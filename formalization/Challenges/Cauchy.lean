/- SPDX-License-Identifier: Apache-2.0
Mathematics adapted from Haibo Lu, A variational law for front selection under
slow temporal variation, 27 December 2026, 37-page edition (CC BY 4.0). -/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Order.LiminfLimsup

/-! # §2.1 (2.1)–(2.3), §2.1, meaning of the mild trace, §2.2 before Definition 2.2

Standalone statement for semantic review. Proofs are pending.
Generated from Statement.lean by scripts/generate.py.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

/-- A scalar function on the whole real line. -/
abbrev Scalar := ℝ → ℝ
/-- The slow coefficient g, with arguments slow time and amplitude. -/
abbrev Medium := ℝ → Scalar
/-- A physical solution u(t,x), time first. -/
abbrev Field := ℝ → Scalar
/-- The amplitude interval. -/
def unitI : Set ℝ := Icc 0 1
/-- Reaction f in (2.1), without truncation. -/
def reaction (g : Medium) (s u : ℝ) := u * (1 - u) * g s u
/-- Linear growth at zero amplitude. -/
def growth (g : Medium) (s : ℝ) := g s 0
/-- Cumulative growth A, evaluated even across zero-growth intervals. -/
def primitive (a : Scalar) (s : ℝ) := ∫ v in (0 : ℝ)..s, a v
/-- Derivatives on the amplitude interval, including its one-sided endpoint jets. -/
def jet (j : ℕ) (v : Scalar) (x : ℝ) := iteratedDerivWithin j v unitI x
/-- (2.2). The same Hölder constant works for orders zero through two.
At exponent one this is the Lipschitz bound. -/
def Admissible (S : ℝ) (g : Medium) : Prop :=
  0 < S ∧
  (∀ s ∈ Icc 0 S, ContDiffOn ℝ 2 (g s) unitI ∧
    (∀ u ∈ Ioc (0 : ℝ) 1, 0 < g s u) ∧ 0 ≤ growth g s ∧
    (growth g s = 0 → 0 < derivWithin (g s) unitI 0)) ∧
  ∃ ζ ∈ Ioc (0 : ℝ) 1, ∃ C > (0 : ℝ), ∀ s ∈ Icc 0 S, ∀ r ∈ Icc 0 S,
    ∀ j : ℕ, j ≤ 2 → ∀ u ∈ unitI,
      |jet j (g s) u - jet j (g r) u| ≤ C * |s - r| ^ ζ
/-- Lebesgue measurable data with the stated pointwise bounds. No continuity
or condition on the support is imposed. -/
def Trace (v : Scalar) : Prop :=
  AEMeasurable v volume ∧ ∀ x, v x ∈ unitI
/-- The line heat kernel for diffusion coefficient one. Only positive lags
occur inside the open time integrals. -/
def kernel (t z : ℝ) : ℝ :=
  Real.exp (-(z ^ 2) / (4 * t)) / Real.sqrt (4 * Real.pi * t)
/-- The convolution integrand at x. -/
def heatTerm (t : ℝ) (v : Scalar) (x y : ℝ) := kernel t (x - y) * v y
/-- Heat evolution Gₜ ∗ v on the real line. -/
def heat (t : ℝ) (v : Scalar) (x : ℝ) : ℝ := ∫ y, heatTerm t v x y
/-- Duhamel integrand for a reaction F, in physical time. -/
def source (F : Medium) (T : ℝ) (u : Field) (t x r : ℝ) :=
  heat (t - r) (fun y => F (r / T) (u r y)) x
/-- Bounded mild evolution on [0,ST] from the given measurable representative.
Both integrations in the Duhamel formula must exist. No uniform convergence
to a discontinuous trace is imposed. -/
def Mild (S T : ℝ) (F : Medium) (v : Scalar) (u : Field) : Prop :=
  u 0 = v ∧
  (∃ M : ℝ, ∀ t ∈ Icc 0 (S*T), ∀ x, |u t x| ≤ M) ∧
  (∀ t ∈ Icc 0 (S*T), AEMeasurable (u t) volume) ∧
  ∀ t ∈ Ioc 0 (S*T), ∀ x : ℝ,
    Integrable (heatTerm t v x) ∧
    (∀ r ∈ Ioo 0 t, Integrable (heatTerm (t-r) (fun y => F (r/T) (u r y)) x)) ∧
    IntegrableOn (source F T u t x) (Ioo 0 t) ∧
    u t x = heat t v x + ∫ r in Ioo 0 t, source F T u t x r
/-- Spatial derivative of a physical field. -/
def dx (u : Field) (t x : ℝ) := deriv (u t) x
/-- Spatial second derivative of a physical field. -/
def dxx (u : Field) (t x : ℝ) := deriv (dx u t) x
/-- Classical regularity and the pointwise PDE on the positive-time strip.
At the last time the time derivative is from the left. -/
def ClassicalPDE (S T : ℝ) (g : Medium) (u : Field) : Prop :=
  let I := Ioc 0 (S*T)
  let rhs := fun t x => dxx u t x + reaction g (t/T) (u t x)
  (∀ w ∈ ({u, dx u, dxx u, rhs} : Set Field),
    ContinuousOn (Function.uncurry w) (I ×ˢ univ)) ∧
  ∀ t ∈ I, ContDiff ℝ 2 (u t) ∧
    ∀ x, HasDerivWithinAt (fun r => u r x) (rhs t x) I t
/-- Invariant range on the closed strip. -/
def InRange (S T : ℝ) (u : Field) : Prop :=
  ∀ t ∈ Icc 0 (S*T), ∀ x, u t x ∈ unitI
/-- The actual solution of (2.1), using the original reaction in both equations. -/
def Solves (S T : ℝ) (g : Medium) (v : Scalar) (u : Field) : Prop :=
  Mild S T (reaction g) v u ∧ InRange S T u ∧ ClassicalPDE S T g u
/-- Extension for testing uniqueness among bounded mild competitors. The
paper specifies the reaction only on [0,1], where this equals f. -/
def extendedReaction (g : Medium) (s z : ℝ) := reaction g s (max 0 (min 1 z))
/-- Existence, regularity and uniqueness on the physical strip. A competitor
need only be mild. No value outside the strip enters uniqueness. -/
def WellPosed (S T : ℝ) (g : Medium) (v : Scalar) : Prop :=
  ∃ u : Field, Solves S T g v u ∧ ∀ w : Field,
    (Mild S T (extendedReaction g) v w ∨ (Mild S T (reaction g) v w ∧ InRange S T w)) →
      EqOn w u (Icc 0 (S*T))
/-- Linearization from a point mass exp(−Th) at physical time Tr and position zero. -/
def pointSolution (a : Scalar) (T r h : ℝ) (t x : ℝ) :=
  Real.exp (T * (primitive a (t/T) - primitive a r - h)) * kernel (t-T*r) x

/-- Section 2.1, including data without a seed. -/
theorem cauchy_problem :
  ∀ (S T : ℝ) (g : Medium) (v : Scalar), Admissible S g → 0 < T → Trace v →
    WellPosed S T g v := by
  sorry

/-- Recovery of a rough initial trace by the heat formula in §2.1.
No convergence at each discontinuity and no global uniform convergence
is demanded. A change on a null set does not affect positive times. -/
theorem trace_recovery :
  ∀ (S T : ℝ) (g : Medium) (v : Scalar) (u : Field),
    Admissible S g → 0 < T → Trace v → Solves S T g v u →
    (∀ᵐ x ∂volume, Tendsto (fun t => u t x) (𝓝[>] 0) (𝓝 (v x))) ∧
    (∀ B > (0 : ℝ), Tendsto (fun t => ∫ x in -B..B, |u t x - v x|) (𝓝[>] 0) (𝓝 0)) ∧
    ∀ (w : Scalar) (z : Field), Trace w → v =ᵐ[volume] w → Solves S T g w z →
      EqOn u z (Ioc 0 (S*T)) := by
  sorry

/-- Elementary linear solution before Definition 2.2, including its initial
measure, evolution and the exact logarithmic prefactor along each ray. -/
theorem linear_propagation :
  ∀ (S : ℝ) (a : Scalar), 0 < S → ContinuousOn a (Icc 0 S) →
    ∀ r ∈ Ico 0 S, ∀ h ≥ (0 : ℝ), ∀ T > (0 : ℝ),
      let w := pointSolution a T r h
      (∀ φ : Scalar, Continuous φ → (∃ C, ∀ x, |φ x| ≤ C) →
        (∀ t ∈ Ioc (T*r) (S*T), Integrable (fun x => w t x * φ x)) ∧
        Tendsto (fun t => ∫ x, w t x * φ x) (𝓝[>] (T*r)) (𝓝 (Real.exp (-T*h) * φ 0))) ∧
      (∀ t ∈ Ioc (T*r) (S*T), ContDiff ℝ 2 (w t) ∧ ∀ x,
        HasDerivWithinAt (fun τ => w τ x) (dxx w t x + a (t/T)*w t x) (Ioc (T*r) (S*T)) t) ∧
      ∀ v ∈ Ioc r S, ∀ lam : ℝ,
        Real.log (w (v*T) (2*lam*T*(v-r))) / T =
          primitive a v - primitive a r - h - lam^2*(v-r) -
          Real.log (4*Real.pi*T*(v-r)) / (2*T) := by
  sorry

end FrontSelection
