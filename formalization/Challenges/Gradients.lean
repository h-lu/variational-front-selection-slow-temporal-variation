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

/-! # (4.4), (4.5), (8.2), Lemma 4.1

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
/-- Step trace, with its specified value at zero. -/
def step (x : ℝ) : ℝ := if x ≤ 0 then 1 else 0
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
/-- Logarithmic height coordinate U, decreasing from one to zero. -/
def logistic (y : ℝ) : ℝ := 1 / (1 + Real.exp y)
/-- J = −U'. -/
def jac (y : ℝ) := logistic y * (1 - logistic y)
/-- Normalized slope at any specified occurrence of U(y). -/
def slopeAt (u : Field) (t x y : ℝ) := -dx u t x / jac y
/-- Defect of the spatial slope relative to an amplitude test F. -/
def slopeDefect (u : Field) (F : Scalar) (t x : ℝ) := -dx u t x - F (u t x)
/-- The ratio of the same spatial slope to a strictly positive amplitude test. -/
def slopeRatio (u : Field) (F : Scalar) (t x : ℝ) := -dx u t x / F (u t x)

/-- The heat gradient estimate (4.4) for any measurable input between zero and one. -/
theorem kernel_gradient :
  ∃ C > (0 : ℝ), ∀ v : Scalar, Trace v → ∀ h > (0 : ℝ), ∀ x : ℝ, ∀ b ∈ Ioc (0 : ℝ) 1,
    heat h v x ≤ b →
      let k := fun y => |deriv (kernel h) (x-y)| * v y
      Integrable k ∧ (∫ y, k y) ≤ C / Real.sqrt h * b * Real.sqrt (1 + |Real.log b|) := by
  sorry

/-- Differential identities (4.5) and (8.2) at all intermediate heights.
The positive test is arbitrary. A common L for both comparisons exists
even on intervals of zero linear growth. -/
theorem slope_identities :
  ∀ (S : ℝ) (g : Medium), Admissible S g →
    (∃ L > (0 : ℝ), ∃ m > (0 : ℝ), ∀ s ∈ Icc 0 S, ∀ z ∈ unitI,
      m ≤ derivWithin (g s) unitI z + L*g s z) ∧
    ∀ T > (0 : ℝ), ∀ (v : Scalar) (u : Field), Trace v → Solves S T g v u →
    ∀ F : Scalar, ContDiff ℝ 2 F → (∀ z ∈ Ioo (0 : ℝ) 1, 0 < F z) →
    ∀ t ∈ Ioo 0 (S*T), ∀ x, u t x ∈ Ioo (0 : ℝ) 1 →
      let z := u t x
      let f := reaction g (t/T)
      let w := slopeDefect u F
      let R := slopeRatio u F
      let h := deriv (fun y => f y / F y) z
      let F₂ := deriv (deriv F) z
      ContDiffAt ℝ 2 (w t) x ∧ ContDiffAt ℝ 2 (R t) x ∧
      HasDerivAt (fun τ => w τ x)
        (dxx w t x + (deriv f z + F₂*(w t x + 2*F z))*w t x + (F z)^2*(h + F₂)) t ∧
      HasDerivAt (fun τ => R τ x)
        (dxx R t x - 2*deriv F z*R t x*dx R t x + R t x*F z*(h + F₂*(R t x)^2)) t := by
  sorry

/-- Lemma 4.1. Constants are chosen before the scale, trace or crossing.
Constant-in-s fields are included. -/
theorem lemma_4_1 :
  ∀ (S : ℝ) (g : Medium), Admissible S g →
    ∃ C > (0 : ℝ), ∃ m > (0 : ℝ), ∀ T > (0 : ℝ),
      (∀ (v : Scalar) (u : Field), Trace v → Solves S T g v u →
        ∀ t ∈ Icc 1 (S*T), ∀ x : ℝ,
          (∀ z ∈ ({u t x, 1 - u t x} : Set ℝ), z ∈ Ioo (0 : ℝ) 1 →
            |dx u t x| ≤ C * z * Real.sqrt (1 + |Real.log z|)) ∧
          ∀ y, u t x = logistic y → |slopeAt u t x y| ≤ C * Real.sqrt (1 + |y|)) ∧
      ∀ w : Field, Solves S T g step w → ∀ t ∈ Ioc 0 (S*T),
        StrictAnti (w t) ∧ Tendsto (w t) atBot (𝓝 1) ∧ Tendsto (w t) atTop (𝓝 0) ∧
        ∀ y : ℝ, (∃! x, w t x = logistic y) ∧ ∀ x, w t x = logistic y →
          m ≤ slopeAt w t x y ∧
          ∀ (v : Scalar) (u : Field), Trace v → Solves S T g v u →
            ∀ z, u t z = w t x → -dx u t z ≤ -dx w t x := by
  sorry

end FrontSelection
