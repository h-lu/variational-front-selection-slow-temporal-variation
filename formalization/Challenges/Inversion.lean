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

/-! # (4.1), (4.2), (4.6), (4.6)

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
/-- E = 1−2U. -/
def skew (y : ℝ) := 1 - 2 * logistic y
/-- Normalized slope at any specified occurrence of U(y). -/
def slopeAt (u : Field) (t x y : ℝ) := -dx u t x / jac y
/-- Left side of the slope inequality in (5.11), in slow time. -/
def heightSpeedAt (g : Medium) (s : ℝ) (P : Scalar) (y : ℝ) :=
  -deriv P y + skew y * P y + g s (logistic y) / P y
/-- A local inverse branch through genuinely decreasing occurrences of U(y).
Continuity selects a single branch if several such crossings coexist. -/
def InverseOn (u x : Field) (D : Set (ℝ × ℝ)) : Prop :=
  ContinuousOn (Function.uncurry x) D ∧
    ∀ z ∈ D, u z.1 (x z.1 z.2) = logistic z.2 ∧ dx u z.1 (x z.1 z.2) < 0
/-- Normalized slope p along a specified inverse branch. -/
def branchSlope (u x : Field) (t y : ℝ) := slopeAt u t (x t y) y
/-- Equal-height velocity (4.1). -/
def heightSpeed (g : Medium) (T : ℝ) (p : Field) (t y : ℝ) :=
  heightSpeedAt g (t/T) (p t) y
/-- Right side of the slope equation (4.2). -/
def slopeRHS (g : Medium) (T : ℝ) (p : Field) (t y : ℝ) :=
  (p t y)^2 * dxx p t y + (g (t/T) (logistic y) - skew y * (p t y)^2) * dx p t y +
    p t y * (deriv (g (t/T)) (logistic y) - 2*(p t y)^2) * jac y

/-- (4.1)–(4.2) and the inverse identities in (4.6) throughout any open branch. -/
theorem inverse_equations :
  ∀ (S T : ℝ) (g : Medium) (v : Scalar) (u x : Field) (D : Set (ℝ × ℝ)),
    Admissible S g → 0 < T → Trace v → Solves S T g v u →
    IsOpen D → D ⊆ Ioo 0 (S*T) ×ˢ univ → InverseOn u x D →
    let p := branchSlope u x
    ∀ t y, (t,y) ∈ D →
      HasDerivAt (x t) (p t y)⁻¹ y ∧ ContDiffAt ℝ 2 (p t) y ∧
      HasDerivAt (fun τ => x τ y) (heightSpeed g T p t y) t ∧
      HasDerivAt (fun τ => p τ y) (slopeRHS g T p t y) t ∧
      heightSpeed g T p t y =
        (dxx u t (x t y) + reaction g (t/T) (logistic y)) / (-dx u t (x t y)) ∧
      dx p t y = skew y * p t y - dxx u t (x t y) / (p t y * jac y) := by
  sorry

/-- Uniform bound in (4.6) at an arbitrary decreasing crossing. -/
theorem inverse_bound :
  ∀ (S : ℝ) (g : Medium), Admissible S g →
    ∀ K > (0 : ℝ), ∀ m > (0 : ℝ), ∃ C > (0 : ℝ),
    ∀ T > (0 : ℝ), ∀ (v : Scalar) (u : Field), Trace v → Solves S T g v u →
      ∀ t ∈ Icc 2 (S*T), ∀ y ∈ Icc (-K) K, ∀ x, u t x = logistic y →
        let p := slopeAt u t x y
        m ≤ p →
        |(dxx u t x + reaction g (t/T) (logistic y)) / (-dx u t x)| +
          |skew y * p - dxx u t x / (p * jac y)| ≤ C := by
  sorry

end FrontSelection
