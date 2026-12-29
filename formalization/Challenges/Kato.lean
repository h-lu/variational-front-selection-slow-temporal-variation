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

/-! # (8.5), Lemma 8.3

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
/-- Difference W of reciprocal slopes in §8.3. -/
def reciprocal (p : Field) (Q : Scalar) (t y : ℝ) := (p t y)⁻¹ - (Q y)⁻¹
/-- Diffusion coefficient D in (8.5). -/
def heightDiffusion (p : Field) (Q : Scalar) (t y : ℝ) := p t y * Q y
/-- Drift b in (8.5). -/
def heightDrift (g : Medium) (T : ℝ) (p : Field) (Q : Scalar) (t y : ℝ) :=
  g (t/T) (logistic y) - skew y * heightDiffusion p Q t y
/-- The differentiated defect S_Q in (8.5). -/
def slopeSource (g : Medium) (T : ℝ) (Q : Scalar) (t : ℝ) :=
  deriv (heightSpeedAt g (t/T) Q)
/-- Either positive part in Lemma 8.3. -/
def positivePart (plus : Bool) (W : Field) (t y : ℝ) :=
  max (if plus then W t y else -W t y) 0
/-- Admissible smooth cutoff χ. -/
def Cutoff (χ : Scalar) : Prop :=
  ContDiff ℝ ∞ χ ∧ Monotone χ ∧ (∀ y ≤ (1/4 : ℝ), χ y = 0) ∧ ∀ y ≥ (1 : ℝ), χ y = 1
/-- Case (i) is represented by oneEnd = true, case (ii) by false. -/
def stripCutoff (χ : Scalar) (oneEnd : Bool) (N y : ℝ) :=
  if oneEnd then χ (y+N) else χ (y+N) * χ (N-y)
/-- Reference exponential for the two comparable weights. -/
def referenceWeight (oneEnd : Bool) (γ y : ℝ) :=
  if oneEnd then Real.exp (γ*y) else Real.exp (-γ*|y|)
/-- The weighted positive part M(t) in (8.6). -/
def weightedMass (χ φ : Scalar) (oneEnd : Bool) (N : ℝ) (H : Field) (t : ℝ) :=
  ∫ y in -N..N, stripCutoff χ oneEnd N y * φ y * H t y
/-- Hypotheses on p, Q, drift and the right boundary in Lemma 8.3.
Both bounds use common constants m and B, which can be enlarged jointly. -/
def DriftStrip (g : Medium) (T L R N m B ρ Y₀ : ℝ) (p : Field) (Q : Scalar)
    (oneEnd plus : Bool) : Prop :=
  ContDiff ℝ 2 Q ∧
  (∀ y ∈ Icc (-N) N, Q y ∈ Icc m B) ∧
  (∀ t ∈ Icc L R, ∀ y ∈ Icc (-N) N,
    let ratio := heightDrift g T p Q t y / heightDiffusion p Q t y
    p t y ∈ Icc m (B * Real.sqrt (1 + |y|)) ∧
    (y < -Y₀ → ρ ≤ ratio) ∧
    (Y₀ < y → if oneEnd then ρ ≤ ratio else ratio ≤ -ρ)) ∧
  (oneEnd = true → ∃ δ > (0 : ℝ), ∀ t ∈ Icc L R, ∀ y ∈ Icc (N-δ) N,
    positivePart plus (reciprocal p Q) t y = 0)

/-- Reciprocal divergence form (8.5), derived on a genuine inverse branch. -/
theorem reciprocal_equation :
  ∀ (S T : ℝ) (g : Medium) (v : Scalar) (u x : Field) (O : Set (ℝ × ℝ)),
    Admissible S g → 0 < T → Trace v → Solves S T g v u →
    IsOpen O → O ⊆ Ioo 0 (S*T) ×ˢ univ → InverseOn u x O →
    ∀ Q : Scalar, ContDiff ℝ 2 Q → (∀ y, 0 < Q y) →
      let p := branchSlope u x
      let W := reciprocal p Q
      let D := heightDiffusion p Q
      let b := heightDrift g T p Q
      ∀ t y, (t,y) ∈ O →
        HasDerivAt (fun τ => W τ y)
          (dxx (fun τ z => D τ z * W τ z) t y +
           dx (fun τ z => b τ z * W τ z) t y + slopeSource g T Q t y) t := by
  sorry

/-- Lemma 8.3. Uniform constants are chosen before N, the time interval,
the solution branch and the comparison slope. The derivative inequality
is almost everywhere in time, with the two-sided case free of boundary order. -/
theorem lemma_8_3 :
  ∀ (S : ℝ) (g : Medium), Admissible S g →
    ∀ (χ : Scalar), Cutoff χ → ∀ oneEnd plus : Bool,
    ∀ m > (0 : ℝ), ∀ B > (0 : ℝ), ∀ ρ > (0 : ℝ), ∀ Y₀ > (0 : ℝ),
    ∀ᶠ γ : ℝ in 𝓝[>] 0, ∃ κ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ A > (0 : ℝ),
    ∀ᶠ N : ℝ in atTop, ∃ φ : Scalar, ContDiff ℝ 2 φ ∧
      (∀ y, 0 < φ y ∧ referenceWeight oneEnd γ y / A ≤ φ y ∧
        φ y ≤ A * referenceWeight oneEnd γ y) ∧
      ∀ T > (0 : ℝ), ∀ L R : ℝ, 0 < L → L < R → R ≤ S*T →
      ∀ (v : Scalar) (u x : Field) (Q : Scalar), Trace v → Solves S T g v u →
      InverseOn u x (Icc L R ×ˢ Icc (-N) N) →
      let p := branchSlope u x
      DriftStrip g T L R N m B ρ Y₀ p Q oneEnd plus →
      let H := positivePart plus (reciprocal p Q)
      let M := weightedMass χ φ oneEnd N H
      ∀ᵐ t ∂volume.restrict (Ioo L R), ∃ d : ℝ, HasDerivAt M d t ∧
        d ≤ -κ * M t + (∫ y in -N..N, φ y * |slopeSource g T Q t y|) +
          C * Real.sqrt (1+N) * Real.exp (-γ*N) := by
  sorry

end FrontSelection
