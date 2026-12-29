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

/-! # (A.3)–(A.4), (A.5), proof of Proposition A.1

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
/-- Logarithmic height coordinate U, decreasing from one to zero. -/
def logistic (y : ℝ) : ℝ := 1 / (1 + Real.exp y)
/-- E = 1−2U. -/
def skew (y : ℝ) := 1 - 2 * logistic y
/-- A positive bounded solution of the frozen slope equation (4.7). -/
def SlopeODE (g : Medium) (s c : ℝ) (P : Scalar) : Prop :=
  (∃ M : ℝ, ∀ y, P y ∈ Ioc 0 M) ∧
  ∀ y, HasDerivAt P (skew y * P y + g s (logistic y) / P y - c) y
/-- The frozen form of (9.10), viewed as a time-independent medium. -/
def perturbed (a B : ℝ) (h : Scalar) : Medium := fun _ u => a + 2 * B^2 * u + h u
/-- The continuous value of h(u)/u at zero is zero under the flatness assumptions. -/
def quotientH (h : Scalar) (u : ℝ) := if u = 0 then 0 else h u / u
/-- Parameter domain and (A.1). Derivatives at the two endpoints are one-sided. -/
def Perturbation (a b : ℝ) (h : Scalar) : Prop :=
  0 < b ∧ a / b^2 ∈ Ico (0 : ℝ) 2 ∧ ContDiffOn ℝ 2 h unitI ∧
  h 0 = 0 ∧ derivWithin h unitI 0 = 0 ∧
  ∀ u ∈ unitI, ∃ d : ℝ, HasDerivWithinAt (quotientH h) d unitI u ∧ |d| ≤ b^2 / 20
/-- Correction variable in (A.2), determined by P since U(y)>0. -/
def correction (b : ℝ) (P : Scalar) (y : ℝ) := (P y / b - 1) / logistic y
/-- The exact bounded neighborhood and slope ODE for the unknown pair (B,P). -/
def RapidPair (a b : ℝ) (h : Scalar) (pair : ℝ × Scalar) : Prop :=
  let B := pair.1
  let P := pair.2
  0 < B ∧ SlopeODE (perturbed a B h) 0 (b+a/b) P ∧
    |2*B^2/b^2 - 2| ≤ 3/100 ∧
    ∀ y : ℝ, |correction b P y| ≤ 3/100 ∧ P y = b * (1 + logistic y * correction b P y)
/-- Density μ in the bounded inverse of Appendix A. -/
def betaDensity (γ y : ℝ) :=
  (logistic y)^γ * (1 - logistic y)^(5-γ)
/-- Normalized integral against μ(y) dy. -/
def betaMean (γ : ℝ) (F : Scalar) :=
  (∫ y, betaDensity γ y * F y) / (∫ y, betaDensity γ y)
/-- (A.4), in the order (σ,w). -/
def betaInverse (γ : ℝ) (F : Scalar) : ℝ × Scalar :=
  let m := betaMean γ F
  (-m, fun y => (∫ v in Iic y, betaDensity γ v * (F v - m)) / betaDensity γ y)
/-- A bounded solution with one unknown constant in (A.3). -/
def BoundedCorrection (γ : ℝ) (F : Scalar) (p : ℝ × Scalar) : Prop :=
  (∃ M, ∀ y, |p.2 y| ≤ M) ∧
  ∀ y, HasDerivAt p.2 ((γ - 5 * logistic y) * p.2 y + p.1 + F y) y
/-- The closed maximum-norm ball in the unknown constant and correction. -/
def correctionBall (m : ℝ) : Set (ℝ × Scalar) :=
  {p | |p.1| ≤ m ∧ Continuous p.2 ∧ ∀ y, |p.2 y| ≤ m}
/-- An upper bound for the distance in the same maximum norm. -/
def ApartAtMost (p z : ℝ × Scalar) (d : ℝ) : Prop :=
  |p.1-z.1| ≤ d ∧ ∀ y, |p.2 y - z.2 y| ≤ d
/-- H₀+R in (A.5), with p = (σ,w). -/
def shootingForce (a b : ℝ) (h : Scalar) (p : ℝ × Scalar) (y : ℝ) :=
  let u := logistic y
  let w := p.2 y
  let H₀ := h u / (b^2*u)
  H₀ + u*w/(1+u*w) * ((a/b^2 + 2*u)*w - p.1 - H₀)
/-- Explicit nonlinear map in Appendix A, Step 2. -/
def shootingMap (a b : ℝ) (h : Scalar) (p : ℝ × Scalar) :=
  betaInverse (2 - a/b^2) (shootingForce a b h p)
/-- Reconstruction of the original unknowns (B,P). -/
def recoverPair (b : ℝ) (p : ℝ × Scalar) : ℝ × Scalar :=
  (b * Real.sqrt (1 + p.1/2), fun y => b * (1 + logistic y * p.2 y))

/-- (A.3)–(A.4), uniqueness and the two operator bounds in Appendix A,
Step 1. The Lipschitz condition uses the amplitude coordinate U(y). -/
theorem shooting_inverse :
  ∀ γ ∈ Ioc (0 : ℝ) 2,
    Integrable (betaDensity γ) ∧ 0 < (∫ y, betaDensity γ y) ∧
    betaMean γ logistic = γ/5 ∧
    ∀ F : Scalar, Continuous F → (∃ M, ∀ y, |F y| ≤ M) →
      let p := betaInverse γ F
      Integrable (fun y => betaDensity γ y * F y) ∧
      BoundedCorrection γ F p ∧ (∀ z, BoundedCorrection γ F z → z = p) ∧
      ∀ L ≥ (0 : ℝ),
        ((∀ v z, |F v - F z| ≤ L * |logistic v - logistic z|) → ∀ y, |p.2 y| ≤ L/5) ∧
        ((∀ y, |F y| ≤ L * logistic y) → ∀ y, |p.2 y| ≤ 2*L) := by
  sorry

/-- The contraction bound and correspondence of fixed points with (A.2).
All parameters are quantified over the entire domain of Proposition A.1. -/
theorem shooting_contraction :
  ∀ (a b : ℝ) (h : Scalar), Perturbation a b h →
    let D := correctionBall (3/100)
    let F := shootingMap a b h
    (∃ m ∈ Ioo (0 : ℝ) (3/100), MapsTo F D (correctionBall m)) ∧
    (∃ k ∈ Ico (0 : ℝ) (37/50), ∀ p ∈ D, ∀ z ∈ D, ∀ d ≥ (0 : ℝ),
      ApartAtMost p z d → ApartAtMost (F p) (F z) (k*d)) ∧
    (∃! p, p ∈ D ∧ F p = p) ∧
    ∀ z, RapidPair a b h z ↔ ∃ p ∈ D, F p = p ∧ recoverPair b p = z := by
  sorry

end FrontSelection
