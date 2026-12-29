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

/-! # Appendix A before Proposition A.1, Proposition A.1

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
/-- The normalized ODE and both limits at infinity in (2.6). -/
def WaveEquation (g : Medium) (s c : ℝ) (W : Scalar) : Prop :=
  ContDiff ℝ 2 W ∧ W 0 = 1/2 ∧
  Tendsto W atBot (𝓝 1) ∧ Tendsto W atTop (𝓝 0) ∧
  ∀ x : ℝ, deriv (deriv W) x + c * deriv W x + reaction g s (W x) = 0
/-- A strictly decreasing frozen connection. WaveLaw also tests every
weakly decreasing solution of the same normalized ODE. -/
def Wave (g : Medium) (s c : ℝ) (W : Scalar) : Prop :=
  StrictAnti W ∧ WaveEquation g s c W
/-- The set of all real wave speeds at s. -/
def speeds (g : Medium) (s : ℝ) : Set ℝ := {c | ∃ W, Wave g s c W}
/-- Infimum over genuine normalized waves. Attainment is a conclusion. -/
def leastSpeed (g : Medium) (s : ℝ) : ℝ := sInf (speeds g s)
/-- A normalized frozen profile. Whenever used in a limit it is required to
solve (2.6), and uniqueness is part of the frozen-wave result. -/
def profile (g : Medium) (s c : ℝ) : Scalar := Classical.epsilon (Wave g s c)
/-- Right exponent of the spatial profile, measured at +∞. -/
def RightExponent (W : Scalar) (b : ℝ) : Prop :=
  Tendsto (fun x => -deriv W x / W x) atTop (𝓝 b)
/-- (9.1) at a single frozen time, including existence with the prescribed tail. -/
def BranchAt (g : Medium) (s b : ℝ) : Prop :=
  let a := growth g s
  let c := b + a / b
  0 < b ∧ (∃ W, Wave g s c W ∧ RightExponent W b) ∧
    leastSpeed g s = if a ≤ b^2 then c else 2 * Real.sqrt a
/-- Logarithmic height coordinate U, decreasing from one to zero. -/
def logistic (y : ℝ) : ℝ := 1 / (1 + Real.exp y)
/-- J = −U'. -/
def jac (y : ℝ) := logistic y * (1 - logistic y)
/-- E = 1−2U. -/
def skew (y : ℝ) := 1 - 2 * logistic y
/-- A positive bounded solution of the frozen slope equation (4.7). -/
def SlopeODE (g : Medium) (s c : ℝ) (P : Scalar) : Prop :=
  (∃ M : ℝ, ∀ y, P y ∈ Ioc 0 M) ∧
  ∀ y, HasDerivAt P (skew y * P y + g s (logistic y) / P y - c) y
/-- The spatial inverse of a normalized wave in height coordinates. -/
def waveInverse (W : Scalar) (y : ℝ) : ℝ := Classical.epsilon (fun x => W x = logistic y)
/-- Slope of the wave in (2.6), evaluated at the inverse height. -/
def frozenSlope (g : Medium) (s c y : ℝ) :=
  let W := profile g s c
  (-deriv W (waveInverse W y)) / jac y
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
/-- Continuous jet coordinates on the compact amplitude interval, in the sup norm. -/
abbrev JetSpace := Fin 3 → C(↥(Icc (0 : ℝ) 1), ℝ)
/-- Parameter space containing (a,b,h,h',h''). -/
abbrev Parameters := ℝ × ℝ × JetSpace
/-- Identification of the function parameter with its C² jet. -/
def Represents (H : JetSpace) (h : Scalar) : Prop :=
  ∀ (j : Fin 3) (u : ↥(Icc (0 : ℝ) 1)), H j u = jet j.val h u.val
/-- Output coordinates B,w,w' with the sup norm for both whole-line functions. -/
abbrev CorrectionSpace := ℝ × (ℝ →ᵇ ℝ) × (ℝ →ᵇ ℝ)
/-- Smooth dependence in Proposition A.1, using a smooth local extension
at boundary parameter values. The last component controls the C¹ norm of w.
The partial derivative varies b with a and the entire jet fixed. -/
def SmoothPair (a b : ℝ) (h : Scalar) : Prop :=
  ∃ H : JetSpace, Represents H h ∧
    ∃ (V : Set Parameters) (F : Parameters → CorrectionSpace),
      IsOpen V ∧ (a,b,H) ∈ V ∧ ContDiffOn ℝ ∞ F V ∧
      (∃ d > (0 : ℝ), HasDerivAt (fun v => (F (a,v,H)).1) d b) ∧
      ∀ p ∈ V, ∀ h' : Scalar, Represents p.2.2 h' → Perturbation p.1 p.2.1 h' →
        let w : Scalar := (F p).2.1
        let P := fun y => p.2.1 * (1 + logistic y * w y)
        RapidPair p.1 p.2.1 h' ((F p).1, P) ∧ ∀ y, HasDerivAt w ((F p).2.2 y) y

/-- The unperturbed calculation before Proposition A.1 has no upper ratio bound. -/
theorem cubic_branch :
  ∀ a ≥ (0 : ℝ), ∀ b > (0 : ℝ),
    let g := perturbed a b (fun _ => 0)
    BranchAt g 0 b ∧ Wave g 0 (b + a/b) (fun x => logistic (b*x)) ∧
    frozenSlope g 0 (b + a/b) = fun _ => b := by
  sorry

/-- Proposition A.1, p. 33, including uniqueness in the stated neighborhood,
parameter dependence, the least speed and both normalized spatial tail laws. -/
theorem proposition_A_1 :
  ∀ (a b : ℝ) (h : Scalar), Perturbation a b h →
    (∃! pair, RapidPair a b h pair) ∧ SmoothPair a b h ∧
    ∀ pair, RapidPair a b h pair →
      let g := perturbed a pair.1 h
      let c := b + a/b
      let W := profile g 0 c
      let Wmin := profile g 0 (leastSpeed g 0)
      BranchAt g 0 b ∧ Wave g 0 c W ∧ frozenSlope g 0 c = pair.2 ∧
      (∃ K > (0 : ℝ), Tendsto (fun x => W x / (K * Real.exp (-b*x))) atTop (𝓝 1)) ∧
      (b^2 < a → Wave g 0 (leastSpeed g 0) Wmin ∧
        ∃ K > (0 : ℝ), Tendsto (fun x => Wmin x / (K*x*Real.exp (-Real.sqrt a*x))) atTop (𝓝 1)) := by
  sorry

end FrontSelection
