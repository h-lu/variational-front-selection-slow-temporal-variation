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

/-! # Lemma 4.2, §4.2 near (4.7), Lemma 4.2 step 2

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
/-- Wave existence and uniqueness assertions of §2.2 and Lemma 4.2. -/
def WaveLaw (S : ℝ) (g : Medium) : Prop :=
  ContinuousOn (leastSpeed g) (Icc 0 S) ∧
  ∀ s ∈ Icc 0 S,
    0 < leastSpeed g s ∧ 2 * Real.sqrt (growth g s) ≤ leastSpeed g s ∧
    IsLeast (speeds g s) (leastSpeed g s) ∧
    ∀ c : ℝ, (c ∈ speeds g s ↔ leastSpeed g s ≤ c) ∧
      (∀ W, Antitone W → WaveEquation g s c W →
        Wave g s c W ∧ ∀ x : ℝ, deriv W x < 0) ∧
      (leastSpeed g s ≤ c →
        (∃! W : Scalar, Wave g s c W) ∧ Wave g s c (profile g s c) ∧
        ∀ x : ℝ, deriv (profile g s c) x < 0)
/-- Arbitrary moving physical observations. Positivity and membership in the
physical window follow eventually at an interior positive slow time. -/
def Observes (T t : ℕ → ℝ) (s : ℝ) : Prop :=
  Tendsto T atTop atTop ∧ Tendsto (fun i => t i / T i) atTop (𝓝 s)
/-- Convergence on every compact spatial interval in all derivative orders
up to k, with the stated regularity of the limit and the late profiles. -/
def LocalC (k : ℕ) (w : ℕ → Scalar) (W : Scalar) : Prop :=
  ContDiff ℝ k W ∧ (∀ᶠ i in atTop, ContDiff ℝ k (w i)) ∧
  ∀ j : ℕ, j ≤ k → ∀ R > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ i in atTop,
    ∀ z ∈ Icc (-R) R, |iteratedDeriv j (w i) z - iteratedDeriv j W z| < ε
/-- Smaller characteristic exponent ν₋(s,c). -/
def nuMinus (a : Scalar) (s c : ℝ) := (c - Real.sqrt (c^2 - 4*a s)) / 2
/-- Larger characteristic exponent ν₊(s,c). -/
def nuPlus (a : Scalar) (s c : ℝ) := (c + Real.sqrt (c^2 - 4*a s)) / 2
/-- Exponent β_* of the least wave. -/
def betaStar (g : Medium) (s : ℝ) := nuPlus (growth g) s (leastSpeed g s)
/-- Logarithmic height coordinate U, decreasing from one to zero. -/
def logistic (y : ℝ) : ℝ := 1 / (1 + Real.exp y)
/-- J = −U'. -/
def jac (y : ℝ) := logistic y * (1 - logistic y)
/-- E = 1−2U. -/
def skew (y : ℝ) := 1 - 2 * logistic y
/-- Normalized slope at any specified occurrence of U(y). -/
def slopeAt (u : Field) (t x y : ℝ) := -dx u t x / jac y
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
/-- Slope P_* of the least wave. -/
def leastSlope (g : Medium) (s : ℝ) := frozenSlope g s (leastSpeed g s)
/-- Limit at the left end in (4.8). -/
def leftRoot (g : Medium) (s c : ℝ) := (Real.sqrt (c^2 + 4 * g s 1) - c) / 2
/-- The right root in (4.8), including c = c_* and a = 0. -/
def rightRoot (g : Medium) (s c : ℝ) :=
  if c = leastSpeed g s then betaStar g s else nuMinus (growth g) s c
/-- Exponential convergence of the slope and its first derivative at both ends. -/
def ExponentialEnds (P : Scalar) (l r : ℝ) : Prop :=
  ∃ C > (0 : ℝ), ∃ ρ > (0 : ℝ),
    (∀ᶠ y in atBot, |P y - l| + |deriv P y| ≤ C * Real.exp (ρ*y)) ∧
    (∀ᶠ y in atTop, |P y - r| + |deriv P y| ≤ C * Real.exp (-ρ*y))
/-- Continuous dependence in C¹ on compact y-intervals throughout the
closed speed epigraph, tested by every convergent sequence. -/
def SlopeContinuity (S : ℝ) (g : Medium) : Prop :=
  ∀ s ∈ Icc 0 S, ∀ c ≥ leastSpeed g s, ∀ r v : ℕ → ℝ,
    Tendsto r atTop (𝓝 s) → Tendsto v atTop (𝓝 c) →
    (∀ i, r i ∈ Icc 0 S ∧ leastSpeed g (r i) ≤ v i) →
    LocalC 1 (fun i => frozenSlope g (r i) (v i)) (frozenSlope g s c)
/-- (4.9), for all traces in [0,1], all occurrences and all heights on
each fixed compact y-interval. The terminal time S is allowed. -/
def LateSlopeBound (S : ℝ) (g : Medium) : Prop :=
  ∀ s ∈ Ioc 0 S, ∀ T t : ℕ → ℝ, Observes T t s →
    (∀ᶠ i in atTop, t i ∈ Ioc 0 (S * T i)) →
    ∀ R > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ i in atTop,
      ∀ (v : Scalar) (u : Field), Trace v → Solves S (T i) g v u →
        ∀ y ∈ Icc (-R) R, ∀ x, u (t i) x = logistic y →
          slopeAt u (t i) x y ≤ leastSlope g s y + ε

/-- Lemma 4.2, pp. 12–14, with the root gap (8.7). The slope and its roots are properties of
actual waves. No least speed or slope is an input. -/
theorem lemma_4_2 :
  ∀ (S : ℝ) (g : Medium), Admissible S g →
    WaveLaw S g ∧ SlopeContinuity S g ∧ LateSlopeBound S g ∧
    (∃ m > (0 : ℝ), ∀ s ∈ Icc 0 S, ∀ y, m ≤ leastSlope g s y) ∧
    (∀ s ∈ Icc 0 S, 0 < growth g s → ∀ c > leastSpeed g s,
      betaStar g s * nuMinus (growth g) s c < growth g s ∧
      betaStar g s * nuMinus (growth g) s (leastSpeed g s) = growth g s) ∧
    ∀ s ∈ Icc 0 S, ∀ c ≥ leastSpeed g s,
      let W := profile g s c
      let P := frozenSlope g s c
      (∀ y, W (waveInverse W y) = logistic y ∧ (∃! x, W x = logistic y)) ∧
      SlopeODE g s c P ∧ (∀ v > c, ∀ y, frozenSlope g s v y < P y) ∧
      Tendsto P atBot (𝓝 (leftRoot g s c)) ∧ Tendsto P atTop (𝓝 (rightRoot g s c)) ∧
      (0 < growth g s → leastSpeed g s < c →
        ExponentialEnds P (leftRoot g s c) (rightRoot g s c)) := by
  sorry

/-- Reconstruction and the upper-function test used in Lemma 4.2 and Appendix A. -/
theorem reconstruction :
  ∀ (S : ℝ) (g : Medium), Admissible S g → ∀ s ∈ Icc 0 S, ∀ c : ℝ,
    (∀ P, SlopeODE g s c P →
      ∃ W, Wave g s c W ∧ ∀ y, W (∫ z in (0 : ℝ)..y, (P z)⁻¹) = logistic y) ∧
    (∀ Q : Scalar, Differentiable ℝ Q → (∃ M : ℝ, ∀ y, Q y ∈ Ioc 0 M) →
      (∀ y, skew y * Q y + g s (logistic y) / Q y - c ≤ deriv Q y) →
      c ∈ speeds g s) := by
  sorry

end FrontSelection
