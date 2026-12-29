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

/-! # §8.3 end of proof of Theorem 2.3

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
/-- Traces indexed by the positive real scale T. -/
abbrev Traces := ℝ → Scalar
/-- Physical solutions indexed by T. -/
abbrev Fields := ℝ → Field
/-- Costs on the nonnegative half-line, with actual extended values. -/
abbrev Cost := ℝ → EReal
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
/-- (2.3). Both the interval and the mass bound precede the scale quantifier. -/
def SeedFamily (v : Traces) : Prop :=
  ∃ B > (0 : ℝ), ∃ m > (0 : ℝ), ∀ T > (0 : ℝ),
    Trace (v T) ∧ m ≤ ∫ x in -B..B, v T x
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
/-- Actual PDE family on a finite slow interval. -/
def Evolves (S : ℝ) (g : Medium) (v : Traces) (u : Fields) : Prop :=
  ∀ T > (0 : ℝ), Solves S T g (v T) (u T)
/-- Nonnegative Lebesgue mass, including on unbounded sets. -/
def mass (v : Scalar) (I : Set ℝ) : ℝ≥0∞ :=
  ∫⁻ x in I, ENNReal.ofReal (v x)
/-- (2.4). Supremum over every unit interval whose left endpoint is at least x. -/
def unitMass (v : Scalar) (x : ℝ) : ℝ≥0∞ :=
  ⨆ w : ℝ, ⨆ _ : x ≤ w, mass v (Icc w (w + 1))
/-- Scaled negative logarithm. For positive T, zero mass gives +∞ and
infinite mass gives −∞. -/
def negLog (T : ℝ) (m : ℝ≥0∞) : EReal := (↑(T⁻¹) : EReal) * (-ENNReal.log m)
/-- Cost H_T. The value at zero is set separately. -/
def scaleCost (v : Traces) (T l : ℝ) : EReal :=
  if 0 < l then negLog T (unitMass (v T) (T*l)) else 0
/-- Lower pointwise cost over real T tending to infinity. -/
def lowerCost (v : Traces) (l : ℝ) : EReal :=
  if 0 < l then liminf (fun T => scaleCost v T l) atTop else 0
/-- Upper pointwise cost over real T tending to infinity. -/
def upperCost (v : Traces) (l : ℝ) : EReal :=
  if 0 < l then limsup (fun T => scaleCost v T l) atTop else 0
/-- A cost in the sense of Definition 2.1. -/
def IsCost (H : Cost) : Prop := H 0 = 0 ∧ ∀ l > (0 : ℝ), 0 ≤ H l
/-- The alternative in (2.5), with a specified positive lower slope.
Only the finite branch needs a real-valued continuous restriction. -/
def RegularWith (H : Cost) (d : ℝ) : Prop :=
  IsCost H ∧ 0 < d ∧
  ((∀ l > (0 : ℝ), H l = ⊤) ∨
   ((∀ l > (0 : ℝ), H l < ⊤) ∧ ContinuousOn (fun l => (H l).toReal) (Ioi 0) ∧
     ∀ w v : ℝ, 0 ≤ w → w < v → H w + ↑(d * (v-w)) ≤ H v))
/-- Regular cost. A positive jump at zero is permitted. -/
def Regular (H : Cost) : Prop := ∃ d, RegularWith H d
/-- Both pointwise costs have the regularity required in Theorem 2.3. -/
def RegularTails (v : Traces) : Prop := Regular (lowerCost v) ∧ Regular (upperCost v)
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
/-- The ordinary launch or the single paid launch in Definition 2.2.
The real witness h excludes any infinite price. -/
def Launch (H : Cost) (r l h : ℝ) : Prop :=
  (l = 0 ∧ h = 0) ∨ (r = 0 ∧ 0 < l ∧ H l = ↑h)
/-- (2.7), including the sign and the full intermediate-time test.
The squared equality and λ ≥ 0 specify the nonnegative square root. -/
def Chord (a : Scalar) (r b h lam : ℝ) : Prop :=
  r < b ∧ 0 ≤ lam ∧ 0 ≤ primitive a b - primitive a r - h ∧
  lam^2 * (b-r) = primitive a b - primitive a r - h ∧
  ∀ v ∈ Ioo r b, primitive a v - primitive a r - h ≤ lam^2 * (v-r)
/-- Contribution of one interval. The last two parameters of the rule are
the minimum ordinary and paid exponents, both zero in Definition 2.2. -/
def Segment (a c : Scalar) (H : Cost) (free paid : ℝ)
    (i : ℕ) (r b z : ℝ) : Prop :=
  r < b ∧ ((z = ∫ v in r..b, c v) ∨
    ∃ l h lam : ℝ, Launch H r l h ∧ (l ≠ 0 → i = 0) ∧ Chord a r b h lam ∧
      (if l = 0 then free else paid) ≤ lam ∧ z = l + 2*lam*(b-r))
/-- All finite sums on [r,s]. Only indices below n occur in the sum.
The empty partition has coincident endpoints and sum zero. -/
def sums (a c : Scalar) (H : Cost) (free paid r s : ℝ) : Set ℝ :=
  {y | ∃ (n : ℕ) (t z : ℕ → ℝ), t 0 = r ∧ t n = s ∧
    (∀ i < n, Segment a c H free paid i (t i) (t (i+1)) (z i)) ∧
    y = ∑ i ∈ Finset.range n, z i}
/-- Y = X[H], a supremum with no optimizer supplied. -/
def path (a c : Scalar) (H : Cost) (s : ℝ) : ℝ :=
  sSup (sums a c H 0 0 0 s)
/-- The selected path for the actual linear growth and least frozen speed. -/
def position (g : Medium) (H : Cost) := path (growth g) (leastSpeed g) H
/-- X from the lower cost. -/
def upperPath (g : Medium) (v : Traces) := position g (lowerCost v)
/-- Z from the upper cost. -/
def lowerPath (g : Medium) (v : Traces) := position g (upperCost v)
/-- Starting coordinate in (2.8). An ordinary segment uses the full supremum
at r, independently of attainment by a finite partition. -/
def launchPoint (Y : Scalar) (r l : ℝ) := if l = 0 then Y r else l
/-- Active linear arrival with the displayed start, price and exponent. -/
def Active (a c : Scalar) (H : Cost) (s r l h lam : ℝ) : Prop :=
  let Y := path a c H
  0 ≤ r ∧ Launch H r l h ∧ Chord a r s h lam ∧
    Y s = launchPoint Y r l + 2*lam*(s-r)
/-- The whole set Λ_H(s). -/
def exponents (a c : Scalar) (H : Cost) (s : ℝ) : Set ℝ :=
  {lam | ∃ r l h, Active a c H s r l h lam}
/-- The extended rightmost superlevel position. The complete order on EReal
gives −∞ for the empty set and +∞ for a set unbounded above. -/
def rightmost (u : Field) (θ t : ℝ) : EReal :=
  sSup ((fun x : ℝ => (x : EReal)) '' {x : ℝ | θ ≤ u t x})
/-- A real rightmost position. Use only with a finiteness assertion. -/
def level (u : Field) (θ t : ℝ) := (rightmost u θ t).toReal
/-- Finiteness and attainment at the indicated height. -/
def Crosses (u : Field) (θ t : ℝ) : Prop :=
  rightmost u θ t = ↑(level u θ t) ∧ u t (level u θ t) = θ
/-- Arbitrary moving physical observations. Positivity and membership in the
physical window follow eventually at an interior positive slow time. -/
def Observes (T t : ℕ → ℝ) (s : ℝ) : Prop :=
  Tendsto T atTop atTop ∧ Tendsto (fun i => t i / T i) atTop (𝓝 s)
/-- Agreement on the full finite interval, including both endpoints. -/
def Agreement (S : ℝ) (g : Medium) (v : Traces) : Prop :=
  EqOn (lowerPath g v) (upperPath g v) (Icc 0 S)
/-- Logarithmic height coordinate U, decreasing from one to zero. -/
def logistic (y : ℝ) : ℝ := 1 / (1 + Real.exp y)
/-- J = −U'. -/
def jac (y : ℝ) := logistic y * (1 - logistic y)
/-- Normalized slope at any specified occurrence of U(y). -/
def slopeAt (u : Field) (t x y : ℝ) := -dx u t x / jac y
/-- The spatial inverse of a normalized wave in height coordinates. -/
def waveInverse (W : Scalar) (y : ℝ) : ℝ := Classical.epsilon (fun x => W x = logistic y)
/-- Slope of the wave in (2.6), evaluated at the inverse height. -/
def frozenSlope (g : Medium) (s c y : ℝ) :=
  let W := profile g s c
  (-deriv W (waveInverse W y)) / jac y
/-- Standing input of §§7–8. Agreement here is entirely variational.
No PDE convergence or regularity of an inverse front is assumed. -/
def CommonPath (S : ℝ) (g : Medium) (v : Traces) (u : Fields) : Prop :=
  Admissible S g ∧ SeedFamily v ∧ RegularTails v ∧ Evolves S g v u ∧ Agreement S g v
/-- Normalized slope p along a specified inverse branch. -/
def branchSlope (u x : Field) (t y : ℝ) := slopeAt u t (x t y) y
/-- The inverse obtained from the actual rightmost superlevel. -/
def rightInverse (u : Field) (t y : ℝ) := level u (logistic y) t
/-- Slope at the rightmost inverse, used only on intervals of genuine crossings. -/
def rightSlope (u : Field) := branchSlope u (rightInverse u)
/-- Finiteness, attainment and strict transversality at the rightmost crossing. -/
def InvertibleAt (u : Field) (t y : ℝ) : Prop :=
  Crosses u (logistic y) t ∧ dx u t (rightInverse u t y) < 0

/-- Final slope convergence of §8 on growing inverse strips. At each fixed
compact height interval both orders converge there. No global inverse for a
finite scale is required. -/
theorem slope_limit :
  ∀ (S : ℝ) (g : Medium) (v : Traces) (u : Fields), CommonPath S g v u →
    let X := upperPath g v
    ∀ s ∈ Ioo 0 S, DifferentiableAt ℝ X s →
      let c := deriv X s
      let P := frozenSlope g s c
      (growth g s = 0 → c = leastSpeed g s ∧ exponents (growth g) (leastSpeed g) (lowerCost v) s = ∅) ∧
      ∀ T t : ℕ → ℝ, Observes T t s →
        ∀ K > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ i in atTop,
          let p := rightSlope (u (T i)) (t i)
          ∀ y ∈ Icc (-K) K, InvertibleAt (u (T i)) (t i) y ∧
            DifferentiableAt ℝ p y ∧ |p y - P y| + |deriv p y - deriv P y| < ε := by
  sorry

end FrontSelection
