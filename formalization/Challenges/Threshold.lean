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

/-! # §6.2 proof of Theorem 6.2 when the lower rate is zero, (6.4), threshold characterization, (6.5)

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
/-- Positive integral on a bounded interval for one fixed trace. -/
def Seeded (v : Scalar) : Prop :=
  Trace v ∧ ∃ B > (0 : ℝ), 0 < ∫ x in -B..B, v x
/-- The repeated family of one fixed trace. -/
def fixed (v : Scalar) : Traces := fun _ => v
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
/-- Infinite cost for a positive start. -/
def stepCost (l : ℝ) : EReal := if 0 < l then ⊤ else 0
/-- Cost kℓ, including k = +∞. -/
def rateCost (k : EReal) (l : ℝ) : EReal := if 0 < l then k * ↑l else 0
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
/-- D(r,s), allowing arbitrary mixtures but no paid launches. -/
def ordinary (a c : Scalar) (r s : ℝ) : ℝ :=
  sSup (sums a c stepCost 0 0 r s)
/-- The selected path for the actual linear growth and least frozen speed. -/
def position (g : Medium) (H : Cost) := path (growth g) (leastSpeed g) H
/-- The step motion W∞. -/
def stepPath (g : Medium) := position g stepCost
/-- Motion Wₖ for an extended positive rate. -/
def ratePath (g : Medium) (k : EReal) := position g (rateCost k)
/-- The extended rightmost superlevel position. The complete order on EReal
gives −∞ for the empty set and +∞ for a set unbounded above. -/
def rightmost (u : Field) (θ t : ℝ) : EReal :=
  sSup ((fun x : ℝ => (x : EReal)) '' {x : ℝ | θ ≤ u t x})
/-- Scaled rightmost position at physical time t. -/
def scaled (u : Fields) (θ T t : ℝ) : EReal := (↑(T⁻¹) : EReal) * rightmost (u T) θ t
/-- The real-scale net at fixed slow time s. -/
def observed (u : Fields) (θ s T : ℝ) : EReal := scaled u θ T (s*T)
/-- Concave majorant on the specified closed interval. -/
def Majorizes (r s : ℝ) (B L : Scalar) : Prop :=
  ConcaveOn ℝ (Icc r s) L ∧ ∀ v ∈ Icc r s, B v ≤ L v
/-- The pointwise infimum of *all* concave majorants. -/
def hull (r s : ℝ) (B : Scalar) (x : ℝ) : ℝ :=
  sInf {z | ∃ L : Scalar, Majorizes r s B L ∧ z = L x}
/-- Verification that the infimum gives the least majorant on the whole interval. -/
def LeastHull (r s : ℝ) (B : Scalar) : Prop :=
  Majorizes r s B (hull r s B) ∧
  ∀ L, Majorizes r s B L → ∀ v ∈ Icc r s, hull r s B v ≤ L v
/-- Slope of the majorant of A. Values at nondifferentiability points are
irrelevant to the Lebesgue integrals. -/
def hullSlope (a : Scalar) (r s : ℝ) := deriv (hull r s (primitive a))
/-- (3.2). The left endpoint is held at zero even for positive h. -/
def paidGrowth (a : Scalar) (r h v : ℝ) :=
  if v = r then 0 else primitive a v - primitive a r - h
/-- Slope in (3.2) at almost every point of [r,s]. -/
def paidSlope (a : Scalar) (r s h : ℝ) := deriv (hull r s (paidGrowth a r h))
/-- Effective linear displacement in (3.2), with zero diagonal integral. -/
def effective (a : Scalar) (r s h : ℝ) :=
  2 * ∫ v in r..s, Real.sqrt (paidSlope a r s h v)
/-- Fixed-trace lower exponential rate of the unit-interval mass. -/
def lowerRate (v : Scalar) : EReal := liminf (fun x => negLog x (unitMass v x)) atTop
/-- Integrand in (6.2), involving the derivative of the least concave majorant. -/
def rateIntegrand (a : Scalar) (k s v : ℝ) : ℝ :=
  let z := Real.sqrt (hullSlope a 0 s v)
  2*z + (max (z-k) 0)^2 / k
/-- Gₖ(s), with Gₖ(0) = 0 by the diagonal integral. -/
def gain (a : Scalar) (k s : ℝ) := ∫ v in (0 : ℝ)..s, rateIntegrand a k s v
/-- Positive finite admissible rates at s, embedded in the complete order. -/
def sufficientRates (g : Medium) (s : ℝ) : Set EReal :=
  {z | ∃ k > (0 : ℝ), z = ↑k ∧ gain (growth g) k s ≤ stepPath g s}
/-- k_c of (6.2), possibly infinite. The inner infimum can be zero. -/
def criticalRate (g : Medium) : EReal :=
  sSup ((fun s => sInf (sufficientRates g s)) '' Ioi (0 : ℝ))
/-- Hypothesis (2.2) on each finite interval, with local constants. -/
def GlobalMedium (g : Medium) : Prop := ∀ S > (0 : ℝ), Admissible S g

/-- The zero-rate case in the proof of Theorem 6.2. Some accumulated
growth must precede the observation. No regularity of either cost is assumed. -/
theorem zero_rate :
  ∀ (S : ℝ) (g : Medium) (v : Scalar) (u : Fields),
    Admissible S g → Seeded v → Evolves S g (fixed v) u → lowerRate v = 0 →
    ∀ s ∈ Ioc 0 S, (∃ r ∈ Ioo 0 s, 0 < primitive (growth g) r) →
      ∀ θ ∈ Ioo (0 : ℝ) 1, limsup (observed u θ s) atTop = ⊤ := by
  sorry

/-- (6.4), including attainment, and the step-motion threshold for every
positive extended rate, whether or not a is positive somewhere. -/
theorem gain_formula :
  ∀ g : Medium, GlobalMedium g →
    let a := growth g
    let c := leastSpeed g
    (∀ s > (0 : ℝ), (sufficientRates g s).Nonempty ∧ LeastHull 0 s (primitive a)) ∧
    (∀ k > (0 : ℝ), ∀ s ≥ (0 : ℝ),
      IntervalIntegrable (rateIntegrand a k s) volume 0 s ∧
      IsGreatest ((fun h => h / k + effective a 0 s h) '' Icc 0 (primitive a s))
        (gain a k s) ∧
      IsGreatest ((fun r => gain a k r + ordinary a c r s) '' Icc 0 s)
        (ratePath g (↑k) s)) ∧
    (∀ k : EReal, 0 < k → (EqOn (ratePath g k) (stepPath g) (Ici 0) ↔ criticalRate g ≤ k)) ∧
    (∀ k j : EReal, 0 < k → k < j → EqOn (ratePath g k) (ratePath g j) (Ici 0) →
      EqOn (ratePath g k) (stepPath g) (Ici 0)) := by
  sorry

/-- (6.5) applies only to nondecreasing linear growth. -/
theorem increasing_threshold :
  ∀ g : Medium, GlobalMedium g → MonotoneOn (growth g) (Ici 0) →
    let W := stepPath g
    let A := primitive (growth g)
    criticalRate g = sSup ((fun s : ℝ =>
      (↑((W s - Real.sqrt ((W s)^2 - 4*s*A s)) / (2*s)) : EReal)) '' Ioi 0) := by
  sorry

end FrontSelection
