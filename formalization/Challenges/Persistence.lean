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

/-! # Corollary 10.2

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
/-- A nonempty compact interval of admissible heights, possibly a singleton. -/
def Heights (lo hi : ℝ) : Prop := 0 < lo ∧ lo ≤ hi ∧ hi < 1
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
/-- (2.3). Both the interval and the mass bound precede the scale quantifier. -/
def SeedFamily (v : Traces) : Prop :=
  ∃ B > (0 : ℝ), ∃ m > (0 : ℝ), ∀ T > (0 : ℝ),
    Trace (v T) ∧ m ≤ ∫ x in -B..B, v T x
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
/-- Extension for testing uniqueness among bounded mild competitors. The
paper specifies the reaction only on [0,1], where this equals f. -/
def extendedReaction (g : Medium) (s z : ℝ) := reaction g s (max 0 (min 1 z))
/-- Existence, regularity and uniqueness on the physical strip. A competitor
need only be mild. No value outside the strip enters uniqueness. -/
def WellPosed (S T : ℝ) (g : Medium) (v : Scalar) : Prop :=
  ∃ u : Field, Solves S T g v u ∧ ∀ w : Field,
    (Mild S T (extendedReaction g) v w ∨ (Mild S T (reaction g) v w ∧ InRange S T w)) →
      EqOn w u (Icc 0 (S*T))
/-- Actual PDE family on a finite slow interval. -/
def Evolves (S : ℝ) (g : Medium) (v : Traces) (u : Fields) : Prop :=
  ∀ T > (0 : ℝ), Solves S T g (v T) (u T)
/-- One family on the entire positive time axis, tested on all finite windows. -/
def OnAxis (g : Medium) (v : Traces) (P : Fields → Prop) : Prop :=
  (∀ S > (0 : ℝ), ∀ T > (0 : ℝ), WellPosed S T g (v T)) ∧
  (∃ u, ∀ S > (0 : ℝ), Evolves S g v u) ∧
  ∀ u, (∀ S > (0 : ℝ), Evolves S g v u) → P u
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
/-- Motion Wₖ for an extended positive rate. -/
def ratePath (g : Medium) (k : EReal) := position g (rateCost k)
/-- The extended rightmost superlevel position. The complete order on EReal
gives −∞ for the empty set and +∞ for a set unbounded above. -/
def rightmost (u : Field) (θ t : ℝ) : EReal :=
  sSup ((fun x : ℝ => (x : EReal)) '' {x : ℝ | θ ≤ u t x})
/-- A real rightmost position. Use only with a finiteness assertion. -/
def level (u : Field) (θ t : ℝ) := (rightmost u θ t).toReal
/-- Finiteness and attainment at the indicated height. -/
def Crosses (u : Field) (θ t : ℝ) : Prop :=
  rightmost u θ t = ↑(level u θ t) ∧ u t (level u θ t) = θ
/-- Scaled rightmost position at physical time t. -/
def scaled (u : Fields) (θ T t : ℝ) : EReal := (↑(T⁻¹) : EReal) * rightmost (u T) θ t
/-- The real-scale net at fixed slow time s. -/
def observed (u : Fields) (θ s T : ℝ) : EReal := scaled u θ T (s*T)
/-- The full finite-limit test at one fixed height, on a set of slow times.
The finite limiting value may depend on s. -/
def FiniteAtHeight (u : Fields) (I : Set ℝ) (θ : ℝ) : Prop :=
  ∀ s ∈ I, ∃ z : ℝ, Tendsto (observed u θ s) atTop (𝓝 (↑z : EReal))
/-- A single height, chosen before all observation times. -/
def OneHeight (u : Fields) (I : Set ℝ) : Prop :=
  ∃ θ ∈ Ioo (0 : ℝ) 1, FiniteAtHeight u I θ
/-- The path Y is the actual limit, at every requested time and height. -/
def AllHeights (u : Fields) (I : Set ℝ) (Y : Scalar) : Prop :=
  ∀ θ ∈ Ioo (0 : ℝ) 1, ∀ s ∈ I, Tendsto (observed u θ s) atTop (𝓝 (↑(Y s) : EReal))
/-- Arbitrary moving physical observations. Positivity and membership in the
physical window follow eventually at an interior positive slow time. -/
def Observes (T t : ℕ → ℝ) (s : ℝ) : Prop :=
  Tendsto T atTop atTop ∧ Tendsto (fun i => t i / T i) atTop (𝓝 s)
/-- Actual physical level velocity. The whole nearby level is real and
attained, so the derivative cannot use EReal.toReal at an infinite value. -/
def LevelSpeed (u : Field) (θ t v : ℝ) : Prop :=
  (∀ᶠ τ in 𝓝 t, Crosses u θ τ) ∧ HasDerivAt (level u θ) v t
/-- Uniform convergence of derivatives, with simultaneous eventual
differentiability on every compact interval of levels. -/
def VelocityLimit (u : Fields) (T t : ℕ → ℝ) (c : ℝ) : Prop :=
  ∀ lo hi, Heights lo hi → ∀ ε > (0 : ℝ), ∀ᶠ i in atTop,
    ∀ θ ∈ Icc lo hi, ∃ v : ℝ, LevelSpeed (u (T i)) θ (t i) v ∧ |v-c| < ε
/-- Convergence on every compact spatial interval in all derivative orders
up to k, with the stated regularity of the limit and the late profiles. -/
def LocalC (k : ℕ) (w : ℕ → Scalar) (W : Scalar) : Prop :=
  ContDiff ℝ k W ∧ (∀ᶠ i in atTop, ContDiff ℝ k (w i)) ∧
  ∀ j : ℕ, j ≤ k → ∀ R > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ i in atTop,
    ∀ z ∈ Icc (-R) R, |iteratedDeriv j (w i) z - iteratedDeriv j W z| < ε
/-- Translate by the rightmost half-height at the observation time. -/
def centered (u : Field) (t z : ℝ) := u t (level u (1/2) t + z)
/-- The two limits in (2.12), for every sequence, with an explicitly
specified limiting wave. No slow rescaling of the spatial offset occurs. -/
def Instant (u : Fields) (s c : ℝ) (W : Scalar) : Prop :=
  ∀ T t : ℕ → ℝ, Observes T t s →
    VelocityLimit u T t c ∧ (∀ᶠ i in atTop, Crosses (u (T i)) (1/2) (t i)) ∧
    LocalC 2 (fun i => centered (u (T i)) (t i)) W
/-- Frozen wave selection at each indicated differentiability point. -/
def SelectsWave (g : Medium) (u : Fields) (Y : Scalar) (I : Set ℝ) : Prop :=
  ∀ s ∈ I, DifferentiableAt ℝ Y s →
    let c := deriv Y s
    leastSpeed g s ≤ c ∧ Wave g s c (profile g s c) ∧
    (∃! W : Scalar, Wave g s c W) ∧ Instant u s c (profile g s c)
/-- Section 9, departure from C on the specified slow-time domain.
Only positive times count. In the empty case sInf in EReal is +∞. -/
def departure (I : Set ℝ) (Y C : Scalar) : EReal :=
  sInf ((fun s : ℝ => (s : EReal)) '' {s ∈ I | 0 < s ∧ Y s ≠ C s})
/-- Logarithmic height coordinate U, decreasing from one to zero. -/
def logistic (y : ℝ) : ℝ := 1 / (1 + Real.exp y)
/-- The ramped Nagumo medium. The reaction is u(1−u)(s+u). -/
def nagumo (s u : ℝ) := s + u
/-- Constant exponent q in (10.1). -/
def qN : ℝ := 1 / Real.sqrt 2
/-- Continued Nagumo position C. -/
def nagumoC (s : ℝ) := qN*s + s^2/(2*qN)
/-- The normalized logistic wave used for exact persistence. -/
def nagumoWave (x : ℝ) := logistic (qN*x)
/-- (10.6) uses the integral of the entire right tail. The extended logarithm
also handles zero mass and an infinite integral without returning a finite default. -/
def TailRate (v : Scalar) (k : EReal) : Prop :=
  0 < k ∧ Tendsto (fun x => negLog x (mass v (Ici x))) atTop (𝓝 k)
/-- Full departure table (10.7), including k=+∞. -/
def DepartureTable (k : EReal) : Prop :=
  let d := departure (Ici 0) (ratePath nagumo k) nagumoC
  (k < ↑qN → d = ↑(2 * qN * k.toReal)) ∧
  (k = ↑qN → d = ⊤) ∧ (↑qN < k → d = 1)
/-- All slow times for one height, with prescribed limit C(s). -/
def Persists (u : Fields) : Prop :=
  ∃ θ ∈ Ioo (0 : ℝ) 1, ∀ s > (0 : ℝ),
    Tendsto (observed u θ s) atTop (𝓝 (↑(nagumoC s) : EReal))
/-- Pointwise cost convergence on *all* positive slow distances. -/
def CriticalCost (v : Traces) : Prop :=
  ∀ l > (0 : ℝ), Tendsto (fun T => scaleCost v T l) atTop (𝓝 (↑(qN*l) : EReal))

/-- Corollary 10.2, p. 32. The fixed-data clause assumes no rate or tail
regularity. The family clause assumes no common limiting cost. -/
theorem corollary_10_2 :
  (∀ v : Scalar, Seeded v →
    OnAxis nagumo (fixed v) (fun u =>
      (OneHeight u (Ioi 0) ↔ ∃ k : EReal, TailRate v k) ∧
      ∀ k : EReal, TailRate v k →
        AllHeights u (Ioi 0) (ratePath nagumo k) ∧
        SelectsWave nagumo u (ratePath nagumo k) (Ioi 0) ∧ DepartureTable k)) ∧
  (∀ v : Traces, SeedFamily v → RegularTails v →
    OnAxis nagumo v (fun u =>
      (Persists u ↔ CriticalCost v) ∧
      (CriticalCost v →
        AllHeights u (Ioi 0) nagumoC ∧
        ∀ s > (0 : ℝ), Wave nagumo s (qN+s/qN) nagumoWave ∧
          Instant u s (qN+s/qN) nagumoWave))) := by
  sorry

end FrontSelection
