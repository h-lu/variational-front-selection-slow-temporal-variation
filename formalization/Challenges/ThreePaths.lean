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

/-! # Corollary 9.4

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
/-- The repeated family of one fixed trace. -/
def fixed (v : Scalar) : Traces := fun _ => v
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
/-- Finite-window statements include existence and apply to every solution. -/
def OnWindow (S : ℝ) (g : Medium) (v : Traces) (P : Fields → Prop) : Prop :=
  (∀ T > (0 : ℝ), WellPosed S T g (v T)) ∧
  (∃ u, Evolves S g v u) ∧ ∀ u, Evolves S g v u → P u
/-- Infinite cost for a positive start. -/
def stepCost (l : ℝ) : EReal := if 0 < l then ⊤ else 0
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
/-- The step motion W∞. -/
def stepPath (g : Medium) := position g stepCost
/-- A strict upward corner of the macroscopic position. -/
def Upward (Y : Scalar) (s : ℝ) : Prop :=
  ∃ l r : ℝ, HasDerivWithinAt Y l (Iio s) s ∧ HasDerivWithinAt Y r (Ioi s) s ∧ l < r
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
/-- The path Y is the actual limit, at every requested time and height. -/
def AllHeights (u : Fields) (I : Set ℝ) (Y : Scalar) : Prop :=
  ∀ θ ∈ Ioo (0 : ℝ) 1, ∀ s ∈ I, Tendsto (observed u θ s) atTop (𝓝 (↑(Y s) : EReal))
/-- Uniform ε-estimate, including finiteness of every position being compared.
The time set is specified in physical units. -/
def PositionOn (u : Fields) (Y : Scalar) (lo hi : ℝ) (times : ℝ → Set ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ T : ℝ in atTop, ∀ θ ∈ Icc lo hi, ∀ t ∈ times T,
    ∃ x : ℝ, rightmost (u T) θ t = ↑x ∧ |x / T - Y (t / T)| < ε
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
/-- Right exponent of the spatial profile, measured at +∞. -/
def RightExponent (W : Scalar) (b : ℝ) : Prop :=
  Tendsto (fun x => -deriv W x / W x) atTop (𝓝 b)
/-- Speed on a specified continuation. -/
def branchSpeed (a b : Scalar) (s : ℝ) := b s + a s / b s
/-- Integrated continuation C in (9.1). -/
def continued (a b : Scalar) := primitive (branchSpeed a b)
/-- (9.1) at a single frozen time, including existence with the prescribed tail. -/
def BranchAt (g : Medium) (s b : ℝ) : Prop :=
  let a := growth g s
  let c := b + a / b
  0 < b ∧ (∃ W, Wave g s c W ∧ RightExponent W b) ∧
    leastSpeed g s = if a ≤ b^2 then c else 2 * Real.sqrt a
/-- Continuous positive branch on the entire window. -/
def Branch (S : ℝ) (g : Medium) (b : Scalar) : Prop :=
  ContinuousOn b (Icc 0 S) ∧ ∀ s ∈ Icc 0 S, BranchAt g s (b s)
/-- Section 9, departure from C on the specified slow-time domain.
Only positive times count. In the empty case sInf in EReal is +∞. -/
def departure (I : Set ℝ) (Y C : Scalar) : EReal :=
  sInf ((fun s : ℝ => (s : EReal)) '' {s ∈ I | 0 < s ∧ Y s ≠ C s})
/-- Average growth on [r,s], with the continuous diagonal value. -/
def average (a : Scalar) (r s : ℝ) :=
  if r = s then a s else (primitive a s - primitive a r) / (s-r)
/-- Ordinary exponent λ_{r,s}. -/
def chordRoot (a : Scalar) (r s : ℝ) := Real.sqrt (average a r s)
/-- Ordinary linear displacement L(r,s). -/
def linear (a : Scalar) (r s : ℝ) := 2 * (s-r) * chordRoot a r s
/-- Strict crossing of a=b² at a single interior time. -/
def FrozenCrossing (S : ℝ) (a b : Scalar) (sf : ℝ) : Prop :=
  sf ∈ Ioo 0 S ∧ a sf = (b sf)^2 ∧
  (∀ s ∈ Ico 0 sf, a s < (b s)^2) ∧ ∀ s ∈ Ioc sf S, (b s)^2 < a s
/-- Unique root in J, with the value of the root explicitly named. -/
def UniqueRoot (J : Set ℝ) (f : Scalar) (x : ℝ) : Prop :=
  x ∈ J ∧ f x = 0 ∧ ∀ y ∈ J, f y = 0 → y = x
/-- Early crossing of the two explicit predictions with a strict upward corner. -/
def Early (S sf : ℝ) (a b X : Scalar) : Prop :=
  let C := continued a b
  ∃ d : ℝ, UniqueRoot (Ioo 0 sf) (fun s => C s - linear a 0 s) d ∧
    departure (Icc 0 S) X C = ↑d ∧ EqOn X C (Icc 0 d) ∧
    EqOn X (linear a 0) (Icc d S) ∧ Upward X d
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
/-- The step motion as an actual PDE limit on a finite window, including
uniform position down to every positive time and the interior wave conclusion. -/
def StepExperiment (S : ℝ) (g : Medium) : Prop :=
  let X := stepPath g
  OnWindow S g (fixed step) (fun u =>
    AllHeights u (Ioc 0 S) X ∧
    (∀ lo hi, Heights lo hi → PositionOn u X lo hi (fun T => Ioc 0 (S*T))) ∧
    SelectsWave g u X (Ioo 0 S))
/-- Common growth in (9.11). -/
def exampleGrowth (s : ℝ) := 1/4 + s
/-- Prescribed spatial exponent in (9.11). -/
def exampleExponent (κ s : ℝ) := Real.sqrt (13/20 + κ*(s - 2/5))
/-- The nonpolynomial perturbation 0.015(1+s)u² cos u. -/
def exampleH (s u : ℝ) := (3/200) * (1+s) * u^2 * Real.cos u
/-- Time-dependent reaction coefficient for a computed coefficient function B. -/
def exampleG (B : Scalar) (s u : ℝ) := perturbed (exampleGrowth s) (B s) (exampleH s) s u
/-- The unknown B must solve the actual inverse-wave problem at every time. -/
def ExampleCoefficient (κ : ℝ) (B : Scalar) : Prop :=
  ∀ s ∈ unitI, ∃ P, RapidPair (exampleGrowth s) (exampleExponent κ s) (exampleH s) (B s, P)
/-- Continuous velocity at a departure point, with the speed of the continuation. -/
def ContinuousDeparture (X C c : Scalar) (d : ℝ) : Prop :=
  departure unitI X C = ↑d ∧ EqOn X C (Icc 0 d) ∧
  HasDerivAt X (c d) d ∧ ContinuousAt (deriv X) d

/-- Corollary 9.4, pp. 29–30. The three paths are real functions on [0,1].
All data, the coefficient construction, frozen crossing and step motion
are included. The speed signs are stated on the intervals in the proof. -/
theorem corollary_9_4 :
  ∀ κ ∈ ({(4:ℝ)/5, 1/4, 0} : Set ℝ),
    let a := exampleGrowth
    let b := exampleExponent κ
    let C := continued a b
    let c := branchSpeed a b
    (∀ s ∈ unitI, Perturbation (a s) (b s) (exampleH s)) ∧
    ∃ B : Scalar, ExampleCoefficient κ B ∧ ContDiffOn ℝ ∞ B unitI ∧
      (∀ B', ExampleCoefficient κ B' → EqOn B' B unitI) ∧
      let g := exampleG B
      let X := stepPath g
      Admissible 1 g ∧ Branch 1 g b ∧ FrozenCrossing 1 a b (2/5) ∧ StepExperiment 1 g ∧
      (κ = 4/5 → Early 1 (2/5) a b X) ∧
      (κ = 1/4 → ContinuousDeparture X C c (2/5) ∧
        ∀ s ∈ Ioo (2/5 : ℝ) (3/5), DifferentiableAt ℝ X s ∧ c s < deriv X s) ∧
      (κ = 0 → ContinuousDeparture X C c (4/5) ∧
        ∀ s ∈ Ioo (4/5 : ℝ) 1, DifferentiableAt ℝ X s ∧ deriv X s < c s) := by
  sorry

end FrontSelection
