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

/-! # Front selection on the real line

The definitions below specify mathematical propositions. No result is assumed.
Time and space are real, and all integrals use Lebesgue measure. Values outside
a stated interval can be filled arbitrarily. One-sided derivatives are taken
within the indicated set. All paper references use the final printed numbers.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

-- block Types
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

-- block Medium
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

-- block Trace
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
/-- Step trace, with its specified value at zero. -/
def step (x : ℝ) : ℝ := if x ≤ 0 then 1 else 0
/-- The additional trace hypothesis for the full open-at-zero time range. -/
def UniformLeft (v : Traces) : Prop :=
  (∀ T > (0 : ℝ), Antitone (v T)) ∧
  ∀ ε > (0 : ℝ), ∀ᶠ x in atBot, ∀ T > (0 : ℝ), |v T x - 1| < ε

-- block Heat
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
/-- One family on the entire positive time axis, tested on all finite windows. -/
def OnAxis (g : Medium) (v : Traces) (P : Fields → Prop) : Prop :=
  (∀ S > (0 : ℝ), ∀ T > (0 : ℝ), WellPosed S T g (v T)) ∧
  (∃ u, ∀ S > (0 : ℝ), Evolves S g v u) ∧
  ∀ u, (∀ S > (0 : ℝ), Evolves S g v u) → P u

-- block Wellposed
/-- Section 2.1, including data without a seed. -/
def CauchyProblem : Prop :=
  ∀ (S T : ℝ) (g : Medium) (v : Scalar), Admissible S g → 0 < T → Trace v →
    WellPosed S T g v

-- block Recovery
/-- Recovery of a rough initial trace by the heat formula in §2.1.
No convergence at each discontinuity and no global uniform convergence
is demanded. A change on a null set does not affect positive times. -/
def TraceRecovery : Prop :=
  ∀ (S T : ℝ) (g : Medium) (v : Scalar) (u : Field),
    Admissible S g → 0 < T → Trace v → Solves S T g v u →
    (∀ᵐ x ∂volume, Tendsto (fun t => u t x) (𝓝[>] 0) (𝓝 (v x))) ∧
    (∀ B > (0 : ℝ), Tendsto (fun t => ∫ x in -B..B, |u t x - v x|) (𝓝[>] 0) (𝓝 0)) ∧
    ∀ (w : Scalar) (z : Field), Trace w → v =ᵐ[volume] w → Solves S T g w z →
      EqOn u z (Ioc 0 (S*T))

-- block Costs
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
/-- Infinite cost for a positive start. -/
def stepCost (l : ℝ) : EReal := if 0 < l then ⊤ else 0
/-- Cost kℓ, including k = +∞. -/
def rateCost (k : EReal) (l : ℝ) : EReal := if 0 < l then k * ↑l else 0
/-- Cost B+kℓ only at positive distances. -/
def affineCost (B k l : ℝ) : EReal := if 0 < l then ↑(B + k*l) else 0

-- block UnitMass
/-- Definition 2.1 in ordinary finite-interval integral notation, the
antitone-trace bounds after it, and both extended logarithm conventions.
The supremum is over all real translates, with no attainment assumption. -/
def MassFacts : Prop :=
  (∀ T > (0 : ℝ), negLog T 0 = ⊤ ∧ negLog T ⊤ = ⊥ ∧
    ∀ y > (0 : ℝ), negLog T (ENNReal.ofReal y) = ↑(-Real.log y / T)) ∧
  ∀ v : Scalar, Trace v →
    (∀ x y : ℝ, x ≤ y → IntervalIntegrable v volume x y ∧
      mass v (Icc x y) = ENNReal.ofReal (∫ z in x..y, v z)) ∧
    Antitone (unitMass v) ∧
    ∀ x : ℝ, unitMass v x ≤ 1 ∧
      IsLUB ((fun w => ∫ z in w..(w+1), v z) '' Ici x) (unitMass v x).toReal ∧
      (Antitone v → v (x+1) ≤ (unitMass v x).toReal ∧ (unitMass v x).toReal ≤ v x)

-- block Wave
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

-- block Partitions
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
/-- Velocity of the moving endpoint of a linear segment. -/
def arrival (a : Scalar) (s lam : ℝ) := lam + a s / lam
/-- The candidate speeds in (2.11), including c_*. -/
def velocities (a c : Scalar) (H : Cost) (s : ℝ) : Set ℝ :=
  insert (c s) (arrival a s '' exponents a c H s)
/-- Value in (2.11). The theorem asserts that this supremum is a maximum. -/
def velocity (a c : Scalar) (H : Cost) (s : ℝ) := sSup (velocities a c H s)

-- block PathLaw
/-- A strict upward corner of the macroscopic position. -/
def Upward (Y : Scalar) (s : ℝ) : Prop :=
  ∃ l r : ℝ, HasDerivWithinAt Y l (Iio s) s ∧ HasDerivWithinAt Y r (Ioi s) s ∧ l < r
/-- The complete deterministic conclusion of Theorem 2.3 for a given cost.
The least-upper-bound clauses rule out totalization of an invalid real supremum. -/
def PathLaw (S : ℝ) (a c : Scalar) (H : Cost) : Prop :=
  let Y := path a c H
  let V := velocity a c H
  Y 0 = 0 ∧ (∀ s ∈ Icc 0 S, IsLUB (sums a c H 0 0 0 s) (Y s)) ∧
  (∃ L : ℝ≥0, LipschitzOnWith L Y (Icc 0 S)) ∧
  (∀ s ∈ Ioc 0 S, ∀ lam ∈ exponents a c H s, 0 < lam) ∧
  (∀ s ∈ Ioo 0 S, IsGreatest (velocities a c H s) (V s) ∧
    Tendsto V (𝓝[>] s) (𝓝 (V s)) ∧ HasDerivWithinAt Y (V s) (Ioi s) s ∧
    ∃ l : ℝ, Tendsto V (𝓝[<] s) (𝓝 l) ∧ HasDerivWithinAt Y l (Iio s) s ∧ l ≤ V s) ∧
  {s ∈ Ioo 0 S | ¬ DifferentiableAt ℝ Y s}.Countable ∧
  ∀ s ∈ Ioo 0 S, ¬ DifferentiableAt ℝ Y s → Upward Y s

-- block Levels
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
/-- (2.9). Only the limsup is identified with X. -/
def Envelopes (S : ℝ) (u : Fields) (X Z : Scalar) : Prop :=
  ∀ s ∈ Ioc 0 S, ∀ θ ∈ Ioo (0 : ℝ) 1,
    ↑(Z s) ≤ liminf (observed u θ s) atTop ∧
    liminf (observed u θ s) atTop ≤ limsup (observed u θ s) atTop ∧
    limsup (observed u θ s) atTop = ↑(X s)

-- block Uniform
/-- Uniform ε-estimate, including finiteness of every position being compared.
The time set is specified in physical units. -/
def PositionOn (u : Fields) (Y : Scalar) (lo hi : ℝ) (times : ℝ → Set ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ T : ℝ in atTop, ∀ θ ∈ Icc lo hi, ∀ t ∈ times T,
    ∃ x : ℝ, rightmost (u T) θ t = ↑x ∧ |x / T - Y (t / T)| < ε
/-- (2.10). The lower time t₀ depends on the height interval before ε or T
is chosen. For uniformly left-saturated nonincreasing data use all t > 0. -/
def UniformPosition (S : ℝ) (v : Traces) (u : Fields) (Y : Scalar) : Prop :=
  ∀ lo hi, Heights lo hi →
    (∃ t₀ > (0 : ℝ), PositionOn u Y lo hi (fun T => Icc t₀ (S*T))) ∧
    (UniformLeft v → PositionOn u Y lo hi (fun T => Ioc 0 (S*T)))

-- block Observation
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

-- block Main
/-- Agreement on the full finite interval, including both endpoints. -/
def Agreement (S : ℝ) (g : Medium) (v : Traces) : Prop :=
  EqOn (lowerPath g v) (upperPath g v) (Icc 0 S)
/-- Theorem 2.3, p. 6. The deterministic velocity clauses apply to
every regular H regardless of agreement. -/
def Selection : Prop :=
  ∀ (S : ℝ) (g : Medium) (v : Traces),
    Admissible S g → SeedFamily v → RegularTails v →
    let X := upperPath g v
    let Z := lowerPath g v
    WaveLaw S g ∧
    (∀ s ∈ Icc 0 S, Z s ≤ X s) ∧
    (∀ H : Cost, Regular H → PathLaw S (growth g) (leastSpeed g) H) ∧
    OnWindow S g v (fun u =>
      Envelopes S u X Z ∧
      (OneHeight u (Ioc 0 S) ↔ Agreement S g v) ∧
      (Agreement S g v → AllHeights u (Ioc 0 S) X ∧
        UniformPosition S v u X ∧ SelectsWave g u X (Ioo 0 S)))

-- block Clock
/-- Diffusion time t at physical time τ for a positive diffusivity D(τ/T). -/
def diffusionTime (D : Scalar) (T τ : ℝ) :=
  ∫ r in (0 : ℝ)..τ, D (r/T)
/-- The corresponding physical field, in the original time variable τ. -/
def inPhysicalClock (D : Scalar) (T : ℝ) (u : Field) (τ : ℝ) :=
  u (diffusionTime D T τ)
/-- Original physical reaction with g specified in the diffusion clock. -/
def originalReaction (D : Scalar) (g : Medium) (r z : ℝ) :=
  D r * reaction g (primitive D r) z
/-- §2.1 after (2.2). The kernel lag uses the integrated diffusivity.
This is a change of time for genuine solutions, including the chain rule
for physical velocities whenever the level derivative exists. -/
def DiffusionClock : Prop :=
  ∀ (U T : ℝ) (D : Scalar) (g : Medium), 0 < U → 0 < T →
    ContinuousOn D (Icc 0 U) → (∀ s ∈ Icc 0 U, 0 < D s) →
    let S := primitive D U
    let t := diffusionTime D T
    let J := Ioc 0 (U*T)
    let f := originalReaction D g
    0 < S ∧ StrictMonoOn t (Icc 0 (U*T)) ∧ t '' Icc 0 (U*T) = Icc 0 (S*T) ∧
    (∀ τ ∈ Icc 0 (U*T), t τ = T*primitive D (τ/T) ∧
      HasDerivWithinAt t (D (τ/T)) (Icc 0 (U*T)) τ) ∧
    (Admissible S g → ∀ (v : Scalar) (u : Field), Trace v → Solves S T g v u →
      let w := inPhysicalClock D T u
      w 0 = v ∧ InRange U T w ∧
      ∀ τ ∈ J, ContDiff ℝ 2 (w τ) ∧
        (∀ x : ℝ,
          let q := fun r => heat (t τ - t r) (fun y => f (r/T) (w r y)) x
          IntegrableOn q (Ioo 0 τ) ∧
          w τ x = heat (t τ) v x + (∫ r in Ioo 0 τ, q r) ∧
          HasDerivWithinAt (fun r => w r x)
            (D (τ/T) * dxx w τ x + f (τ/T) (w τ x)) J τ) ∧
        (τ < U*T → ∀ θ ∈ Ioo (0 : ℝ) 1, ∀ c, LevelSpeed u θ (t τ) c →
          LevelSpeed w θ τ (D (τ/T) * c)))

-- block SingleCost
/-- Pointwise convergence of the actual costs to a specified H on (0,∞). -/
def HasCost (v : Traces) (H : Cost) : Prop :=
  ∀ l > (0 : ℝ), Tendsto (fun T => scaleCost v T l) atTop (𝓝 (H l))
/-- The single-cost specialization for arbitrary families, including those
with a positive jump at zero. No assertion of equality on physical scales. -/
def SingleCostLimit : Prop :=
  ∀ (S : ℝ) (g : Medium) (v : Traces) (H : Cost),
    Admissible S g → SeedFamily v → Regular H → HasCost v H →
      let Y := position g H
      OnWindow S g v (fun u =>
        AllHeights u (Ioc 0 S) Y ∧ UniformPosition S v u Y ∧ SelectsWave g u Y (Ioo 0 S))

-- block Geometry
/-- Independent hypotheses of §3, without any hypothesis about PDE solutions. -/
def Geometry (S : ℝ) (a c : Scalar) : Prop :=
  0 < S ∧ ContinuousOn a (Icc 0 S) ∧ ContinuousOn c (Icc 0 S) ∧
  ∀ s ∈ Icc 0 S, 0 ≤ a s ∧ 2 * Real.sqrt (a s) ≤ c s ∧ 0 < c s
/-- Minimum frozen speed on a slow interval. -/
def floorSpeed (S : ℝ) (c : Scalar) := sInf (c '' Icc 0 S)
/-- The larger class of costs used in §3.1 and (7.1). -/
def GeneralCost (H : Cost) : Prop :=
  IsCost H ∧ MonotoneOn H (Ici 0) ∧ LowerSemicontinuousOn H (Ici 0) ∧
  ∃ d > (0 : ℝ), ∀ l ≥ (0 : ℝ), ↑(d*l) ≤ H l

-- block Majorant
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
/-- The cap m(h) for the majorant slopes. -/
def cap (a : Scalar) (r s h : ℝ) :=
  sSup ((fun v => (primitive a v - primitive a r - h) / (v-r)) '' Ioc r s)
/-- Domain for joint continuity, in (r,s,h) order. -/
def budget (S : ℝ) (a : Scalar) : Set (ℝ × ℝ × ℝ) :=
  {p | p.1 ∈ Icc 0 S ∧ p.2.1 ∈ Icc p.1 S ∧
    p.2.2 ∈ Icc 0 (primitive a p.2.1 - primitive a p.1)}

-- block HullFacts
/-- A Lipschitz interior with endpoints allowed to be raised, as in §3.1. -/
def RaisedEndpoints (r s : ℝ) (B : Scalar) : Prop :=
  ∃ (f : Scalar) (L : ℝ≥0), LipschitzOnWith L f (Icc r s) ∧
    EqOn B f (Ioo r s) ∧ f r ≤ B r ∧ f s ≤ B s
/-- (3.1), contact derivatives and the chords of the least concave majorant. -/
def MajorantContacts : Prop :=
  ∀ r s : ℝ, r < s → ∀ B, RaisedEndpoints r s B →
    let G := hull r s B
    let l := (fun v => (B v - B r) / (v-r)) '' Ioc r s
    let h := (fun v => (B s - B v) / (s-v)) '' Ico r s
    LeastHull r s B ∧ G r = B r ∧ G s = B s ∧
    (∃ L, LipschitzOnWith L G (Icc r s)) ∧
    IsLUB l (sSup l) ∧ IsGLB h (sInf h) ∧
    HasDerivWithinAt G (sSup l) (Ioi r) r ∧ HasDerivWithinAt G (sInf h) (Iio s) s ∧
    (∀ᵐ v ∂volume.restrict (Ioo r s),
      DifferentiableAt ℝ B v ∧ DifferentiableAt ℝ G v ∧ (G v = B v → deriv G v = deriv B v)) ∧
    ∀ x ∈ Ioo r s, B x < G x →
      ∃ u ∈ Ico r x, ∃ v ∈ Ioc x s, G u = B u ∧ G v = B v ∧
        ∀ y ∈ Ioo u v, B y < G y ∧ G y = B u + (B v - B u) * (y-u)/(v-u)

-- block Cap
/-- Lemma 3.1 and the well-definedness of the majorants in (3.2)–(3.4).
The derivative identity concerns almost every point, including on contact sets. -/
def SlopeCap : Prop :=
  ∀ (S : ℝ) (a : Scalar), 0 < S → ContinuousOn a (Icc 0 S) →
    (∀ s ∈ Icc 0 S, 0 ≤ a s) →
    ContinuousOn (fun p : ℝ × ℝ × ℝ => effective a p.1 p.2.1 p.2.2) (budget S a) ∧
    ∀ r ∈ Icc 0 S, ∀ s ∈ Ioc r S,
      let Δ := primitive a s - primitive a r
      let w := hullSlope a r s
      LeastHull r s (primitive a) ∧
      (0 < Δ → StrictAntiOn (effective a r s) (Icc 0 Δ)) ∧
      ∀ h ∈ Icc 0 Δ,
        let B := paidGrowth a r h
        let p := paidSlope a r s h
        LeastHull r s B ∧
        IsLUB ((fun v => (primitive a v - primitive a r - h) / (v-r)) '' Ioc r s)
          (cap a r s h) ∧
        IntervalIntegrable w volume r s ∧ IntervalIntegrable p volume r s ∧
        IntervalIntegrable (fun v => Real.sqrt (p v)) volume r s ∧
        (∀ᵐ v ∂volume.restrict (Icc r s),
          DifferentiableAt ℝ (hull r s (primitive a)) v ∧
          DifferentiableAt ℝ (hull r s B) v ∧ p v = min (w v) (cap a r s h) ∧
          0 ≤ p v ∧ p v ≤ sSup (a '' Icc r s)) ∧
        (∫ v in r..s, w v - p v) = h

-- block CompactStarts
/-- Feasible (r,ℓ) in (3.5). -/
def Feasible (a : Scalar) (H : Cost) (s r l : ℝ) : Prop :=
  r ∈ Icc 0 s ∧ 0 ≤ l ∧ H l ≤ ↑(primitive a r)
/-- Objective of (3.5), used on feasible pairs where H(ℓ) is finite. -/
def startValue (a c : Scalar) (H : Cost) (s r l : ℝ) :=
  l + effective a 0 r (H l).toReal + ordinary a c r s
/-- Range of the start objective over all feasible pairs. -/
def starts (a c : Scalar) (H : Cost) (s : ℝ) : Set ℝ :=
  {z | ∃ r l, Feasible a H s r l ∧ z = startValue a c H s r l}
/-- Maximization in (3.5) including the identity of the optimizing start. -/
def OptimalPair (a c : Scalar) (H : Cost) (s r l : ℝ) : Prop :=
  Feasible a H s r l ∧ IsGreatest (starts a c H s) (startValue a c H s r l)
/-- (3.3), (3.5), (3.6), cost comparison and (3.10). The start formula
at this level is a supremum. The hypothesis on cost is only lower semicontinuity,
monotonicity and a positive linear lower bound. -/
def StartFormula : Prop :=
  ∀ (S : ℝ) (a c : Scalar) (H : Cost), Geometry S a c → GeneralCost H →
    let Y := path a c H
    ∀ s ∈ Icc 0 S,
      IsLUB (sums a c H 0 0 0 s) (Y s) ∧ IsLUB (starts a c H s) (Y s) ∧
      ordinary a c s s = 0 ∧
      (∀ r ∈ Icc 0 s, IsLUB (sums a c stepCost 0 0 r s) (ordinary a c r s)) ∧
      (∀ K : Cost, GeneralCost K → (∀ l ≥ (0 : ℝ), K l ≤ H l) → Y s ≤ path a c K s) ∧
      ((∀ v ∈ Icc 0 S, c v = 2 * Real.sqrt (a v)) →
        ordinary a c 0 s = 2 * ∫ v in (0 : ℝ)..s, Real.sqrt (hullSlope a 0 s v)) ∧
      ∀ r ∈ Icc 0 s, ∀ l h, Launch H r l h →
        let z := launchPoint Y r l
        (h ≤ primitive a s - primitive a r → z + effective a r s h ≤ Y s) ∧
        ∀ k ≥ (0 : ℝ), (∀ v ∈ Icc r s, Y v ≤ z + 2*k*(v-r)) →
          ∀ v ∈ Icc r s, primitive a v - primitive a r - h ≤ k^2*(v-r)

-- block Trimming
/-- Lemma 3.2 and (3.9). Both restrictions keep all wave segments. -/
def Trimming : Prop :=
  ∀ (S : ℝ) (a c : Scalar) (H : Cost) (d : ℝ), Geometry S a c → RegularWith H d →
    let Y := path a c H
    let D := ordinary a c
    let c₀ := floorSpeed S c
    0 < c₀ ∧ IsLeast (c '' Icc 0 S) c₀ ∧
    (∃ L : ℝ≥0, LipschitzOnWith L Y (Icc 0 S)) ∧
    (∃ L : ℝ≥0, LipschitzOnWith L (Function.uncurry D)
      {p : ℝ × ℝ | p.1 ∈ Icc 0 S ∧ p.2 ∈ Icc p.1 S}) ∧
    ∀ s ∈ Icc 0 S,
      IsLUB (sums a c H (c₀/2) d 0 s) (Y s) ∧
      IsGreatest (starts a c H s) (Y s) ∧
      (0 < s → ↑(primitive a s) < H (Y s)) ∧
      (∀ r ∈ Icc 0 s, IsLUB (sums a c stepCost (c₀/2) d r s) (D r s) ∧
        c₀*(s-r) ≤ Y s - Y r ∧ Y r + D r s ≤ Y s ∧
        ∀ v ∈ Icc r s, D r v + D v s ≤ D r s) ∧
      ∀ r l h lam, Active a c H s r l h lam →
        (if l = 0 then c₀/2 else d) ≤ lam ∧ lam^2 ≤ a s ∧
        ∀ v ∈ Icc r s, Y v ≤ launchPoint Y r l + 2*lam*(v-r)

-- block Cuts
/-- (3.7)–(3.8) on an affordable prefix of a positive-exponent segment.
The slopes w are recomputed on the shorter interval. -/
def CutIdentity : Prop :=
  ∀ (S : ℝ) (a : Scalar), 0 < S → ContinuousOn a (Icc 0 S) →
    (∀ v ∈ Icc 0 S, 0 ≤ a v) →
    ∀ r ∈ Icc 0 S, ∀ b ∈ Ioc r S, ∀ h ≥ (0 : ℝ), ∀ lam > (0 : ℝ),
    Chord a r b h lam → ∀ u ∈ Ioo r b, h ≤ primitive a u - primitive a r →
      let w := paidSlope a r u h
      (∀ᵐ v ∂volume.restrict (Icc r u), w v ∈ Icc 0 (lam^2)) ∧
      2*lam*(b-r) - effective a r u h =
        2*lam*(b-u) + 2*(∫ v in r..u, (lam^2 - w v)/(lam + Real.sqrt (w v))) ∧
      (∫ v in r..u, lam^2 - w v) = ∫ v in u..b, a v - lam^2
/-- (3.12) with the actual arrival deficit as error, the secant upper
bound, and the locally uniform right extension (3.13). -/
def SecantBounds : Prop :=
  ∀ (S : ℝ) (a c : Scalar) (H : Cost) (d : ℝ), Geometry S a c → RegularWith H d →
    let Y := path a c H
    let V := velocity a c H
    ∀ s ∈ Ioo 0 S, ∀ ε > (0 : ℝ),
      (∃ δ > (0 : ℝ), ∀ b ∈ Ioc 0 S, ∀ u ∈ Ico 0 b, |u-s| < δ → |b-s| < δ →
        Y b - Y u ≤ (V s + ε)*(b-u) ∧
        ∀ r ∈ Icc 0 u, ∀ l h lam : ℝ, Launch H r l h → Chord a r b h lam →
          (if l = 0 then floorSpeed S c / 2 else d) ≤ lam →
          let error := Y b - launchPoint Y r l - 2*lam*(b-r)
          error ≤ δ → Y b - Y u ≤ (arrival a s lam + ε)*(b-u) + error) ∧
      ∀ gap > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ u ∈ Ioo 0 S, ∀ v ∈ Ioc u S,
        |u-s| < δ → v-u < δ → c u + gap ≤ V u →
          (V u - ε)*(v-u) ≤ Y v - Y u

-- block Secants
/-- Proposition 3.3, including the strict difference quotient (3.11). -/
def ArrivalLaw : Prop :=
  ∀ (S : ℝ) (a c : Scalar) (H : Cost), Geometry S a c → Regular H →
    let Y := path a c H
    PathLaw S a c H ∧
    ∀ s ∈ Ioo 0 S, DifferentiableAt ℝ Y s →
      (∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ u v : ℝ,
        u < v → |u-s| < δ → |v-s| < δ → |(Y v - Y u) / (v-u) - deriv Y s| < ε) ∧
      ∀ lam ∈ exponents a c H s, arrival a s lam = deriv Y s ∧ lam ≤ Real.sqrt (a s)

-- block Exposed
/-- Lemma 6.1 and the strict record (6.1). Both coordinates of the maximizing pair are forced. -/
def ExposedStart : Prop :=
  ∀ (S : ℝ) (g : Medium) (v : Traces), Admissible S g → SeedFamily v →
    RegularTails v → ¬ Agreement S g v →
    let F := OptimalPair (growth g) (leastSpeed g) (lowerCost v)
    let X := upperPath g v
    let Z := lowerPath g v
    ∃ s ∈ Ioo 0 S, DifferentiableAt ℝ X s ∧ (∀ r ∈ Ico 0 s, X r - Z r < X s - Z s) ∧
      ∃ l > (0 : ℝ), lowerCost v l < upperCost v l ∧
      F s s l ∧ ∀ r z, F s r z → r = s ∧ z = l

-- block Rates
/-- Fixed-trace lower exponential rate of the unit-interval mass. -/
def lowerRate (v : Scalar) : EReal := liminf (fun x => negLog x (unitMass v x)) atTop
/-- Fixed-trace upper exponential rate of the unit-interval mass. -/
def upperRate (v : Scalar) : EReal := limsup (fun x => negLog x (unitMass v x)) atTop
/-- Limiting costs after Definition 2.1, including the two extended cases. -/
def FixedCosts : Prop :=
  ∀ v : Scalar, Trace v → 0 ≤ lowerRate v ∧ lowerRate v ≤ upperRate v ∧
    EqOn (lowerCost (fixed v)) (rateCost (lowerRate v)) (Ici 0) ∧
    EqOn (upperCost (fixed v)) (rateCost (upperRate v)) (Ici 0)
/-- Insensitivity to any fixed positive interval length. -/
def MassLength : Prop :=
  ∀ v : Traces, (∀ T > (0 : ℝ), Trace (v T)) → ∀ L > (0 : ℝ), ∀ l > (0 : ℝ),
    let F := fun T : ℝ => negLog T
      (⨆ w : ℝ, ⨆ _ : T*l ≤ w, mass (v T) (Icc w (w+L)))
    liminf F atTop = lowerCost v l ∧ limsup F atTop = upperCost v l

-- block Threshold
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
/-- The full right side of (6.3). -/
def RateCriterion (g : Medium) (v : Scalar) : Prop :=
  0 < lowerRate v ∧ (lowerRate v = upperRate v ∨ criticalRate g ≤ lowerRate v)
/-- Hypothesis (2.2) on each finite interval, with local constants. -/
def GlobalMedium (g : Medium) : Prop := ∀ S > (0 : ℝ), Admissible S g

-- block RateOptimization
/-- (6.4), including attainment, and the step-motion threshold for every
positive extended rate, whether or not a is positive somewhere. -/
def GainFormula : Prop :=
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
      EqOn (ratePath g k) (stepPath g) (Ici 0))
/-- (6.5) applies only to nondecreasing linear growth. -/
def IncreasingThreshold : Prop :=
  ∀ g : Medium, GlobalMedium g → MonotoneOn (growth g) (Ici 0) →
    let W := stepPath g
    let A := primitive (growth g)
    criticalRate g = sSup ((fun s : ℝ =>
      (↑((W s - Real.sqrt ((W s)^2 - 4*s*A s)) / (2*s)) : EReal)) '' Ioi 0)

-- block Fixed
/-- Theorem 6.2, p. 18. All-time convergence for a single fixed height.
The positive-growth assumption is existential and the rates may be infinite. -/
def FixedTrace : Prop :=
  ∀ (g : Medium) (v : Scalar), GlobalMedium g →
    (∃ s ≥ (0 : ℝ), growth g s ≠ 0) → Seeded v →
    let W := ratePath g (lowerRate v)
    OnAxis g (fixed v) (fun u =>
      (OneHeight u (Ioi 0) ↔ RateCriterion g v) ∧
      (RateCriterion g v →
        AllHeights u (Ioi 0) W ∧
        (EqOn W (stepPath g) (Ici 0) ↔ criticalRate g ≤ lowerRate v) ∧
        ∀ S > (0 : ℝ), UniformPosition S (fixed v) u W ∧ SelectsWave g u W (Ioo 0 S)))

-- block ZeroRate
/-- The zero-rate case in the proof of Theorem 6.2. Some accumulated
growth must precede the observation. No regularity of either cost is assumed. -/
def ZeroRate : Prop :=
  ∀ (S : ℝ) (g : Medium) (v : Scalar) (u : Fields),
    Admissible S g → Seeded v → Evolves S g (fixed v) u → lowerRate v = 0 →
    ∀ s ∈ Ioc 0 S, (∃ r ∈ Ioo 0 s, 0 < primitive (growth g) r) →
      ∀ θ ∈ Ioo (0 : ℝ) 1, limsup (observed u θ s) atTop = ⊤

-- block Roots
/-- Smaller characteristic exponent ν₋(s,c). -/
def nuMinus (a : Scalar) (s c : ℝ) := (c - Real.sqrt (c^2 - 4*a s)) / 2
/-- Larger characteristic exponent ν₊(s,c). -/
def nuPlus (a : Scalar) (s c : ℝ) := (c + Real.sqrt (c^2 - 4*a s)) / 2
/-- Exponent β_* of the least wave. -/
def betaStar (g : Medium) (s : ℝ) := nuPlus (growth g) s (leastSpeed g s)

-- block Branch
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
/-- Running maximum of D_b(v)=A(v)-b²v, including time zero. -/
def excess (a : Scalar) (b s : ℝ) :=
  sSup ((fun v => primitive a v - b^2*v) '' Icc 0 s)

-- block Record
/-- Theorem 9.1, p. 27. No monotonicity assumption on growth.
The maximum of a in the denominator is taken over the given time range. -/
def ConstantBranch : Prop :=
  ∀ (S b : ℝ) (g : Medium), Admissible S g → Branch S g (fun _ => b) →
    let a := growth g
    let C := continued a (fun _ => b)
    let M := excess a b
    let W := stepPath g
    let aMax := sSup (a '' Icc 0 S)
    IsGreatest (a '' Icc 0 S) aMax ∧
    (∀ s ∈ Ioc 0 S,
      IsGreatest ((fun v => primitive a v - b^2*v) '' Icc 0 s) (M s) ∧
      (M s)^2 / (b * (b + Real.sqrt aMax)^2 * s) ≤ C s - W s ∧
      (W s = C s ↔ M s = 0)) ∧
    EqOn (ratePath g (↑b)) C (Icc 0 S)

-- block LaunchGeometry
/-- Average growth on [r,s], with the continuous diagonal value. -/
def average (a : Scalar) (r s : ℝ) :=
  if r = s then a s else (primitive a s - primitive a r) / (s-r)
/-- Ordinary exponent λ_{r,s}. -/
def chordRoot (a : Scalar) (r s : ℝ) := Real.sqrt (average a r s)
/-- Ordinary linear displacement L(r,s). -/
def linear (a : Scalar) (r s : ℝ) := 2 * (s-r) * chordRoot a r s
/-- An active ordinary segment for the step, with specified launch and arrival. -/
def StepLaunch (g : Medium) (r s : ℝ) : Prop :=
  Active (growth g) (leastSpeed g) stepCost s r 0 0 (chordRoot (growth g) r s)

-- block ChordDerivatives
/-- (9.3) and (9.5) for an arbitrary continuous strictly increasing growth.
The derivatives include the one-sided tests at the ends of the window. -/
def LinearDerivatives : Prop :=
  ∀ (S : ℝ) (a : Scalar), 0 < S → ContinuousOn a (Icc 0 S) →
    StrictMonoOn a (Icc 0 S) → (∀ s ∈ Icc 0 S, 0 ≤ a s) →
    ∀ s ∈ Ioc 0 S, ∀ r ∈ Ico 0 s,
      let k := chordRoot a r s
      Chord a r s 0 k ∧ Real.sqrt (a r) < k ∧ k < Real.sqrt (a s) ∧
      (∀ u ∈ Ico 0 r, linear a u r + linear a r s < linear a u s) ∧
      HasDerivWithinAt (linear a r) (arrival a s k) (Ioc r S) s ∧
      HasDerivWithinAt (fun v => linear a v s) (-(arrival a r k)) (Ico 0 s) r

-- block Pairing
/-- Proposition 9.2. Only the last conclusion needs a specified continuation. -/
def PairedRoots : Prop :=
  ∀ (S : ℝ) (g : Medium), Admissible S g → StrictMonoOn (growth g) (Icc 0 S) →
    let a := growth g
    let X := stepPath g
    (∀ s ∈ Ioc 0 S, ∀ r ∈ Ioo 0 s, StepLaunch g r s →
      HasDerivAt X (leastSpeed g r) r ∧ 2 * Real.sqrt (a r) < leastSpeed g r ∧
      chordRoot a r s = betaStar g r ∧
      (s < S → DifferentiableAt ℝ X s → chordRoot a r s = nuMinus a s (deriv X s))) ∧
    ∀ b : Scalar, Branch S g b →
      ∀ p q : ℝ, 0 ≤ p → q ≤ S → EqOn X (continued a b) (Ioo p q) →
      (∀ s ∈ Ioo p q, (b s)^2 < a s) → ∀ s ∈ Ioo p q,
        (StepLaunch g 0 s ∧ b s = chordRoot a 0 s) ∨
        ∃ r ∈ Ioo 0 s, StepLaunch g r s ∧ b s = b r ∧ b r = chordRoot a r s

-- block SignTools
/-- Strict crossing of a=b² at a single interior time. -/
def FrozenCrossing (S : ℝ) (a b : Scalar) (sf : ℝ) : Prop :=
  sf ∈ Ioo 0 S ∧ a sf = (b sf)^2 ∧
  (∀ s ∈ Ico 0 sf, a s < (b s)^2) ∧ ∀ s ∈ Ioc sf S, (b s)^2 < a s
/-- The launch test G in (9.6). -/
def testG (a b : Scalar) (r s : ℝ) := (b r)^2 - average a r s
/-- The arrival test R in (9.6). -/
def testR (a b : Scalar) (s : ℝ) := (a s)^2 - (b s)^2 * average a 0 s
/-- A unique zero in an open interval with strict signs on the two sides. -/
def SignChange (f : Scalar) (r s : ℝ) : Prop :=
  ∃ d ∈ Ioo r s, f d = 0 ∧ (∀ t ∈ Ioo r d, f t < 0) ∧ ∀ t ∈ Ioo d s, 0 < f t
/-- Unique root in J, with the value of the root explicitly named. -/
def UniqueRoot (J : Set ℝ) (f : Scalar) (x : ℝ) : Prop :=
  x ∈ J ∧ f x = 0 ∧ ∀ y ∈ J, f y = 0 → y = x
/-- Derivative in the interior and left derivative at S. -/
def SpeedAt (S : ℝ) (X : Scalar) (s v : ℝ) : Prop :=
  if s = S then HasDerivWithinAt X v (Iio S) S else HasDerivAt X v s
/-- Early crossing of the two explicit predictions with a strict upward corner. -/
def Early (S sf : ℝ) (a b X : Scalar) : Prop :=
  let C := continued a b
  ∃ d : ℝ, UniqueRoot (Ioo 0 sf) (fun s => C s - linear a 0 s) d ∧
    departure (Icc 0 S) X C = ↑d ∧ EqOn X C (Icc 0 d) ∧
    EqOn X (linear a 0) (Icc d S) ∧ Upward X d
/-- Sign requirement on the partial derivative with respect to r,
throughout the open launch region, for every terminal time. -/
def LaunchSign (S sf : ℝ) (a b : Scalar) (positive : Bool) : Prop :=
  ∀ s ∈ Ioc 0 S, ∀ r ∈ Ioo 0 (min s sf),
    ∃ v : ℝ, HasDerivAt (fun z => testG a b z s) v r ∧
      if positive then 0 < v else v < 0

-- block SignLaw
/-- Proposition 9.3, p. 28, both tests. In case (1) the optimizing
launch is chosen separately for each arrival s, including S. -/
def LaunchTests : Prop :=
  ∀ (S sf : ℝ) (g : Medium) (b : Scalar), Admissible S g → Branch S g b →
    let a := growth g
    let X := stepPath g
    let C := continued a b
    StrictMonoOn a (Icc 0 S) → ContDiffOn ℝ 1 a (Ioc 0 S) →
    ContDiffOn ℝ 1 b (Ioc 0 S) → FrozenCrossing S a b sf →
    (LaunchSign S sf a b false →
      EqOn X C (Icc 0 sf) ∧ ∀ s ∈ Ioc sf S,
        ∃ r ∈ Ico 0 sf,
          (if testG a b 0 s ≤ 0 then r = 0
           else UniqueRoot (Ioo 0 sf) (fun v => testG a b v s) r) ∧
          X s = C r + linear a r s ∧
          IsGreatest ((fun v => C v + linear a v s) '' Icc 0 sf) (X s) ∧
          SpeedAt S X s (arrival a s (chordRoot a r s))) ∧
    (LaunchSign S sf a b true → SignChange (testR a b) 0 sf → Early S sf a b X)

-- block Height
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

-- block Comparison
/-- Defect of the spatial slope relative to an amplitude test F. -/
def slopeDefect (u : Field) (F : Scalar) (t x : ℝ) := -dx u t x - F (u t x)
/-- The ratio of the same spatial slope to a strictly positive amplitude test. -/
def slopeRatio (u : Field) (F : Scalar) (t x : ℝ) := -dx u t x / F (u t x)
/-- Differential identities (4.5) and (8.2) at all intermediate heights.
The positive test is arbitrary. A common L for both comparisons exists
even on intervals of zero linear growth. -/
def SlopeIdentities : Prop :=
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
        (dxx R t x - 2*deriv F z*R t x*dx R t x + R t x*F z*(h + F₂*(R t x)^2)) t

-- block Gradient
/-- The heat gradient estimate (4.4) for any measurable input between zero and one. -/
def KernelGradient : Prop :=
  ∃ C > (0 : ℝ), ∀ v : Scalar, Trace v → ∀ h > (0 : ℝ), ∀ x : ℝ, ∀ b ∈ Ioc (0 : ℝ) 1,
    heat h v x ≤ b →
      let k := fun y => |deriv (kernel h) (x-y)| * v y
      Integrable k ∧ (∫ y, k y) ≤ C / Real.sqrt h * b * Real.sqrt (1 + |Real.log b|)
/-- Lemma 4.1. Constants are chosen before the scale, trace or crossing.
Constant-in-s fields are included. -/
def GradientAndStep : Prop :=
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
            ∀ z, u t z = w t x → -dx u t z ≤ -dx w t x

-- block Frozen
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
def FrozenWaves : Prop :=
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
        ExponentialEnds P (leftRoot g s c) (rightRoot g s c))
/-- Reconstruction and the upper-function test used in Lemma 4.2 and Appendix A. -/
def SlopeReconstruction : Prop :=
  ∀ (S : ℝ) (g : Medium), Admissible S g → ∀ s ∈ Icc 0 S, ∀ c : ℝ,
    (∀ P, SlopeODE g s c P →
      ∃ W, Wave g s c W ∧ ∀ y, W (∫ z in (0 : ℝ)..y, (P z)⁻¹) = logistic y) ∧
    (∀ Q : Scalar, Differentiable ℝ Q → (∃ M : ℝ, ∀ y, Q y ∈ Ioc 0 M) →
      (∀ y, skew y * Q y + g s (logistic y) / Q y - c ≤ deriv Q y) →
      c ∈ speeds g s)

-- block ImplicitSetup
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

-- block Shooting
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
/-- (A.3)–(A.4), uniqueness and the two operator bounds in Appendix A,
Step 1. The Lipschitz condition uses the amplitude coordinate U(y). -/
def ShootingInverse : Prop :=
  ∀ γ ∈ Ioc (0 : ℝ) 2,
    Integrable (betaDensity γ) ∧ 0 < (∫ y, betaDensity γ y) ∧
    betaMean γ logistic = γ/5 ∧
    ∀ F : Scalar, Continuous F → (∃ M, ∀ y, |F y| ≤ M) →
      let p := betaInverse γ F
      Integrable (fun y => betaDensity γ y * F y) ∧
      BoundedCorrection γ F p ∧ (∀ z, BoundedCorrection γ F z → z = p) ∧
      ∀ L ≥ (0 : ℝ),
        ((∀ v z, |F v - F z| ≤ L * |logistic v - logistic z|) → ∀ y, |p.2 y| ≤ L/5) ∧
        ((∀ y, |F y| ≤ L * logistic y) → ∀ y, |p.2 y| ≤ 2*L)

-- block FixedPoint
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
/-- The contraction bound and correspondence of fixed points with (A.2).
All parameters are quantified over the entire domain of Proposition A.1. -/
def ShootingContraction : Prop :=
  ∀ (a b : ℝ) (h : Scalar), Perturbation a b h →
    let D := correctionBall (3/100)
    let F := shootingMap a b h
    (∃ m ∈ Ioo (0 : ℝ) (3/100), MapsTo F D (correctionBall m)) ∧
    (∃ k ∈ Ico (0 : ℝ) (37/50), ∀ p ∈ D, ∀ z ∈ D, ∀ d ≥ (0 : ℝ),
      ApartAtMost p z d → ApartAtMost (F p) (F z) (k*d)) ∧
    (∃! p, p ∈ D ∧ F p = p) ∧
    ∀ z, RapidPair a b h z ↔ ∃ p ∈ D, F p = p ∧ recoverPair b p = z

-- block ImplicitSmooth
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

-- block Implicit
/-- Proposition A.1, p. 33, including uniqueness in the stated neighborhood,
parameter dependence, the least speed and both normalized spatial tail laws. -/
def NoncubicConstruction : Prop :=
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
        ∃ K > (0 : ℝ), Tendsto (fun x => Wmin x / (K*x*Real.exp (-Real.sqrt a*x))) atTop (𝓝 1))
/-- The unperturbed calculation before Proposition A.1 has no upper ratio bound. -/
def CubicBranch : Prop :=
  ∀ a ≥ (0 : ℝ), ∀ b > (0 : ℝ),
    let g := perturbed a b (fun _ => 0)
    BranchAt g 0 b ∧ Wave g 0 (b + a/b) (fun x => logistic (b*x)) ∧
    frozenSlope g 0 (b + a/b) = fun _ => b

-- block StepPDE
/-- The step motion as an actual PDE limit on a finite window, including
uniform position down to every positive time and the interior wave conclusion. -/
def StepExperiment (S : ℝ) (g : Medium) : Prop :=
  let X := stepPath g
  OnWindow S g (fixed step) (fun u =>
    AllHeights u (Ioc 0 S) X ∧
    (∀ lo hi, Heights lo hi → PositionOn u X lo hi (fun T => Ioc 0 (S*T))) ∧
    SelectsWave g u X (Ioo 0 S))
/-- Step specialization of Theorem 2.3, with actual infinite unit-mass cost. -/
def StepSelection : Prop :=
  ∀ (S : ℝ) (g : Medium), Admissible S g →
    EqOn (lowerCost (fixed step)) stepCost (Ici 0) ∧
    EqOn (upperCost (fixed step)) stepCost (Ici 0) ∧ StepExperiment S g

-- block PowerExample
/-- Power ramp (9.9), with the real power also used at time zero. -/
def powerGrowth (α s : ℝ) := s^α
/-- Exponent of the continued cubic branch in (9.9). -/
def powerExponent (α s : ℝ) := Real.sqrt ((1 + powerGrowth α s) / 2)
/-- Medium in the worked example (9.9). -/
def powerG (α s u : ℝ) := powerGrowth α s + (1 + powerGrowth α s)*u
/-- The three regimes of the analytical example (9.9) for the step.
This example is separate from the noncubic paths of Corollary 9.4. -/
def PowerRamp : Prop :=
  ∀ α > (0 : ℝ),
    let a := powerGrowth α
    let b := powerExponent α
    let g := powerG α
    let C := continued a b
    let X := stepPath g
    let e := ((1+α)/2)^(1/α)
    GlobalMedium g ∧ (∀ S > (0 : ℝ), Branch S g b ∧ StepExperiment S g) ∧
    (∀ S > (1 : ℝ), FrozenCrossing S a b 1) ∧
    (α < 1 → ∀ S > (1 : ℝ), Early S 1 a b X) ∧
    (α = 1 → EqOn X C (Icc 0 1) ∧ EqOn X (linear a 0) (Ici 1) ∧
      (∀ r ∈ Icc (0 : ℝ) 1, C r + linear a r 1 = C 1) ∧
      departure (Ici 0) X C = 1 ∧ HasDerivWithinAt X 2 (Iio 1) 1 ∧
      HasDerivWithinAt X (3/Real.sqrt 2) (Ioi 1) 1) ∧
    (1 < α → 1 < e ∧ EqOn X C (Icc 0 1) ∧ departure (Ici 0) X C = 1 ∧
      HasDerivAt X 2 1 ∧ ContinuousAt (deriv X) 1 ∧
      (∀ s ≥ e, StepLaunch g 0 s ∧ X s = linear a 0 s) ∧
      ∃ r : Scalar, StrictAntiOn r (Ioo 1 e) ∧ Tendsto r (𝓝[>] 1) (𝓝 1) ∧
        Tendsto r (𝓝[<] e) (𝓝 0) ∧
        ∀ s ∈ Ioo 1 e, UniqueRoot (Ioo 0 1) (fun v => testG a b v s) (r s) ∧
          StepLaunch g (r s) s ∧ chordRoot a (r s) s = b (r s) ∧
          b (r s) < b s ∧ b s < Real.sqrt (a s) ∧
          C s < X s ∧ linear a 0 s < X s ∧
          DifferentiableAt ℝ X s ∧ branchSpeed a b s < deriv X s)

-- block ThreePaths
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
def ThreeDepartures : Prop :=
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
        ∀ s ∈ Ioo (4/5 : ℝ) 1, DifferentiableAt ℝ X s ∧ deriv X s < c s)

-- block Nagumo
/-- The ramped Nagumo medium. The reaction is u(1−u)(s+u). -/
def nagumo (s u : ℝ) := s + u
/-- Constant exponent q in (10.1). -/
def qN : ℝ := 1 / Real.sqrt 2
/-- Continued Nagumo position C. -/
def nagumoC (s : ℝ) := qN*s + s^2/(2*qN)
/-- Exponent λ₀(s) from the origin. -/
def nagumoRoot (s : ℝ) := Real.sqrt (s/2)
/-- Late affine-tail position E_{B,k}. -/
def affineEnd (B k s : ℝ) := k*s + (s^2/2 - B)/k
/-- Predicate specifying exactly the root range and equation (10.4) or (10.5).
The equality case B=(q−k)², k<q, uses (10.4). -/
def Switch (B k s : ℝ) : Prop :=
  if k < qN ∧ B ≤ (qN-k)^2 then
    s ∈ Icc (2*qN*k) 1 ∧ (qN-k)*s*(s/(2*qN)-k) = B
  else
    max 1 (2*k^2) ≤ s ∧ s*(nagumoRoot s - k)^2 = B
/-- The normalized logistic wave used for exact persistence. -/
def nagumoWave (x : ℝ) := logistic (qN*x)
/-- The translating solution (10.2), in physical coordinates. -/
def translating (T t x : ℝ) := nagumoWave (x - T*nagumoC (t/T))

-- block NagumoBranch
/-- The frozen branch and exact solution (10.1)–(10.2). -/
def ExactNagumo : Prop :=
  GlobalMedium nagumo ∧
  (∀ s ≥ (0 : ℝ), BranchAt nagumo s qN ∧ Wave nagumo s (qN + s/qN) nagumoWave ∧
    HasDerivAt nagumoC (qN + s/qN) s) ∧
  (∀ S > (1/2 : ℝ), FrozenCrossing S (growth nagumo) (fun _ => qN) (1/2)) ∧
  ∀ S > (0 : ℝ), ∀ T > (0 : ℝ), Solves S T nagumo nagumoWave (translating T)

-- block NagumoTransitions
/-- Theorem 10.1, p. 31, including the exceptional switch without departure.
Both matching formulas are required at each common endpoint. -/
def NagumoPositions : Prop :=
  let W := stepPath nagumo
  (∀ S > (0 : ℝ), StepExperiment S nagumo) ∧
  EqOn W nagumoC (Icc 0 1) ∧
  (∀ s ≥ (1 : ℝ), W s = 2*s*nagumoRoot s) ∧
  departure (Ici 0) W nagumoC = 1 ∧
  ∀ B ≥ (0 : ℝ), ∀ k > (0 : ℝ),
    let Y := position nagumo (affineCost B k)
    Regular (affineCost B k) ∧ (∃! d, Switch B k d) ∧ ∀ d, Switch B k d →
      EqOn Y W (Icc 0 d) ∧ EqOn Y (affineEnd B k) (Ici d) ∧
      (k = qN → B = 0 →
        d = 1 ∧ EqOn Y nagumoC (Ici 0) ∧ departure (Ici 0) Y nagumoC = ⊤)

-- block Tail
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
/-- Tail conversion in the proof of Corollary 10.2 and its threshold computation. -/
def TailConversion : Prop :=
  criticalRate nagumo = ⊤ ∧
  ∀ v : Scalar, Trace v → ∀ k : EReal, 0 < k →
    (TailRate v k ↔ lowerRate v = k ∧ upperRate v = k)

-- block NagumoPersistence
/-- Corollary 10.2, p. 32. The fixed-data clause assumes no rate or tail
regularity. The family clause assumes no common limiting cost. -/
def NagumoPersistence : Prop :=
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
          Instant u s (qN+s/qN) nagumoWave)))

-- block LinearKernel
/-- Linearization from a point mass exp(−Th) at physical time Tr and position zero. -/
def pointSolution (a : Scalar) (T r h : ℝ) (t x : ℝ) :=
  Real.exp (T * (primitive a (t/T) - primitive a r - h)) * kernel (t-T*r) x
/-- Elementary linear solution before Definition 2.2, including its initial
measure, evolution and the exact logarithmic prefactor along each ray. -/
def LinearPropagation : Prop :=
  ∀ (S : ℝ) (a : Scalar), 0 < S → ContinuousOn a (Icc 0 S) →
    ∀ r ∈ Ico 0 S, ∀ h ≥ (0 : ℝ), ∀ T > (0 : ℝ),
      let w := pointSolution a T r h
      (∀ φ : Scalar, Continuous φ → (∃ C, ∀ x, |φ x| ≤ C) →
        (∀ t ∈ Ioc (T*r) (S*T), Integrable (fun x => w t x * φ x)) ∧
        Tendsto (fun t => ∫ x, w t x * φ x) (𝓝[>] (T*r)) (𝓝 (Real.exp (-T*h) * φ 0))) ∧
      (∀ t ∈ Ioc (T*r) (S*T), ContDiff ℝ 2 (w t) ∧ ∀ x,
        HasDerivWithinAt (fun τ => w τ x) (dxx w t x + a (t/T)*w t x) (Ioc (T*r) (S*T)) t) ∧
      ∀ v ∈ Ioc r S, ∀ lam : ℝ,
        Real.log (w (v*T) (2*lam*T*(v-r))) / T =
          primitive a v - primitive a r - h - lam^2*(v-r) -
          Real.log (4*Real.pi*T*(v-r)) / (2*T)

-- block Seed
/-- A seed of half-length R and mass at least m, centered at x at time t. -/
def Seed (u : Field) (t x R m : ℝ) : Prop := m ≤ ∫ y in (x-R)..(x+R), u t y
/-- Right-half-line supremum of amplitudes. Used only for bounded solutions. -/
def farValue (u : Field) (t x : ℝ) := sSup (u t '' Ici x)
/-- Uniform filling of the expanding cone, with a fixed speed chosen before ε. -/
def ConeFilling (S : ℝ) (g : Medium) : Prop :=
  ∀ R > (0 : ℝ), ∀ m > (0 : ℝ), ∃ v₀ > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ L > (0 : ℝ),
    ∀ T > (0 : ℝ), ∀ (v : Scalar) (u : Field), Trace v → Solves S T g v u →
      ∀ t₀ ∈ Icc 0 (S*T), ∀ x₀, Seed u t₀ x₀ R m →
        ∀ t ∈ Icc (t₀+L) (S*T), ∀ x, |x-x₀| ≤ v₀*(t-t₀) → |u t x - 1| < ε
/-- Lemma 5.1 and (5.1), uniform over times, centers, scales and data. -/
def MassFilling : Prop :=
  ∀ (S : ℝ) (g : Medium), Admissible S g → ConeFilling S g ∧
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ T > (0 : ℝ), 1 ≤ S*T →
      ∀ (v : Scalar) (u : Field), Trace v → Solves S T g v u →
        ∀ x : ℝ, ∀ d ≥ (1 : ℝ),
          unitMass v x ≠ ⊤ ∧ c * (unitMass v x).toReal ≤ farValue u 1 x ∧
          farValue u 1 x ≤ C * ((unitMass v (x-d)).toReal + Real.exp (-(d^2)/8))

-- block Trial
/-- (5.2) in laboratory coordinates, extended by zero. -/
def sineTrial (a : Scalar) (T r h lam v R δ x₀ t x : ℝ) : ℝ :=
  let z := x - x₀ - v*(t-r*T)
  if z ∈ Ioo 0 R then
    δ * Real.exp (-v*z/2) * Real.sin (Real.pi*z/R) *
    Real.exp (T * (primitive a (t/T) - primitive a r - h - lam^2*(t/T-r)))
  else 0
/-- (5.2)–(5.3). Interior residual, zero extension and signs of the two
spatial derivative jumps. R is chosen before the small positive amplitude. -/
def SineEstimate : Prop :=
  ∀ (S : ℝ) (g : Medium), Admissible S g →
    ∃ C > (0 : ℝ), ∀ r ∈ Icc 0 S, ∀ b ∈ Ioc r S, ∀ h ≥ (0 : ℝ), ∀ lam,
      Chord (growth g) r b h lam → ∀ v ∈ Ioo 0 (2*lam),
      ∀ᶠ R : ℝ in atTop, ∀ᶠ δ : ℝ in 𝓝[>] 0,
        let e := v^2/4 + Real.pi^2/R^2 + C*δ - lam^2
        e ≤ 0 ∧ ∀ T > (0 : ℝ), ∀ x₀ : ℝ,
          let w := sineTrial (growth g) T r h lam v R δ x₀
          (∀ t ∈ Icc (r*T) (b*T), ∀ x, w t x ∈ Icc 0 δ) ∧
          ∀ t ∈ Ioo (r*T) (b*T),
            let left := x₀ + v*(t-r*T)
            (∃ j > (0 : ℝ), HasDerivWithinAt (w t) j (Ioi left) left) ∧
            (∃ j < (0 : ℝ), HasDerivWithinAt (w t) j (Iio (left+R)) (left+R)) ∧
            ∀ x ∈ Ioo left (left+R), ContDiffAt ℝ 2 (w t) x ∧
              ∃ d, HasDerivAt (fun τ => w τ x) d t ∧
                d - dxx w t x - reaction g (t/T) (w t x) ≤ e * w t x

-- block PushedTrial
/-- Positive part of the pushed-wave trial in (5.4). -/
def pushedTrial (W ψ : Scalar) (δ x : ℝ) := max (W x - δ * ψ x) 0
/-- A strictly slower translating lower profile. Its cutoff is on the right,
and the residual is tested where the profile is positive. -/
def PushedEstimate : Prop :=
  ∀ (S : ℝ) (g : Medium), Admissible S g → ∀ s ∈ Icc 0 S,
    let c := leastSpeed g s
    let W := profile g s c
    2 * Real.sqrt (growth g s) < c →
    ∀ ε > (0 : ℝ), ∃ v ∈ Ioo (max 0 (c-ε)) c,
      ∃ ψ : Scalar, ContDiff ℝ ∞ ψ ∧ (∀ x, 0 < ψ x) ∧
      (∀ᶠ x in atBot, ψ x = 1) ∧ (∀ᶠ x in atTop, ψ x = Real.exp (-c*x/2)) ∧
      ∀ᶠ δ : ℝ in 𝓝[>] 0,
        let V := pushedTrial W ψ δ
        0 < V 0 ∧ (∃ z < (1 : ℝ), ∀ x, V x ∈ Icc 0 z) ∧ (∀ᶠ x in atTop, V x = 0) ∧
        ∀ᶠ r in 𝓝[Icc 0 S] s, ∀ x, 0 < V x →
          ContDiffAt ℝ 2 V x ∧ 0 < deriv (deriv V) x + v*deriv V x + reaction g r (V x)

-- block Transfers
/-- Propagation by a positive-speed linear subsolution from either a fixed
seed or a unit interval with a strict initial cost advantage. -/
def LinearSeed : Prop :=
  ∀ (S : ℝ) (g : Medium), Admissible S g →
    ∀ r ∈ Icc 0 S, ∀ b ∈ Ioc r S, ∀ h ≥ (0 : ℝ), ∀ lam,
      Chord (growth g) r b h lam → ∀ v ∈ Ioo 0 (2*lam),
      ∀ R > (0 : ℝ), ∀ m > (0 : ℝ), ∀ h' : ℝ,
        ∃ R' > (0 : ℝ), ∃ m' > (0 : ℝ), ∀ᶠ T : ℝ in atTop,
          ∀ (w : Scalar) (u : Field), Trace w → Solves S T g w u → ∀ x₀ : ℝ,
            ((h = 0 ∧ Seed u (r*T) x₀ R m) ∨
              (r = 0 ∧ h' < h ∧ Real.exp (-T*h') ≤ ∫ x in x₀..(x₀+1), w x)) →
            Seed u (b*T) (x₀+v*T*(b-r)) R' m'
/-- Propagation over a wave segment with an arbitrarily small displacement
error after division by T, without a half-line lower bound on the data. -/
def WaveSeed : Prop :=
  ∀ (S : ℝ) (g : Medium), Admissible S g →
    ∀ r ∈ Icc 0 S, ∀ b ∈ Ioc r S, ∀ R > (0 : ℝ), ∀ m > (0 : ℝ), ∀ ε > (0 : ℝ),
      ∃ R' > (0 : ℝ), ∃ m' > (0 : ℝ), ∀ᶠ T : ℝ in atTop,
        ∀ (w : Scalar) (u : Field), Trace w → Solves S T g w u → ∀ x₀ : ℝ,
          Seed u (r*T) x₀ R m →
          ∃ x, Seed u (b*T) x R' m' ∧
            |(x-x₀)/T - ∫ s in r..b, leastSpeed g s| < ε

-- block PDEBounds
/-- Uniform exterior smallness in (5.5), pointwise quantified over the entire
unbounded exterior, for one specified T and tolerance. -/
def OutsideSmall (S : ℝ) (Y : Scalar) (u : Fields) (δ ε T : ℝ) : Prop :=
  ∀ t ∈ Icc 1 (S*T), ∀ x : ℝ, Y (t/T) + δ ≤ x/T → |u T t x| < ε
/-- Lemma 5.2. The first assertion allows moving times, including approach
to the terminal slow time from within the physical window. -/
def LowerBounds : Prop :=
  ∀ (S : ℝ) (g : Medium) (v : Traces) (u : Fields) (H : Cost),
    Admissible S g → SeedFamily v → Evolves S g v u → Regular H →
    ∀ s ∈ Ioc 0 S, ∀ θ ∈ Ioo (0 : ℝ) 1,
      let y : EReal := ↑(position g H s)
      ((∀ l > (0 : ℝ), upperCost v l ≤ H l) →
        ∀ T t : ℕ → ℝ, Observes T t s → (∀ᶠ i in atTop, t i ∈ Ioc 0 (S*T i)) →
          y ≤ liminf (fun i => scaled u θ (T i) (t i)) atTop) ∧
      ((∀ l > (0 : ℝ), lowerCost v l = H l) → y ≤ limsup (observed u θ s) atTop)
/-- Lemma 5.3. A seed is not required for the upper bound. -/
def UpperBound : Prop :=
  ∀ (S : ℝ) (g : Medium) (v : Traces) (u : Fields) (H : Cost),
    Admissible S g → (∀ T > (0 : ℝ), Trace (v T)) → Evolves S g v u → Regular H →
    (∀ l > (0 : ℝ), H l ≤ lowerCost v l) →
    ∀ δ > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ T : ℝ in atTop, OutsideSmall S (position g H) u δ ε T
/-- The same estimates on any sequence of scales. The cost bounds use
only that sequence, including the second limsup of Lemma 5.2. -/
def BoundsOnSequences : Prop :=
  ∀ (S : ℝ) (g : Medium) (v : Traces) (u : Fields) (H : Cost) (T : ℕ → ℝ),
    Admissible S g → (∀ R > (0 : ℝ), Trace (v R)) → Evolves S g v u → Regular H →
    Tendsto T atTop atTop →
    let h := fun l i => scaleCost v (T i) l
    let Y := position g H
    ((∀ l > (0 : ℝ), H l ≤ liminf (h l) atTop) →
      ∀ δ > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ i in atTop, OutsideSmall S Y u δ ε (T i)) ∧
    (SeedFamily v → ∀ s ∈ Ioc 0 S, ∀ θ ∈ Ioo (0 : ℝ) 1,
      ((∀ l > (0 : ℝ), limsup (h l) atTop ≤ H l) →
        ∀ t : ℕ → ℝ, Observes T t s → (∀ᶠ i in atTop, t i ∈ Ioc 0 (S*T i)) →
          ↑(Y s) ≤ liminf (fun i => scaled u θ (T i) (t i)) atTop) ∧
      ((∀ l > (0 : ℝ), liminf (h l) atTop = H l) →
        ↑(Y s) ≤ limsup (fun i => observed u θ s (T i)) atTop))

-- block Common
/-- Standing input of §§7–8. Agreement here is entirely variational.
No PDE convergence or regularity of an inverse front is assumed. -/
def CommonPath (S : ℝ) (g : Medium) (v : Traces) (u : Fields) : Prop :=
  Admissible S g ∧ SeedFamily v ∧ RegularTails v ∧ Evolves S g v u ∧ Agreement S g v
/-- A compact slow-time interval inside (0,S], possibly a singleton. -/
def SlowWindow (S l r : ℝ) : Prop := 0 < l ∧ l ≤ r ∧ r ≤ S
/-- (5.14), including uniformity on compact slow-time intervals and the
empty-interval convention. -/
def InteriorFilling : Prop :=
  ∀ (S : ℝ) (g : Medium) (v : Traces) (u : Fields), CommonPath S g v u →
    ∀ l r, SlowWindow S l r → ∀ δ > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ T : ℝ in atTop,
      ∀ s ∈ Icc l r, ∀ x ∈ Icc 0 (T*(upperPath g v s - δ)), |u T (s*T) x - 1| < ε

-- block Weights
/-- The nonnegative bounded nonincreasing weights used in (5.7) and (7.5).
The real endpoint values bound all interior values. -/
def Weight (r s : ℝ) (k : Scalar) : Prop :=
  AntitoneOn k (Icc r s) ∧ ∀ v ∈ Icc r s, 0 ≤ k v
/-- Actual one-sided limit at the initial time. -/
def initialWeight (k : Scalar) (r : ℝ) := limUnder (𝓝[>] r) k
/-- Actual one-sided limit at the terminal time. -/
def finalWeight (k : Scalar) (s : ℝ) := limUnder (𝓝[<] s) k
/-- Weighted essential supremum on the positive half-line, allowing infinity. -/
def weightedNorm (k : ℝ) (v : Scalar) : ℝ≥0∞ :=
  essSup (fun w => ENNReal.ofReal (Real.exp (k*w) * |v w|)) (volume.restrict (Ioi 0))

-- block HalfHeat
/-- Dirichlet heat kernel on the positive half-line by reflection. -/
def dirichlet (t w y : ℝ) := kernel t (w-y) - kernel t (w+y)
/-- Kernel for the drift, potential and additive source in (5.6).
Integration by parts in y moves the bounded drift onto the kernel. -/
def halfTerm (F a : Scalar) (T σ : ℝ) (b D : Field) (t w τ y : ℝ) :=
  dirichlet (t-τ) w y * ((a (τ/T) + σ) * D τ y + b τ y) -
    deriv (dirichlet (t-τ) w) y * deriv F (τ/T) * D τ y
/-- Dirichlet mild solution of (5.6) with source b and trace v at rT.
The spatial variable w is measured from the moving boundary. -/
def HalfHeat (F a : Scalar) (T σ r s : ℝ) (v : Scalar) (b D : Field) : Prop :=
  let I := Ioc (r*T) (s*T)
  (∀ w > (0 : ℝ), D (r*T) w = v w) ∧ (∀ t ∈ I, D t 0 = 0) ∧
  (∃ C : ℝ, ∀ t ∈ I, ∀ w ≥ (0 : ℝ), D t w ∈ Icc 0 C) ∧
  ContinuousOn (Function.uncurry D) (I ×ˢ Ici 0) ∧
  ∀ t ∈ I, ∀ w > (0 : ℝ),
    let init := fun y => dirichlet (t-r*T) w y * v y
    let K := halfTerm F a T σ b D t w
    let q := fun τ => ∫ y in Ioi 0, K τ y
    IntegrableOn init (Ioi 0) ∧
    (∀ τ ∈ Ioo (r*T) t, IntegrableOn (K τ) (Ioi 0)) ∧
    IntegrableOn q (Ioo (r*T) t) ∧ D t w = (∫ y in Ioi 0, init y) + ∫ τ in Ioo (r*T) t, q τ
/-- The decreasing-weight estimate (5.7). The initial values may be rough
and the boundary any Lipschitz graph. -/
def TiltEstimate : Prop :=
  ∀ (F a : Scalar) (T σ r s : ℝ), 0 < T → 0 < σ → 0 ≤ r → r < s →
    ContinuousOn a (Icc r s) → (∃ L, LipschitzOnWith L F (Icc r s)) →
    ∀ v : Scalar, AEMeasurable v (volume.restrict (Ioi 0)) →
    (∃ M, ∀ w > (0 : ℝ), v w ∈ Icc 0 M) →
    let sol := HalfHeat F a T σ r s v (fun _ _ => 0)
    (∃ D, sol D) ∧ ∀ D, sol D → ∀ k, Weight r s k →
      let f := fun z => (k z)^2 - k z * deriv F z + a z + σ
      IntervalIntegrable f volume r s ∧
      weightedNorm (finalWeight k s) (D (s*T)) ≤
        weightedNorm (initialWeight k r) v * ENNReal.ofReal (Real.exp (T * ∫ z in r..s, f z))

-- block Tilt
/-- Upper comparison path from §5.3. -/
def shifted (Y : Scalar) (η s : ℝ) := Y s + η*(1+s)
/-- (5.8), at every possible emission time, using half the majorant slope. -/
def TiltGap : Prop :=
  ∀ (S : ℝ) (a c : Scalar) (H : Cost), Geometry S a c → Regular H →
    ∀ η ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Ioc 0 S, ∀ r ∈ Ico 0 s,
      let F := shifted (path a c H) η
      LeastHull r s F ∧ ∃ k, Weight r s k ∧
        (∀ᵐ z ∂volume.restrict (Icc r s), HasDerivAt (hull r s F) (2 * k z) z) ∧
        (∫ z in r..s, (k z)^2 - k z * deriv F z + a z) ≤ -(η^2)*(s-r)/4
/-- (5.9), from all unit intervals to the smoothed supremum at time one. -/
def CostAtOne : Prop :=
  ∀ (S : ℝ) (g : Medium) (v : Traces) (u : Fields) (H : Cost),
    Admissible S g → (∀ T > (0 : ℝ), Trace (v T)) → Evolves S g v u → Regular H →
    (∀ l > (0 : ℝ), H l ≤ lowerCost v l) →
    ∀ l > (0 : ℝ), H l ≤ liminf
      (fun T => negLog T (ENNReal.ofReal (farValue (u T) 1 (T*l)))) atTop
/-- Source supported at the cutoff z=w−B in [R,R+1] in §5.3. -/
def cutoffSource (k : Scalar) (κ T R B C t w : ℝ) :=
  if w - B ∈ Icc R (R+1) then C * Real.exp (-(k (t/T) + κ/2)*R) else 0
/-- (5.10) and (5.13). Fix the comparison margin first. The terminal
uniform bound uses the limit in T before the limit in R. -/
def CutoffDecay : Prop :=
  ∀ (S : ℝ) (g : Medium) (v : Traces) (u : Fields) (H : Cost),
    Admissible S g → (∀ T > (0 : ℝ), Trace (v T)) → Evolves S g v u → Regular H →
    (∀ l > (0 : ℝ), H l ≤ lowerCost v l) →
    ∀ η ∈ Ioo (0 : ℝ) 1,
      let F := shifted (position g H) η
      let a := growth g
      ∃ κ ∈ Ioo 0 (floorSpeed S (leastSpeed g) / 2),
      ∃ σ ∈ Ioo 0 (η^2/8), ∃ ρ > (0 : ℝ),
        let k := fun r => leastSpeed g r / 2 - κ
        (∀ r ∈ Icc 0 S, 0 < k r ∧
          ∀ᵐ z ∂volume.restrict (Icc r (min S (r+ρ))),
            (k r)^2 - k r * deriv F z + a z + σ ≤ -σ) ∧
        ∀ B > (0 : ℝ), ∀ C > (0 : ℝ), ∀ ε > (0 : ℝ),
          ∀ᶠ R : ℝ in atTop, ∀ᶠ T : ℝ in atTop,
            let init := fun w => u T 1 (w + T * F (1/T))
            let sol := HalfHeat F a T σ (1/T) S init (cutoffSource k κ T R B C)
            (∃ D, sol D) ∧ ∀ D, sol D → ∀ t ∈ Icc 1 (S*T), ∀ w > (0 : ℝ), D t w < ε

-- block FiniteProfile
/-- Left side of the slope inequality in (5.11), in slow time. -/
def heightSpeedAt (g : Medium) (s : ℝ) (P : Scalar) (y : ℝ) :=
  -deriv P y + skew y * P y + g s (logistic y) / P y
/-- The uniformly positive slope P and the interpolated profile Φ in §5.3.
The integral inverts the logarithmic height, fixing Φ(s,0) at 1/2. -/
def Interpolated (S : ℝ) (g : Medium) (η κ : ℝ) (P Φ : Field) : Prop :=
  ∃ m > (0 : ℝ), ∃ C > (0 : ℝ), ∃ Y₀ : ℝ, ∀ s ∈ Icc 0 S,
    let k := leastSpeed g s / 2 - κ
    ContDiff ℝ 1 (P s) ∧ ContDiff ℝ 2 (Φ s) ∧
    (∀ y, P s y ∈ Icc m C ∧
      Φ s (∫ z in (0 : ℝ)..y, (P s z)⁻¹) = logistic y ∧
      heightSpeedAt g s (P s) y ≤ leastSpeed g s + η/4 ∧
      (Y₀ ≤ y → k + κ/2 ≤ P s y)) ∧
    ∀ z, Φ s z ∈ Ioo (0 : ℝ) 1 ∧
      (∃ d, HasDerivWithinAt (fun r => Φ r z) d (Icc 0 S) s ∧
        |d| ≤ C*(1+|z|)*Φ s z*(1-Φ s z)) ∧
      (0 ≤ z → Φ s z + |dx Φ s z| + |dxx Φ s z| ≤ C*Real.exp (-(k+κ/2)*z))
/-- The uncut core of the upper profile at z = w−B, in slow time. -/
def coreProfile (Φ : Field) (γ s z : ℝ) := min 1 ((1+γ)*Φ s z)
/-- (5.11)–(5.12). The residual is required on the nonconstant part of
the core, almost everywhere in slow time because F is Lipschitz. -/
def FiniteProfile : Prop :=
  ∀ (S : ℝ) (g : Medium) (H : Cost), Admissible S g → Regular H →
    ∀ η ∈ Ioo (0 : ℝ) 1, ∀ κ ∈ Ioo 0 (floorSpeed S (leastSpeed g) / 2),
      let F := shifted (position g H) η
      ∃ P Φ, Interpolated S g η κ P Φ ∧
        ∀ᶠ γ : ℝ in 𝓝[>] 0, ∃ c > (0 : ℝ),
          let Ψ := coreProfile Φ γ
          ∀ᶠ B : ℝ in atTop,
            (∀ s ∈ Icc 0 S, ∀ z ≤ -B, Ψ s z = 1) ∧
            ∀ᶠ R : ℝ in atTop, ∀ᶠ T : ℝ in atTop,
              ∀ᵐ s ∂volume.restrict (Ioc 0 S), DifferentiableAt ℝ F s ∧
                ∀ z ∈ Icc (-B) R, Ψ s z < 1 →
                  ContDiffAt ℝ 2 (Ψ s) z ∧
                  ∃ d, HasDerivAt (fun t => Ψ (t/T) z) d (s*T) ∧
                    c * Φ s z * (1 - Φ s z) ≤
                      d - dxx Ψ s z - deriv F s * dx Ψ s z - reaction g s (Ψ s z)

-- block Subsequence
/-- Convergence at all positive rational distances along a real sequence of scales. -/
def RationalLimits (v : Traces) (T : ℕ → ℝ) : Prop :=
  Tendsto T atTop atTop ∧
  ∀ q > (0 : ℚ), ∃ h : EReal, Tendsto (fun i => scaleCost v (T i) q) atTop (𝓝 h)
/-- Left-continuous cost (7.1), built independently of the predicted position. -/
def subCost (v : Traces) (T : ℕ → ℝ) (l : ℝ) : EReal :=
  if 0 < l then
    sSup {h | ∃ q > (0 : ℚ), (q : ℝ) < l ∧ Tendsto (fun i => scaleCost v (T i) q) atTop (𝓝 h)}
  else 0
/-- (7.1)–(7.3). Every sequence admits an extraction. Every sequence
already converging at the rationals gives the same path, with no regular-cost
assumption on its left-continuous representative. -/
def SubsequenceCost : Prop :=
  ∀ (S : ℝ) (g : Medium) (v : Traces) (u : Fields), CommonPath S g v u →
    (∀ T : ℕ → ℝ, Tendsto T atTop atTop →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ RationalLimits v (T ∘ φ)) ∧
    ∀ T : ℕ → ℝ, RationalLimits v T →
      let H := subCost v T
      let X := upperPath g v
      GeneralCost H ∧ EqOn (position g H) X (Icc 0 S) ∧
      (∀ l > (0 : ℝ), lowerCost v l ≤ H l ∧ H l ≤ upperCost v l ∧
        Tendsto H (𝓝[<] l) (𝓝 (H l)) ∧
        ∀ x : ℕ → ℝ, Tendsto (fun i => x i / T i) atTop (𝓝 l) →
          H l ≤ liminf (fun i => negLog (T i) (ENNReal.ofReal (u (T i) 1 (x i)))) atTop) ∧
      ∀ L R, SlowWindow S L R → ∃ ρ > (0 : ℝ), ∃ δ > (0 : ℝ),
        ∀ s ∈ Icc L R, ∀ l ≥ X s - ρ, ↑(primitive (growth g) s + δ) ≤ lowerCost v l ∧
          lowerCost v l ≤ H l

-- block Exterior
/-- Possible starts in (7.5), including initial starts beyond the target. -/
def Emission (X : Scalar) (H : Cost) (s r l h : ℝ) : Prop :=
  0 ≤ r ∧ r < s ∧ ((l = X r ∧ h = 0) ∨ (r = 0 ∧ 0 < l ∧ H l = ↑h))
/-- Permitted straight lines in (7.4), with the obstacle imposed at *all* times. -/
def Visible (X : Scalar) (H : Cost) (s ξ r l h : ℝ) : Prop :=
  Emission X H s r l h ∧ l ≤ ξ ∧
    ∀ v ∈ Icc r s, X v ≤ l + (ξ-l)*(v-r)/(s-r)
/-- Straight-line cost at an exterior point. -/
def action (a : Scalar) (s ξ r l h : ℝ) :=
  h + (ξ-l)^2 / (4*(s-r)) - primitive a s + primitive a r
/-- Feasible costs in (7.4). -/
def exteriorCosts (a X : Scalar) (H : Cost) (s ξ : ℝ) : Set ℝ :=
  {z | ∃ r l h, Visible X H s ξ r l h ∧ z = action a s ξ r l h}
/-- Exterior rate I. Existence of a minimizer is asserted below. -/
def exteriorRate (a X : Scalar) (H : Cost) (s ξ : ℝ) :=
  sInf (exteriorCosts a X H s ξ)
/-- All half-slopes K of minimizing lines. -/
def halfSlopes (a X : Scalar) (H : Cost) (s ξ : ℝ) : Set ℝ :=
  {k | ∃ r l h, Visible X H s ξ r l h ∧ action a s ξ r l h = exteriorRate a X H s ξ ∧
    k = (ξ-l) / (2*(s-r))}
/-- The open exterior band over a closed time window. -/
def exteriorBand (X : Scalar) (L R z : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc L R ∧ p.2 - X p.1 ∈ Ioo 0 z}
/-- Attainment and strict positivity of the cost and the range of minimizing
half-slopes. Both extrema of K are actual elements. -/
def ExteriorMinima (a X : Scalar) (H : Cost) (L R z : ℝ) : Prop :=
  ∃ C > (0 : ℝ), ∃ m > (0 : ℝ), ∀ s ∈ Icc L R, ∀ d ∈ Ioc 0 z,
    let ξ := X s + d
    let I := exteriorRate a X H s ξ
    let K := halfSlopes a X H s ξ
    IsLeast (exteriorCosts a X H s ξ) I ∧ 0 < I ∧ I ≤ C*d ∧
      IsLeast K (sInf K) ∧ IsGreatest K (sSup K) ∧ m ≤ sInf K

-- block Dual
/-- Weight-dependent quantity inside the supremum of (7.5). -/
def dualPayoff (a X : Scalar) (s ξ r l : ℝ) (k : Scalar) : ℝ :=
  (∫ v in r..s, k v * deriv X v - (k v)^2 - a v) +
    finalWeight k s * (ξ - X s) - initialWeight k r * (l - X r)
/-- The full dual functional, with no line constraint. -/
def dual (a X : Scalar) (s ξ r l h : ℝ) :=
  h + sSup (dualPayoff a X s ξ r l '' {k | Weight r s k})
/-- All values of the dual functional over unrestricted starts. -/
def dualCosts (a X : Scalar) (H : Cost) (s ξ : ℝ) : Set ℝ :=
  {z | ∃ r l h, Emission X H s r l h ∧ z = dual a X s ξ r l h}
/-- Lemma 7.1. Continuity on the band including its outer edge and the
minorant (7.6) at interior spatial points. -/
def ExteriorDuality : Prop :=
  ∀ (S : ℝ) (g : Medium) (v : Traces) (u : Fields) (T : ℕ → ℝ),
    CommonPath S g v u → RationalLimits v T →
    let a := growth g
    let X := upperPath g v
    let H := subCost v T
    let I := exteriorRate a X H
    ∀ L R, SlowWindow S L R → ∃ z > (0 : ℝ),
      ExteriorMinima a X H L R z ∧
      ContinuousOn (Function.uncurry I)
        {p : ℝ × ℝ | p.1 ∈ Icc L R ∧ p.2 - X p.1 ∈ Ioc 0 z} ∧
      ∀ s ∈ Icc L R, ∀ ξ : ℝ, ξ - X s ∈ Ioc 0 z →
        IsGLB (dualCosts a X H s ξ) (I s ξ) ∧
        (∀ r l h, Emission X H s r l h →
          IsLUB (dualPayoff a X s ξ r l '' {k | Weight r s k}) (dual a X s ξ r l h - h)) ∧
        (ξ - X s < z → ∃ μ : Scalar,
          (∀ᶠ b in 𝓝 0, I s ξ + μ b * b ≤ I s (ξ+b)) ∧
          Tendsto (fun b => Metric.infDist (μ b) (halfSlopes a X H s ξ)) (𝓝 0) (𝓝 0))

-- block TerminalWeight
/-- Raise the two endpoints of X to the emission and observation positions. -/
def raisedGraph (X : Scalar) (r s l ξ v : ℝ) :=
  if v = r then l else if v = s then ξ else X v
/-- (7.7). This computation concerns a fixed source with l < ξ.
It does not require its straight line to stay above the obstacle. -/
def TerminalWeight : Prop :=
  ∀ (r s : ℝ) (a X : Scalar) (l ξ h : ℝ), r < s →
    ContinuousOn a (Icc r s) → MonotoneOn X (Icc r s) →
    (∃ L, LipschitzOnWith L X (Icc r s)) → X r ≤ l → X s < ξ → l < ξ →
      let B := raisedGraph X r s l ξ
      let G := hull r s B
      let R := (fun v => (ξ - X v)/(s-v)) '' Ioo r s
      let D := dualPayoff a X s ξ r l
      LeastHull r s B ∧ IsGLB R (sInf R) ∧
      IntervalIntegrable (fun v => (deriv G v)^2 / 4 - a v) volume r s ∧
      dual a X s ξ r l h = h + (∫ v in r..s, (deriv G v)^2 / 4 - a v) ∧
      ∃ k, Weight r s k ∧
        (∀ᵐ v ∂volume.restrict (Ioo r s), HasDerivAt G (2*k v) v) ∧
        IsGreatest (D '' {w | Weight r s w}) (D k) ∧
        finalWeight k s = min ((ξ-l)/(s-r)) (sInf R) / 2

-- block RateLaw
/-- Logarithmic spatial slope at a physical point. Positivity at late
observations is required separately. -/
def logSlope (u : Field) (t x : ℝ) := -dx u t x / u t x
/-- Local uniform convergence of both scaled negative logs in Proposition 7.2.
Each comparison explicitly asserts a finite value before taking its difference. -/
def LogOrders (u : Fields) (T : ℕ → ℝ) (I : ℝ → Scalar) (D : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ D, ∀ ε > (0 : ℝ), ∃ V ∈ 𝓝[D] p, ∀ᶠ i in atTop, ∀ q ∈ V ∩ D,
    let t := q.1 * T i
    let x := q.2 * T i
    ∀ z ∈ ({u (T i) t x, farValue (u (T i)) t x} : Set ℝ),
      0 < z ∧ ∃ y : ℝ, negLog (T i) (ENNReal.ofReal z) = ↑y ∧ |y - I q.1 q.2| < ε
/-- Proposition 7.2. At every converging sequence of slow coordinates
the slopes are bounded and every subsequential limit lies in the stated interval. -/
def ExteriorLaw : Prop :=
  ∀ (S : ℝ) (g : Medium) (v : Traces) (u : Fields) (T : ℕ → ℝ),
    CommonPath S g v u → RationalLimits v T →
    let a := growth g
    let X := upperPath g v
    let H := subCost v T
    ∀ L R, SlowWindow S L R → ∃ z > (0 : ℝ),
      let D := exteriorBand X L R z
      ExteriorMinima a X H L R z ∧ LogOrders u T (exteriorRate a X H) D ∧
      ∀ p ∈ D, ∀ q : ℕ → ℝ × ℝ, Tendsto q atTop (𝓝[D] p) →
        let K := halfSlopes a X H p.1 p.2
        let b := fun i => logSlope (u (T i)) ((q i).1 * T i) ((q i).2 * T i)
        (∃ C : ℝ, ∀ i, |b i| ≤ C) ∧
        ∀ φ : ℕ → ℕ, StrictMono φ → ∀ y, Tendsto (b ∘ φ) atTop (𝓝 y) →
          y ∈ Icc (sInf K) (sSup K)
/-- Lemma 7.3. The lower limit is an extended-real limit, with full
convergence required above the least speed. -/
def EdgeExponents : Prop :=
  ∀ (S : ℝ) (g : Medium) (v : Traces) (u : Fields) (T : ℕ → ℝ),
    CommonPath S g v u → RationalLimits v T →
    let X := upperPath g v
    let a := growth g
    ∀ s ∈ Ioo 0 S, DifferentiableAt ℝ X s → 0 < a s →
      let c := deriv X s
      let n := nuMinus a s c
      ∀ r z k : ℕ → ℝ, Tendsto r atTop (𝓝 s) → Tendsto z atTop (𝓝[>] 0) →
        (∀ᶠ i in atTop, k i ∈ halfSlopes a X (subCost v T) (r i) (X (r i) + z i)) →
        ↑n ≤ liminf (fun i => (↑(k i) : EReal)) atTop ∧
        (leastSpeed g s < c → Tendsto k atTop (𝓝 n))

-- block HeatApproximation
/-- Propagate a physical profile for the last hT time units with the linear
growth alone. The last argument is physical space. -/
def lastHeat (a : Scalar) (u : Field) (T s h x : ℝ) :=
  Real.exp (T * (primitive a s - primitive a (s-h))) * heat (h*T) (u ((s-h)*T)) x
/-- (7.9) uniformly on compact subsets of a sufficiently small exterior band. -/
def RelativeHeatEstimate : Prop :=
  ∀ (S : ℝ) (g : Medium) (v : Traces) (u : Fields) (T : ℕ → ℝ),
    CommonPath S g v u → RationalLimits v T →
    let X := upperPath g v
    ∀ L R, SlowWindow S L R → ∃ z > (0 : ℝ),
      ∀ K ⊆ exteriorBand X L R z, IsCompact K → ∀ᶠ h : ℝ in 𝓝[>] 0,
        ∃ c > (0 : ℝ), ∀ᶠ i in atTop, ∀ p ∈ K,
          let w := u (T i)
          let t := p.1 * T i
          let x := p.2 * T i
          let f := lastHeat (growth g) w (T i) p.1 h
          0 < w t x ∧ DifferentiableAt ℝ f x ∧
          |w t x - f x| + |dx w t x - deriv f x| ≤ Real.exp (-c*T i) * w t x

-- block Inversion
/-- A local inverse branch through genuinely decreasing occurrences of U(y).
Continuity selects a single branch if several such crossings coexist. -/
def InverseOn (u x : Field) (D : Set (ℝ × ℝ)) : Prop :=
  ContinuousOn (Function.uncurry x) D ∧
    ∀ z ∈ D, u z.1 (x z.1 z.2) = logistic z.2 ∧ dx u z.1 (x z.1 z.2) < 0
/-- Normalized slope p along a specified inverse branch. -/
def branchSlope (u x : Field) (t y : ℝ) := slopeAt u t (x t y) y
/-- The inverse obtained from the actual rightmost superlevel. -/
def rightInverse (u : Field) (t y : ℝ) := level u (logistic y) t
/-- Slope at the rightmost inverse, used only on intervals of genuine crossings. -/
def rightSlope (u : Field) := branchSlope u (rightInverse u)
/-- Finiteness, attainment and strict transversality at the rightmost crossing. -/
def InvertibleAt (u : Field) (t y : ℝ) : Prop :=
  Crosses u (logistic y) t ∧ dx u t (rightInverse u t y) < 0
/-- Equal-height velocity (4.1). -/
def heightSpeed (g : Medium) (T : ℝ) (p : Field) (t y : ℝ) :=
  heightSpeedAt g (t/T) (p t) y
/-- Right side of the slope equation (4.2). -/
def slopeRHS (g : Medium) (T : ℝ) (p : Field) (t y : ℝ) :=
  (p t y)^2 * dxx p t y + (g (t/T) (logistic y) - skew y * (p t y)^2) * dx p t y +
    p t y * (deriv (g (t/T)) (logistic y) - 2*(p t y)^2) * jac y
/-- (4.1)–(4.2) and the inverse identities in (4.6) throughout any open branch. -/
def InverseEquations : Prop :=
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
      dx p t y = skew y * p t y - dxx u t (x t y) / (p t y * jac y)
/-- Uniform bound in (4.6) at an arbitrary decreasing crossing. -/
def InverseBound : Prop :=
  ∀ (S : ℝ) (g : Medium), Admissible S g →
    ∀ K > (0 : ℝ), ∀ m > (0 : ℝ), ∃ C > (0 : ℝ),
    ∀ T > (0 : ℝ), ∀ (v : Scalar) (u : Field), Trace v → Solves S T g v u →
      ∀ t ∈ Icc 2 (S*T), ∀ y ∈ Icc (-K) K, ∀ x, u t x = logistic y →
        let p := slopeAt u t x y
        m ≤ p →
        |(dxx u t x + reaction g (t/T) (logistic y)) / (-dx u t x)| +
          |skew y * p - dxx u t x / (p * jac y)| ≤ C

-- block Strip
/-- Lemma 8.1. Strict decrease on the physical band is a result even for
disconnected initial data. The inverse is the rightmost one in the whole line. -/
def DecreasingStrip : Prop :=
  ∀ (S : ℝ) (g : Medium) (v : Traces) (u : Fields) (T : ℕ → ℝ),
    CommonPath S g v u → RationalLimits v T →
    let X := upperPath g v
    ∀ L R, SlowWindow S L R →
      ∃ γ > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ m > (0 : ℝ), ∃ C > (0 : ℝ),
        ∀ᶠ i in atTop,
          let w := u (T i)
          let J := Icc (L*T i) (R*T i)
          let B := Icc (-(δ*T i)) (δ*T i)
          InverseOn w (rightInverse w) (J ×ˢ B) ∧
          ∀ t ∈ J,
            (∀ x, |x / T i - X (t / T i)| ≤ γ → dx w t x < 0) ∧
            ∀ y ∈ B, InvertibleAt w t y ∧ |rightInverse w t y / T i - X (t / T i)| ≤ γ ∧
              rightSlope w t y ∈ Icc m (C * Real.sqrt (1 + |y|))
/-- (8.3) at height coordinate δT. Choose a small window, then a small
fixed δ, then the scale, uniformly over the window. -/
def EdgeSlope : Prop :=
  ∀ (S : ℝ) (g : Medium) (v : Traces) (u : Fields) (T : ℕ → ℝ),
    CommonPath S g v u → RationalLimits v T →
    let X := upperPath g v
    ∀ s ∈ Ioo 0 S, DifferentiableAt ℝ X s → 0 < growth g s →
      let n := nuMinus (growth g) s (deriv X s)
      ∀ η > (0 : ℝ), ∀ᶠ σ : ℝ in 𝓝[>] 0, ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ᶠ i in atTop,
        ∀ t : ℝ, |t / T i - s| ≤ σ →
          let y := δ*T i
          let p := rightSlope (u (T i)) t y
          InvertibleAt (u (T i)) t y ∧ n-η < p ∧ (leastSpeed g s < deriv X s → p < n+η)
/-- Lemma 8.2, with Y₀ chosen before σ, δ and T. No positive-growth
hypothesis at s is needed for this one-sided estimate. -/
def RightStrip : Prop :=
  ∀ (S : ℝ) (g : Medium) (v : Traces) (u : Fields) (T : ℕ → ℝ),
    CommonPath S g v u → RationalLimits v T →
    ∀ s ∈ Ioo 0 S, DifferentiableAt ℝ (upperPath g v) s →
      ∀ η > (0 : ℝ), ∃ Y₀ : ℝ, ∀ᶠ σ : ℝ in 𝓝[>] 0, ∀ᶠ δ : ℝ in 𝓝[>] 0,
        ∀ᶠ i in atTop, ∀ t : ℝ, |t / T i - s| ≤ σ → ∀ y ∈ Icc Y₀ (δ*T i),
          InvertibleAt (u (T i)) t y ∧ rightSlope (u (T i)) t y ≤ betaStar g s + η

-- block Reciprocal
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
/-- Reciprocal divergence form (8.5), derived on a genuine inverse branch. -/
def ReciprocalEquation : Prop :=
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
           dx (fun τ z => b τ z * W τ z) t y + slopeSource g T Q t y) t

-- block Kato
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
/-- Lemma 8.3. Uniform constants are chosen before N, the time interval,
the solution branch and the comparison slope. The derivative inequality
is almost everywhere in time, with the two-sided case free of boundary order. -/
def ReciprocalEstimate : Prop :=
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
          C * Real.sqrt (1+N) * Real.exp (-γ*N)

-- block Transfer
/-- Final slope convergence of §8 on growing inverse strips. At each fixed
compact height interval both orders converge there. No global inverse for a
finite scale is required. -/
def SlopeLimit : Prop :=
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
            DifferentiableAt ℝ p y ∧ |p y - P y| + |deriv p y - deriv P y| < ε

end FrontSelection
