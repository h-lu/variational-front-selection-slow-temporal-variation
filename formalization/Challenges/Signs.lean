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

/-! # Proposition 9.3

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
/-- Velocity of the moving endpoint of a linear segment. -/
def arrival (a : Scalar) (s lam : ℝ) := lam + a s / lam
/-- A strict upward corner of the macroscopic position. -/
def Upward (Y : Scalar) (s : ℝ) : Prop :=
  ∃ l r : ℝ, HasDerivWithinAt Y l (Iio s) s ∧ HasDerivWithinAt Y r (Ioi s) s ∧ l < r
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

/-- Proposition 9.3, p. 28, both tests. In case (1) the optimizing
launch is chosen separately for each arrival s, including S. -/
theorem proposition_9_3 :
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
    (LaunchSign S sf a b true → SignChange (testR a b) 0 sf → Early S sf a b X) := by
  sorry

end FrontSelection
