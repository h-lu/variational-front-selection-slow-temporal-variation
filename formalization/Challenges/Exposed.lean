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

/-! # Lemma 6.1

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
/-- Traces indexed by the positive real scale T. -/
abbrev Traces := ℝ → Scalar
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
/-- X from the lower cost. -/
def upperPath (g : Medium) (v : Traces) := position g (lowerCost v)
/-- Z from the upper cost. -/
def lowerPath (g : Medium) (v : Traces) := position g (upperCost v)
/-- Agreement on the full finite interval, including both endpoints. -/
def Agreement (S : ℝ) (g : Medium) (v : Traces) : Prop :=
  EqOn (lowerPath g v) (upperPath g v) (Icc 0 S)
/-- Concave majorant on the specified closed interval. -/
def Majorizes (r s : ℝ) (B L : Scalar) : Prop :=
  ConcaveOn ℝ (Icc r s) L ∧ ∀ v ∈ Icc r s, B v ≤ L v
/-- The pointwise infimum of *all* concave majorants. -/
def hull (r s : ℝ) (B : Scalar) (x : ℝ) : ℝ :=
  sInf {z | ∃ L : Scalar, Majorizes r s B L ∧ z = L x}
/-- (3.2). The left endpoint is held at zero even for positive h. -/
def paidGrowth (a : Scalar) (r h v : ℝ) :=
  if v = r then 0 else primitive a v - primitive a r - h
/-- Slope in (3.2) at almost every point of [r,s]. -/
def paidSlope (a : Scalar) (r s h : ℝ) := deriv (hull r s (paidGrowth a r h))
/-- Effective linear displacement in (3.2), with zero diagonal integral. -/
def effective (a : Scalar) (r s h : ℝ) :=
  2 * ∫ v in r..s, Real.sqrt (paidSlope a r s h v)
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

/-- Lemma 6.1 and the strict record (6.1). Both coordinates of the maximizing pair are forced. -/
theorem lemma_6_1 :
  ∀ (S : ℝ) (g : Medium) (v : Traces), Admissible S g → SeedFamily v →
    RegularTails v → ¬ Agreement S g v →
    let F := OptimalPair (growth g) (leastSpeed g) (lowerCost v)
    let X := upperPath g v
    let Z := lowerPath g v
    ∃ s ∈ Ioo 0 S, DifferentiableAt ℝ X s ∧ (∀ r ∈ Ico 0 s, X r - Z r < X s - Z s) ∧
      ∃ l > (0 : ℝ), lowerCost v l < upperCost v l ∧
      F s s l ∧ ∀ r z, F s r z → r = s ∧ z = l := by
  sorry

end FrontSelection
