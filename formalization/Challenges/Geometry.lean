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

/-! # Lemma 3.2, Proposition 3.3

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
/-- Infinite cost for a positive start. -/
def stepCost (l : ℝ) : EReal := if 0 < l then ⊤ else 0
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
/-- Independent hypotheses of §3, without any hypothesis about PDE solutions. -/
def Geometry (S : ℝ) (a c : Scalar) : Prop :=
  0 < S ∧ ContinuousOn a (Icc 0 S) ∧ ContinuousOn c (Icc 0 S) ∧
  ∀ s ∈ Icc 0 S, 0 ≤ a s ∧ 2 * Real.sqrt (a s) ≤ c s ∧ 0 < c s
/-- Minimum frozen speed on a slow interval. -/
def floorSpeed (S : ℝ) (c : Scalar) := sInf (c '' Icc 0 S)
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

/-- Lemma 3.2 and (3.9). Both restrictions keep all wave segments. -/
theorem lemma_3_2 :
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
        ∀ v ∈ Icc r s, Y v ≤ launchPoint Y r l + 2*lam*(v-r) := by
  sorry

/-- Proposition 3.3, including the strict difference quotient (3.11). -/
theorem proposition_3_3 :
  ∀ (S : ℝ) (a c : Scalar) (H : Cost), Geometry S a c → Regular H →
    let Y := path a c H
    PathLaw S a c H ∧
    ∀ s ∈ Ioo 0 S, DifferentiableAt ℝ Y s →
      (∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ u v : ℝ,
        u < v → |u-s| < δ → |v-s| < δ → |(Y v - Y u) / (v-u) - deriv Y s| < ε) ∧
      ∀ lam ∈ exponents a c H s, arrival a s lam = deriv Y s ∧ lam ≤ Real.sqrt (a s) := by
  sorry

end FrontSelection
