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

/-! # (3.1), §3.1, Lemma 3.1, (3.3), (3.5), (3.6), (3.10)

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
/-- Costs on the nonnegative half-line, with actual extended values. -/
abbrev Cost := ℝ → EReal
/-- The amplitude interval. -/
def unitI : Set ℝ := Icc 0 1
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
/-- A cost in the sense of Definition 2.1. -/
def IsCost (H : Cost) : Prop := H 0 = 0 ∧ ∀ l > (0 : ℝ), 0 ≤ H l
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
/-- Independent hypotheses of §3, without any hypothesis about PDE solutions. -/
def Geometry (S : ℝ) (a c : Scalar) : Prop :=
  0 < S ∧ ContinuousOn a (Icc 0 S) ∧ ContinuousOn c (Icc 0 S) ∧
  ∀ s ∈ Icc 0 S, 0 ≤ a s ∧ 2 * Real.sqrt (a s) ≤ c s ∧ 0 < c s
/-- The larger class of costs used in §3.1 and (7.1). -/
def GeneralCost (H : Cost) : Prop :=
  IsCost H ∧ MonotoneOn H (Ici 0) ∧ LowerSemicontinuousOn H (Ici 0) ∧
  ∃ d > (0 : ℝ), ∀ l ≥ (0 : ℝ), ↑(d*l) ≤ H l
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
/-- A Lipschitz interior with endpoints allowed to be raised, as in §3.1. -/
def RaisedEndpoints (r s : ℝ) (B : Scalar) : Prop :=
  ∃ (f : Scalar) (L : ℝ≥0), LipschitzOnWith L f (Icc r s) ∧
    EqOn B f (Ioo r s) ∧ f r ≤ B r ∧ f s ≤ B s
/-- Feasible (r,ℓ) in (3.5). -/
def Feasible (a : Scalar) (H : Cost) (s r l : ℝ) : Prop :=
  r ∈ Icc 0 s ∧ 0 ≤ l ∧ H l ≤ ↑(primitive a r)
/-- Objective of (3.5), used on feasible pairs where H(ℓ) is finite. -/
def startValue (a c : Scalar) (H : Cost) (s r l : ℝ) :=
  l + effective a 0 r (H l).toReal + ordinary a c r s
/-- Range of the start objective over all feasible pairs. -/
def starts (a c : Scalar) (H : Cost) (s : ℝ) : Set ℝ :=
  {z | ∃ r l, Feasible a H s r l ∧ z = startValue a c H s r l}

/-- (3.1), contact derivatives and the chords of the least concave majorant. -/
theorem majorant_contacts :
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
        ∀ y ∈ Ioo u v, B y < G y ∧ G y = B u + (B v - B u) * (y-u)/(v-u) := by
  sorry

/-- Lemma 3.1 and the well-definedness of the majorants in (3.2)–(3.4).
The derivative identity concerns almost every point, including on contact sets. -/
theorem lemma_3_1 :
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
        (∫ v in r..s, w v - p v) = h := by
  sorry

/-- (3.3), (3.5), (3.6), cost comparison and (3.10). The start formula
at this level is a supremum. The hypothesis on cost is only lower semicontinuity,
monotonicity and a positive linear lower bound. -/
theorem start_formula :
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
          ∀ v ∈ Icc r s, primitive a v - primitive a r - h ≤ k^2*(v-r) := by
  sorry

end FrontSelection
