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

/-! # (9.3), (9.5), Proposition 9.2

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
/-- The line heat kernel for diffusion coefficient one. Only positive lags
occur inside the open time integrals. -/
def kernel (t z : ℝ) : ℝ :=
  Real.exp (-(z ^ 2) / (4 * t)) / Real.sqrt (4 * Real.pi * t)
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
/-- Starting coordinate in (2.8). An ordinary segment uses the full supremum
at r, independently of attainment by a finite partition. -/
def launchPoint (Y : Scalar) (r l : ℝ) := if l = 0 then Y r else l
/-- Active linear arrival with the displayed start, price and exponent. -/
def Active (a c : Scalar) (H : Cost) (s r l h lam : ℝ) : Prop :=
  let Y := path a c H
  0 ≤ r ∧ Launch H r l h ∧ Chord a r s h lam ∧
    Y s = launchPoint Y r l + 2*lam*(s-r)
/-- Velocity of the moving endpoint of a linear segment. -/
def arrival (a : Scalar) (s lam : ℝ) := lam + a s / lam
/-- Smaller characteristic exponent ν₋(s,c). -/
def nuMinus (a : Scalar) (s c : ℝ) := (c - Real.sqrt (c^2 - 4*a s)) / 2
/-- Larger characteristic exponent ν₊(s,c). -/
def nuPlus (a : Scalar) (s c : ℝ) := (c + Real.sqrt (c^2 - 4*a s)) / 2
/-- Exponent β_* of the least wave. -/
def betaStar (g : Medium) (s : ℝ) := nuPlus (growth g) s (leastSpeed g s)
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

/-- (9.3) and (9.5) for an arbitrary continuous strictly increasing growth.
The derivatives include the one-sided tests at the ends of the window. -/
theorem linear_derivatives :
  ∀ (S : ℝ) (a : Scalar), 0 < S → ContinuousOn a (Icc 0 S) →
    StrictMonoOn a (Icc 0 S) → (∀ s ∈ Icc 0 S, 0 ≤ a s) →
    ∀ s ∈ Ioc 0 S, ∀ r ∈ Ico 0 s,
      let k := chordRoot a r s
      Chord a r s 0 k ∧ Real.sqrt (a r) < k ∧ k < Real.sqrt (a s) ∧
      (∀ u ∈ Ico 0 r, linear a u r + linear a r s < linear a u s) ∧
      HasDerivWithinAt (linear a r) (arrival a s k) (Ioc r S) s ∧
      HasDerivWithinAt (fun v => linear a v s) (-(arrival a r k)) (Ico 0 s) r := by
  sorry

/-- Proposition 9.2. Only the last conclusion needs a specified continuation. -/
theorem proposition_9_2 :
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
        ∃ r ∈ Ioo 0 s, StepLaunch g r s ∧ b s = b r ∧ b r = chordRoot a r s := by
  sorry

end FrontSelection
