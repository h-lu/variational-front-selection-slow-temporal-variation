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

/-! # (5.6)–(5.7), (5.8), (7.7)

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
/-- Independent hypotheses of §3, without any hypothesis about PDE solutions. -/
def Geometry (S : ℝ) (a c : Scalar) : Prop :=
  0 < S ∧ ContinuousOn a (Icc 0 S) ∧ ContinuousOn c (Icc 0 S) ∧
  ∀ s ∈ Icc 0 S, 0 ≤ a s ∧ 2 * Real.sqrt (a s) ≤ c s ∧ 0 < c s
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
/-- Upper comparison path from §5.3. -/
def shifted (Y : Scalar) (η s : ℝ) := Y s + η*(1+s)
/-- Weight-dependent quantity inside the supremum of (7.5). -/
def dualPayoff (a X : Scalar) (s ξ r l : ℝ) (k : Scalar) : ℝ :=
  (∫ v in r..s, k v * deriv X v - (k v)^2 - a v) +
    finalWeight k s * (ξ - X s) - initialWeight k r * (l - X r)
/-- The full dual functional, with no line constraint. -/
def dual (a X : Scalar) (s ξ r l h : ℝ) :=
  h + sSup (dualPayoff a X s ξ r l '' {k | Weight r s k})
/-- Raise the two endpoints of X to the emission and observation positions. -/
def raisedGraph (X : Scalar) (r s l ξ v : ℝ) :=
  if v = r then l else if v = s then ξ else X v

/-- The decreasing-weight estimate (5.7). The initial values may be rough
and the boundary any Lipschitz graph. -/
theorem tilt_estimate :
  ∀ (F a : Scalar) (T σ r s : ℝ), 0 < T → 0 < σ → 0 ≤ r → r < s →
    ContinuousOn a (Icc r s) → (∃ L, LipschitzOnWith L F (Icc r s)) →
    ∀ v : Scalar, AEMeasurable v (volume.restrict (Ioi 0)) →
    (∃ M, ∀ w > (0 : ℝ), v w ∈ Icc 0 M) →
    let sol := HalfHeat F a T σ r s v (fun _ _ => 0)
    (∃ D, sol D) ∧ ∀ D, sol D → ∀ k, Weight r s k →
      let f := fun z => (k z)^2 - k z * deriv F z + a z + σ
      IntervalIntegrable f volume r s ∧
      weightedNorm (finalWeight k s) (D (s*T)) ≤
        weightedNorm (initialWeight k r) v * ENNReal.ofReal (Real.exp (T * ∫ z in r..s, f z)) := by
  sorry

/-- (5.8), at every possible emission time, using half the majorant slope. -/
theorem tilt_gap :
  ∀ (S : ℝ) (a c : Scalar) (H : Cost), Geometry S a c → Regular H →
    ∀ η ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Ioc 0 S, ∀ r ∈ Ico 0 s,
      let F := shifted (path a c H) η
      LeastHull r s F ∧ ∃ k, Weight r s k ∧
        (∀ᵐ z ∂volume.restrict (Icc r s), HasDerivAt (hull r s F) (2 * k z) z) ∧
        (∫ z in r..s, (k z)^2 - k z * deriv F z + a z) ≤ -(η^2)*(s-r)/4 := by
  sorry

/-- (7.7). This computation concerns a fixed source with l < ξ.
It does not require its straight line to stay above the obstacle. -/
theorem terminal_weight :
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
        finalWeight k s = min ((ξ-l)/(s-r)) (sInf R) / 2 := by
  sorry

end FrontSelection
