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

/-! # Proposition 7.2, Lemma 7.3, (7.9)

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
/-- (2.3). Both the interval and the mass bound precede the scale quantifier. -/
def SeedFamily (v : Traces) : Prop :=
  ∃ B > (0 : ℝ), ∃ m > (0 : ℝ), ∀ T > (0 : ℝ),
    Trace (v T) ∧ m ≤ ∫ x in -B..B, v T x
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
/-- X from the lower cost. -/
def upperPath (g : Medium) (v : Traces) := position g (lowerCost v)
/-- Z from the upper cost. -/
def lowerPath (g : Medium) (v : Traces) := position g (upperCost v)
/-- Agreement on the full finite interval, including both endpoints. -/
def Agreement (S : ℝ) (g : Medium) (v : Traces) : Prop :=
  EqOn (lowerPath g v) (upperPath g v) (Icc 0 S)
/-- Smaller characteristic exponent ν₋(s,c). -/
def nuMinus (a : Scalar) (s c : ℝ) := (c - Real.sqrt (c^2 - 4*a s)) / 2
/-- Right-half-line supremum of amplitudes. Used only for bounded solutions. -/
def farValue (u : Field) (t x : ℝ) := sSup (u t '' Ici x)
/-- Standing input of §§7–8. Agreement here is entirely variational.
No PDE convergence or regularity of an inverse front is assumed. -/
def CommonPath (S : ℝ) (g : Medium) (v : Traces) (u : Fields) : Prop :=
  Admissible S g ∧ SeedFamily v ∧ RegularTails v ∧ Evolves S g v u ∧ Agreement S g v
/-- A compact slow-time interval inside (0,S], possibly a singleton. -/
def SlowWindow (S l r : ℝ) : Prop := 0 < l ∧ l ≤ r ∧ r ≤ S
/-- Convergence at all positive rational distances along a real sequence of scales. -/
def RationalLimits (v : Traces) (T : ℕ → ℝ) : Prop :=
  Tendsto T atTop atTop ∧
  ∀ q > (0 : ℚ), ∃ h : EReal, Tendsto (fun i => scaleCost v (T i) q) atTop (𝓝 h)
/-- Left-continuous cost (7.1), built independently of the predicted position. -/
def subCost (v : Traces) (T : ℕ → ℝ) (l : ℝ) : EReal :=
  if 0 < l then
    sSup {h | ∃ q > (0 : ℚ), (q : ℝ) < l ∧ Tendsto (fun i => scaleCost v (T i) q) atTop (𝓝 h)}
  else 0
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
/-- Propagate a physical profile for the last hT time units with the linear
growth alone. The last argument is physical space. -/
def lastHeat (a : Scalar) (u : Field) (T s h x : ℝ) :=
  Real.exp (T * (primitive a s - primitive a (s-h))) * heat (h*T) (u ((s-h)*T)) x

/-- Proposition 7.2. At every converging sequence of slow coordinates
the slopes are bounded and every subsequential limit lies in the stated interval. -/
theorem proposition_7_2 :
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
          y ∈ Icc (sInf K) (sSup K) := by
  sorry

/-- Lemma 7.3. The lower limit is an extended-real limit, with full
convergence required above the least speed. -/
theorem lemma_7_3 :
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
        (leastSpeed g s < c → Tendsto k atTop (𝓝 n)) := by
  sorry

/-- (7.9) uniformly on compact subsets of a sufficiently small exterior band. -/
theorem heat_approximation :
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
          |w t x - f x| + |dx w t x - deriv f x| ≤ Real.exp (-c*T i) * w t x := by
  sorry

end FrontSelection
