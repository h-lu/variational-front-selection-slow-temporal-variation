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

/-! # Lemma 5.1, (5.2)–(5.3), §5.2 after (5.3)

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
/-- Nonnegative Lebesgue mass, including on unbounded sets. -/
def mass (v : Scalar) (I : Set ℝ) : ℝ≥0∞ :=
  ∫⁻ x in I, ENNReal.ofReal (v x)
/-- (2.4). Supremum over every unit interval whose left endpoint is at least x. -/
def unitMass (v : Scalar) (x : ℝ) : ℝ≥0∞ :=
  ⨆ w : ℝ, ⨆ _ : x ≤ w, mass v (Icc w (w + 1))
/-- (2.7), including the sign and the full intermediate-time test.
The squared equality and λ ≥ 0 specify the nonnegative square root. -/
def Chord (a : Scalar) (r b h lam : ℝ) : Prop :=
  r < b ∧ 0 ≤ lam ∧ 0 ≤ primitive a b - primitive a r - h ∧
  lam^2 * (b-r) = primitive a b - primitive a r - h ∧
  ∀ v ∈ Ioo r b, primitive a v - primitive a r - h ≤ lam^2 * (v-r)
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
/-- (5.2) in laboratory coordinates, extended by zero. -/
def sineTrial (a : Scalar) (T r h lam v R δ x₀ t x : ℝ) : ℝ :=
  let z := x - x₀ - v*(t-r*T)
  if z ∈ Ioo 0 R then
    δ * Real.exp (-v*z/2) * Real.sin (Real.pi*z/R) *
    Real.exp (T * (primitive a (t/T) - primitive a r - h - lam^2*(t/T-r)))
  else 0

/-- Lemma 5.1 and (5.1), uniform over times, centers, scales and data. -/
theorem lemma_5_1 :
  ∀ (S : ℝ) (g : Medium), Admissible S g → ConeFilling S g ∧
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ T > (0 : ℝ), 1 ≤ S*T →
      ∀ (v : Scalar) (u : Field), Trace v → Solves S T g v u →
        ∀ x : ℝ, ∀ d ≥ (1 : ℝ),
          unitMass v x ≠ ⊤ ∧ c * (unitMass v x).toReal ≤ farValue u 1 x ∧
          farValue u 1 x ≤ C * ((unitMass v (x-d)).toReal + Real.exp (-(d^2)/8)) := by
  sorry

/-- (5.2)–(5.3). Interior residual, zero extension and signs of the two
spatial derivative jumps. R is chosen before the small positive amplitude. -/
theorem sine_estimate :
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
                d - dxx w t x - reaction g (t/T) (w t x) ≤ e * w t x := by
  sorry

/-- Propagation by a positive-speed linear subsolution from either a fixed
seed or a unit interval with a strict initial cost advantage. -/
theorem linear_seed :
  ∀ (S : ℝ) (g : Medium), Admissible S g →
    ∀ r ∈ Icc 0 S, ∀ b ∈ Ioc r S, ∀ h ≥ (0 : ℝ), ∀ lam,
      Chord (growth g) r b h lam → ∀ v ∈ Ioo 0 (2*lam),
      ∀ R > (0 : ℝ), ∀ m > (0 : ℝ), ∀ h' : ℝ,
        ∃ R' > (0 : ℝ), ∃ m' > (0 : ℝ), ∀ᶠ T : ℝ in atTop,
          ∀ (w : Scalar) (u : Field), Trace w → Solves S T g w u → ∀ x₀ : ℝ,
            ((h = 0 ∧ Seed u (r*T) x₀ R m) ∨
              (r = 0 ∧ h' < h ∧ Real.exp (-T*h') ≤ ∫ x in x₀..(x₀+1), w x)) →
            Seed u (b*T) (x₀+v*T*(b-r)) R' m' := by
  sorry

end FrontSelection
