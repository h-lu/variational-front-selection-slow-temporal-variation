/- SPDX-License-Identifier: Apache-2.0
Mathematics adapted from Haibo Lu, A variational law for front selection under
slow temporal variation, 27 December 2026, 37-page edition (CC BY 4.0). -/
module

public import Statement
public import Solutions.Support.LinearStart
public import Solutions.Support.ExpandingSeed
public import Solutions.Support.UnitSmoothing

/-! # Cone filling, unit-interval smoothing, and linear propagation
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

/-- Lemma 5.1 and (5.1), uniform over times, centers, scales and data. -/
theorem lemma_5_1 :
  ∀ (S : ℝ) (g : Medium), Admissible S g → ConeFilling S g ∧
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ T > (0 : ℝ), 1 ≤ S*T →
      ∀ (v : Scalar) (u : Field), Trace v → Solves S T g v u →
        ∀ x : ℝ, ∀ d ≥ (1 : ℝ),
          unitMass v x ≠ ⊤ ∧ c * (unitMass v x).toReal ≤ farValue u 1 x ∧
          farValue u 1 x ≤ C * ((unitMass v (x-d)).toReal + Real.exp (-(d^2)/8)) := by
  intro S g hg
  obtain ⟨L,hF⟩ := hg.extension
  have hp := zero_lt_two.trans_le heatCover_lower
  refine ⟨hg.cone_filling,kernel 1 1,kernel_pos zero_lt_one _,Real.exp L * heatCover,
    by positivity,fun T hT ht v u hv hu x d hd => ?_⟩
  have p := hu.regular hg hT hv
  exact ⟨hv.unitMass_ne_top x,p.unit_lower ht x,p.unit_upper hF ht x (zero_le_one.trans hd)⟩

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
  exact sine_estimate_proof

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
  exact linear_seed_proof

end FrontSelection
