/- SPDX-License-Identifier: Apache-2.0
Mathematics adapted from Haibo Lu, A variational law for front selection under
slow temporal variation, 27 December 2026, 37-page edition (CC BY 4.0). -/
module

public import Statement
public import Solutions.Support.CoreResidual

/-! # A finite family of strict upper profiles
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

/-- (5.11)–(5.12). The residual is required on the nonconstant part of
the core, almost everywhere in slow time because F is Lipschitz. -/
theorem finite_profile :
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
                      d - dxx Ψ s z - deriv F s * dx Ψ s z - reaction g s (Ψ s z) := by
  intro S g H hg hH η hη κ hκ F
  obtain ⟨P,hp,Y,h⟩ := hg.blended hη.1 hκ.1
  refine ⟨P,blendProfile P,hp.interpolated h,?_⟩
  filter_upwards [hp.core_test hg hη.1 h,self_mem_nhdsWithin] with γ he hγ
  obtain ⟨c,hc,hc'⟩ := he
  refine ⟨c,hc,?_⟩
  filter_upwards [hp.left hγ] with B hb
  refine ⟨fun s _ z => hb s z,Eventually.of_forall fun R => ?_⟩
  filter_upwards [hc' B R] with T hT
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self
    (shifted_deriv hg.geometry hH η),ae_restrict_mem measurableSet_Ioc] with s hd hs
  refine ⟨hd.1,fun z hz ha => ?_⟩
  obtain ⟨h₁,d,h₂,h₃⟩ := hT s (Ioc_subset_Icc_self hs) z hz ha
  exact ⟨h₁,d,h₂,h₃ _ hd.2⟩

end FrontSelection
