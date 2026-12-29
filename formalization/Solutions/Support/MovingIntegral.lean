module

public import Solutions.Support.Duhamel

/-! # Convergence with moving integrable majorants -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
  {F G : ι → Scalar} {f g : Scalar} {μ : Measure ℝ}

private lemma clipped_integral
    (hi : ∀ᶠ i in l, Integrable (F i) μ ∧ ∀ᵐ x ∂μ, 0 ≤ F i x)
    (hf : Integrable f μ) (hp : ∀ᵐ x ∂μ, 0 ≤ f x)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun i => F i x) l (𝓝 (f x))) :
    Tendsto (fun i => ∫ x, min (F i x) (f x) ∂μ) l (𝓝 (∫ x, f x ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence f
    (hi.mono fun i h => (h.1.inf hf).aestronglyMeasurable) ?_ hf ?_
  · filter_upwards [hi] with i h
    filter_upwards [h.2,hp] with x hx hy
    rw [Real.norm_eq_abs,abs_of_nonneg (le_min hx hy)]
    exact min_le_right _ _
  filter_upwards [ht] with x hx
  simpa using hx.min (tendsto_const_nhds (x := f x))

lemma moving_integral
    (hi : ∀ᶠ i in l, Integrable (F i) μ ∧ Integrable (G i) μ ∧ ∀ᵐ x ∂μ, |F i x| ≤ G i x)
    (hf : Integrable f μ) (hg : Integrable g μ) (hp : ∀ᵐ x ∂μ, |f x| ≤ g x)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun i => F i x) l (𝓝 (f x)))
    (hu : ∀ᵐ x ∂μ, Tendsto (fun i => G i x) l (𝓝 (g x)))
    (hc : Tendsto (fun i => ∫ x, G i x ∂μ) l (𝓝 (∫ x, g x ∂μ))) :
    Tendsto (fun i => ∫ x, F i x ∂μ) l (𝓝 (∫ x, f x ∂μ)) := by
  have h₁ := clipped_integral (F := fun i x => G i x + F i x)
    (hi.mono fun i h => ⟨h.2.1.add h.1,h.2.2.mono fun x hx =>
      neg_le_iff_add_nonneg.mp (neg_le_abs _ |>.trans hx)⟩)
    (hg.add hf) (hp.mono fun x hx => neg_le_iff_add_nonneg.mp ((neg_le_abs _).trans hx))
    ((hu.and ht).mono fun _ h => h.1.add h.2)
  have h₂ := clipped_integral (F := fun i x => G i x - F i x)
    (hi.mono fun i h => ⟨h.2.1.sub h.1,h.2.2.mono fun x hx =>
      sub_nonneg.mpr ((le_abs_self _).trans hx)⟩)
    (hg.sub hf) (hp.mono fun x hx => sub_nonneg.mpr ((le_abs_self _).trans hx))
    ((hu.and ht).mono fun _ h => h.1.sub h.2)
  simp only [Pi.add_apply, Pi.sub_apply] at h₁ h₂
  rw [integral_add hg hf] at h₁
  rw [integral_sub hg hf] at h₂
  have ha := h₁.sub hc
  have hb := hc.sub h₂
  rw [add_sub_cancel_left] at ha
  rw [sub_sub_cancel] at hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ha hb ?_ ?_
  · filter_upwards [hi] with i h
    rw [sub_le_iff_le_add',← integral_add h.2.1 h.1]
    exact integral_mono ((h.2.1.add h.1).inf (hg.add hf)) (h.2.1.add h.1) (fun _ => min_le_left _ _)
  filter_upwards [hi] with i h
  rw [le_sub_comm,← integral_sub h.2.1 h.1]
  exact integral_mono ((h.2.1.sub h.1).inf (hg.sub hf)) (h.2.1.sub h.1) (fun _ => min_le_left _ _)

end FrontSelection
