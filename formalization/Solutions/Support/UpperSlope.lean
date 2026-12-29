module

public import Solutions.Support.PhaseSlope

/-! # Comparison with bounded upper functions and existence of a frozen connection -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {g : Medium} {s t c d M y : ℝ} {P Q U V : Scalar}

lemma compare_from_left (hu : Continuous U) (hv : Continuous V)
    (h₀ : ∀ δ > (0:ℝ), ∀ t, ∃ x ≤ t, U x ≤ V x + δ)
    (hd : ∀ y, V y < U y → ∃ p q, HasDerivAt U p y ∧ HasDerivAt V q y ∧ p ≤ q)
    (t : ℝ) : U t ≤ V t := by
  apply le_of_forall_pos_le_add
  intro δ hδ
  obtain ⟨x,hx,hx'⟩ := h₀ δ hδ t
  refine scalar_compare hu.continuousOn (hv.add continuous_const).continuousOn hx' ?_
    (right_mem_Icc.mpr hx)
  intro y _ hy
  obtain ⟨p,q,hp,hq,hpq⟩ := hd y (lt_of_le_of_lt (le_add_of_nonneg_right hδ.le) hy)
  exact ⟨p,q,hp,hq.add_const _,hpq⟩

lemma jac_bot : Tendsto jac atBot (𝓝 0) := by
  simpa using! logistic_bot.mul (logistic_bot.const_sub 1)

lemma jac_top : Tendsto jac atTop (𝓝 0) := by
  simpa using! logistic_top.mul (logistic_top.const_sub 1)

lemma upper_flux_top (hb : ∃ M, ∀ y, Q y ∈ Ioc 0 M) :
    Tendsto (fun y => jac y * Q y) atTop (𝓝 0) := by
  obtain ⟨M,hM⟩ := hb
  apply jac_top.zero_mul_isBoundedUnder_le
  apply isBoundedUnder_of_eventually_le (a := M)
  exact Eventually.of_forall fun y => by simpa [Real.norm_eq_abs,abs_of_pos (hM y).1] using (hM y).2

lemma upper_flux_bot (hb : ∃ M, ∀ y, Q y ∈ Ioc 0 M) :
    Tendsto (fun y => jac y * Q y) atBot (𝓝 0) := by
  obtain ⟨M,hM⟩ := hb
  apply jac_bot.zero_mul_isBoundedUnder_le
  apply isBoundedUnder_of_eventually_le (a := M)
  exact Eventually.of_forall fun y => by simpa [Real.norm_eq_abs,abs_of_pos (hM y).1] using (hM y).2

lemma phase_compare (h : Frozen g s)
    (hd : ∀ y, HasDerivAt P (skew y * P y + g s (logistic y)/P y - d) y)
    (hl : Tendsto (fun y => jac y * P y) atBot (𝓝 0))
    (hq : ∀ y, 0 < Q y) (hdq : Differentiable ℝ Q)
    (hu : ∀ y, skew y * Q y + g s (logistic y)/Q y - c ≤ deriv Q y)
    (hcd : c ≤ d) (t : ℝ) : P t ≤ Q t := by
  apply le_of_mul_le_mul_left _ (jac_pos t)
  have hpc : Continuous P := continuous_iff_continuousAt.mpr fun _ => (hd _).continuousAt
  apply compare_from_left (jac_continuous.mul hpc) (jac_continuous.mul hdq.continuous)
  · intro δ hδ x
    obtain ⟨y,hy,hle⟩ := ((eventually_le_atBot x).and (hl.eventually (gt_mem_nhds hδ))).exists
    exact ⟨y,hy,le_trans hle.le (le_add_of_nonneg_left (mul_nonneg (jac_pos y).le (hq y).le))⟩
  intro y hy
  have hlt := lt_of_mul_lt_mul_left hy (jac_pos y).le
  have hg := h.pos (Ioo_subset_Ioc_self (logistic_mem y))
  have hle := div_le_div_of_nonneg_left hg.le (hq y) hlt.le
  refine ⟨_,_,(jac_deriv y).mul (hd y),(jac_deriv y).mul (hdq y).hasDerivAt,?_⟩
  have hj := (jac_pos y).le
  linarith only [mul_le_mul_of_nonneg_left (hu y) hj,mul_le_mul_of_nonneg_left hle hj,
    mul_le_mul_of_nonneg_left hcd hj]

namespace Frozen

variable (h : Frozen g s) (hc : 0 ≤ c)
include h hc

lemma moving_bot : Tendsto (fun y => jac y * movingSlope g s c y) atBot (𝓝 0) := by
  have ht : Tendsto (fun y => 1-logistic y) atBot (𝓝[unitI] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using logistic_bot.const_sub 1,
      Eventually.of_forall fun y => unit_flip (logistic_unit y)⟩
  have h' := (h.flux_cont hc 0 (left_mem_Icc.mpr zero_le_one)).tendsto.comp ht
  rw [h.flux_zero hc] at h'
  exact h'.congr' (Eventually.of_forall fun y => (h.moving_mul hc y).symm)

lemma flux_of_bound (hb : ∃ M, ∀ y, movingSlope g s c y ∈ Ioc 0 M) :
    flux g s c 1 = 0 := by
  have ht : Tendsto (fun y => 1-logistic y) atTop (𝓝[unitI] 1) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using logistic_top.const_sub 1,
      Eventually.of_forall fun y => unit_flip (logistic_unit y)⟩
  have h' := (h.flux_cont hc 1 (right_mem_Icc.mpr zero_le_one)).tendsto.comp ht
  exact tendsto_nhds_unique (h'.congr' (Eventually.of_forall fun y =>
    (h.moving_mul hc y).symm)) (upper_flux_top hb)

omit hc in
lemma upper_test (hd : Differentiable ℝ Q) (hb : ∃ M, ∀ y, Q y ∈ Ioc 0 M)
    (hu : ∀ y, skew y * Q y + g s (logistic y)/Q y - c ≤ deriv Q y) : c ∈ speeds g s := by
  let d := max c 0
  have hd' : 0 ≤ d := le_max_right _ _
  have hle := phase_compare h (h.moving_deriv hd') (h.moving_bot hd')
    (fun y => (hb.choose_spec y).1) hd hu (le_max_left c 0)
  have he := h.flux_of_bound hd' ⟨hb.choose,fun y =>
    ⟨h.moving_pos hd' y,(hle y).trans (hb.choose_spec y).2⟩⟩
  have hpos := h.speed_pos hd' he
  have heq : d = c := max_eq_left (le_of_not_gt fun hc' => by
    rw [show d = 0 from max_eq_right hc'.le] at hpos
    exact lt_irrefl _ hpos)
  exact heq ▸ h.speed_of_flux hd' he

end Frozen

end FrontSelection
