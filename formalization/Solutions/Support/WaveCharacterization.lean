module

public import Solutions.Support.WaveSign

/-! # The shooting endpoint criterion and uniqueness at a fixed speed -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {g : Medium} {s c x y : ℝ} {W V P : Scalar}

namespace Wave

variable (hw : Wave g s c W) (h : Frozen g s)
include hw h

lemma flux_eq (x : ℝ) : -deriv W x = flux g s c (1-W x) := by
  let U := fun y => -deriv W y
  let V := fun y => flux g s c (1-W y)
  have hc := (hw.speed_pos h).le
  have hU : Continuous U := hw.2.diff'.continuous.neg
  have hV : Continuous V := (h.flux_cont hc).comp_continuous
    (continuous_const.sub hw.2.diff.continuous) fun y => unit_flip (Ioo_subset_Icc_self (hw.range y))
  have hd (y : ℝ) : HasDerivAt U (reaction g s (W y) - c*U y) y := by
    convert! (hw.2.ode y).neg using 1
    unfold U
    ring
  have hd' (y : ℝ) : HasDerivAt V (reaction g s (W y)/V y*U y - c*U y) y := by
    have hv := (h.flux_deriv hc (open_flip (hw.range y))).comp y
      ((hw.2.diff y).hasDerivAt.const_sub 1)
    rw [sub_sub_cancel,sub_mul] at hv
    exact hv
  have hpos (y : ℝ) : 0 < V y := h.flux_pos hc (open_flip (hw.range y))
  have hq (y : ℝ) : 0 ≤ reaction g s (W y)/V y :=
    div_nonneg (hw.2.reaction_nonneg hw.1.antitone h y) (hpos y).le
  apply le_antisymm
  · apply compare_from_left hU hV
    · intro δ hδ t
      obtain ⟨z,hz,hle⟩ := hw.small_left t hδ
      exact ⟨z,hz,hle.trans (le_add_of_nonneg_left (hpos z).le)⟩
    intro y hy
    refine ⟨_,_,hd y,hd' y,sub_le_sub ?_ le_rfl⟩
    have hb := mul_le_mul_of_nonneg_left hy.le (hq y)
    rwa [div_mul_cancel₀ _ (hpos _).ne'] at hb
  apply compare_from_left hV hU
  · intro δ hδ t
    have ht : Tendsto (fun y => 1-W y) atBot (𝓝[unitI] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa using hw.2.2.2.1.const_sub 1,
        Eventually.of_forall fun z => unit_flip (Ioo_subset_Icc_self (hw.range z))⟩
    have hv := (h.flux_cont hc 0 (left_mem_Icc.mpr zero_le_one)).tendsto.comp ht
    rw [h.flux_zero hc] at hv
    obtain ⟨z,hz,hz'⟩ := ((eventually_le_atBot t).and (hv.eventually (gt_mem_nhds hδ))).exists
    exact ⟨z,hz,hz'.le.trans (le_add_of_nonneg_left (neg_nonneg.mpr (hw.neg h z).le))⟩
  intro y hy
  refine ⟨_,_,hd' y,hd y,sub_le_sub ?_ le_rfl⟩
  have hb := mul_le_mul_of_nonneg_left hy.le (hq y)
  rwa [div_mul_cancel₀ _ (hpos _).ne'] at hb

lemma flux_one : flux g s c 1 = 0 := by
  have hc := (hw.speed_pos h).le
  have ht : Tendsto (fun y => 1-W y) atTop (𝓝[unitI] 1) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using hw.2.2.2.2.1.const_sub 1,
      Eventually.of_forall fun z => unit_flip (Ioo_subset_Icc_self (hw.range z))⟩
  have hv := (h.flux_cont hc 1 (right_mem_Icc.mpr zero_le_one)).tendsto.comp ht
  have hn : 0 ≤ flux g s c 1 := Real.sqrt_nonneg _
  exact (hn.eq_of_not_lt (fun hp => by
    obtain ⟨a,ha⟩ := ((hv.eventually_const_lt (half_lt_self hp))).exists_forall_of_atTop
    obtain ⟨x,hx,hx'⟩ := hw.small_right a (half_pos hp)
    rw [hw.flux_eq h] at hx'
    exact (ha x hx).not_ge hx')).symm

lemma slope : SlopeODE g s c (movingSlope g s c) :=
  h.moving_ode (hw.speed_pos h).le (hw.flux_one h)

lemma height_derivative (x : ℝ) :
    HasDerivAt (height ∘ W) (movingSlope g s c (height (W x))) x := by
  convert! (height_deriv (hw.range x)).comp x (hw.2.diff x).hasDerivAt using 1
  rw [movingSlope,jac,logistic_height (hw.range x),← hw.flux_eq h,div_eq_mul_inv]
  ring

lemma coordinate (x : ℝ) : spatial (movingSlope g s c) (height (W x)) = x := by
  let f := fun z => spatial (movingSlope g s c) (height (W z)) - z
  have hd (z : ℝ) : HasDerivAt f 0 z := by
    have hp := hw.slope h
    have he := (spatial_deriv hp.cont hp.pos (height (W z))).comp z (hw.height_derivative h z)
    rw [inv_mul_cancel₀ (hp.pos _).ne'] at he
    simpa using! he.sub (hasDerivAt_id' z)
  have he := is_const_of_deriv_eq_zero (fun z => (hd z).differentiableAt)
    (fun z => (hd z).deriv) x 0
  have he₀ : height (W 0) = 0 := by rw [hw.2.2.1,← logistic_zero,height_logistic]
  simp only [f,he₀,spatial_zero,sub_zero,sub_eq_zero] at he
  exact he

lemma unique (hv : Wave g s c V) : W = V := by
  ext x
  have hp := hw.slope h
  have he : height (W x) = height (V x) :=
    (spatial_mono hp.cont hp.pos).injective ((hw.coordinate h x).trans (hv.coordinate h x).symm)
  exact height_anti.injOn (hw.range x) (hv.range x) he

end Wave

lemma Frozen.speed_iff (h : Frozen g s) :
    c ∈ speeds g s ↔ 0 ≤ c ∧ flux g s c 1 = 0 := by
  constructor
  · rintro ⟨W,hw⟩
    exact ⟨(hw.speed_pos h).le,hw.flux_one h⟩
  exact fun hc => h.speed_of_flux hc.1 hc.2

end FrontSelection
