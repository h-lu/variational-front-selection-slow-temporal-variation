module

public import Solutions.Support.WaveRoots

/-! # The larger terminal root is selected exactly at the least speed -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {P : Scalar} {s c d x y b : ℝ} {g : Medium}

lemma logistic_top_within : Tendsto logistic atTop (𝓝[unitI] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨logistic_top,Eventually.of_forall logistic_unit⟩

lemma logistic_bot_within : Tendsto logistic atBot (𝓝[unitI] 1) :=
  tendsto_nhdsWithin_iff.mpr ⟨logistic_bot,Eventually.of_forall logistic_unit⟩

lemma skew_top : Tendsto skew atTop (𝓝 1) := by
  simpa using! (logistic_top.const_mul 2).const_sub 1

lemma skew_bot : Tendsto skew atBot (𝓝 (-1)) := by
  simpa [show (1:ℝ) - 2 = -1 by norm_num] using! (logistic_bot.const_mul 2).const_sub 1

namespace Frozen

variable (h : Frozen g s)
include h

lemma speed_of_tail (hc : 0 ≤ c) (hb : ∀ᶠ y in atTop, movingSlope g s c y ≤ b) :
    c ∈ speeds g s := by
  have ht : Tendsto (fun y => 1-logistic y) atTop (𝓝[unitI] 1) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using logistic_top.const_sub 1,
      Eventually.of_forall fun y => unit_flip (logistic_unit y)⟩
  have h' := (h.flux_cont hc 1 (right_mem_Icc.mpr zero_le_one)).tendsto.comp ht
  apply h.speed_of_flux hc
  apply le_antisymm _ (Real.sqrt_nonneg _)
  have he : Tendsto (fun y => jac y * b) atTop (𝓝 0) := by simpa using jac_top.mul_const b
  apply le_of_tendsto_of_tendsto h' he
  filter_upwards [hb] with z hz
  exact (h.moving_mul hc z).symm.trans_le (mul_le_mul_of_nonneg_left hz (jac_pos z).le)

lemma below_barrier (hc : 0 ≤ c) (hy : movingSlope g s c y ≤ b)
    (hgap : ∀ z ≥ y, skew z * b + g s (logistic z)/b < c) :
    c ∈ speeds g s := by
  apply h.speed_of_tail hc (b := b)
  filter_upwards [eventually_ge_atTop y] with z hz
  apply barrier_down (continuous_iff_continuousAt.mpr fun t => (h.moving_deriv hc t).continuousAt)
    hy _ hz
  intro t ht he
  have h' := h.moving_deriv hc t
  rw [he] at h'
  exact ⟨_,sub_neg.mpr (hgap _ ht),h'⟩

lemma least_barrier (hd : d < leastSpeed g s)
    (hgap : ∀ z ≥ y, skew z * b + g s (logistic z)/b ≤ d) : b ≤ leastSlope g s y := by
  rw [leastSlope,h.frozen_eq le_rfl]
  by_contra! hlt
  have hc := h.least_pos
  have ht : Tendsto (fun c => movingSlope g s c y) (𝓝[<] (leastSpeed g s))
      (𝓝 (movingSlope g s (leastSpeed g s) y)) := by
    apply Tendsto.div_const
    exact (h.flux_speed_cont (unit_flip (logistic_unit y)) _ hc.le).continuousAt
      (Ici_mem_nhds hc) |>.tendsto.mono_left nhdsWithin_le_nhds
  have hnear : ∀ᶠ c in 𝓝[<] (leastSpeed g s), c ∈ Ioo (max d 0) (leastSpeed g s) :=
    Ioo_mem_nhdsLT (max_lt hd hc)
  obtain ⟨c,hc'',hlt'⟩ := (hnear.and (ht.eventually (gt_mem_nhds hlt))).exists
  have hc0 := max_lt_iff.mp hc''.1
  exact hc''.2.not_ge (h.least.2 (h.below_barrier hc0.2.le hlt'.le
    (fun z hz => (hgap _ hz).trans_lt hc0.1)))

lemma star_top : Tendsto (leastSlope g s) atTop (𝓝 (betaStar g s)) := by
  obtain ⟨r,hr,ht,he⟩ := (h.star.ends h).2
  let c := leastSpeed g s
  have hle : c ≤ 2*r := by
    by_contra! hlt
    let b := c/2
    have hp : 0 < b := half_pos h.least_pos
    have hb : r < b := by unfold b; linarith only [hlt]
    have hgap : b + growth g s/b < c := by
      rw [add_comm,← lt_sub_iff_add_lt,div_lt_iff₀ hp]
      change r^2 - c*r + growth g s = 0 at he
      unfold b at *
      nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr hb.ne),he]
    have hlim : Tendsto (fun z => skew z*b + g s (logistic z)/b) atTop (𝓝 (b+growth g s/b)) := by
      simpa [growth] using! (skew_top.mul_const b).add
        (((h.cont 0 (left_mem_Icc.mpr zero_le_one)).tendsto.comp logistic_top_within).div_const b)
    obtain ⟨d,h₁,h₂⟩ := exists_between hgap
    obtain ⟨a,ha⟩ := (hlim.eventually (gt_mem_nhds h₁)).exists_forall_of_atTop
    obtain ⟨z,hz,hz'⟩ := ((eventually_ge_atTop a).and (ht.eventually (gt_mem_nhds hb))).exists
    exact hz'.not_ge (h.least_barrier h₂ (fun v hv => (ha v (hz.trans hv)).le))
  rwa [betaStar,nuPlus_of_eq he hle]

lemma faster_top (hc : leastSpeed g s < c) :
    Tendsto (frozenSlope g s c) atTop (𝓝 (nuMinus (growth g) s c)) := by
  obtain ⟨r,hr,ht,he⟩ := ((h.slope hc.le).ends h).2
  have hle : r ≤ betaStar g s :=
    le_of_tendsto_of_tendsto ht h.star_top (Eventually.of_forall fun y =>
      (h.decreasing le_rfl hc y).le)
  have hle' : 2*r ≤ c := by
    by_contra! hgt
    have hlt := nuPlus_strict (a := growth g) (s := s) h.least_pos.le hc
    rw [nuPlus_of_eq he hgt.le] at hlt
    exact hlt.not_ge hle
  rwa [nuMinus_of_eq he hle']

lemma right_limit (hc : leastSpeed g s ≤ c) :
    Tendsto (frozenSlope g s c) atTop (𝓝 (rightRoot g s c)) := by
  rcases hc.eq_or_lt with he|he
  · rw [← he,rightRoot,ite_eq_left rfl]
    exact h.star_top
  rw [rightRoot,ite_eq_right he.ne']
  exact h.faster_top he

end Frozen

end FrontSelection
