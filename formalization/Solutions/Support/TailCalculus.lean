module

public import Solutions.Support.RapidBranch

/-! # Derivative bounds and asymptotics for the inverse height coordinate -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

namespace Tail

variable {f v : Scalar} {k d : ℝ}

lemma affine_lower (hd : ∀ y, HasDerivAt f (v y) y) (hv : ∀ᶠ y in atTop, k < v y) :
    ∃ A, ∀ᶠ y in atTop, k*y + A ≤ f y := by
  obtain ⟨z,hz⟩ := eventually_atTop.mp hv
  refine ⟨f z-k*z,?_⟩
  filter_upwards [eventually_gt_atTop z] with y hy
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f v hy hc.continuousOn (fun t _ => hd t)
  have h := hz t ht.1.le
  rw [he,lt_div_iff₀ (sub_pos.mpr hy)] at h
  linarith only [h]

lemma ratio_lower (hd : ∀ y, HasDerivAt f (v y) y) (hv : Tendsto v atTop (𝓝 k)) (hdk : d < k) :
    ∀ᶠ y in atTop, d < f y / y := by
  obtain ⟨r,h₁,h₂⟩ := exists_between hdk
  obtain ⟨A,hA⟩ := affine_lower hd (hv.eventually (lt_mem_nhds h₂))
  have ht := ((tendsto_const_nhds (x := A)).div_atTop (tendsto_id (α := ℝ))).const_add r
  rw [add_zero] at ht
  filter_upwards [hA,ht.eventually (lt_mem_nhds h₁),eventually_gt_atTop (0:ℝ)] with y hy hr hp
  rw [lt_div_iff₀ hp]
  have h : d < r + A/y := hr
  rw [add_comm,← sub_lt_iff_lt_add,lt_div_iff₀ hp] at h
  linarith only [hy,h]

lemma ratio (hd : ∀ y, HasDerivAt f (v y) y) (hv : Tendsto v atTop (𝓝 k)) :
    Tendsto (fun y => f y / y) atTop (𝓝 k) := by
  refine tendsto_order.mpr ⟨fun _ => ratio_lower hd hv,?_⟩
  intro r hr
  filter_upwards [ratio_lower (fun y => (hd y).neg) hv.neg (neg_lt_neg hr)] with y hy
  rwa [Pi.neg_apply,neg_div,neg_lt_neg_iff] at hy

/-- A weight with half the decay exponent of the logistic coordinate. -/
def wt (y : ℝ) := Real.exp (y/2)

lemma wt_pos (y : ℝ) : 0 < wt y := Real.exp_pos _

lemma wt_inv : Tendsto (fun y => (wt y)⁻¹) atTop (𝓝 0) := by
  simp only [wt,← Real.exp_neg]
  exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 2)))

lemma logistic_wt (y : ℝ) : logistic y * wt y ≤ (wt y)⁻¹ := by
  refine (mul_le_mul_of_nonneg_right (logi_bound y) (wt_pos y).le).trans_eq ?_
  rw [wt,← Real.exp_add,← Real.exp_neg,show -y+y/2 = -(y/2) by ring]

lemma logistic_half : Tendsto (fun y => logistic y*wt y) atTop (𝓝 0) :=
  squeeze_zero (fun y => (mul_pos (logistic_pos y) (wt_pos y)).le) logistic_wt wt_inv


lemma half_error (h : ∀ y, |f y| ≤ k*logistic y) :
    Tendsto (fun y => f y*wt y) atTop (𝓝 0) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have ht := logistic_half.const_mul k
  rw [mul_zero] at ht
  refine squeeze_zero (fun _ => dist_nonneg) ?_ ht
  intro y
  rw [Real.dist_eq,sub_zero,abs_mul,abs_of_pos (wt_pos y),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h y) (wt_pos y).le

lemma limit_of_deriv (hd : ∀ y, HasDerivAt f (v y) y)
    (hv : Tendsto (fun y => v y*wt y) atTop (𝓝 0)) :
    ∃ K, Tendsto f atTop (𝓝 K) := by
  have he : v = deriv f := funext fun y => (hd y).deriv.symm
  obtain ⟨z,hz⟩ := eventually_atTop.mp (hv.abs.eventually (gt_mem_nhds
    (by norm_num : |(0:ℝ)| < 1)))
  refine ⟨_,tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi (a := z)
    (fun y _ => hd y) ?_⟩
  apply (integrableOn_exp_mul_Ioi (by norm_num : -(1:ℝ)/2 < 0) z).mono'
    (he.symm ▸ (measurable_deriv f).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hh := (hz y hy.le).le
  rw [abs_mul,abs_of_pos (wt_pos y),← le_div_iff₀ (wt_pos y),one_div,wt,← Real.exp_neg] at hh
  rwa [Real.norm_eq_abs,show -1/2*y = -(y/2) by ring]

end Tail

end FrontSelection
