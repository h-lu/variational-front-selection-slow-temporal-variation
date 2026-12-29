module

public import Solutions.Support.HeatPath
public import Mathlib.Analysis.Calculus.FDeriv.Extend

/-! # The generator at time zero and the moving-source limit -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {a b M N D t x : ℝ} {v : Scalar} {w : Field}

lemma lag_tendsto (t : ℝ) : Tendsto (fun r => r-t) (𝓝[>] t) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,eventually_mem_nhdsWithin.mono fun _ h => sub_pos.mpr h⟩
  simpa using (show Tendsto (fun r => r) (𝓝[>] t) (𝓝 t) from
    continuousWithinAt_id).sub_const t

lemma BoundedData.heat_time_shift (hv : BoundedData M v)
    (hd : Differentiable ℝ v) (hd' : Differentiable ℝ (deriv v))
    (hc : Continuous (deriv (deriv v))) (hb : BoundedData N (deriv v))
    (hb' : BoundedData D (deriv (deriv v))) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s => heat s v x) (heat t (deriv (deriv v)) x) t := by
  have he := hv.heat_dxx ht x
  rw [show convolve (dx kernel) t v = heat t (deriv v) from
    funext (hv.heat_dx_shift hd hd'.continuous hb.bound ht)] at he
  rw [← hb.heat_dx_shift hd' hc hb'.bound ht,← he.unique (hb.heat_dx ht x)]
  exact hv.heat_time ht x

lemma BoundedData.generator (hv : BoundedData M v)
    (hd : Differentiable ℝ v) (hd' : Differentiable ℝ (deriv v))
    (hc : Continuous (deriv (deriv v))) (hb : BoundedData N (deriv v))
    (hb' : BoundedData D (deriv (deriv v))) (t x : ℝ) :
    Tendsto (fun r => (heat (r-t) v x - v x) / (r-t)) (𝓝[>] t)
      (𝓝 (deriv (deriv v) x)) := by
  let f := fun r => if r = t then v x else heat (r-t) v x
  have he : f t = v x := by simp [f]
  have hd₁ (r : ℝ) (hr : t < r) : HasDerivAt f (heat (r-t) (deriv (deriv v)) x) r := by
    have h := (hv.heat_time_shift hd hd' hc hb hb' (sub_pos.mpr hr) x).comp r
      ((hasDerivAt_id' r).sub_const t)
    rw [mul_one] at h
    exact h.congr_of_eventuallyEq ((eventually_gt_nhds hr).mono fun _ h' => ite_eq_right h'.ne')
  have hf : ContinuousWithinAt f (Ioi t) t := by
    change Tendsto _ _ (𝓝 (f t))
    rw [he]
    exact ((hv.heat_initial hd.continuous x).comp (lag_tendsto t)).congr'
      (eventually_mem_nhdsWithin.mono fun _ hr => (ite_eq_right (ne_of_gt hr)).symm)
  have h := hasDerivWithinAt_Ici_of_tendsto_deriv
    (fun r hr => (hd₁ r hr).differentiableAt.differentiableWithinAt)
    hf self_mem_nhdsWithin (((hb'.heat_initial hc x).comp (lag_tendsto t)).congr'
      (eventually_mem_nhdsWithin.mono fun r hr => (hd₁ r hr).deriv.symm))
  apply ((hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl _)).mp h.Ioi_of_Ici).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [slope_def_field,he,show f r = _ from ite_eq_right (ne_of_gt hr)]

lemma StripData.heat_initial {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {f h : α → ℝ} (hw : StripData a b M w) (ht : t ∈ Ioc a b) (x : ℝ)
    (hf : Tendsto f l (𝓝[>] 0)) (hh : Tendsto h l (𝓝 t)) (he : ∀ᶠ i in l, h i ∈ Ioc a b) :
    Tendsto (fun i => heat (f i) (w (h i)) x) l (𝓝 (w t x)) := by
  obtain ⟨hf₀,hf₁⟩ := tendsto_nhdsWithin_iff.mp hf
  let F := fun i y => kernel 1 y * w (h i) (x-Real.sqrt (f i)*y)
  let G := fun y => kernel 1 y * w t x
  have h₁ : Tendsto (fun i => ∫ y, F i y) l (𝓝 (∫ y, G y)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y => kernel 1 y*M)
      ?_ ?_ ((kernel_int one_pos).mul_const M) (Eventually.of_forall fun y => ?_)
    · filter_upwards [he] with i hi
      exact ((kernel_cont _).mul ((hw.cont.slice hi).comp
        (continuous_const.sub (continuous_const.mul continuous_id)))).aestronglyMeasurable
    · filter_upwards [he] with i hi
      exact Eventually.of_forall fun y => by
        dsimp only [F]
        rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (kernel_nonneg _ _)]
        exact mul_le_mul_of_nonneg_left (hw.bound _ hi _) (kernel_nonneg _ _)
    have hy : Tendsto (fun i => x-Real.sqrt (f i)*y) l (𝓝 x) := by
      simpa using (hf₀.sqrt.mul_const y).const_sub x
    exact tendsto_const_nhds.mul (hw.cont.tendsto ht hh hy he)
  unfold G at h₁
  rw [integral_mul_const,kernel_mass one_pos,one_mul] at h₁
  refine h₁.congr' (hf₁.mono fun i hi => ?_)
  dsimp only
  rw [heat_reflect]
  exact (kernel_change hi (fun y => w (h i) (x-y))).symm

lemma StripData.potential_slope (hw : StripData a b M w) (ht : t ∈ Ioo a b) (x : ℝ) :
    Tendsto (fun r => potential kernel t w r x / (r-t)) (𝓝[>] t) (𝓝 (w t x)) := by
  let F := fun r s => heat (r-((r-t)*s+t)) (w ((r-t)*s+t)) x
  have h₀ : ∀ᶠ r in 𝓝[>] t, r ∈ Ioc t b := by
    rw [← nhdsWithin_Ioc_eq_nhdsGT ht.2]; exact eventually_mem_nhdsWithin
  have hi (r : ℝ) (hr : r ∈ Ioc t b) (s : ℝ) (hs : s ∈ Ioo 0 1) :
      (r-t)*s+t ∈ Ioo t r := by
    constructor <;> nlinarith [hr.1,hs.1,hs.2]
  have hh (r : ℝ) (hr : r ∈ Ioc t b) (s : ℝ) (hs : s ∈ Ioo 0 1) :
      (r-t)*s+t ∈ Ioc a b :=
    Ioc_subset_Ioc_left ht.1.le (open_time hr (hi r hr s hs))
  have h₁ : Tendsto (fun r => ∫ s in Ioo 0 1, F r s) (𝓝[>] t)
      (𝓝 (∫ _s in Ioo (0:ℝ) 1, w t x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => M)
      ?_ ?_ (integrableOn_const (by simp)) ?_
    · filter_upwards [h₀] with r hr
      exact ((gaussian_bound.time_cont (hw.mono ht.1.le) hr x).comp
        (continuousOn_const.mul continuousOn_id |>.add continuousOn_const)
        (hi r hr)).aestronglyMeasurable measurableSet_Ioo
    · filter_upwards [h₀] with r hr
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [Real.norm_eq_abs]
      exact (hw.data (hh _ hr _ hs)).abs_heat (sub_pos.mpr (hi _ hr _ hs).2) x
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hl : Tendsto (fun r => r) (𝓝[>] t) (𝓝 t) := continuousWithinAt_id
    have he : Tendsto (fun r => (r-t)*s+t) (𝓝[>] t) (𝓝 t) := by
      simpa using ((hl.sub_const t).mul_const s).add_const t
    exact hw.heat_initial (Ioo_subset_Ioc_self ht) x (tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using hl.sub he,h₀.mono fun _ hr => sub_pos.mpr (hi _ hr _ hs).2⟩)
      he (h₀.mono fun _ hr => hh _ hr _ hs)
  simp [Real.volume_real_Ioo] at h₁
  apply h₁.congr'
  filter_upwards [h₀] with r hr
  rw [open_integral zero_le_one,potential,open_integral hr.1.le]
  have he := intervalIntegral.integral_comp_mul_add (a := 0) (b := 1)
    (fun s => heat (r-s) (w s) x) (sub_pos.mpr hr.1).ne' t
  simpa only [mul_zero,zero_add,mul_one,sub_add_cancel,smul_eq_mul,div_eq_inv_mul] using! he

end FrontSelection
