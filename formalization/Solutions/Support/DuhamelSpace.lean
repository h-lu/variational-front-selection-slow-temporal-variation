module

public import Solutions.Support.Duhamel

/-! # Spatial differentiation and transfer to a regular source -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {a b M N t : ℝ} {w : Field} {v : Scalar}

lemma potential_dx (hw : StripData a b M w) (ht : t ∈ Ioc a b) (x : ℝ) :
    HasDerivAt (potential kernel a w t) (potential (dx kernel) a w t x) x := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioo a t))
    (F := fun z r => convolve kernel (t-r) (w r) z)
    (F' := fun z r => convolve (dx kernel) (t-r) (w r) z) univ_mem
    (Eventually.of_forall fun z => (gaussian_bound.time_int constant_lag hw ht z).aestronglyMeasurable)
    (gaussian_bound.time_int constant_lag hw ht x)
    (dx_gaussian.time_int gradNorm_int hw ht x).aestronglyMeasurable ?_
    ((interval_lag_int gradNorm_int ht.1.le).mul_const M) ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr z _
    rw [Real.norm_eq_abs]
    exact dx_gaussian.estimate (hw.data (open_time ht hr)) (sub_pos.mpr hr.2) z
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr z _
  exact (hw.data (open_time ht hr)).heat_dx (sub_pos.mpr hr.2) z

lemma BoundedData.heat_dx_shift (hv : BoundedData M v) (hd : Differentiable ℝ v)
    (hc : Continuous (deriv v)) (hb : ∀ x, |deriv v x| ≤ N)
    (ht : 0 < t) (x : ℝ) :
    convolve (dx kernel) t v x = heat t (deriv v) x := by
  have hi (z : ℝ) : Integrable (fun y => kernel t y * v (z-y)) :=
    BoundedData.product ⟨(hd.continuous.comp (continuous_const.sub continuous_id)).aemeasurable,
      fun _ => hv.bound _⟩ (kernel_int ht)
  have hi' : Integrable (fun y => kernel t y * deriv v (x-y)) :=
    BoundedData.product ⟨(hc.comp (continuous_const.sub continuous_id)).aemeasurable,
      fun _ => hb _⟩ (kernel_int ht)
  have he := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun z y => kernel t y * v (z-y)) (F' := fun z y => kernel t y * deriv v (z-y))
    (x₀ := x) univ_mem (Eventually.of_forall fun z => (hi z).aestronglyMeasurable)
    (hi x) hi'.aestronglyMeasurable (Eventually.of_forall fun y z _ => by
      rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (kernel_nonneg _ _)]
      exact mul_le_mul_of_nonneg_left (hb _) (kernel_nonneg _ _))
    ((kernel_int ht).mul_const N) (Eventually.of_forall fun y z _ => by
      simpa [Function.comp_def] using ((hd (z-y)).hasDerivAt.comp z
        ((hasDerivAt_id' z).sub_const y)).const_mul (kernel t y))).2
  simp_rw [← heat_reflect] at he
  exact (hv.heat_dx ht x).unique he

lemma potential_dx_shift (hw : StripData a b M w)
    (hd : ∀ r ∈ Ioc a b, Differentiable ℝ (w r))
    (hb : StripData a b N (dx w)) (ht : t ∈ Ioc a b) (x : ℝ) :
    potential (dx kernel) a w t x = potential kernel a (dx w) t x := by
  apply setIntegral_congr_fun measurableSet_Ioo
  intro r hr
  have hr' := open_time ht hr
  exact (hw.data hr').heat_dx_shift (hd _ hr') (hb.cont.slice hr') (hb.bound _ hr')
    (sub_pos.mpr hr.2) x

lemma BoundedData.heat_initial (hv : BoundedData M v) (hc : Continuous v) (x : ℝ) :
    Tendsto (fun t => heat t v x) (𝓝[>] 0) (𝓝 (v x)) := by
  simp_rw [heat_reflect]
  simpa only [Function.comp_apply,sub_zero] using
    kernel_initial (v := fun y => v (x-y)) (hc.comp (continuous_const.sub continuous_id))
      (fun _ => hv.bound _)

end FrontSelection
