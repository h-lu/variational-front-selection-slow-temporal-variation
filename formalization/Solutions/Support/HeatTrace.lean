module

public import Solutions.Support.KernelBounds
public import Solutions.Support.HeatSemigroup
public import Mathlib.MeasureTheory.Covering.OneDim

/-! # Initial convergence at Lebesgue points -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {v : Scalar} {t R M : ℝ}

lemma BoundedData.local_int (h : BoundedData M v) : LocallyIntegrable v volume :=
  locallyIntegrable_iff.mpr fun _ hk =>
    IntegrableOn.of_bound hk.measure_lt_top h.meas.restrict.aestronglyMeasurable M
      (Eventually.of_forall h.norm)

lemma kernel_tail (ht : 0 < t) {x : ℝ} (h : R ≤ |x|) (hR : 0 ≤ R) :
    kernel t x ≤ 2*Real.exp (-(R^2)/(8*t)) * kernel (2*t) x := by
  have he : R^2/(8*t) ≤ x^2/(8*t) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    simpa using pow_le_pow_left₀ hR h 2
  rw [neg_div,Real.exp_neg,← div_eq_mul_inv,div_mul_eq_mul_div,le_div_iff₀ (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he)
    (kernel_nonneg _ _)).trans (kernel_double ht x)

lemma unit_dist {y z : ℝ} (hy : y ∈ unitI) (hz : z ∈ unitI) : |y-z| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [hy.1,hy.2,hz.1,hz.2]

lemma Trace.heat_error (hv : Trace v) (ht : 0 < t) (hR : 0 < R) (x : ℝ) :
    |heat t v x - v x| ≤ 2*R/Real.sqrt (4*Real.pi) *
      (⨍ y in Metric.closedBall x (R*Real.sqrt t), ‖v y - v x‖) +
        2*Real.exp (-(R^2)/8) := by
  let A := Metric.closedBall x (R*Real.sqrt t)
  let f := fun y => ‖v y - v x‖
  have hm : MeasurableSet A := measurableSet_closedBall
  have hv' := hv.bdd.sub (const_data (v x))
  have hi : IntegrableOn f A := (hv'.local_int.integrableOn_isCompact
    (isCompact_closedBall x (R*Real.sqrt t))).norm
  have h₁ := (hi.integrable_indicator hm).const_mul (1 / Real.sqrt (4*Real.pi*t))
  have h₂ := ((kernel_int (by positivity : 0 < 2*t)).comp_sub_left x).const_mul
    (2*Real.exp (-(R^2)/8))
  have he : heat t v x - v x = heat t (fun y => v y - v x) x := by
    rw [hv.bdd.heat_sub (const_data (v x)) ht,heat_const ht]
  rw [he,heat,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono (hv'.heat_int ht x).norm (h₁.add h₂) (fun y => ?_)).trans_eq ?_)
  · rw [heatTerm,norm_mul,Real.norm_eq_abs,abs_of_nonneg (kernel_nonneg _ _),Pi.add_apply]
    have hk := kernel_nonneg (2*t) (x-y)
    by_cases h : y ∈ A
    · rw [indicator_of_mem h]
      apply le_add_of_le_of_nonneg _ (by positivity)
      exact mul_le_mul_of_nonneg_right (kernel_upper ht _) (norm_nonneg _)
    rw [indicator_of_notMem h,mul_zero,zero_add]
    apply le_trans (mul_le_of_le_one_right (kernel_nonneg _ _) (by
      rw [Real.norm_eq_abs]; exact unit_dist (hv.2 _) (hv.2 _)))
    have h' : R*Real.sqrt t ≤ |x-y| := by
      rw [← Real.dist_eq,dist_comm]
      exact (lt_of_not_ge h).le
    have hq := kernel_tail ht h' (by positivity)
    rw [mul_pow,Real.sq_sqrt ht.le,show -(R^2*t)/(8*t) = -(R^2)/8 by field_simp] at hq
    exact hq
  simp only [Pi.add_apply]
  rw [integral_add h₁ h₂,integral_const_mul,integral_const_mul,
    kernel_translate_mass (by positivity : 0 < 2*t),mul_one,integral_indicator hm,
    setAverage_eq,Real.volume_real_closedBall (by positivity),smul_eq_mul,
    Real.sqrt_mul (by positivity : 0 ≤ 4*Real.pi)]
  change _ * (∫ y in A, f y) + _ = _ * (_ * ∫ y in A, f y) + _
  have hp := Real.sqrt_pos.mpr ht
  field_simp

lemma Trace.heat_recovery (hv : Trace v) :
    ∀ᵐ x, Tendsto (fun t => heat t v x) (𝓝[>] 0) (𝓝 (v x)) := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub volume
    hv.bdd.local_int 1] with x hx
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hlim : Tendsto (fun R : ℝ => 2*Real.exp (-(R^2)/8)) atTop (𝓝 0) := by
    have h : Tendsto (fun R : ℝ => -(R^2)/8) atTop atBot := by
      simp_rw [neg_div]
      exact tendsto_neg_atTop_atBot.comp
        ((tendsto_pow_atTop (by decide : 2 ≠ 0)).atTop_div_const (by norm_num : 0 < (8:ℝ)))
    simpa using (Real.tendsto_exp_atBot.comp h).const_mul 2
  obtain ⟨R,hR,hR'⟩ := ((eventually_gt_atTop 0).and
    (hlim.eventually (gt_mem_nhds (half_pos hε)))).exists
  have hδ : Tendsto (fun t => R*Real.sqrt t) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,eventually_mem_nhdsWithin.mono fun _ ht =>
      mul_pos hR (Real.sqrt_pos.mpr ht)⟩
    simpa using ((Real.continuous_sqrt.continuousWithinAt (x := 0)
      (s := Ioi 0)).tendsto.const_mul R)
  have h := hx (fun _ => x) _ hδ (eventually_mem_nhdsWithin.mono fun _ ht =>
    Metric.mem_closedBall_self (by rw [one_mul]; exact mul_nonneg hR.le (Real.sqrt_nonneg _)))
  have h' := h.const_mul (2*R/Real.sqrt (4*Real.pi))
  rw [mul_zero] at h'
  filter_upwards [self_mem_nhdsWithin,h'.eventually (gt_mem_nhds (half_pos hε))] with t ht hh
  rw [Real.dist_eq]
  exact (hv.heat_error ht hR x).trans_lt ((add_lt_add hh hR').trans_eq (add_halves ε))

end FrontSelection
