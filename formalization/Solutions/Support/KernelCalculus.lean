module

public import Solutions.Support.HeatBasic

/-! # Heat equation, derivatives and concentration of the line kernel -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {t x M : ℝ} {v : Scalar}

lemma kernel_deriv (t x : ℝ) :
    HasDerivAt (kernel t) (-x/(2*t)*kernel t x) x := by
  have he : HasDerivAt (fun x : ℝ => -(x^2)/(4*t)) (-x/(2*t)) x := by
    convert! ((hasDerivAt_id' x).pow 2).neg.div_const (4*t) using 1
    norm_num
    ring
  convert! he.exp.div_const (Real.sqrt (4*Real.pi*t)) using 1
  rw [kernel]
  ring

lemma kernel_deriv_eq (t x : ℝ) : deriv (kernel t) x = -x/(2*t)*kernel t x :=
  (kernel_deriv t x).deriv

lemma kernel_deriv2 (t x : ℝ) : HasDerivAt (deriv (kernel t))
    ((x^2/(4*t^2) - 1/(2*t))*kernel t x) x := by
  rw [show deriv (kernel t) = _ from funext (kernel_deriv_eq t)]
  convert! (((hasDerivAt_id' x).neg.div_const (2*t)).mul (kernel_deriv t x)) using 1
  simp only [Pi.neg_apply]
  ring

lemma kernel_deriv2_eq (t x : ℝ) :
    deriv (deriv (kernel t)) x = (x^2/(4*t^2) - 1/(2*t))*kernel t x := (kernel_deriv2 t x).deriv

lemma kernel_time (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun r => kernel r x) (deriv (deriv (kernel t)) x) t := by
  have he : HasDerivAt (fun r : ℝ => -(x^2)/(4*r)) (x^2/(4*t^2)) t := by
    convert! (hasDerivAt_const t (-(x^2))).div
      ((hasDerivAt_id' t).const_mul 4) (by positivity) using 1
    ring
  have hp : 0 < 4*Real.pi*t := by positivity
  have hs := ((hasDerivAt_id' t).const_mul (4*Real.pi)).sqrt hp.ne'
  rw [kernel_deriv2_eq]
  convert! he.exp.div hs (Real.sqrt_pos.mpr hp).ne' using 1
  rw [kernel]
  have hroot := Real.sqrt_pos.mpr hp
  field_simp
  rw [Real.sq_sqrt (by positivity : 0 ≤ 4*t*Real.pi)]
  ring

lemma kernel_scale (ht : 0 < t) (x : ℝ) :
    kernel t (Real.sqrt t*x) = kernel 1 x / Real.sqrt t := by
  unfold kernel
  rw [mul_pow,Real.sq_sqrt ht.le,
    show -(t*x^2)/(4*t) = -(x^2)/(4*1) by field_simp,
    Real.sqrt_mul (by positivity : 0 ≤ 4*Real.pi),mul_one,mul_one]
  ring

lemma kernel_change (ht : 0 < t) (v : Scalar) :
    (∫ x, kernel t x * v x) = ∫ z, kernel 1 z * v (Real.sqrt t*z) := by
  have hp := Real.sqrt_pos.mpr ht
  have he := Measure.integral_comp_mul_left (fun x => kernel t x * v x) (Real.sqrt t)
  simp only [kernel_scale ht,abs_of_pos (inv_pos.mpr hp),smul_eq_mul] at he
  simp_rw [div_mul_eq_mul_div] at he
  rw [integral_div,div_eq_inv_mul] at he
  exact (mul_left_cancel₀ (inv_ne_zero hp.ne') he).symm

lemma kernel_initial (hc : Continuous v) (hb : ∀ x, |v x| ≤ M) :
    Tendsto (fun t => ∫ x, kernel t x * v x) (𝓝[>] 0) (𝓝 (v 0)) := by
  have he : (∫ x, kernel 1 x * v 0) = v 0 := by
    rw [integral_mul_const,kernel_mass one_pos,one_mul]
  have ht : Tendsto (fun t => ∫ x, kernel 1 x * v (Real.sqrt t*x)) (𝓝[>] 0)
      (𝓝 (∫ x, kernel 1 x * v 0)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => kernel 1 x*M)
      (Eventually.of_forall fun _ => ((kernel_cont 1).mul
        (hc.comp (continuous_const.mul continuous_id))).aestronglyMeasurable)
      (Eventually.of_forall fun _ => Eventually.of_forall fun x => ?_)
      ((kernel_int one_pos).mul_const M) (Eventually.of_forall fun x => ?_)
    · rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (kernel_nonneg _ _)]
      exact mul_le_mul_of_nonneg_left (hb _) (kernel_nonneg _ _)
    have hx : Tendsto (fun t => Real.sqrt t*x) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((Real.continuous_sqrt.continuousAt (x := 0)).continuousWithinAt
        (s := Ioi 0)).tendsto.mul_const x
    exact tendsto_const_nhds.mul ((hc.tendsto 0).comp hx)
  rw [he] at ht
  exact ht.congr' (eventually_mem_nhdsWithin.mono fun _ h => (kernel_change h v).symm)

end FrontSelection
