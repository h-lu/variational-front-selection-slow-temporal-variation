module

public import Solutions.Support.KernelCalculus

/-! # Gaussian domination for the derivatives in the Duhamel integral -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {t b : ℝ}

lemma kernel_double (ht : 0 < t) (x : ℝ) :
    kernel t x * Real.exp (x^2/(8*t)) ≤ 2 * kernel (2*t) x := by
  have h : Real.sqrt (4*Real.pi*(2*t)) ≤ 2 * Real.sqrt (4*Real.pi*t) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    nlinarith [mul_pos Real.pi_pos ht]
  rw [kernel,kernel,div_mul_eq_mul_div,← Real.exp_add,
    show -(x^2)/(4*t)+x^2/(8*t) = -(x^2)/(4*(2*t)) by ring,
    ← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h (Real.exp_pos (-(x^2)/(4*(2*t)))).le]

lemma kernel_dx_abs (ht : 0 < t) (x : ℝ) :
    |deriv (kernel t) x| = |x|/(2*t) * kernel t x := by
  rw [kernel_deriv_eq,abs_mul,abs_div,abs_neg,abs_of_pos (by positivity : 0 < 2*t),
    abs_of_nonneg (kernel_nonneg _ _)]

lemma kernel_dx_bound (ht : 0 < t) (x : ℝ) :
    |deriv (kernel t) x| ≤ 4/Real.sqrt t * kernel (2*t) x := by
  have hp := Real.sqrt_pos.mpr ht
  have he : |x|/(2*t) ≤ 2/Real.sqrt t * Real.exp (x^2/(8*t)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
    field_simp
    nlinarith [sq_nonneg (|x|-Real.sqrt t),Real.sq_sqrt ht.le,sq_abs x]
  rw [kernel_dx_abs ht]
  apply le_trans (mul_le_mul_of_nonneg_right he (kernel_nonneg _ _))
  rw [mul_assoc,mul_comm (Real.exp _)]
  apply le_trans (mul_le_mul_of_nonneg_left (kernel_double ht x) (by positivity))
  exact le_of_eq (by ring)

lemma kernel_dxx_bound (ht : 0 < t) (x : ℝ) :
    |deriv (deriv (kernel t)) x| ≤ 4/t * kernel (2*t) x := by
  have he : |x^2/(4*t^2) - 1/(2*t)| ≤ 2/t * Real.exp (x^2/(8*t)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
    rw [abs_le]
    constructor <;> field_simp <;> nlinarith [sq_nonneg x]
  rw [kernel_deriv2_eq,abs_mul,abs_of_nonneg (kernel_nonneg _ _)]
  apply le_trans (mul_le_mul_of_nonneg_right he (kernel_nonneg _ _))
  rw [mul_assoc,mul_comm (Real.exp _)]
  apply le_trans (mul_le_mul_of_nonneg_left (kernel_double ht x) (by positivity))
  exact le_of_eq (by ring)

lemma kernel_dx_int (ht : 0 < t) : Integrable (deriv (kernel t)) :=
  ((kernel_int (by positivity : 0 < 2*t)).const_mul (4/Real.sqrt t)).mono'
    ((kernel_space t 1).continuous_deriv le_rfl).aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact kernel_dx_bound ht _)

lemma kernel_dxx_int (ht : 0 < t) : Integrable (deriv (deriv (kernel t))) := by
  refine ((kernel_int (by positivity : 0 < 2*t)).const_mul (4/t)).mono' ?_
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact kernel_dxx_bound ht _)
  simp_rw [show deriv (deriv (kernel t)) = _ from funext (kernel_deriv2_eq t)]
  apply Continuous.aestronglyMeasurable
  fun_prop

lemma kernel_dx_split (ht : 0 < t) (hb : 0 < b) (x : ℝ) {z : ℝ} (hz : z ∈ unitI) :
    |deriv (kernel t) x| * z ≤ 2*Real.sqrt (1+|Real.log b|)/Real.sqrt t * (kernel t x * z)
      + 8/Real.sqrt t*b * kernel (4*t) x := by
  have hp := Real.sqrt_pos.mpr ht
  have hk := kernel_nonneg t x
  have hk' := kernel_nonneg (4*t) x
  have hz' := hz.1
  by_cases h : |x| ≤ 4*Real.sqrt t*Real.sqrt (1+|Real.log b|)
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [kernel_dx_abs ht,mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    refine (div_le_div_of_nonneg_right h (by positivity)).trans_eq ?_
    field_simp
    rw [Real.sq_sqrt ht.le]
    norm_num
  apply le_add_of_nonneg_of_le (by positivity)
  have hl : -Real.log b ≤ x^2/(8*(2*t)) := by
    have hsq := pow_le_pow_left₀ (by positivity) (le_of_not_ge h) 2
    rw [mul_pow,mul_pow,Real.sq_sqrt ht.le,Real.sq_sqrt (by positivity),sq_abs] at hsq
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (neg_le_abs (Real.log b)) ht.le]
  have hb' : 1 ≤ Real.exp (x^2/(8*(2*t))) * b := by
    have h₀ := Real.one_le_exp_iff.mpr (show 0 ≤ x^2/(8*(2*t))+Real.log b by linarith)
    rwa [Real.exp_add,Real.exp_log hb] at h₀
  have hkb : kernel (2*t) x ≤ 2*kernel (4*t) x * b := by
    apply le_trans (le_mul_of_one_le_right (kernel_nonneg _ _) hb')
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by
      simpa only [show 2*(2*t) = 4*t by ring] using kernel_double (show 0 < 2*t by positivity) x) hb.le
  apply le_trans (mul_le_of_le_one_right (abs_nonneg _) hz.2)
  apply le_trans (kernel_dx_bound ht x)
  apply le_trans (mul_le_mul_of_nonneg_left hkb (by positivity))
  exact le_of_eq (by ring)

lemma Trace.kernel_gradient {v : Scalar} (hv : Trace v) (ht : 0 < t)
    (x : ℝ) (hb : 0 < b) (h : heat t v x ≤ b) :
    let k := fun y => |deriv (kernel t) (x-y)| * v y
    Integrable k ∧ (∫ y, k y) ≤ 10 / Real.sqrt t * b * Real.sqrt (1 + |Real.log b|) := by
  have hi := hv.bdd.product ((kernel_dx_int ht).comp_sub_left x).abs
  refine ⟨hi,?_⟩
  have hp := Real.sqrt_pos.mpr ht
  have ht' : 0 < 4*t := by positivity
  let c := 2*Real.sqrt (1+|Real.log b|)/Real.sqrt t
  let d := 8/Real.sqrt t*b
  have hc : 0 ≤ c := by unfold c; positivity
  have hd : 0 ≤ d := by unfold d; positivity
  have h₁ := (hv.bdd.heat_int ht x).const_mul c
  have h₂ := ((kernel_int ht').comp_sub_left x).const_mul d
  refine le_trans (integral_mono hi (h₁.add h₂)
    (fun y => kernel_dx_split ht hb (x-y) (hv.2 y))) ?_
  simp only [Pi.add_apply]
  rw [integral_add h₁ h₂,integral_const_mul,integral_const_mul,kernel_translate_mass ht',mul_one]
  apply le_trans (add_le_add_left (mul_le_mul_of_nonneg_left h hc) d)
  have hs : 1 ≤ Real.sqrt (1+|Real.log b|) := by
    exact Real.one_le_sqrt.mpr (by simp)
  apply le_trans (add_le_add_right (le_mul_of_one_le_right hd hs) (c*b))
  exact le_of_eq (by unfold c d; ring)

end FrontSelection
