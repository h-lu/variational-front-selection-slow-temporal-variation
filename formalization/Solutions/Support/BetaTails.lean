module

public import Solutions.Support.BetaDensity

/-! # Uniform integrating-factor estimates by differential inequalities -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

namespace Beta

variable {γ y : ℝ}

def leftMajorant (γ y : ℝ) := betaDensity γ y * (4*γ/(5*logistic y))

def ratio (γ y : ℝ) := 5*logistic y/γ

def rightMajorant (γ y : ℝ) :=
  betaDensity γ y * (1 + ratio γ y + 2 * ratio γ y ^ 2)

lemma left_deriv (γ y : ℝ) :
    HasDerivAt (leftMajorant γ) (leftMajorant γ y * (4*logistic y+1-γ)) y := by
  have hu := logistic_pos y
  convert! (density_deriv γ y).mul ((hasDerivAt_const y (4*γ)).div
    ((logistic_deriv y).const_mul 5) (by positivity)) using 1
  simp only [leftMajorant,jac,Pi.div_apply]
  field_simp
  ring

lemma ratio_deriv (γ y : ℝ) :
    HasDerivAt (ratio γ) (-(ratio γ y)*(1-logistic y)) y := by
  convert! ((logistic_deriv y).const_mul 5).div_const γ using 1
  unfold ratio jac
  ring

def rightSlopeBound (γ t : ℝ) := γ * (1-t) * (1+t+2*t^2) + t*(1-γ*t/5)*(1+4*t)

lemma right_deriv (hγ : 0 < γ) (y : ℝ) :
    HasDerivAt (fun x => -rightMajorant γ x)
      (betaDensity γ y * rightSlopeBound γ (ratio γ y)) y := by
  have hd := ratio_deriv γ y
  convert! ((density_deriv γ y).mul ((hd.const_add 1).add ((hd.pow 2).const_mul 2))).neg using 1
  unfold rightSlopeBound ratio
  norm_num
  field_simp
  ring

variable (hγ : γ ∈ Ioc (0:ℝ) 2)
include hγ

lemma ratio_pos (y : ℝ) : 0 < ratio γ y :=
  div_pos (mul_pos (by norm_num) (logistic_pos _)) hγ.1

lemma left_control (hy : γ ≤ 5*logistic y) :
    γ*betaDensity γ y ≤ leftMajorant γ y * (4*logistic y+1-γ) := by
  have hu := logistic_pos y
  have h : 5*logistic y ≤ 4*(4*logistic y+1-γ) := by linarith [hγ.2]
  have hm := (pos γ y)
  have hg := hγ.1
  unfold leftMajorant
  field_simp
  linarith only [h]

lemma right_control {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : γ ≤ rightSlopeBound γ t := by
  have hn := mul_nonneg (sq_nonneg t)
    (mul_nonneg (sub_nonneg.mpr ht.2) hγ.1.le)
  unfold rightSlopeBound
  linarith only [hn,ht.1,mul_nonneg (sub_nonneg.mpr hγ.2) (sq_nonneg t)]

lemma left_tail (hy : γ ≤ 5*logistic y) :
    γ*(∫ x in Iic y, betaDensity γ x) ≤ 4*betaDensity γ y := by
  have hi := (integrable hγ).const_mul γ
  rw [← integral_const_mul]
  refine le_of_tendsto (intervalIntegral_tendsto_integral_Iic y hi.integrableOn tendsto_id) ?_
  filter_upwards [eventually_le_atBot y] with z hz
  have h := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le
    (g' := fun x => leftMajorant γ x * (4*logistic x+1-γ)) hz
    (fun x _ => (left_deriv γ x).continuousAt.continuousWithinAt)
    (fun x _ => (left_deriv γ x).hasDerivWithinAt) hi.integrableOn
    (fun x hx => left_control hγ (hy.trans (mul_le_mul_of_nonneg_left
      (logistic_anti.antitone hx.2.le) (by norm_num))))
  refine h.trans ((sub_le_self _ ?_).trans ?_)
  · unfold leftMajorant
    exact mul_nonneg (pos _ _).le
      (div_nonneg (by have := hγ.1; positivity)
        (mul_nonneg (by norm_num) (logistic_pos _).le))
  rw [mul_comm 4]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (mul_pos (by norm_num) (logistic_pos y))).mpr
    (by linarith only [hy])) (pos _ _).le

lemma right_tail (hy : 5*logistic y ≤ γ) :
    γ*(∫ x in Ioi y, betaDensity γ x) ≤ 4*betaDensity γ y := by
  have hi := (integrable hγ).const_mul γ
  have hr (x : ℝ) (hx : y ≤ x) : ratio γ x ∈ Icc (0:ℝ) 1 :=
    ⟨(ratio_pos hγ _).le,(div_le_one hγ.1).mpr
      ((mul_le_mul_of_nonneg_left (logistic_anti.antitone hx) (by norm_num)).trans hy)⟩
  rw [← integral_const_mul]
  refine le_of_tendsto (intervalIntegral_tendsto_integral_Ioi y hi.integrableOn tendsto_id) ?_
  filter_upwards [eventually_ge_atTop y] with z hz
  have h := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le
    (g' := fun x => betaDensity γ x * rightSlopeBound γ (ratio γ x)) hz
    (fun x _ => (right_deriv hγ.1 x).continuousAt.continuousWithinAt)
    (fun x _ => (right_deriv hγ.1 x).hasDerivWithinAt) hi.integrableOn
    (fun x hx => (mul_comm _ _).trans_le
      (mul_le_mul_of_nonneg_left (right_control hγ (hr _ hx.1.le)) (pos _ _).le))
  rw [neg_sub_neg] at h
  refine h.trans ((sub_le_self _ ?_).trans ?_)
  · have := ratio_pos hγ z
    exact mul_nonneg (pos _ _).le (by positivity)
  rw [mul_comm 4]
  exact mul_le_mul_of_nonneg_left
    (by nlinarith [(hr y le_rfl).1,(hr y le_rfl).2]) (pos _ _).le

end Beta

end FrontSelection
