module

public import Solutions.Support.Logistic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # The integrating factor for the shooting equation -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

namespace Beta

variable {γ y : ℝ} {F : Scalar}

lemma pos (γ y : ℝ) : 0 < betaDensity γ y :=
  mul_pos (Real.rpow_pos_of_pos (logistic_pos y) _)
    (Real.rpow_pos_of_pos (sub_pos.mpr (logistic_lt y)) _)

lemma density_deriv (γ y : ℝ) : HasDerivAt (betaDensity γ)
    ((5*logistic y-γ)*betaDensity γ y) y := by
  have hu := logistic_pos y
  have hv := sub_pos.mpr (logistic_lt y)
  have hd := logistic_deriv y
  convert! (hd.rpow_const (p := γ) (.inl hu.ne')).mul
    ((hd.const_sub 1).rpow_const (p := 5-γ) (.inl hv.ne')) using 1
  rw [Real.rpow_sub_one hu.ne',Real.rpow_sub_one hv.ne',betaDensity,jac]
  field_simp
  ring

@[fun_prop] lemma density_cont (γ : ℝ) : Continuous (betaDensity γ) :=
  continuous_iff_continuousAt.mpr fun y => (density_deriv γ y).continuousAt

lemma one_sub (y : ℝ) : 0 < 1-logistic y := sub_pos.mpr (logistic_lt y)

lemma exp_bound (y : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    logistic y ^ r ≤ Real.exp (-r*y) := by
  have h := Real.rpow_le_rpow (logistic_pos y).le (logi_bound y) hr
  rw [← Real.exp_mul,show -y*r = -r*y by ring] at h
  exact h

variable (hγ : γ ∈ Ioc (0:ℝ) 2)
include hγ

lemma left_bound (y : ℝ) : betaDensity γ y ≤ Real.exp ((5-γ)*y) := by
  have hv := exp_bound (-y) (show 0 ≤ 5-γ by linarith [hγ.2])
  rw [logistic_neg,neg_mul_neg] at hv
  exact (mul_le_of_le_one_left (Real.rpow_nonneg (one_sub _).le _)
    (Real.rpow_le_one (logistic_pos _).le (logistic_lt _).le hγ.1.le)).trans hv

lemma right_bound (y : ℝ) : betaDensity γ y ≤ Real.exp (-γ*y) := by
  exact (mul_le_of_le_one_right (Real.rpow_nonneg (logistic_pos _).le _)
    (Real.rpow_le_one (one_sub _).le (sub_le_self _ (logistic_pos _).le)
      (show 0 ≤ 5-γ by linarith [hγ.2]))).trans (exp_bound y hγ.1.le)

lemma bot : Tendsto (betaDensity γ) atBot (𝓝 0) :=
  squeeze_zero (fun y => (pos _ y).le) (left_bound hγ)
    (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atBot (show 0 < 5-γ by linarith [hγ.2])))

lemma top : Tendsto (betaDensity γ) atTop (𝓝 0) :=
  squeeze_zero (fun y => (pos _ y).le) (right_bound hγ)
    (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hγ.1)))

lemma integrable : Integrable (betaDensity γ) := by
  rw [← integrableOn_univ,← (show Iic (0:ℝ) ∪ Ioi 0 = univ from Iic_union_Ioi),integrableOn_union]
  have hm := (density_cont γ).aestronglyMeasurable (μ := volume)
  constructor
  · refine (integrableOn_exp_mul_Iic (show 0 < 5-γ by linarith [hγ.2]) 0).mono'
      hm.restrict (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs,abs_of_pos (pos _ _)]
    exact left_bound hγ _
  refine (integrableOn_exp_mul_Ioi (neg_neg_of_pos hγ.1) 0).mono'
    hm.restrict (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs,abs_of_pos (pos _ _)]
  exact right_bound hγ _

lemma mass_pos : 0 < ∫ y, betaDensity γ y :=
  integral_pos_of_integrable_nonneg_ne_zero (density_cont γ) (integrable hγ)
    (fun y => (pos γ y).le) (pos γ 0).ne'

lemma product (hc : Continuous F) (hb : ∃ M, ∀ y, |F y| ≤ M) :
    Integrable (fun y => betaDensity γ y * F y) := by
  obtain ⟨M,hM⟩ := hb
  refine ((integrable hγ).mul_const M).mono'
    ((density_cont _).mul hc).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (pos _ _)]
  exact mul_le_mul_of_nonneg_left (hM _) (pos _ _).le

lemma logistic_int : Integrable (fun y => betaDensity γ y * logistic y) :=
  product hγ logistic_continuous ⟨1,fun y => by rw [abs_of_pos (logistic_pos y)]; exact (logistic_lt y).le⟩

lemma diff_int : Integrable (fun y => (5*logistic y-γ)*betaDensity γ y) := by
  convert! ((logistic_int hγ).const_mul 5).sub ((integrable hγ).const_mul γ) using 1
  ext
  simp only [Pi.sub_apply]
  ring

lemma mean : betaMean γ logistic = γ/5 := by
  have hi := integral_of_hasDerivAt_of_tendsto (density_deriv γ) (diff_int hγ) (bot hγ) (top hγ)
  simp_rw [show ∀ y, (5*logistic y-γ)*betaDensity γ y =
    5*(betaDensity γ y*logistic y)-γ*betaDensity γ y from fun _ => by ring] at hi
  rw [integral_sub ((logistic_int hγ).const_mul _) ((integrable hγ).const_mul _),
    integral_const_mul,integral_const_mul] at hi
  rw [betaMean,div_eq_div_iff (mass_pos hγ).ne' (by norm_num)]
  linarith only [hi]

end Beta

end FrontSelection
