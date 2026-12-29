module

public import Solutions.Support.Admissible
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-! # Logistic height coordinates and their inverse -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {s S c y u : ℝ} {g : Medium}

lemma logistic_pos (y : ℝ) : 0 < logistic y := by unfold logistic; positivity

lemma logistic_lt (y : ℝ) : logistic y < 1 :=
  (div_lt_one (by positivity : 0 < 1 + Real.exp y)).mpr (lt_add_of_pos_right _ (Real.exp_pos y))

lemma logistic_mem (y : ℝ) : logistic y ∈ Ioo (0:ℝ) 1 := ⟨logistic_pos y, logistic_lt y⟩

lemma logistic_unit (y : ℝ) : logistic y ∈ unitI := Ioo_subset_Icc_self (logistic_mem y)

lemma jac_pos (y : ℝ) : 0 < jac y := mul_pos (logistic_pos y) (sub_pos.mpr (logistic_lt y))

lemma skew_abs (y : ℝ) : |skew y| ≤ 1 := by
  rw [skew,abs_le]
  constructor <;> linarith only [logistic_lt y, logistic_pos y]

@[simp] lemma logistic_zero : logistic 0 = 1/2 := by norm_num [logistic]

lemma logistic_neg (y : ℝ) : logistic (-y) = 1 - logistic y := by
  unfold logistic
  rw [Real.exp_neg]
  have := Real.exp_pos y
  field_simp
  ring

lemma logistic_top : Tendsto logistic atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ 1 Real.tendsto_exp_atTop)

lemma logistic_bot : Tendsto logistic atBot (𝓝 1) := by
  simpa using! (tendsto_const_nhds (x := (1:ℝ))).div
    (Real.tendsto_exp_atBot.const_add 1) (by norm_num)

lemma logistic_deriv (y : ℝ) : HasDerivAt logistic (-jac y) y := by
  have h := (Real.hasDerivAt_exp y).const_add 1
  have hp := Real.exp_pos y
  convert! (hasDerivAt_const y (1:ℝ)).div h (by positivity) using 1
  unfold jac logistic
  field_simp
  ring

lemma logistic_anti : StrictAnti logistic :=
  strictAnti_of_deriv_neg fun _ => (logistic_deriv _).deriv.trans_lt (neg_neg_of_pos (jac_pos _))

@[fun_prop] lemma logistic_continuous : Continuous logistic :=
  continuous_iff_continuousAt.mpr fun _ => (logistic_deriv _).continuousAt

lemma jac_deriv (y : ℝ) : HasDerivAt jac (-skew y * jac y) y := by
  convert! (logistic_deriv y).mul ((logistic_deriv y).const_sub (1:ℝ)) using 1
  unfold skew jac
  ring

@[fun_prop] lemma jac_continuous : Continuous jac :=
  continuous_iff_continuousAt.mpr fun _ => (jac_deriv _).continuousAt

@[fun_prop] lemma skew_continuous : Continuous skew := by unfold skew; fun_prop

lemma skew_deriv (y : ℝ) : HasDerivAt skew (2 * jac y) y := by
  convert! ((logistic_deriv y).const_mul 2).const_sub 1 using 1
  ring

lemma Admissible.logistic_pos (hg : Admissible S g) (hs : s ∈ Icc 0 S) (y : ℝ) :
    0 < g s (logistic y) := (hg.2.1 s hs).2.1 _ (Ioo_subset_Ioc_self (logistic_mem y))

lemma Admissible.logistic_cont (hg : Admissible S g) (hs : s ∈ Icc 0 S) :
    Continuous (fun y => g s (logistic y)) :=
  (hg.2.1 s hs).1.continuousOn.comp_continuous logistic_continuous logistic_unit

def height (u : ℝ) := Real.log ((1-u)/u)

lemma logistic_height (hu : u ∈ Ioo (0:ℝ) 1) : logistic (height u) = u := by
  have hu' := hu.1
  have hv := sub_pos.mpr hu.2
  rw [logistic,height,Real.exp_log (div_pos hv hu')]
  field_simp
  ring

@[simp] lemma height_logistic (y : ℝ) : height (logistic y) = y :=
  logistic_anti.injective (logistic_height (logistic_mem y))

lemma height_deriv (hu : u ∈ Ioo (0:ℝ) 1) :
    HasDerivAt height (-(u*(1-u))⁻¹) u := by
  have hu' := hu.1
  have hv := sub_pos.mpr hu.2
  have h := (((hasDerivAt_id' u).const_sub 1).div
    (hasDerivAt_id' u) hu'.ne').log (div_pos hv hu').ne'
  convert! h using 1
  simp only [Pi.div_apply]
  field_simp
  ring

lemma height_anti : StrictAntiOn height (Ioo (0:ℝ) 1) := by
  intro x hx y hy hxy
  rw [← logistic_anti.lt_iff_gt, logistic_height hx, logistic_height hy]
  exact hxy

lemma logi_bound (y : ℝ) : logistic y ≤ Real.exp (-y) := by
  rw [Real.exp_neg,logistic,one_div]
  exact inv_anti₀ (Real.exp_pos y) (by linarith)

end FrontSelection
