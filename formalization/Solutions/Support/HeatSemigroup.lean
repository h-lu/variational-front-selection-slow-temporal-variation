module

public import Solutions.Support.HeatBasic

/-! # Convolution composition on the full line -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {s t M N : ℝ} {v u : Scalar}

lemma kernel_product (ht : 0 < t) (hs : 0 < s) (x y z : ℝ) :
    kernel t (x-y) * kernel s (y-z) =
      kernel (t+s) (x-z) * kernel (t*s/(t+s)) (y-(s*x+t*z)/(t+s)) := by
  have hp := add_pos ht hs
  unfold kernel
  rw [div_mul_div_comm,div_mul_div_comm,← Real.exp_add,← Real.exp_add,
      ← Real.sqrt_mul (by positivity),← Real.sqrt_mul (by positivity)]
  congr 2 <;> field_simp; ring

lemma kernel_comp (ht : 0 < t) (hs : 0 < s) (x z : ℝ) :
    (∫ y, kernel t (x-y) * kernel s (y-z)) = kernel (t+s) (x-z) := by
  simp_rw [kernel_product ht hs]
  rw [integral_const_mul,integral_sub_right_eq_self,kernel_mass (by positivity),mul_one]

lemma kernel_pair_int {p : Scalar} (hp : Integrable p) (hs : 0 < s) :
    Integrable (fun q : ℝ × ℝ => p q.1 * kernel s (q.1-q.2)) (volume.prod volume) := by
  refine (integrable_prod_iff (hp.aemeasurable.comp_fst.mul
    (show Continuous (fun q : ℝ × ℝ => kernel s (q.1-q.2)) by fun_prop).aemeasurable
      |>.aestronglyMeasurable)).mpr ⟨Eventually.of_forall fun y =>
        ((kernel_int hs).comp_sub_left y).const_mul (p y),?_⟩
  simp only [Pi.mul_apply,norm_mul,Real.norm_eq_abs,abs_of_nonneg (kernel_nonneg _ _),
    integral_const_mul,kernel_translate_mass hs,mul_one]
  exact hp.abs

namespace BoundedData

variable (hv : BoundedData M v)
include hv

lemma heat_pair_int {p : Scalar} (hp : Integrable p) (hs : 0 < s) :
    Integrable (Function.uncurry fun y z => p y * heatTerm s v y z) (volume.prod volume) := by
  simp only [heatTerm,← mul_assoc]
  exact (kernel_pair_int hp hs).mul_bdd hv.meas.comp_snd.aestronglyMeasurable
    (Eventually.of_forall fun q => hv.norm q.2)

lemma heat_comp (ht : 0 < t) (hs : 0 < s) (x : ℝ) :
    heat t (heat s v) x = heat (t+s) v x := by
  unfold heat
  simp only [heatTerm,← integral_const_mul]
  have he := integral_integral_swap (hv.heat_pair_int ((kernel_int ht).comp_sub_left x) hs)
  simp only [heatTerm] at he
  rw [he]
  simp_rw [← mul_assoc,integral_mul_const,kernel_comp ht hs]

lemma heat_add (hu : BoundedData N u) (ht : 0 < t) (x : ℝ) :
    heat t (fun y => v y + u y) x = heat t v x + heat t u x := by
  simp only [heat,heatTerm,mul_add]
  exact integral_add (hv.heat_int ht x) (hu.heat_int ht x)

lemma heat_sub (hu : BoundedData N u) (ht : 0 < t) (x : ℝ) :
    heat t (fun y => v y - u y) x = heat t v x - heat t u x := by
  simp only [heat,heatTerm,mul_sub]
  exact integral_sub (hv.heat_int ht x) (hu.heat_int ht x)

end BoundedData

lemma heat_smul (d t : ℝ) (v : Scalar) (x : ℝ) :
    heat t (fun y => d*v y) x = d * heat t v x := by
  simp only [heat,heatTerm,mul_left_comm _ d,integral_const_mul]

end FrontSelection
