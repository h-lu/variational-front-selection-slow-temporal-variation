module

public import Solutions.Support.HeatSemigroup

/-! # Positivity of the heat determinant on the ordered half-plane -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {x y z r s A B M N t : ℝ} {W : Field} {v w : Scalar}

lemma kernel_total_positive (ht : 0 < t) (hxy : x ≤ y) (hrs : r ≤ s) :
    kernel t (y-r)*kernel t (x-s) ≤ kernel t (x-r)*kernel t (y-s) := by
  unfold kernel
  rw [div_mul_div_comm,div_mul_div_comm,← Real.exp_add,← Real.exp_add,← add_div,← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [Real.exp_le_exp]
  exact div_le_div_of_nonneg_right (by
    nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hrs)]) (by positivity)

lemma kernel_wedge (ht : 0 < t) (hxy : x ≤ y) (hA : 0 ≤ A)
    (ha : ∀ r s, W r s = -W s r) (hh : ∀ r s, r ≤ s → -A ≤ W r s) (r s : ℝ) :
    -(A*kernel t (x-r))*kernel t (y-s) + -(A*kernel t (y-r))*kernel t (x-s) ≤
      kernel t (x-r)*(kernel t (y-s)*W r s) - kernel t (y-r)*(kernel t (x-s)*W r s) := by
  rcases le_total r s with h|h
  · have hc := kernel_total_positive ht hxy h
    linarith only [mul_le_mul_of_nonneg_left (hh r s h) (sub_nonneg.mpr hc),
      mul_nonneg hA (mul_nonneg (kernel_nonneg t (y-r)) (kernel_nonneg t (x-s)))]
  have hc := kernel_total_positive ht hxy h
  rw [ha r s]
  linarith only [mul_le_mul_of_nonneg_left (hh s r h) (sub_nonneg.mpr hc),
    mul_nonneg hA (mul_nonneg (kernel_nonneg t (x-r)) (kernel_nonneg t (y-s)))]

lemma heat_wedge_inner (ht : 0 < t) (hxy : x ≤ y) (hA : 0 ≤ A)
    (ha : ∀ r s, W r s = -W s r) (hh : ∀ r s, r ≤ s → -A ≤ W r s)
    (r : ℝ) (hw : BoundedData M (W r)) :
    -(A*kernel t (x-r)) + -(A*kernel t (y-r)) ≤
      kernel t (x-r)*heat t (W r) y - kernel t (y-r)*heat t (W r) x := by
  have h₁ := ((kernel_int ht).comp_sub_left y).const_mul (-(A*kernel t (x-r)))
  have h₂ := ((kernel_int ht).comp_sub_left x).const_mul (-(A*kernel t (y-r)))
  have h₃ := (hw.heat_int ht y).const_mul (kernel t (x-r))
  have h₄ := (hw.heat_int ht x).const_mul (kernel t (y-r))
  have h := integral_mono (h₁.add h₂) (h₃.sub h₄) (kernel_wedge ht hxy hA ha hh r)
  simp only [Pi.add_apply,Pi.sub_apply] at h
  rw [integral_add h₁ h₂,integral_sub h₃ h₄,integral_const_mul,integral_const_mul,
    integral_const_mul,integral_const_mul,kernel_translate_mass ht,kernel_translate_mass ht,
    mul_one,mul_one] at h
  exact h

lemma heat_wedge (ht : 0 < t) (hxy : x ≤ y) (hA : 0 ≤ A)
    (ha : ∀ r s, W r s = -W s r) (hh : ∀ r s, r ≤ s → -A ≤ W r s)
    (hw : ∀ r, ∃ M, BoundedData M (W r))
    (hi : BoundedData M (fun r => heat t (W r) x))
    (hj : BoundedData N (fun r => heat t (W r) y)) :
    -A + -A ≤ heat t (fun r => heat t (W r) y) x - heat t (fun r => heat t (W r) x) y := by
  have h₁ := (((kernel_int ht).comp_sub_left x).const_mul A).neg
  have h₂ := (((kernel_int ht).comp_sub_left y).const_mul A).neg
  have h₃ := hj.heat_int ht x
  have h₄ := hi.heat_int ht y
  have h := integral_mono (h₁.add h₂) (h₃.sub h₄) (fun r =>
    heat_wedge_inner ht hxy hA ha hh r (hw r).choose_spec)
  simp only [Pi.add_apply,Pi.sub_apply] at h
  rw [integral_add h₁ h₂,integral_sub h₃ h₄] at h
  simp only [Pi.neg_apply] at h
  rw [integral_neg,integral_neg,integral_const_mul,
    integral_const_mul,kernel_translate_mass ht,kernel_translate_mass ht,mul_one] at h
  exact h

end FrontSelection
