module

public import Solutions.Support.BetaEquation

/-! # Bounds for the constant and function components of the inverse -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

namespace Beta
variable {γ A D L : ℝ} {F : Scalar} (hγ : γ ∈ Ioc (0:ℝ) 2) (h : Data F)
include hγ h

lemma mean_bound (hL : ∀ y, |F y| ≤ L) : |betaMean γ F| ≤ L := by
  rw [betaMean,abs_div,abs_of_pos (mass_pos hγ),div_le_iff₀ (mass_pos hγ),mul_comm,
    ← integral_mul_const]
  refine (abs_integral_le_integral_abs).trans (integral_mono (h.int hγ).abs
    ((integrable hγ).mul_const _) fun x => ?_)
  rw [abs_mul,abs_of_pos (pos _ _)]
  exact mul_le_mul_of_nonneg_left (hL _) (pos _ _).le

lemma mean_weighted (hL : ∀ y, |F y| ≤ L*logistic y) : |betaMean γ F| ≤ L*(γ/5) := by
  rw [← mean hγ,betaMean,betaMean,abs_div,abs_of_pos (mass_pos hγ),← mul_div_assoc,
    div_le_div_iff_of_pos_right (mass_pos hγ),← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono (h.int hγ).abs
    ((logistic_int hγ).const_mul _) fun x => ?_)
  rw [abs_mul,abs_of_pos (pos _ _),mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hL _) (pos _ _).le

lemma integral_bound (hs : Set ℝ)
    (he : ∀ y, |F y-betaMean γ F| ≤ A + D*(5*logistic y-γ)) :
    |∫ y in hs, weighted γ F y| ≤ A*(∫ y in hs, betaDensity γ y) +
      D*(∫ y in hs, (5*logistic y-γ)*betaDensity γ y) := by
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_add ((integrable hγ).integrableOn.const_mul _)
      ((diff_int hγ).integrableOn.const_mul _)]
  refine abs_integral_le_integral_abs.trans (integral_mono
    (weighted_int hγ h).integrableOn.abs
    (((integrable hγ).integrableOn.const_mul _).add
      ((diff_int hγ).integrableOn.const_mul _)) fun x => ?_)
  rw [weighted,abs_mul,abs_of_pos (pos _ _)]
  exact (mul_le_mul_of_nonneg_left (he _) (pos _ _).le).trans_eq (by ring)

/-- The two sides use different primitives. The factor 4 works throughout
the interval of allowed exponents. -/
lemma function_bound (hA : 0 ≤ A) (hD : 0 ≤ D)
    (he : ∀ y, |F y-betaMean γ F| ≤ A + D*(5*logistic y-γ)) (y : ℝ) :
    |(betaInverse γ F).2 y| ≤ A*(4/γ) + D := by
  rw [betaInverse,abs_div,abs_of_pos (pos _ _),div_le_iff₀ (pos _ _)]
  change |∫ x in Iic y, weighted γ F x| ≤ _
  rcases le_total γ (5*logistic y) with hy|hy
  · have ht := integral_Iic_of_hasDerivAt_of_tendsto' (a := y)
      (fun x _ => density_deriv γ x) (diff_int hγ).integrableOn (bot hγ)
    refine (integral_bound hγ h (Iic y) he).trans ?_
    rw [ht,sub_zero,add_mul,mul_assoc]
    apply add_le_add_left
    apply mul_le_mul_of_nonneg_left _ hA
    rw [div_mul_eq_mul_div,le_div_iff₀ hγ.1,mul_comm]
    exact left_tail hγ hy
  have ht := integral_Ioi_of_hasDerivAt_of_tendsto' (a := y)
    (fun x _ => density_deriv γ x) (diff_int hγ).integrableOn (top hγ)
  rw [from_right hγ h,abs_neg]
  refine (integral_bound hγ h (Ioi y) he).trans ?_
  rw [ht,zero_sub,add_mul,mul_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ hA)
    (mul_le_mul_of_nonneg_left (neg_le_self (pos _ _).le) hD)
  rw [div_mul_eq_mul_div,le_div_iff₀ hγ.1,mul_comm]
  exact right_tail hγ hy

lemma general (hL : 0 ≤ L) (he : ∀ y, |F y| ≤ L) (y : ℝ) :
    |(betaInverse γ F).2 y| ≤ 8/γ*L := by
  refine (function_bound hγ h (show 0 ≤ 2*L by positivity) (le_refl 0) (fun x => ?_) y).trans_eq
    (by ring)
  exact (abs_sub _ _).trans (by linarith only [he x,mean_bound hγ h he])

lemma solves : BoundedCorrection γ F (betaInverse γ F) := by
  obtain ⟨L,hL⟩ := h.bound
  exact ⟨⟨_,general hγ h ((abs_nonneg _).trans (hL 0)) hL⟩,
    fun y => inverse_deriv _ h (weighted_int hγ h)⟩

lemma weighted_bound (hL : 0 ≤ L) (he : ∀ y, |F y| ≤ L*logistic y) (y : ℝ) :
    |(betaInverse γ F).2 y| ≤ 2*L := by
  have hp := hγ.1
  refine (function_bound hγ h (show 0 ≤ 2*γ*L/5 by positivity)
    (show 0 ≤ L/5 by positivity) (fun x => ?_) y).trans ?_
  · exact (abs_sub _ _).trans (by linarith only [he x,mean_weighted hγ h he])
  field_simp
  linarith

end Beta

end FrontSelection
