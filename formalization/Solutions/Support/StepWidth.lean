module

public import Solutions.Support.StepBranch

/-! # A bounded width forces near equality of the two extreme velocities -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {s S T t H A N m L δ : ℝ} {g : Medium} {u : Field}

lemma Parabolic.step_width (p : Parabolic S T g step u)
    (ht : t ∈ Ioo 0 (S*T)) (hN : 0 < N) (hm : 0 < m)
    (hf : ∀ y, m ≤ rightSlope u t y) :
    rightInverse u t N - rightInverse u t (-N) ∈ Icc 0 (2*N/m) := by
  have h : -N < N := by linarith
  have hd (y : ℝ) : HasDerivAt (rightInverse u t) (rightSlope u t y)⁻¹ y :=
    p.step_branch.derivative ⟨ht,mem_univ _⟩
  have hf' : Differentiable ℝ (rightInverse u t) := fun _ => (hd _).differentiableAt
  obtain ⟨z,_,he⟩ := exists_deriv_eq_slope _ h hf'.continuous.continuousOn hf'.differentiableOn
  rw [(hd z).deriv] at he
  have hx := (eq_div_iff (sub_pos.mpr h).ne').mp he
  rw [← hx]
  exact ⟨mul_nonneg (inv_nonneg.mpr (hm.le.trans (hf z))) (sub_pos.mpr h).le,
    (mul_le_mul_of_nonneg_right (inv_anti₀ hm (hf z)) (sub_pos.mpr h).le).trans_eq
      (by rw [div_eq_mul_inv]; ring)⟩

namespace Autonomous

def stepSpeed (g : Medium) (s : ℝ) (u : Field) : Field :=
  heightSpeed (freeze g s) 1 (rightSlope u)

lemma nearly_flat (p : Parabolic H 1 (freeze g s) step u) (hN : 0 < N)
    (hm : 0 < m) (hf : ∀ r ∈ Ioc 0 (H*1), ∀ y, m ≤ rightSlope u r y)
    (hA : 1 < A) (hH : A < H) (hδ : 2*N/m ≤ δ*(A-1)) :
    ∃ t ∈ Ioo 0 (H*1), 1 ≤ t ∧ stepSpeed g s u t N - stepSpeed g s u t (-N) ≤ δ := by
  let W := fun r => rightInverse u r N - rightInverse u r (-N)
  have hsub : Icc 1 A ⊆ Ioo 0 (H*1) :=
    Icc_subset_Ioo zero_lt_one (by simpa using hH)
  have hd (r : ℝ) (hr : r ∈ Icc 1 A) :
      HasDerivAt W (stepSpeed g s u r N - stepSpeed g s u r (-N)) r :=
    (p.step_branch.x_time (show (r,N) ∈ _ from ⟨hsub hr,mem_univ _⟩)).sub
      (p.step_branch.x_time ⟨hsub hr,mem_univ _⟩)
  have hc : DifferentiableOn ℝ W (Icc 1 A) :=
    fun r hr => (hd r hr).differentiableAt.differentiableWithinAt
  obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope W hA hc.continuousOn (hc.mono Ioo_subset_Icc_self)
  have hi := Ioo_subset_Icc_self ht
  refine ⟨t,hsub hi,ht.1.le,?_⟩
  rw [← (hd t hi).deriv,he,div_le_iff₀ (sub_pos.mpr hA)]
  have hb (r : ℝ) (hr : r ∈ Icc 1 A) : W r ∈ Icc 0 (2*N/m) :=
    p.step_width (hsub hr) hN hm (hf r (Ioo_subset_Ioc_self (hsub hr)))
  exact (sub_le_self _ (hb 1 (left_mem_Icc.mpr hA.le)).1).trans
    ((hb A (right_mem_Icc.mpr hA.le)).2.trans hδ)

end Autonomous

end FrontSelection
