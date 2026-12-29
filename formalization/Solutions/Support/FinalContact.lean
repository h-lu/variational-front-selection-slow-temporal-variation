module

public import Solutions.Support.PayoffLines

/-! # An interior contact before the last visible segment -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {s r t ξ l h k : ℝ} {X : Scalar} {H : Cost}

lemma final_contact (e : Emission X H s r l h)
    (hc : ContinuousOn X (Icc r s)) (hm : MonotoneOn X (Icc r s))
    (hl : X r ≤ l) (hl' : l < ξ) (hx : X s < ξ) (hne : ¬Visible X H s ξ r l h) :
    ∃ t ∈ Ioo r s, ∃ k > (0:ℝ), 2*k*(s-t) = ξ-X t ∧
      l + 2*k*(t-r) ≤ X t ∧
      (∀ y ∈ Icc r t, X y + 2*k*(t-y) ≤ X t) ∧
      Visible X H s ξ t (X t) 0 := by
  have hrs := e.2.1
  let f := fun t => (s-t)/(ξ-X t)
  have hi (y) (hy : y ∈ Icc r s) := sub_pos.mpr
    ((hm hy (right_mem_Icc.mpr hrs.le) hy.2).trans_lt hx)
  have hf : ContinuousOn f (Icc r s) := (continuousOn_const.sub continuousOn_id).div
    (continuousOn_const.sub hc) (fun _ hy => (hi _ hy).ne')
  obtain ⟨t,ht,ht'⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hrs.le) hf
  have h₁ : (s-r)/(ξ-l) < f t := by
    by_contra! hh
    refine hne (visible_iff.mpr ⟨e,hl'.le,fun y hy => ?_⟩)
    have he : (s-y)/(ξ-X y) ≤ (s-r)/(ξ-l) := (ht' hy).trans hh
    have h₂ : (s-y)*(ξ-l) ≤ (s-r)*(ξ-X y) :=
      (div_le_div_iff₀ (hi _ hy) (sub_pos.mpr hl')).mp he
    have h₃ := lineRate_eq hrs ξ l
    apply le_of_mul_le_mul_right _ (sub_pos.mpr hrs)
    linarith only [h₂,congrArg ((y-r)* ·) h₃]
  have ht₁ := ht.1.lt_of_ne (by
    rintro rfl
    exact h₁.not_ge (div_le_div_of_nonneg_left (sub_nonneg.mpr hrs.le)
      (sub_pos.mpr hl') (sub_le_sub_left hl _)))
  have ht₂ := ht.2.lt_of_ne (by
    rintro rfl
    simp only [f,sub_self,zero_div] at h₁
    exact h₁.not_ge (div_nonneg (sub_nonneg.mpr hrs.le) (sub_nonneg.mpr hl'.le)))
  let k := lineRate s ξ t (X t)
  have h₂ : 2*k*(s-t) = ξ-X t := lineRate_eq ht₂ ξ (X t)
  have hk : 0 < k := div_pos (hi _ ht) (mul_pos zero_lt_two (sub_pos.mpr ht₂))
  have h₃ (y) (hy : y ∈ Icc r s) : 2*k*(s-y) ≤ ξ-X y := by
    have hh : (s-y)/(ξ-X y) ≤ (s-t)/(ξ-X t) := ht' hy
    apply le_of_mul_le_mul_right _ (sub_pos.mpr ht₂)
    linarith only [(div_le_div_iff₀ (hi _ hy) (hi _ ht)).mp hh,congrArg ((s-y)* ·) h₂]
  refine ⟨t,⟨ht₁,ht₂⟩,k,hk,h₂,?_,?_,?_⟩
  · apply le_of_mul_le_mul_right _ (sub_pos.mpr ht₂)
    linarith only [(div_lt_div_iff₀ (sub_pos.mpr hl') (hi _ ht)).mp h₁,congrArg ((t-r)* ·) h₂]
  · intro y hy
    linarith only [h₂,h₃ y (Icc_subset_Icc_right ht.2 hy)]
  refine visible_iff.mpr ⟨⟨e.1.trans ht.1,ht₂,.inl ⟨rfl,rfl⟩⟩,(sub_pos.mp (hi _ ht)).le,?_⟩
  intro y hy
  change _ ≤ X t+2*k*(y-t)
  linarith only [h₂,h₃ y (Icc_subset_Icc_left ht.1 hy)]

end FrontSelection
