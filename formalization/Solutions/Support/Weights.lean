module

public import Solutions.Support.LinearDual

/-! # Endpoint values and integration against decreasing weights -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {r s x u v : ℝ} {k F : Scalar}

lemma ac_subinterval (hf : AbsolutelyContinuousOnInterval F r s)
    (hu : u ∈ Icc r s) (hv : v ∈ Icc r s) : AbsolutelyContinuousOnInterval F u v :=
  hf.mono (by rw [uIcc_of_le (hu.1.trans hu.2)]; exact uIcc_subset_Icc hu hv)

lemma ac_lip {L : ℝ≥0} (hf : LipschitzOnWith L F (Icc r s)) (hrs : r ≤ s) :
    AbsolutelyContinuousOnInterval F r s :=
  LipschitzOnWith.absolutelyContinuousOnInterval (by rwa [uIcc_of_le hrs] :
    LipschitzOnWith L F (uIcc r s))

namespace Weight

variable (hk : Weight r s k) (hrs : r < s)
include hk hrs

lemma initial :
    IsLUB (k '' Ioo r s) (initialWeight k r) ∧ initialWeight k r ≤ k r := by
  have hu : k r ∈ upperBounds (k '' Ioo r s) := by
    rintro _ ⟨x,hx,rfl⟩
    exact hk.1 (left_mem_Icc.mpr hrs.le) (Ioo_subset_Icc_self hx) hx.1.le
  have hn := nonempty_Ioo.mpr hrs
  have hl := isLUB_csSup (hn.image k) ⟨_,hu⟩
  rw [initialWeight,(AntitoneOn.tendsto_nhdsWithin_Ioo_right hn
    (hk.1.mono Ioo_subset_Icc_self) ⟨_,hu⟩).limUnder_eq]
  exact ⟨hl,hl.2 hu⟩

lemma final :
    IsGLB (k '' Ioo r s) (finalWeight k s) ∧ k s ≤ finalWeight k s := by
  have hu : k s ∈ lowerBounds (k '' Ioo r s) := by
    rintro _ ⟨x,hx,rfl⟩
    exact hk.1 (Ioo_subset_Icc_self hx) (right_mem_Icc.mpr hrs.le) hx.2.le
  have hn := nonempty_Ioo.mpr hrs
  have hl := isGLB_csInf (hn.image k) ⟨_,hu⟩
  rw [finalWeight,(AntitoneOn.tendsto_nhdsWithin_Ioo_left hn
    (hk.1.mono Ioo_subset_Icc_self) ⟨_,hu⟩).limUnder_eq]
  exact ⟨hl,hl.2 hu⟩

lemma order : finalWeight k s ≤ initialWeight k r := by
  obtain ⟨x,hx⟩ := nonempty_Ioo.mpr hrs
  exact ((hk.final hrs).1.1 ⟨x,hx,rfl⟩).trans ((hk.initial hrs).1.1 ⟨x,hx,rfl⟩)

lemma mul_int (hi : IntervalIntegrable F volume r s) :
    IntervalIntegrable (fun t => k t * F t) volume r s := by
  have hw := anti_int hk.1 hrs.le
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hrs.le] at hi hw ⊢
  apply hi.bdd_mul (c := k r) hw.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (hk.2 x hx)]
  exact hk.1 (left_mem_Icc.mpr hrs.le) hx hx.1

lemma sq_int : IntervalIntegrable (fun t => (k t)^2) volume r s := by
  simp_rw [sq]
  exact hk.mul_int hrs (anti_int hk.1 hrs.le)

lemma by_parts (hf : AbsolutelyContinuousOnInterval F r s)
    (hp : ∀ x ∈ Icc r s, 0 ≤ F x) :
    finalWeight k s * F s - initialWeight k r * F r ≤ ∫ x in r..s, k x * deriv F x := by
  let b := finalWeight k s
  let a := initialWeight k r
  let w x := min a (max b (k x)) - b
  have ha : AntitoneOn w (Icc r s) := fun _ hx _ hy hxy =>
    sub_le_sub (min_le_min le_rfl (max_le_max le_rfl (hk.1 hx hy hxy))) le_rfl
  have he : w s = 0 := by
    unfold w
    rw [max_eq_left (hk.final hrs).2,min_eq_right (hk.order hrs),sub_self]
  obtain ⟨z,hz,h⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg_of_antitoneOn
    hrs.le he.ge ha hf.intervalIntegrable_deriv
  have hwr : w r = a - b := by
    unfold w
    rw [min_eq_left ((hk.initial hrs).2.trans (le_max_right _ _))]
  have hi : EqOn (fun x => w x * deriv F x)
      (fun x => k x * deriv F x - b * deriv F x) (Ioo r s) := by
    intro t ht
    dsimp [w]
    rw [max_eq_right (show b ≤ k t from (hk.final hrs).1.1 ⟨t,ht,rfl⟩),
      min_eq_right (show k t ≤ a from (hk.initial hrs).1.1 ⟨t,ht,rfl⟩),sub_mul]
  rw [integral_congr_inside hrs.le hi,
    intervalIntegral.integral_sub (hk.mul_int hrs hf.intervalIntegrable_deriv)
      (hf.intervalIntegrable_deriv.const_mul _),
    intervalIntegral.integral_const_mul,hf.integral_deriv_eq_sub,hwr,
    (ac_subinterval hf (left_mem_Icc.mpr hrs.le) hz).integral_deriv_eq_sub] at h
  change b * F s - a * F r ≤ _
  linarith only [h,mul_nonneg (sub_nonneg.mpr (show b ≤ a from hk.order hrs)) (hp z hz)]

end Weight

end FrontSelection
