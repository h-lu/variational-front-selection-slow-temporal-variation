module

public import Solutions.Support.PowerMedium
public import Solutions.Support.EarlyPath

/-! # The power-law launch test from tangent-line remainders -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

namespace Power

variable {α r s S : ℝ}

def slope (α r : ℝ) := α*r^(α-1)

lemma growth_deriv (α : ℝ) (hr : 0 < r) : HasDerivAt (powerGrowth α) (slope α r) r :=
  Real.hasDerivAt_rpow_const (.inl hr.ne')

lemma slope_sign (hα : 0 < α) (hn : α ≠ 1) (hr : 0 < r) (hrs : r < s) :
    0 < (α-1)*(slope α s-slope α r) := by
  unfold slope
  rcases lt_or_gt_of_ne hn with h|h
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr h) (sub_neg.mpr
      (mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg hr hrs (by linarith)) hα))
  exact mul_pos (sub_pos.mpr h) (sub_pos.mpr
    (mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hr.le hrs (by linarith)) hα))

lemma tangent_sign (hα : 0 < α) (hn : α ≠ 1) (hr : 0 < r) (hrs : r < s) :
    0 < (α-1)*(powerGrowth α s-powerGrowth α r-slope α r*(s-r)) := by
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (powerGrowth α) (slope α) hrs
    (continuous hα).continuousOn (fun _ ht => growth_deriv _ (hr.trans ht.1))
  rw [eq_div_iff (sub_ne_zero.mpr hrs.ne')] at he
  rw [← he,← sub_mul,← mul_assoc]
  exact mul_pos (slope_sign hα hn hr ht.1) (sub_pos.mpr hrs)

lemma average_sign (hα : 0 < α) (hn : α ≠ 1) (hr : 0 < r) (hrs : r < s) :
    (α-1)*(slope α r/2-(average (powerGrowth α) r s-powerGrowth α r)/(s-r)) < 0 := by
  let a := powerGrowth α
  let F := fun x => (α-1)*(primitive a x - primitive a r - a r*(x-r)
    - slope α r/2*(x-r)^2)
  have hc : ContinuousOn a (Icc 0 s) := (continuous hα).continuousOn
  have hf : StrictMonoOn F (Icc r s) := by
    have hp := (primitive_continuous hc).mono (Icc_subset_Icc_left hr.le)
    refine strictMono_deriv (by unfold F; fun_prop) ?_
    intro x hx
    have hd := primitive_deriv_interior hc (show x ∈ Ioo 0 s from ⟨hr.trans hx.1,hx.2⟩)
    have h₁ := (hasDerivAt_id' x).sub_const r
    refine ⟨_,?_,tangent_sign hα hn hr hx.1⟩
    convert! (((hd.sub_const _).sub (h₁.const_mul _)).sub
      ((h₁.pow 2).const_mul _)).const_mul (α-1) using 1
    unfold a
    ring
  have he := hf (left_mem_Icc.mpr hrs.le) (right_mem_Icc.mpr hrs.le) hrs
  have hi : 0 < F s := by simpa only [F,sub_self,mul_zero,zero_pow (by decide : 2 ≠ 0)] using he
  unfold F a at hi
  rw [← average_mul] at hi
  field_simp
  apply lt_of_mul_lt_mul_right _ (sub_nonneg.mpr hrs.le)
  linarith only [hi]

lemma launch (hα : 0 < α) (hn : α ≠ 1) (hr : 0 < r) (hrs : r < s) :
    ∃ v, HasDerivAt (fun z => testG (growth (powerG α)) (powerExponent α) z s) v r ∧
      (α-1)*v < 0 := by
  rw [growth_eq]
  have hd := (average_deriv_left (continuous hα).continuousOn hr.le hrs le_rfl).hasDerivAt
    (Ico_mem_nhds hr hrs)
  have hb : HasDerivAt (fun z => powerExponent α z ^ 2) (slope α r/2) r := by
    apply (((growth_deriv α hr).const_add 1).div_const 2).congr_of_eventuallyEq
    exact eventually_of_mem (Ici_mem_nhds hr) fun _ hz => square _ hz
  exact ⟨_,hb.sub hd,average_sign hα hn hr hrs⟩

lemma negative (hα : 1 < α) (S : ℝ) :
    LaunchSign S 1 (growth (powerG α)) (powerExponent α) false := by
  intro s _ r hr
  obtain ⟨v,hd,hv⟩ := launch (one_pos.trans hα) hα.ne' hr.1 (lt_min_iff.mp hr.2).1
  exact ⟨v,hd,neg_of_mul_neg_right hv (sub_nonneg.mpr hα.le)⟩

lemma positive (hα : 0 < α) (h : α < 1) (S : ℝ) :
    LaunchSign S 1 (growth (powerG α)) (powerExponent α) true := by
  intro s _ r hr
  obtain ⟨v,hd,hv⟩ := launch hα h.ne hr.1 (lt_min_iff.mp hr.2).1
  exact ⟨v,hd,pos_of_mul_neg_right hv (sub_nonpos.mpr h.le)⟩


lemma testR_eq (hα : 0 < α) (hs : 0 < s) :
    testR (growth (powerG α)) (powerExponent α) s =
      powerGrowth α s*((2*α+1)*powerGrowth α s-1)/(2*(α+1)) := by
  rw [testR,growth_eq,square α hs.le,average_zero hα hs]
  field_simp
  ring

lemma sign_change (hα : 0 < α) :
    SignChange (testR (growth (powerG α)) (powerExponent α)) 0 1 := by
  let F := fun s => (2*α+1)*powerGrowth α s-1
  have hm : StrictMonoOn F (Icc 0 1) := fun _ hx _ hy h =>
    sub_lt_sub_right (mul_lt_mul_of_pos_left (increasing hα hx.1 hy.1 h)
      (by positivity)) 1
  have hc : Continuous F := (continuous_const.mul (continuous hα)).sub continuous_const
  have hl : F 0 < 0 := by simp [F,powerGrowth,Real.zero_rpow hα.ne']
  have hu : 0 < F 1 := by simp [F,powerGrowth,hα]
  obtain ⟨d,hd,he⟩ := intermediate_value_Icc zero_le_one hc.continuousOn
    (show 0 ∈ Icc _ _ from ⟨hl.le,hu.le⟩)
  have hd' : d ∈ Ioo (0:ℝ) 1 := by
    exact ⟨hd.1.lt_of_ne (fun h => hl.ne (h.symm ▸ he)),hd.2.lt_of_ne
      (fun h => hu.ne' (h ▸ he))⟩
  have ht (s : ℝ) (hs : 0 < s) : 0 < powerGrowth α s := Real.rpow_pos_of_pos hs _
  refine ⟨d,hd',?_,fun s hs => ?_,fun s hs => ?_⟩
  · rw [testR_eq hα hd'.1,show (2*α+1)*powerGrowth α d-1 = 0 from he,mul_zero,zero_div]
  · rw [testR_eq hα hs.1]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (ht _ hs.1)
      ((hm (Ioo_subset_Icc_self (Ioo_subset_Ioo_right hd.2 hs)) hd hs.2).trans_eq he))
      (by positivity)
  have hs' := hd'.1.trans hs.1
  rw [testR_eq hα hs']
  exact div_pos (mul_pos (ht _ hs') (he.symm.trans_lt
    (hm hd ⟨hs'.le,hs.2.le⟩ hs.1))) (by positivity)

lemma early (hα : 0 < α) (h : α < 1) (hS : 1 < S) :
    Early S 1 (powerGrowth α) (powerExponent α) (stepPath (powerG α)) := by
  rw [← growth_eq]
  exact (ramp hα hS).positive_test (positive hα h S) (sign_change hα)

end Power

end FrontSelection
