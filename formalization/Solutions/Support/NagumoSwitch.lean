module

public import Solutions.Support.NagumoStep

/-! # Existence and uniqueness for both switch equations -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

namespace Nagumo

def early (k s : ℝ) := (qN-k)*s*(s/(2*qN)-k)
def late (k s : ℝ) := s*(nagumoRoot s-k)^2

variable {B k d r s : ℝ}

lemma root_mono : StrictMonoOn nagumoRoot (Ici 0) := by
  intro r hr s _ hrs
  exact Real.sqrt_lt_sqrt (div_nonneg hr (by norm_num)) (by linarith)

lemma root_ge (hk : 0 < k) : k ≤ nagumoRoot s ↔ 2*k^2 ≤ s := by
  rw [nagumoRoot,Real.le_sqrt' hk]
  constructor <;> intro <;> linarith

lemma root_start (hk : 0 < k) : nagumoRoot (2*k^2) = k := by
  rw [nagumoRoot,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),Real.sqrt_sq hk.le]

lemma early_eq (k s : ℝ) : early k s = (qN-k)/(2*qN)*s*(s-2*qN*k) := by
  have := pos
  unfold early
  field_simp

lemma early_one (k : ℝ) : early k 1 = (qN-k)^2 := by
  have := pos
  have he : 1/(2*qN) = qN := by
    rw [div_eq_iff (by positivity)]
    nlinarith [square]
  rw [early,he]
  ring

lemma late_one (k : ℝ) : late k 1 = (qN-k)^2 := by rw [late,root_one,one_mul]

lemma early_mono (hk : 0 < k) (h : k < qN) : StrictMonoOn (early k) (Ici (2*qN*k)) := by
  have hp := pos
  intro r hr s _ hrs
  rw [early_eq,early_eq]
  have hc : 0 < (qN-k)/(2*qN) := by have := sub_pos.mpr h; positivity
  have hr' : 2*qN*k ≤ r := hr
  have hs : 0 < s := lt_of_le_of_lt (by positivity) (hr'.trans_lt hrs)
  exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
    (mul_le_mul_of_nonneg_left hrs.le hc.le) (by linarith)
    (sub_nonneg.mpr hr') (mul_pos hc hs)

lemma late_mono (hk : 0 < k) : StrictMonoOn (late k) (Ici (2*k^2)) := by
  intro r hr s _ hrs
  have hr' : 2*k^2 ≤ r := hr
  have hp := lt_of_lt_of_le (by positivity) hr'
  have he : nagumoRoot r < nagumoRoot s :=
    root_mono hp.le (hp.trans hrs).le hrs
  have hh := sub_nonneg.mpr ((root_ge hk).mpr hr')
  exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hrs.le
    (pow_lt_pow_left₀ (sub_lt_sub_right he _) hh (by norm_num)) (sq_nonneg _) (hp.trans hrs)

/-- The lower endpoint for the second equation depends on which side
of the constant exponent the tail rate lies. -/
lemma late_base (hB : 0 ≤ B) (hk : 0 < k) (h : ¬ (k < qN ∧ B ≤ (qN-k)^2)) :
    late k (max 1 (2*k^2)) ≤ B := by
  rcases lt_or_ge k qN with he|he
  · rw [max_eq_left (by nlinarith [square]),late_one]
    exact le_of_not_ge fun hw => h ⟨he,hw⟩
  rw [max_eq_right (by nlinarith [square,pos]),late,root_start hk]
  simpa using hB

lemma late_unbounded (hk : 0 < k) (B : ℝ) : ∃ s ≥ max 1 (2*k^2), B ≤ late k s := by
  let s := max B (2*(k+1)^2)
  have hs : 2*(k+1)^2 ≤ s := le_max_right _ _
  have hr : k+1 ≤ nagumoRoot s := (root_ge (by linarith)).mpr hs
  have hs' : 1 ≤ s := by nlinarith
  exact ⟨s,max_le hs' (by nlinarith), (le_max_left _ _).trans
    (le_mul_of_one_le_right (by linarith : 0 ≤ s) (by nlinarith))⟩

lemma unique_switch (hB : 0 ≤ B) (hk : 0 < k) : ∃! d, Switch B k d := by
  unfold Switch
  by_cases h : k < qN ∧ B ≤ (qN-k)^2
  · simp only [ite_eq_left h]
    have hp := pos
    have hs : 2*qN*k ≤ 1 := by nlinarith [h.1,square]
    have hc : Continuous (early k) := by unfold early; fun_prop
    obtain ⟨d,hd,he⟩ := intermediate_value_Icc hs hc.continuousOn
      (show B ∈ Icc (early k (2*qN*k)) (early k 1) from
        ⟨by simpa [early_eq] using hB,by rw [early_one]; exact h.2⟩)
    exact ⟨d,⟨hd,he⟩,fun _ hy => (early_mono hk h.1).injOn hy.1.1 hd.1
      (hy.2.trans he.symm)⟩
  simp only [ite_eq_right h]
  obtain ⟨s,hs,hs'⟩ := late_unbounded hk B
  have hc : Continuous (late k) := by unfold late nagumoRoot; fun_prop
  obtain ⟨d,hd,he⟩ := intermediate_value_Icc hs hc.continuousOn
    (show B ∈ Icc (late k (max 1 (2*k^2))) (late k s) from ⟨late_base hB hk h,hs'⟩)
  exact ⟨d,⟨hd.1,he⟩,fun _ hy => (late_mono hk).injOn
    ((le_max_right _ _).trans hy.1) ((le_max_right _ _).trans hd.1) (hy.2.trans he.symm)⟩

end Nagumo

end FrontSelection
