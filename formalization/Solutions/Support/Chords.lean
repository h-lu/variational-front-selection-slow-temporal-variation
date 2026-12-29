module

public import Solutions.Support.Primitive
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-! # Increasing growth, strict chord merger and endpoint derivatives -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {S u r s : ℝ} {a : Scalar}

lemma average_mul (a : Scalar) (r s : ℝ) :
    average a r s * (s-r) = primitive a s - primitive a r := by
  by_cases h : r = s
  · simp [h]
  rw [average, ite_eq_right h, div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm h))]

lemma average_witness (ha : ContinuousOn a (Icc 0 S)) (hr : 0 ≤ r) (hrs : r < s) (hs : s ≤ S) :
    ∃ v ∈ Ioo r s, a v = average a r s := by
  rw [average, ite_eq_right hrs.ne]
  exact exists_hasDerivAt_eq_slope _ _ hrs
    ((primitive_continuous ha).mono (Icc_subset_Icc hr hs))
    (fun _ h => primitive_deriv_interior ha (Ioo_subset_Ioo hr hs h))

lemma average_bounds (ha : ContinuousOn a (Icc 0 S)) (hm : MonotoneOn a (Icc 0 S))
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s ≤ S) :
    a r ≤ average a r s ∧ average a r s ≤ a s := by
  rcases hrs.eq_or_lt with h|h
  · simp [h, average]
  obtain ⟨v,hv,eq⟩ := average_witness ha hr h hs
  rw [← eq]
  have hv' := Ioo_subset_Icc_self (Ioo_subset_Ioo hr hs hv)
  exact ⟨hm ⟨hr, hrs.trans hs⟩ hv' hv.1.le, hm hv' ⟨hr.trans hrs, hs⟩ hv.2.le⟩

lemma average_strict_bounds (ha : ContinuousOn a (Icc 0 S)) (hm : StrictMonoOn a (Icc 0 S))
    (hr : 0 ≤ r) (hrs : r < s) (hs : s ≤ S) :
    a r < average a r s ∧ average a r s < a s := by
  obtain ⟨v,hv,eq⟩ := average_witness ha hr hrs hs
  rw [← eq]
  have hv' := Ioo_subset_Icc_self (Ioo_subset_Ioo hr hs hv)
  exact ⟨hm ⟨hr, hrs.le.trans hs⟩ hv' hv.1, hm hv' ⟨hr.trans hrs.le, hs⟩ hv.2⟩

lemma average_mono_right (ha : ContinuousOn a (Icc 0 S)) (hm : MonotoneOn a (Icc 0 S))
    (hu : 0 ≤ u) (hur : u ≤ r) (hrs : r < s) (hs : s ≤ S) :
    average a u r ≤ average a u s := by
  have h := (average_bounds ha hm hu hur (hrs.le.trans hs)).2.trans
    (average_bounds ha hm (hu.trans hur) hrs.le hs).1
  apply le_of_mul_le_mul_right _ (sub_pos.mpr (hur.trans_lt hrs))
  linarith only [mul_le_mul_of_nonneg_right h (sub_pos.mpr hrs).le,
    average_mul a u r, average_mul a r s, average_mul a u s]

lemma average_strict_right (ha : ContinuousOn a (Icc 0 S)) (hm : StrictMonoOn a (Icc 0 S))
    (hu : 0 ≤ u) (hur : u ≤ r) (hrs : r < s) (hs : s ≤ S) :
    average a u r < average a u s := by
  have h := (average_bounds ha hm.monotoneOn hu hur (hrs.le.trans hs)).2.trans_lt
    (average_strict_bounds ha hm (hu.trans hur) hrs hs).1
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr (hur.trans_lt hrs)).le
  linarith only [mul_lt_mul_of_pos_right h (sub_pos.mpr hrs),
    average_mul a u r, average_mul a r s, average_mul a u s]

lemma chordRoot_sq (h : 0 ≤ average a r s) : chordRoot a r s ^ 2 = average a r s :=
  Real.sq_sqrt h

lemma chordRoot_budget (h : 0 ≤ average a r s) :
    chordRoot a r s ^ 2 * (s-r) = primitive a s - primitive a r := by
  rw [chordRoot_sq h, average_mul]

lemma chord_of_monotone (ha : ContinuousOn a (Icc 0 S)) (hm : MonotoneOn a (Icc 0 S))
    (hr : 0 ≤ r) (hrs : r < s) (hs : s ≤ S) (hp : 0 ≤ a r) :
    Chord a r s 0 (chordRoot a r s) := by
  have h := hp.trans (average_bounds ha hm hr hrs.le hs).1
  refine ⟨hrs, Real.sqrt_nonneg _, ?_, by rw [sub_zero, chordRoot_budget h], ?_⟩
  · rw [sub_zero, ← average_mul]
    exact mul_nonneg h (sub_pos.mpr hrs).le
  · intro v hv
    rw [sub_zero, ← average_mul, chordRoot_sq h]
    exact mul_le_mul_of_nonneg_right (average_mono_right ha hm hr hv.1.le hv.2 hs)
      (sub_pos.mpr hv.1).le

lemma linear_strict_merge (ha : ContinuousOn a (Icc 0 S)) (hm : StrictMonoOn a (Icc 0 S))
    (hu : 0 ≤ u) (hur : u < r) (hrs : r < s) (hs : s ≤ S) (hp : 0 ≤ a u) :
    linear a u r + linear a r s < linear a u s := by
  obtain ⟨h₁,h₂⟩ := average_strict_bounds ha hm hu hur (hrs.le.trans hs)
  have h₃ := (average_strict_bounds ha hm (hu.trans hur.le) hrs hs).1
  have h₄ := (average_strict_bounds ha hm hu (hur.trans hrs) hs).1
  have hlt : chordRoot a u r < chordRoot a r s :=
    Real.sqrt_lt_sqrt (hp.trans h₁.le) (h₂.trans h₃)
  have m := mul_pos (mul_pos (sub_pos.mpr hur) (sub_pos.mpr hrs)) (sq_pos_of_pos (sub_pos.mpr hlt))
  have sq : ((r-u)*chordRoot a u r + (s-r)*chordRoot a r s)^2 <
      ((s-u)*chordRoot a u s)^2 := by
    linear_combination
      m + (s-u) * chordRoot_budget (hp.trans h₁.le)
        + (s-u) * chordRoot_budget (hp.trans ((h₁.trans h₂).trans h₃).le)
        - (s-u) * chordRoot_budget (hp.trans h₄.le)
  have hn : 0 ≤ (s-u)*chordRoot a u s :=
    mul_nonneg (sub_pos.mpr (hur.trans hrs)).le (Real.sqrt_nonneg _)
  have h := lt_of_pow_lt_pow_left₀ 2 hn sq
  unfold linear
  linarith only [h]

lemma average_deriv_right (ha : ContinuousOn a (Icc 0 S))
    (hr : 0 ≤ r) (hrs : r < s) (hs : s ≤ S) :
    HasDerivWithinAt (average a r) ((a s - average a r s) / (s-r)) (Ioc r S) s := by
  have hd := (primitive_deriv ha ⟨hr.trans hrs.le,hs⟩).mono
    (show Ioc r S ⊆ Icc 0 S from fun _ h => ⟨hr.trans h.1.le,h.2⟩)
  have h := (hd.sub_const (primitive a r)).div
    ((hasDerivWithinAt_id s (Ioc r S)).sub_const r) (sub_ne_zero.mpr hrs.ne')
  have e : (a s * (s-r) - (primitive a s - primitive a r) * 1) / (s-r)^2 =
      (a s - average a r s) / (s-r) := by
    rw [← average_mul]
    field_simp
  simp only [id_eq, e] at h
  exact h.congr (fun v hv => ite_eq_right hv.1.ne) (ite_eq_right hrs.ne)

lemma average_deriv_left (ha : ContinuousOn a (Icc 0 S))
    (hr : 0 ≤ r) (hrs : r < s) (hs : s ≤ S) :
    HasDerivWithinAt (fun v => average a v s) ((average a r s - a r) / (s-r)) (Ico 0 s) r := by
  have hd := (primitive_deriv ha ⟨hr,hrs.le.trans hs⟩).mono
    (show Ico 0 s ⊆ Icc 0 S from fun _ h => ⟨h.1,h.2.le.trans hs⟩)
  have h := (hd.const_sub (primitive a s)).div
    ((hasDerivWithinAt_id r (Ico 0 s)).const_sub s) (sub_ne_zero.mpr hrs.ne')
  have e : (-a r * (s-r) - (primitive a s - primitive a r) * -1) / (s-r)^2 =
      (average a r s - a r) / (s-r) := by
    rw [← average_mul]
    field_simp
    ring
  simp only [id_eq, e] at h
  exact h.congr (fun v hv => ite_eq_right hv.2.ne) (ite_eq_right hrs.ne)

lemma linear_deriv_right (ha : ContinuousOn a (Icc 0 S))
    (hr : 0 ≤ r) (hrs : r < s) (hs : s ≤ S) (hp : 0 < average a r s) :
    HasDerivWithinAt (linear a r) (arrival a s (chordRoot a r s)) (Ioc r S) s := by
  have hd := ((hasDerivWithinAt_id s (Ioc r S)).sub_const r).const_mul 2
  have h := hd.mul ((average_deriv_right ha hr hrs hs).sqrt hp.ne')
  have hk : 0 < chordRoot a r s := Real.sqrt_pos.mpr hp
  convert h using 1
  · rfl
  change arrival a s (chordRoot a r s) = 2 * 1 * chordRoot a r s +
    2 * (s-r) * ((a s - average a r s) / (s-r) / (2 * chordRoot a r s))
  unfold arrival
  rw [← chordRoot_sq hp.le]
  field_simp
  ring

lemma linear_deriv_left (ha : ContinuousOn a (Icc 0 S))
    (hr : 0 ≤ r) (hrs : r < s) (hs : s ≤ S) (hp : 0 < average a r s) :
    HasDerivWithinAt (fun v => linear a v s) (-(arrival a r (chordRoot a r s))) (Ico 0 s) r := by
  have hd := ((hasDerivWithinAt_id r (Ico 0 s)).const_sub s).const_mul 2
  have h := hd.mul ((average_deriv_left ha hr hrs hs).sqrt hp.ne')
  have hk : 0 < chordRoot a r s := Real.sqrt_pos.mpr hp
  convert h using 1
  · rfl
  change -arrival a r (chordRoot a r s) = 2 * -1 * chordRoot a r s +
    2 * (s-r) * ((average a r s - a r) / (s-r) / (2 * chordRoot a r s))
  unfold arrival
  rw [← chordRoot_sq hp.le]
  field_simp
  ring

end FrontSelection
