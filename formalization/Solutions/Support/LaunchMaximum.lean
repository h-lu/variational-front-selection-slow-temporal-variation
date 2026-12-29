module

public import Solutions.Support.Ramp

/-! # Maximum over launches at or before the crossing -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

namespace Ramp

variable {S sf r s t : ℝ} {g : Medium} {b : Scalar} (R : Ramp S sf g b)
include R

/-- Applies also to a flat objective, as in the linear power ramp. -/
lemma pre_path (h : ∀ s ∈ Ioc 0 sf, ∀ r ∈ Icc 0 s,
    objective (growth g) b s r ≤ continued (growth g) b s) :
    EqOn (stepPath g) (continued (growth g) b) (Icc 0 sf) := by
  intro s hs
  refine le_antisymm (path_upper (Y := continued (growth g) b) hs.1 (by simp [continued]) ?_ ?_)
    (R.step_ge hs)
  · intro r t hr hrt ht
    rw [R.wave_before ⟨hr,hrt.le⟩ (ht.trans hs.2)]
    linarith
  intro r t l p k hr ht hl hk
  obtain ⟨rfl,rfl⟩ := launch_step hl
  have hkt : k = chordRoot (growth g) r t := by
    rw [chordRoot,average,ite_eq_right hk.1.ne, ← sub_zero
      (primitive (growth g) t - primitive (growth g) r),← hk.2.2.2.1,
      mul_div_cancel_right₀ _ (sub_ne_zero.mpr hk.1.ne'), Real.sqrt_sq hk.2.1]
  rw [hkt,zero_add,mul_right_comm]
  exact h t ⟨hr.trans_lt hk.1,ht.trans hs.2⟩ r ⟨hr,hk.1.le⟩

lemma wave_split (hr : 0 ≤ r) (hrf : r ≤ sf) (hs : s ∈ Icc sf S) :
    (∫ x in r..s, leastSpeed g x) ≤
    continued (growth g) b sf - continued (growth g) b r + linear (growth g) sf s := by
  have hf := Ioo_subset_Icc_self R.transition
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (window_integrable R.geo.2.2.1 ⟨hr,hrf.trans hf.2⟩ hf)
    (window_integrable R.geo.2.2.1 hf ⟨hf.1.trans hs.1,hs.2⟩),
    R.wave_before ⟨hr,hrf⟩ le_rfl]
  exact add_le_add le_rfl (R.wave_after ⟨le_rfl,hs.1⟩ hs.2)

lemma sums_post (hpre : EqOn (stepPath g) (continued (growth g) b) (Icc 0 sf))
    (hs : s ≤ S) {y : ℝ} (hy : y ∈ sums (growth g) (leastSpeed g) stepCost 0 0 0 s)
    (hfs : sf ≤ s) :
    ∃ r ∈ Icc 0 sf, y ≤ objective (growth g) b s r := by
  revert hfs
  refine sums_induction (P := fun t z => sf ≤ t →
    ∃ r ∈ Icc 0 sf, z ≤ objective (growth g) b t r) hy ?_ ?_
  · intro h
    exact False.elim (R.transition.1.not_ge h)
  intro r t z w i hr ht hseg hz ih hft
  have ht' := ht.trans hs
  have hrt := hseg.1.le
  have hlinear : w = (∫ x in r..t, leastSpeed g x) ∨ w = linear (growth g) r t := by
    rcases hseg.2 with h|⟨l,p,k,hl,_,hk,_,e⟩
    · exact .inl h
    obtain ⟨rfl,rfl⟩ := launch_step hl
    right
    rw [e, linear,chordRoot,average,ite_eq_right hk.1.ne,← sub_zero
      (primitive (growth g) t - primitive (growth g) r),← hk.2.2.2.1,
      mul_div_cancel_right₀ _ (sub_ne_zero.mpr hk.1.ne'), Real.sqrt_sq hk.2.1,zero_add,
      mul_right_comm]
  rcases le_total r sf with h|h
  · have hz' : z ≤ continued (growth g) b r :=
      ((path_lub R.geo step_floor ⟨hr,hrt.trans ht'⟩).1 hz).trans_eq (hpre ⟨hr,h⟩)
    rcases hlinear with rfl|rfl
    · refine ⟨sf,right_mem_Icc.mpr R.transition.1.le,?_⟩
      unfold objective
      linarith only [hz',R.wave_split hr h ⟨hft,ht'⟩]
    exact ⟨r,⟨hr,h⟩,add_le_add hz' le_rfl⟩
  obtain ⟨u,hu,hz'⟩ := ih h
  have hw : w ≤ linear (growth g) r t := hlinear.elim
    (fun h' => h'.trans_le (R.wave_after ⟨h,hrt⟩ ht')) (fun h' => h'.le)
  refine ⟨u,hu,?_⟩
  unfold objective at *
  linarith only [hz',hw,R.merge hu.1 (hu.2.trans h) hrt ht']

lemma post_max (hpre : EqOn (stepPath g) (continued (growth g) b) (Icc 0 sf))
    (hs : s ∈ Icc sf S) (hr : r ∈ Icc 0 sf)
    (hmax : ∀ v ∈ Icc 0 sf, objective (growth g) b s v ≤ objective (growth g) b s r) :
    stepPath g s = objective (growth g) b s r ∧
    IsGreatest (objective (growth g) b s '' Icc 0 sf) (stepPath g s) := by
  have eq : stepPath g s = objective (growth g) b s r := by
    refine le_antisymm (csSup_le (sums_nonempty _ _ _ _ _
      (R.transition.1.le.trans hs.1)) ?_) (R.step_objective hr (hr.2.trans hs.1) hs.2)
    intro z hz
    obtain ⟨u,hu,he⟩ := R.sums_post hpre hs.2 hz hs.1
    exact he.trans (hmax u hu)
  refine ⟨eq,⟨r,hr,eq.symm⟩,?_⟩
  rintro _ ⟨v,hv,rfl⟩
  exact (hmax v hv).trans_eq eq.symm

/-- The sign test determines a unique launch. A zero at 0 is assigned to 0. -/
lemma best_start (h : LaunchSign S sf (growth g) b false) (hs : s ∈ Ioc sf S) :
    ∃ r ∈ Ico 0 sf,
      (if testG (growth g) b 0 s ≤ 0 then r = 0
       else UniqueRoot (Ioo 0 sf) (fun v => testG (growth g) b v s) r) ∧
      (∀ v ∈ Icc 0 sf, v < r → 0 < testG (growth g) b v s) ∧
      (∀ v ∈ Icc 0 sf, r < v → testG (growth g) b v s < 0) := by
  have hf := R.transition.1
  have ha := R.g_anti h (show s ∈ Ioc 0 S from ⟨hf.trans hs.1,hs.2⟩)
  rw [min_eq_right hs.1.le] at ha
  by_cases h0 : testG (growth g) b 0 s ≤ 0
  · simp only [ite_eq_left h0]
    exact ⟨0,⟨le_rfl,hf⟩,rfl,fun _ hv h => False.elim (h.not_ge hv.1),
      fun _ hv h => (ha (left_mem_Icc.mpr hf.le) hv h).trans_le h0⟩
  have hn := R.test_late hs
  have hc := (R.g_cont hs.2).mono (Icc_subset_Icc_right hs.1.le)
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc' hf.le hc (show 0 ∈ Icc _ _ from ⟨hn.le,(not_le.mp h0).le⟩)
  have hr0 : 0 < r := hr.1.lt_of_ne (by rintro rfl; exact h0 he.le)
  have hrf : r < sf := hr.2.lt_of_ne (by rintro rfl; exact hn.ne he)
  simp only [ite_eq_right h0]
  exact ⟨r,⟨hr.1,hrf⟩,⟨⟨hr0,hrf⟩,he,fun _ hv hv' =>
      ha.injOn (Ioo_subset_Icc_self hv) hr (hv'.trans he.symm)⟩,
    fun _ hv h => he ▸ ha hv hr h,fun _ hv h => he ▸ ha hr hv h⟩

lemma maximize (hs : s ∈ Ioc sf S) (hr : r ∈ Ico 0 sf)
    (hl : ∀ v ∈ Icc 0 sf, v < r → 0 < testG (growth g) b v s)
    (hu : ∀ v ∈ Icc 0 sf, r < v → testG (growth g) b v s < 0)
    (v : ℝ) (hv : v ∈ Icc 0 sf) (hne : v ≠ r) :
    objective (growth g) b s v < objective (growth g) b s r := by
  have hs' : s ∈ Ioc 0 S := ⟨R.transition.1.trans hs.1,hs.2⟩
  rcases lt_or_gt_of_ne hne with h|h
  · have hm := R.obj_increasing hs' (r := 0) le_rfl
      (le_min (hr.2.trans hs.1).le hr.2.le)
      fun _ h' => hl _ ⟨h'.1.le,h'.2.le.trans hr.2.le⟩ h'.2
    exact hm ⟨hv.1,h.le⟩ (right_mem_Icc.mpr hr.1) h
  have hm := R.obj_decreasing hs' hr.1 (le_min hs.1.le le_rfl)
    fun _ h' => hu _ ⟨hr.1.trans h'.1.le,h'.2.le⟩ h'.1
  exact hm (left_mem_Icc.mpr hr.2.le) ⟨h.le,hv.2⟩ h

end Ramp

end FrontSelection
