module

public import Solutions.Support.Departure

/-! # Optimality of a launch from zero after the crossing of predictions -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

namespace Ramp

variable {g : Medium} {b : Scalar} {s r t d sf S : ℝ} (R : Ramp S sf g b)
include R

lemma wave_overtaking (hd : d ∈ Ioo 0 sf)
    (hvel : ∀ t ∈ Ico d sf,
      branchSpeed (growth g) b t < arrival (growth g) t (chordRoot (growth g) 0 t))
    (hr : d ≤ r) (hrs : r ≤ s) (hs : s ≤ S) :
    linear (growth g) 0 r + (∫ x in r..s, leastSpeed g x) ≤ linear (growth g) 0 s := by
  have hm : MonotoneOn (fun x => linear (growth g) 0 x - primitive (leastSpeed g) x)
      (Icc d S) := by
    refine mono_deriv (((linear_continuous_right R.adm.growth_continuous le_rfl).sub
      (primitive_continuous R.geo.2.2.1)).mono (Icc_subset_Icc_left hd.1.le)) ?_
    intro x hx
    have hx' : x ∈ Ioo 0 S := ⟨hd.1.trans hx.1,hx.2⟩
    refine ⟨_,(R.linear_deriv hx').sub (primitive_deriv_interior R.geo.2.2.1 hx'),sub_nonneg.mpr ?_⟩
    rcases lt_or_ge x sf with h|h
    · exact (R.branch.speed_le R.adm x (Ioo_subset_Icc_self hx')).trans
        (hvel x ⟨hx.1.le,h⟩).le
    rw [R.after ⟨h,hx.2.le⟩]
    exact speed_above (R.adm.growth_nonneg x (Ioo_subset_Icc_self hx'))
      (R.roots le_rfl hx'.1 hx'.2.le).1
  rw [← primitive_sub R.geo.2.2.1 ⟨hd.1.le.trans hr,hrs.trans hs⟩
    ⟨hd.1.le.trans (hr.trans hrs),hs⟩]
  linarith only [hm ⟨hr,hrs.trans hs⟩ ⟨hr.trans hrs,hs⟩ hrs]

lemma paths_of_catch_up (h : LaunchSign S sf (growth g) b true)
    (hd : d ∈ Ioo 0 sf) (he : linear (growth g) 0 d = continued (growth g) b d)
    (hlo : ∀ s ∈ Ioo 0 d, linear (growth g) 0 s < continued (growth g) b s)
    (hhi : ∀ s ∈ Ioc d sf, continued (growth g) b s < linear (growth g) 0 s)
    (hv : ∀ s ∈ Ico d sf,
      branchSpeed (growth g) b s < arrival (growth g) s (chordRoot (growth g) 0 s)) :
    EqOn (stepPath g) (continued (growth g) b) (Icc 0 d) ∧
    EqOn (stepPath g) (linear (growth g) 0) (Icc d S) := by
  let Y (s : ℝ) := if s ≤ d then continued (growth g) b s else linear (growth g) 0 s
  have hb (t : ℝ) (ht : t ≤ d) : Y t = continued (growth g) b t := ite_eq_left ht
  have ha (t : ℝ) (ht : d ≤ t) : Y t = linear (growth g) 0 t := by
    rcases ht.eq_or_lt with h|h
    · subst t
      exact (hb d le_rfl).trans he.symm
    exact ite_eq_right h.not_ge
  have hf := R.transition
  have hdS := hd.2.trans hf.2
  have hbound (s : ℝ) (hs : s ∈ Icc 0 S) : stepPath g s ≤ Y s := by
    refine path_upper hs.1 (by rw [hb 0 hd.1.le]; simp [continued]) ?_ ?_
    · intro r t hr hrt ht
      rcases le_total t d with htd|htd
      · rw [hb r (hrt.le.trans htd),hb t htd,R.wave_before ⟨hr,hrt.le⟩ (htd.trans hd.2.le)]
        linarith
      rw [ha t htd]
      rcases le_total d r with hdr|hdr
      · rw [ha r hdr]
        exact R.wave_overtaking hd hv hdr hrt.le (ht.trans hs.2)
      have hd' : d ∈ Icc 0 S := ⟨hd.1.le,hdS.le⟩
      rw [hb r hdr,← intervalIntegral.integral_add_adjacent_intervals
        (window_integrable R.geo.2.2.1 ⟨hr,hdr.trans hdS.le⟩ hd')
        (window_integrable R.geo.2.2.1 hd' ⟨hd.1.le.trans htd,ht.trans hs.2⟩),
        R.wave_before ⟨hr,hdr⟩ hd.2.le]
      linarith only [he,R.wave_overtaking hd hv le_rfl htd (ht.trans hs.2)]
    intro r t l p k hr ht hl hk
    obtain ⟨rfl,rfl⟩ := launch_step hl
    have hkt : k = chordRoot (growth g) r t := by
      rw [chordRoot,average,ite_eq_right hk.1.ne, ← sub_zero
        (primitive (growth g) t - primitive (growth g) r),← hk.2.2.2.1,
        mul_div_cancel_right₀ _ (sub_ne_zero.mpr hk.1.ne'), Real.sqrt_sq hk.2.1]
    rw [hkt,zero_add,mul_right_comm]
    change Y r + linear (growth g) r t ≤ Y t
    rcases le_total d r with hdr|hdr
    · rw [ha r hdr,ha t (hdr.trans hk.1.le)]
      exact R.merge le_rfl hr hk.1.le (ht.trans hs.2)
    rw [hb r hdr]
    rcases le_total sf t with hft|hft
    · rw [ha t (hd.2.le.trans hft)]
      simpa [objective,continued] using
        (R.obj_late_decreasing h (s := t) ⟨hft,ht.trans hs.2⟩).antitoneOn
          (left_mem_Icc.mpr hf.1.le) ⟨hr,hdr.trans hd.2.le⟩ hr
    apply (R.endpoint_max h (s := t) (r := r) ⟨hr.trans_lt hk.1,hft⟩ ⟨hr,hk.1.le⟩).trans
    rcases lt_trichotomy t d with htd|rfl|htd
    · rw [hb t htd.le,max_eq_right (hlo t ⟨hr.trans_lt hk.1,htd⟩).le]
    · simp only [hb _ le_rfl,he,max_self,le_refl]
    · rw [ha t htd.le,max_eq_left (hhi t ⟨htd,hft⟩).le]
  constructor
  · intro t ht
    exact le_antisymm ((hbound _ ⟨ht.1,ht.2.trans hdS.le⟩).trans_eq (hb _ ht.2))
      (R.step_ge ⟨ht.1,ht.2.trans hd.2.le⟩)
  intro t ht
  refine le_antisymm ((hbound _ ⟨hd.1.le.trans ht.1,ht.2⟩).trans_eq (ha _ ht.1)) ?_
  simpa using R.step_objective (left_mem_Icc.mpr hf.1.le) (hd.1.le.trans ht.1) ht.2

lemma positive_test (h : LaunchSign S sf (growth g) b true)
    (hR : SignChange (testR (growth g) b) 0 sf) :
    Early S sf (growth g) b (stepPath g) := by
  obtain ⟨d,hd,he,hlo,hhi,hv⟩ := R.catch_up h hR
  obtain ⟨h₁,h₂⟩ := R.paths_of_catch_up h hd he hlo hhi hv
  have hds : d ∈ Ioo 0 S := ⟨hd.1,hd.2.trans R.transition.2⟩
  refine ⟨d,⟨hd,sub_eq_zero.mpr he.symm,?_⟩,?_,h₁,h₂,
    upward_of_eqOn hds h₁ h₂ (R.continued_deriv hds) (R.linear_deriv hds) (hv d ⟨le_rfl,hd.2⟩)⟩
  · intro y hy h
    have h' := sub_eq_zero.mp h
    rcases lt_trichotomy y d with h|h|h
    · exact False.elim ((hlo y ⟨hy.1,h⟩).ne' h')
    · exact h
    · exact False.elim ((hhi y ⟨h,hy.2.le⟩).ne h')
  · apply departure_eq hd.1.le hds.2 h₁
    filter_upwards [Ioc_mem_nhdsGT hd.2] with t ht
    rw [h₂ ⟨ht.1.le,ht.2.trans R.transition.2.le⟩]
    exact (hhi t ht).ne'

end Ramp

end FrontSelection
