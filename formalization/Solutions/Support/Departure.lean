module

public import Solutions.Support.LaunchMaximum

/-! # First departure and strict upward corners -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {s r t d S : ℝ} {X C Y : Scalar}

/-- The endpoint need not belong to the set whose infimum gives departure. -/
lemma departure_eq (hd : 0 ≤ d) (hdS : d < S)
    (he : EqOn X C (Icc 0 d))
    (hne : ∀ᶠ s in 𝓝[>] d, X s ≠ C s) :
    departure (Icc 0 S) X C = (d : EReal) := by
  apply le_antisymm
  · apply ge_of_tendsto (EReal.tendsto_coe.mpr (show Tendsto (fun s : ℝ => s)
      (𝓝[>] d) (𝓝 d) from tendsto_id.mono_left nhdsWithin_le_nhds))
    filter_upwards [Ioc_mem_nhdsGT hdS,hne] with u hu h
    exact sInf_le ⟨u,⟨⟨hd.trans hu.1.le,hu.2⟩,hd.trans_lt hu.1,h⟩,rfl⟩
  apply le_sInf
  rintro _ ⟨u,⟨hu,_,hne⟩,rfl⟩
  exact EReal.coe_le_coe_iff.mpr (le_of_not_gt fun h => hne (he ⟨hu.1,h.le⟩))

lemma upward_of_eqOn (hd : d ∈ Ioo 0 S) (hleft : EqOn X C (Icc 0 d))
    (hright : EqOn X Y (Icc d S)) {l v : ℝ}
    (hl : HasDerivAt C l d) (hv : HasDerivAt Y v d) (h : l < v) : Upward X d := by
  refine ⟨l,v,hl.hasDerivWithinAt.congr_of_eventuallyEq ?_ (hleft (right_mem_Icc.mpr hd.1.le)),
    hv.hasDerivWithinAt.congr_of_eventuallyEq ?_ (hright (left_mem_Icc.mpr hd.2.le)),h⟩
  · filter_upwards [Ico_mem_nhdsLT hd.1] with _ hu using hleft (Ico_subset_Icc_self hu)
  · filter_upwards [Ioc_mem_nhdsGT hd.2] with _ hu using hright (Ioc_subset_Icc_self hu)

def overtaking (a b : Scalar) (s : ℝ) := linear a 0 s - continued a b s

namespace Ramp

variable {g : Medium} {b : Scalar} {sf : ℝ} (R : Ramp S sf g b)
include R

lemma linear_deriv (hs : s ∈ Ioo 0 S) : HasDerivAt (linear (growth g) 0)
    (arrival (growth g) s (chordRoot (growth g) 0 s)) s :=
  (linear_deriv_right R.adm.growth_continuous le_rfl hs.1 hs.2.le
    (R.average_pos le_rfl hs.1 hs.2.le)).hasDerivAt (Ioc_mem_nhds hs.1 hs.2)

lemma continued_deriv (hs : s ∈ Ioo 0 S) : HasDerivAt (continued (growth g) b)
    (branchSpeed (growth g) b s) s :=
  primitive_deriv_interior (R.branch.speed_continuous R.adm) hs

lemma overtaking_continuous : ContinuousOn (overtaking (growth g) b) (Icc 0 S) :=
  (linear_continuous_right R.adm.growth_continuous le_rfl).sub
    (R.branch.continued_continuous R.adm)

lemma velocity_test (hs : s ∈ Ioc 0 sf) :
    (testR (growth g) b s < 0 →
      arrival (growth g) s (chordRoot (growth g) 0 s) < branchSpeed (growth g) b s) ∧
    (0 < testR (growth g) b s →
      branchSpeed (growth g) b s < arrival (growth g) s (chordRoot (growth g) 0 s)) := by
  let k := chordRoot (growth g) 0 s
  have hs' : s ∈ Icc 0 S := ⟨hs.1.le,hs.2.trans R.transition.2.le⟩
  have ha := R.adm.growth_nonneg s hs'
  have hb := R.branch.pos s hs'
  have hk : 0 < k := (R.roots le_rfl hs.1 hs'.2).1
  have hkb : k < b s := (R.roots le_rfl hs.1 hs'.2).2.2.trans_le
    (Real.sqrt_le_iff.mpr ⟨hb.le,R.before (Ioc_subset_Icc_self hs)⟩)
  have hR : testR (growth g) b s = (growth g s - b s*k) * (growth g s + b s*k) := by
    rw [testR,← chordRoot_sq (R.average_pos le_rfl hs.1 hs'.2).le]
    unfold k
    ring
  have he : arrival (growth g) s k - branchSpeed (growth g) b s =
      (growth g s-b s*k)*((b s-k)/(b s*k)) := by
    unfold arrival branchSpeed
    field_simp
    ring
  have hd := div_pos (sub_pos.mpr hkb) (mul_pos hb hk)
  have hp := add_nonneg ha (mul_pos hb hk).le
  rw [hR]
  constructor
  · intro h
    exact sub_neg.mp (he.trans_lt (mul_neg_of_neg_of_pos (neg_of_mul_neg_left h hp) hd))
  intro h
  exact sub_pos.mp (he.symm ▸ mul_pos (pos_of_mul_pos_left h hp) hd)

lemma catch_up (h : LaunchSign S sf (growth g) b true)
    (hR : SignChange (testR (growth g) b) 0 sf) :
    ∃ d ∈ Ioo 0 sf, linear (growth g) 0 d = continued (growth g) b d ∧
      (∀ s ∈ Ioo 0 d, linear (growth g) 0 s < continued (growth g) b s) ∧
      (∀ s ∈ Ioc d sf, continued (growth g) b s < linear (growth g) 0 s) ∧
      (∀ s ∈ Ico d sf,
        branchSpeed (growth g) b s < arrival (growth g) s (chordRoot (growth g) 0 s)) := by
  obtain ⟨m,hm,_,hlo,hhi⟩ := hR
  have hf := R.transition
  have hp : 0 < overtaking (growth g) b sf := by
    have hp := R.obj_late_decreasing h (s := sf) ⟨le_rfl,hf.2.le⟩
      (left_mem_Icc.mpr hf.1.le) (right_mem_Icc.mpr hf.1.le) hf.1
    simpa [overtaking] using sub_pos.mpr hp
  have hc := R.overtaking_continuous.mono (Icc_subset_Icc_right hf.2.le)
  have hdec : StrictAntiOn (overtaking (growth g) b) (Icc 0 m) := by
    refine strictAnti_deriv (hc.mono (Icc_subset_Icc_right hm.2.le)) ?_
    intro s hs
    have hs' : s ∈ Ioo 0 S := ⟨hs.1,hs.2.trans (hm.2.trans hf.2)⟩
    exact ⟨_,(R.linear_deriv hs').sub (R.continued_deriv hs'),
      sub_neg.mpr ((R.velocity_test ⟨hs.1,(hs.2.trans hm.2).le⟩).1 (hlo s hs))⟩
  have hneg (s : ℝ) (hs : s ∈ Ioc 0 m) : overtaking (growth g) b s < 0 := by
    have hz : overtaking (growth g) b 0 = 0 := by simp [overtaking,continued]
    exact (hdec (left_mem_Icc.mpr hm.1.le) (Ioc_subset_Icc_self hs) hs.1).trans_eq hz
  have hvel (s : ℝ) (hs : s ∈ Ioo m sf) :=
    (R.velocity_test (s := s) ⟨hm.1.trans hs.1,hs.2.le⟩).2 (hhi s hs)
  have hc' := hc.mono (Icc_subset_Icc_left hm.1.le)
  have hinc : StrictMonoOn (overtaking (growth g) b) (Icc m sf) := by
    refine strictMono_deriv hc' ?_
    intro s hs
    have hs' : s ∈ Ioo 0 S := ⟨hm.1.trans hs.1,hs.2.trans hf.2⟩
    exact ⟨_,(R.linear_deriv hs').sub (R.continued_deriv hs'),sub_pos.mpr (hvel s hs)⟩
  have hnm := hneg m ⟨hm.1,le_rfl⟩
  obtain ⟨d,hd,he⟩ := intermediate_value_Icc hm.2.le hc'
    (show (0:ℝ) ∈ Icc _ _ from ⟨hnm.le,hp.le⟩)
  have hmd : m < d := hd.1.lt_of_ne (by rintro rfl; exact hnm.ne he)
  have hdf : d < sf := hd.2.lt_of_ne (by rintro rfl; exact hp.ne' he)
  refine ⟨d,⟨hm.1.trans hmd,hdf⟩,sub_eq_zero.mp he,?_,?_,?_⟩
  · intro s hs
    rcases le_total s m with h|h
    · exact sub_neg.mp (hneg s ⟨hs.1,h⟩)
    exact sub_neg.mp ((hinc ⟨h,hs.2.le.trans hd.2⟩ hd hs.2).trans_eq he)
  · intro s hs
    exact sub_pos.mp (he.symm.trans_lt (hinc hd ⟨hd.1.trans hs.1.le,hs.2⟩ hs.1))
  · intro s hs
    exact hvel s ⟨hmd.trans_le hs.1,hs.2⟩

end Ramp

end FrontSelection
