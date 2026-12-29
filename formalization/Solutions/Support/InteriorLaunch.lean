module

public import Solutions.Support.SmoothCrossing

/-! # Interior launch, strict speed advantage and separation from both competitors -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {S sf s e r w v a : ℝ} {g : Medium} {b : Scalar}

lemma smaller_root_faster (hw : 0 < w) (h : w < v) (hv : v < Real.sqrt a) :
    v + a/v < w + a/w := by
  have hp := hw.trans h
  have hs := (Real.lt_sqrt hp.le).mp hv
  field_simp
  linarith only [mul_pos (sub_pos.mpr h) (show 0 < a-w*v by nlinarith)]

namespace Ramp

variable (R : Ramp S sf g b) (h : LaunchSign S sf (growth g) b false)
include R h

lemma root_motion (hm : StrictMonoOn b (Icc 0 S)) (hs : s ∈ Ioo sf S)
    (hz : 0 < testG (growth g) b 0 s) :
    ∃ r, UniqueRoot (Ioo 0 sf) (fun v => testG (growth g) b v s) r ∧
      StepLaunch g r s ∧ chordRoot (growth g) r s = b r ∧
      b r < b s ∧ b s < Real.sqrt (growth g s) ∧
      linear (growth g) 0 s < stepPath g s ∧
      DifferentiableAt ℝ (stepPath g) s ∧
      branchSpeed (growth g) b s < deriv (stepPath g) s := by
  have ht := Ioo_subset_Ioc_self hs
  obtain ⟨r,hr,he,hc,hd⟩ := R.post_launch h ht
  rw [ite_eq_right hz.not_ge] at he
  rw [SpeedAt,ite_eq_right hs.2.ne] at hd
  have hr' : r ∈ Icc 0 S := ⟨hr.1,hr.2.le.trans R.transition.2.le⟩
  have hs' : s ∈ Ioc 0 S := ⟨R.transition.1.trans hs.1,hs.2.le⟩
  have hp := R.branch.pos r hr'
  have ht' : chordRoot (growth g) r s = b r := by
    have hx : b r ^ 2 = average (growth g) r s := sub_eq_zero.mp he.2.1
    rw [chordRoot,← hx,Real.sqrt_sq hp.le]
  have h₁ := hm hr' (Ioc_subset_Icc_self hs') (hr.2.trans hs.1)
  have h₂ := (Real.lt_sqrt (hp.trans h₁).le).mpr (R.crossing.2.2.2 _ ht)
  refine ⟨r,he,hc,ht',h₁,h₂,?_,hd.differentiableAt,?_⟩
  · have hg := R.g_anti h hs'
    rw [min_eq_right hs.1.le] at hg
    have hinc := R.obj_increasing hs' le_rfl (le_min (hr.2.trans hs.1).le hr.2.le)
      (fun _ hx => he.2.1 ▸ hg ⟨hx.1.le,hx.2.le.trans hr.2.le⟩ (Ico_subset_Icc_self hr) hx.2)
    have hh := hinc (left_mem_Icc.mpr hr.1) (right_mem_Icc.mpr hr.1) he.1.1
    rw [hc.eq,R.pre h (Ico_subset_Icc_self hr)]
    simpa [objective,continued] using hh
  rw [hd.deriv,ht']
  exact smaller_root_faster hp h₁ h₂

lemma separates (hm : StrictMonoOn b (Icc 0 S)) (hs : s ∈ Ioo sf S)
    (hz : 0 < testG (growth g) b 0 s) :
    continued (growth g) b s < stepPath g s := by
  let F := fun x => stepPath g x - continued (growth g) b x
  have hsub : Icc sf s ⊆ Icc 0 S := Icc_subset_Icc R.transition.1.le hs.2.le
  have hc : ContinuousOn F (Icc sf s) :=
    ((path_continuous R.geo ⟨1,step_regular one_pos⟩).mono hsub).sub
      ((R.branch.continued_continuous R.adm).mono hsub)
  have hi : StrictMonoOn F (Icc sf s) := by
    refine strictMono_deriv hc ?_
    intro x hx
    have hp := R.transition.1.trans hx.1
    have hx' := hx.2.trans hs.2
    have hz' : 0 < testG (growth g) b 0 x := by
      rw [testG] at hz ⊢
      exact hz.trans_le (sub_le_sub_left (average_mono_right R.adm.growth_continuous
        R.growing.monotoneOn le_rfl hp.le hx.2 hs.2.le) _)
    obtain ⟨_,_,_,_,_,_,_,hd,he⟩ := R.root_motion h hm ⟨hx.1,hx'⟩ hz'
    exact ⟨_,hd.hasDerivAt.sub (R.continued_deriv ⟨hp,hx'⟩),sub_pos.mpr he⟩
  have hh := hi (left_mem_Icc.mpr hs.1.le) (right_mem_Icc.mpr hs.1.le) hs.1
  unfold F at hh
  rw [R.pre h (right_mem_Icc.mpr R.transition.1.le),sub_self] at hh
  exact sub_pos.mp hh


lemma interior_interval (hm : StrictMonoOn b (Icc 0 S))
    (he : e ∈ Ioo sf S) (heq : testG (growth g) b 0 e = 0) :
    ∃ ρ : Scalar, StrictAntiOn ρ (Ioo sf e) ∧ Tendsto ρ (𝓝[>] sf) (𝓝 sf) ∧
      Tendsto ρ (𝓝[<] e) (𝓝 0) ∧
      ∀ s ∈ Ioo sf e, UniqueRoot (Ioo 0 sf) (fun v => testG (growth g) b v s) (ρ s) ∧
        StepLaunch g (ρ s) s ∧ chordRoot (growth g) (ρ s) s = b (ρ s) ∧
        b (ρ s) < b s ∧ b s < Real.sqrt (growth g s) ∧
        continued (growth g) b s < stepPath g s ∧ linear (growth g) 0 s < stepPath g s ∧
        DifferentiableAt ℝ (stepPath g) s ∧
        branchSpeed (growth g) b s < deriv (stepPath g) s := by
  have hf := R.transition.1
  have hu (s) (hs : s ∈ Ioo sf e) : s ∈ Ioo sf S := ⟨hs.1,hs.2.trans he.2⟩
  have hz (s) (hs : s ∈ Ioo sf e) : 0 < testG (growth g) b 0 s := by
    have h₀ := average_strict_right R.adm.growth_continuous R.growing le_rfl
      (hf.trans hs.1).le hs.2 he.2.le
    rw [testG] at heq ⊢
    linarith only [h₀,heq]
  choose! ρ hρ hl hb hb' ha hx hd hv using
    fun s hs => R.root_motion h hm (hu s hs) (hz s hs)
  have hr (s) (hs : s ∈ Ioo sf e) := Ioo_subset_Icc_self (hρ s hs).1
  have hg (s) (hs : s ∈ Icc sf e) :
      StrictAntiOn (fun v => testG (growth g) b v s) (Icc 0 sf) := by
    have hh := R.g_anti h (show s ∈ Ioc 0 S from ⟨hf.trans_le hs.1,hs.2.trans he.2.le⟩)
    rwa [min_eq_right hs.1] at hh
  refine ⟨ρ,?_,?_,?_,fun s hs => ⟨hρ s hs,hl s hs,hb s hs,hb' s hs,ha s hs,
    R.separates h hm (hu s hs) (hz s hs),hx s hs,hd s hs,hv s hs⟩⟩
  · intro s hs t ht hst
    by_contra! hn
    have h₁ := (hg t (Ioo_subset_Icc_self ht)).antitoneOn (hr s hs) (hr t ht) hn
    have h₂ := average_strict_right R.adm.growth_continuous R.growing (hr s hs).1
      ((hr s hs).2.trans hs.1.le) hst (hu _ ht).2.le
    have h₃ := (hρ _ hs).2.1
    have h₄ := (hρ _ ht).2.1
    unfold testG at h₁ h₃ h₄
    linarith only [h₁,h₂,h₃,h₄]
  · refine tendsto_order.mpr ⟨fun v hv => ?_,fun v hv => ?_⟩
    · let w := max 0 v
      have hw : w ∈ Ico 0 sf := ⟨le_max_left _ _,max_lt hf hv⟩
      have h₀ := hg sf (left_mem_Icc.mpr he.1.le) (Ico_subset_Icc_self hw)
        (right_mem_Icc.mpr hf.le) hw.2
      have h₁ : 0 < testG (growth g) b w sf :=
        (R.test_terminal (right_mem_Icc.mpr hf.le)).trans_lt h₀
      have hc : ContinuousOn (testG (growth g) b w) (Icc sf e) :=
        continuousOn_const.sub ((average_continuous R.adm.growth_continuous).comp
          (continuousOn_const.prodMk continuousOn_id)
          (fun _ ht => ⟨hw.1,hw.2.le.trans ht.1,ht.2.trans he.2.le⟩))
      have ht := (hc _ (left_mem_Icc.mpr he.1.le)).tendsto.eventually (lt_mem_nhds h₁)
      rw [nhdsWithin_Icc_eq_nhdsGE he.1] at ht
      filter_upwards [Ioo_mem_nhdsGT he.1,ht.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self)]
        with s hs hs'
      apply lt_of_le_of_lt (le_max_right 0 v)
      exact lt_of_not_ge fun hle => (not_le_of_gt hs') (((hg s
        (Ioo_subset_Icc_self hs)).antitoneOn (hr s hs) (Ico_subset_Icc_self hw) hle).trans_eq
          (hρ s hs).2.1)
    filter_upwards [Ioo_mem_nhdsGT he.1] with s hs using (hr s hs).2.trans_lt hv
  refine tendsto_order.mpr ⟨fun v hv => ?_,fun v hv => ?_⟩
  · filter_upwards [Ioo_mem_nhdsLT he.1] with s hs using hv.trans_le (hr s hs).1
  let w := min sf v
  have hw : w ∈ Ioc 0 sf := ⟨lt_min hf hv,min_le_left _ _⟩
  have hn : testG (growth g) b w e < 0 := (hg e (right_mem_Icc.mpr he.1.le)
    (left_mem_Icc.mpr hf.le) (Ioc_subset_Icc_self hw) hw.1).trans_eq heq
  have hc := (R.g_cont_right (Ioc_subset_Icc_self hw)).continuousAt
    (Ioc_mem_nhds he.1 he.2)
  filter_upwards [Ioo_mem_nhdsLT he.1,
    (hc.eventually (gt_mem_nhds hn)).filter_mono nhdsWithin_le_nhds] with s hs hs'
  apply lt_of_lt_of_le _ (min_le_right sf v)
  exact lt_of_not_ge fun hle => (not_le_of_gt hs') (((hρ s hs).2.1).symm.trans_le
    ((hg s (Ioo_subset_Icc_self hs)).antitoneOn (Ioc_subset_Icc_self hw) (hr s hs) hle))

end Ramp

end FrontSelection
