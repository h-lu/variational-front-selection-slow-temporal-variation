module

public import Solutions.Support.MovingMaximum
public import Solutions.Support.StepLaunch
public import Solutions.Support.Departure

/-! # Smooth motion across a decreasing launch test -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

namespace Ramp

variable {S sf r s : ℝ} {g : Medium} {b : Scalar} (R : Ramp S sf g b)
  (h : LaunchSign S sf (growth g) b false)

include R

lemma launch_of_sum (hr : r ∈ Ico 0 s) (hs : s ≤ S)
    (he : stepPath g s = stepPath g r + linear (growth g) r s) : StepLaunch g r s := by
  have hc := chord_of_monotone R.adm.growth_continuous R.growing.monotoneOn hr.1 hr.2 hs
    (R.adm.growth_nonneg _ ⟨hr.1,hr.2.le.trans hs⟩)
  refine ⟨hr.1,.inl ⟨rfl,rfl⟩,hc,?_⟩
  rw [launchPoint,ite_eq_left rfl,mul_right_comm]
  exact he

include h

lemma pre : EqOn (stepPath g) (continued (growth g) b) (Icc 0 sf) :=
  (R.negative_test h).1

lemma strict_pre (hs : s ∈ Ioc 0 sf) (hr : r ∈ Ico 0 s) :
    objective (growth g) b s r < continued (growth g) b s := by
  have hs' : s ∈ Ioc 0 S := ⟨hs.1,hs.2.trans R.transition.2.le⟩
  have hm := R.g_anti h hs'
  rw [min_eq_left hs.2] at hm
  have hi : StrictMonoOn (objective (growth g) b s) (Icc 0 s) :=
    R.obj_increasing hs' le_rfl (le_min le_rfl hs.2)
      (fun _ hv => (R.test_terminal (Ioc_subset_Icc_self hs)).trans_lt
        (hm (Ioo_subset_Icc_self hv) (right_mem_Icc.mpr hs.1.le) hv.2))
  simpa using hi (Ico_subset_Icc_self hr) (right_mem_Icc.mpr hs.1.le) hr.2

lemma pre_deriv (hs : s ∈ Ioc 0 sf) :
    HasDerivAt (stepPath g) (branchSpeed (growth g) b s) s := by
  have hs' : s ∈ Ioo 0 S := ⟨hs.1,hs.2.trans_lt R.transition.2⟩
  have hm := velocity_max R.geo (step_regular one_pos) (Ioo_subset_Ioc_self hs')
  have he : velocity (growth g) (leastSpeed g) stepCost s = leastSpeed g s := by
    rcases hm.1 with hv|⟨k,hk,_⟩
    · exact hv
    obtain ⟨r,hr,ac,_⟩ := exponents_step hk
    have hh := ac.eq
    rw [R.pre h (Ioc_subset_Icc_self hs),R.pre h ⟨hr.1,hr.2.le.trans hs.2⟩] at hh
    exact ((R.strict_pre h hs hr).ne hh.symm).elim
  rw [R.branch.least_eq _ (Ioo_subset_Icc_self hs'),
    ite_eq_left (R.before (Ioc_subset_Icc_self hs))] at he
  have hd := (velocity_sides R.geo (step_regular one_pos) hs').rightDeriv
  rw [he] at hd
  apply glue_derivatives _ hd
  exact (R.continued_deriv hs').hasDerivWithinAt.congr_of_eventuallyEq
    ((eventually_mem_set.mpr (Ico_mem_nhdsLT hs.1)).mono fun _ ht =>
      R.pre h ⟨ht.1,ht.2.le.trans hs.2⟩) (R.pre h (Ioc_subset_Icc_self hs))

lemma post_launch (hs : s ∈ Ioc sf S) :
    ∃ r ∈ Ico 0 sf,
      (if testG (growth g) b 0 s ≤ 0 then r = 0
       else UniqueRoot (Ioo 0 sf) (fun v => testG (growth g) b v s) r) ∧
      StepLaunch g r s ∧
      SpeedAt S (stepPath g) s (arrival (growth g) s (chordRoot (growth g) r s)) := by
  obtain ⟨r,hr,he,hv,_,hd⟩ := (R.negative_test h).2 s hs
  refine ⟨r,hr,he,R.launch_of_sum ⟨hr.1,hr.2.trans hs.1⟩ hs.2 ?_,hd⟩
  rw [R.pre h (Ico_subset_Icc_self hr)]
  exact hv

lemma from_zero (hs : s ∈ Ioc sf S) (hz : testG (growth g) b 0 s ≤ 0) :
    StepLaunch g 0 s ∧ stepPath g s = linear (growth g) 0 s ∧
      SpeedAt S (stepPath g) s (arrival (growth g) s (chordRoot (growth g) 0 s)) := by
  obtain ⟨r,_,he,hc,hd⟩ := R.post_launch h hs
  rw [ite_eq_left hz] at he
  subst r
  exact ⟨hc,by simpa only [stepPath,position,path_zero,zero_add] using hc.eq,hd⟩

lemma diff_step (hs : s ∈ Ioo 0 S) : DifferentiableAt ℝ (stepPath g) s := by
  rcases le_or_gt s sf with hh|hh
  · exact (R.pre_deriv h ⟨hs.1,hh⟩).differentiableAt
  obtain ⟨_,_,_,_,hd⟩ := R.post_launch h ⟨hh,hs.2.le⟩
  rw [SpeedAt,ite_eq_right hs.2.ne] at hd
  exact hd.differentiableAt

lemma speed_cont (hs : s ∈ Ioo 0 S) : ContinuousAt (deriv (stepPath g)) s := by
  have hv := (velocity_sides R.geo (step_regular one_pos) hs).cont (R.diff_step h hs)
  refine hv.congr ?_
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
  exact (derivative_right_eq (R.diff_step h ht)
    (velocity_sides R.geo (step_regular one_pos) ht).rightDeriv).symm

end Ramp

end FrontSelection
