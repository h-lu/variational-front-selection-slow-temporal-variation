module

public import Solutions.Support.WaveLaw
public import Solutions.Support.PathLaw

/-! # Exclusion of consecutive linear segments at a step launch -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {S r s u k : ℝ} {g : Medium}

lemma exponents_step (hk : k ∈ exponents (growth g) (leastSpeed g) stepCost s) :
    ∃ r ∈ Ico 0 s, StepLaunch g r s ∧ k = chordRoot (growth g) r s := by
  obtain ⟨r,l,h,ac⟩ := hk
  obtain ⟨rfl,rfl⟩ := launch_step ac.2.1
  have H := ac.2.2.1
  have he : k = chordRoot (growth g) r s := by
    rw [chordRoot,average,ite_eq_right H.1.ne,← sub_zero
      (primitive (growth g) s - primitive (growth g) r),← H.2.2.2.1,
      mul_div_cancel_right₀ _ (sub_ne_zero.mpr H.1.ne'),Real.sqrt_sq H.2.1]
  exact ⟨r,⟨ac.1,H.1⟩,by rw [he] at ac; exact ac,he⟩

lemma StepLaunch.eq (h : StepLaunch g r s) :
    stepPath g s = stepPath g r + linear (growth g) r s := by
  have he := h.2.2.2
  rw [launchPoint,ite_eq_left rfl,mul_right_comm] at he
  exact he

lemma step_linear (hg : Admissible S g) (hm : StrictMonoOn (growth g) (Icc 0 S))
    (hr : r ∈ Icc 0 s) (hs : s ≤ S) :
    stepPath g r + linear (growth g) r s ≤ stepPath g s :=
  path_linear hg.geometry hm.monotoneOn step_floor hr hs

lemma step_average (hg : Admissible S g) (hm : StrictMonoOn (growth g) (Icc 0 S))
    (hr : r ∈ Ico 0 s) (hs : s ≤ S) :
    0 < average (growth g) r s ∧
    (growth g r < (chordRoot (growth g) r s)^2 ∧
      (chordRoot (growth g) r s)^2 < growth g s) := by
  have h := average_strict_bounds hg.growth_continuous hm hr.1 hr.2 hs
  have hp := (hg.growth_nonneg _ ⟨hr.1,hr.2.le.trans hs⟩).trans_lt h.1
  rw [chordRoot_sq hp.le]
  exact ⟨hp,h⟩

namespace StepLaunch

variable (ac : StepLaunch g r s) (hg : Admissible S g)
    (hm : StrictMonoOn (growth g) (Icc 0 S)) (hs : s ≤ S)
include ac hg hm hs

lemma no_previous : exponents (growth g) (leastSpeed g) stepCost r = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro k hk
  obtain ⟨u,hu,h,_⟩ := exponents_step hk
  have hrs := ac.2.2.1.1
  have hlt := linear_strict_merge hg.growth_continuous hm hu.1 hu.2 hrs hs
    (hg.growth_nonneg _ ⟨hu.1,(hu.2.trans hrs).le.trans hs⟩)
  linarith only [ac.eq,h.eq,hlt,step_linear hg hm ⟨hu.1,(hu.2.trans hrs).le⟩ hs]

lemma at_launch (hr : 0 < r) : HasDerivAt (stepPath g) (leastSpeed g r) r := by
  have hr' : r ∈ Ioo 0 S := ⟨hr,ac.2.2.1.1.trans_le hs⟩
  have hreg := step_regular one_pos
  have hside := velocity_sides hg.geometry hreg hr'
  have he : velocity (growth g) (leastSpeed g) stepCost r = leastSpeed g r := by
    simp [velocity,velocities,ac.no_previous hg hm hs]
  obtain ⟨l,hl,hld,hle⟩ := hside.left
  have hle' : leastSpeed g r ≤ l := by
    have hcont := (hg.speed_cont _ (Ioo_subset_Icc_self hr')).continuousAt
      (Icc_mem_nhds hr'.1 hr'.2)
    apply le_of_tendsto_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds) hl
    filter_upwards [Ioo_mem_nhdsLT hr] with x hx using
      velocity_wave hg.geometry hreg ⟨hx.1,hx.2.le.trans hr'.2.le⟩
  have hl' := (hle.trans_eq he).antisymm hle'
  rw [hl'] at hld
  exact glue_derivatives hld (he ▸ hside.rightDeriv)

lemma stationarity (hr : 0 < r) :
    leastSpeed g r = arrival (growth g) r (chordRoot (growth g) r s) := by
  have hrs := ac.2.2.1.1
  have hx : IsLocalMax (fun v => stepPath g v + linear (growth g) v s) r := by
    filter_upwards [Ioo_mem_nhds hr hrs] with v hv
    exact (step_linear hg hm (Ioo_subset_Icc_self hv) hs).trans_eq ac.eq
  have hl := linear_deriv_left hg.growth_continuous hr.le hrs hs
    (step_average hg hm ⟨hr.le,hrs⟩ hs).1
  have hd := hl.hasDerivAt (mem_of_superset (Ioo_mem_nhds hr hrs) Ioo_subset_Ico_self)
  exact sub_eq_zero.mp (hx.hasDerivAt_eq_zero ((ac.at_launch hg hm hs hr).add hd))

lemma pushed (hr : 0 < r) : 2 * Real.sqrt (growth g r) < leastSpeed g r := by
  have hrs := ac.2.2.1.1
  obtain ⟨hp,h₁,_⟩ := step_average hg hm ⟨hr.le,hrs⟩ hs
  rw [ac.stationarity hg hm hs hr,arrival]
  exact speed_strict (hg.growth_nonneg r ⟨hr.le,hrs.le.trans hs⟩)
    (Real.sqrt_pos.mpr hp) h₁.ne

lemma launch_root (hr : 0 < r) : chordRoot (growth g) r s = betaStar g r := by
  have hrs := ac.2.2.1.1
  obtain ⟨hp,h₁,_⟩ := step_average hg hm ⟨hr.le,hrs⟩ hs
  rw [betaStar,ac.stationarity hg hm hs hr]
  exact (nuPlus_of_sum (Real.sqrt_pos.mpr hp) h₁.le).symm

omit hs in
lemma arrival_root (hs' : s < S) (hd : DifferentiableAt ℝ (stepPath g) s) :
    chordRoot (growth g) r s = nuMinus (growth g) s (deriv (stepPath g) s) := by
  have hrs := ac.2.2.1.1
  obtain ⟨hp,_,h₂⟩ := step_average hg hm ⟨ac.1,hrs⟩ hs'.le
  have he := Active.derivative ac hg.geometry (step_regular one_pos)
    ⟨ac.1.trans_lt hrs,hs'⟩ hd
  change _ = deriv (stepPath g) s at he
  rw [← he]
  exact (nuMinus_of_sum (Real.sqrt_pos.mpr hp) h₂.le).symm

end StepLaunch

lemma step_launch_above (hg : Admissible S g) (hs : s ∈ Ioo 0 S)
    (hd : DifferentiableAt ℝ (stepPath g) s) (hlt : leastSpeed g s < deriv (stepPath g) s) :
    ∃ r ∈ Ico 0 s, StepLaunch g r s := by
  have he : deriv (stepPath g) s = velocity (growth g) (leastSpeed g) stepCost s :=
    derivative_right_eq hd (velocity_sides hg.geometry (step_regular one_pos) hs).rightDeriv
  rw [he] at hlt
  have hmem := (velocity_max hg.geometry (step_regular one_pos) (Ioo_subset_Ioc_self hs)).1
  rcases hmem with e|⟨k,hk,_⟩
  · exact False.elim (hlt.ne' e)
  obtain ⟨r,hr,ac,_⟩ := exponents_step hk
  exact ⟨r,hr,ac⟩

lemma Branch.beta_of_pushed {b : Scalar} (hb : Branch S g b) (hs : s ∈ Icc 0 S)
    (hp : 2*Real.sqrt (growth g s) < leastSpeed g s) : betaStar g s = b s := by
  rw [betaStar,hb.least_eq _ hs]
  split
  next h => exact nuPlus_of_sum (hb.pos _ hs) h
  next h =>
    rw [hb.least_eq _ hs,ite_eq_right h] at hp
    exact False.elim (lt_irrefl _ hp)

lemma branch_launch {b : Scalar} {p q : ℝ} (hg : Admissible S g)
    (hm : StrictMonoOn (growth g) (Icc 0 S)) (hb : Branch S g b)
    (hp : 0 ≤ p) (hq : q ≤ S)
    (he : EqOn (stepPath g) (continued (growth g) b) (Ioo p q))
    (hs : s ∈ Ioo p q) (hlt : (b s)^2 < growth g s) :
    (StepLaunch g 0 s ∧ b s = chordRoot (growth g) 0 s) ∨
    ∃ r ∈ Ioo 0 s, StepLaunch g r s ∧ b s = b r ∧ b r = chordRoot (growth g) r s := by
  have hs' := Ioo_subset_Ioo hp hq hs
  have hs'' := Ioo_subset_Icc_self hs'
  have hd : HasDerivAt (stepPath g) (b s + growth g s / b s) s := by
    apply (primitive_deriv_interior (hb.speed_continuous hg) hs').congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with x hx using he hx
  have hgt : leastSpeed g s < deriv (stepPath g) s := by
    rw [hb.least_eq _ hs'',ite_eq_right hlt.not_ge,hd.deriv]
    exact speed_strict (hg.growth_nonneg s hs'') (hb.pos _ hs'') hlt.ne'
  obtain ⟨r,hr,ac⟩ := step_launch_above hg hs' hd.differentiableAt hgt
  have heq := ac.arrival_root hg hm hs'.2 hd.differentiableAt
  rw [hd.deriv,nuMinus_of_sum (hb.pos _ hs'') hlt.le] at heq
  rcases hr.1.eq_or_lt with e|e
  · left
    rwa [e,and_iff_left heq.symm]
  have hbr := hb.beta_of_pushed ⟨e.le,hr.2.le.trans hs'.2.le⟩ (ac.pushed hg hm hs'.2.le e)
  have he' := (ac.launch_root hg hm hs'.2.le e).trans hbr
  exact .inr ⟨r,⟨e,hr.2⟩,ac,heq.symm.trans he',he'.symm⟩

end FrontSelection
