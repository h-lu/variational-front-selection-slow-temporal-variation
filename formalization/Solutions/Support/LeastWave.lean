module

public import Solutions.Support.PhaseDependence

/-! # Attainment of the least speed and ordering of positive slopes -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {g : Medium} {s c d t y : ℝ} {P : Scalar}

namespace Frozen

variable (h : Frozen g s)
include h

lemma flux_speed_cont (ht : t ∈ unitI) :
    ContinuousOn (fun c => flux g s c t) (Ici 0) := by
  intro c hc
  refine tendsto_flux (G := fun _ => g) (R := fun _ => s) (U := fun _ => t)
    h hc ht (Eventually.of_forall fun _ => h) (tendsto_id.mono_left nhdsWithin_le_nhds)
    self_mem_nhdsWithin (tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds,Eventually.of_forall fun _ => ht⟩)
    (tendsto_const_nhds (x := 0)) ?_
  exact Eventually.of_forall fun _ _ _ => by simp

lemma speeds_closed : IsClosed (speeds g s) := by
  have he : speeds g s = {c | c ∈ Ici 0 ∧ flux g s c 1 = 0} :=
    Set.ext fun _ => h.speed_iff
  rw [he]
  exact isClosed_Ici.isClosed_eq (h.flux_speed_cont (right_mem_Icc.mpr zero_le_one))
    continuousOn_const

lemma speeds_nonempty : (speeds g s).Nonempty := by
  obtain ⟨M,hM,hb⟩ := h.bound
  refine ⟨1+M,h.upper_test (Q := fun _ => 1) (differentiable_const _)
    ⟨1,fun _ => ⟨zero_lt_one,le_rfl⟩⟩ ?_⟩
  intro y
  rw [deriv_const,div_one,mul_one]
  exact sub_nonpos.mpr (add_le_add (abs_le.mp (skew_abs y)).2 (hb _ (logistic_unit y)))

lemma least : IsLeast (speeds g s) (leastSpeed g s) :=
  h.speeds_closed.isLeast_csInf h.speeds_nonempty ⟨0,fun _ hc => (h.speed_iff.mp hc).1⟩

lemma speed_positive (hc : c ∈ speeds g s) : 0 < c :=
  h.speed_pos (h.speed_iff.mp hc).1 (h.speed_iff.mp hc).2

lemma least_pos : 0 < leastSpeed g s := h.speed_positive h.least.1

lemma moving (hc : c ∈ speeds g s) : SlopeODE g s c (movingSlope g s c) :=
  h.moving_ode (h.speed_iff.mp hc).1 (h.speed_iff.mp hc).2

lemma speed_mem : c ∈ speeds g s ↔ leastSpeed g s ≤ c := by
  refine ⟨fun hc => h.least.2 hc,fun hc => ?_⟩
  have hp := h.moving h.least.1
  refine h.upper_test (fun y => (hp.2 y).differentiableAt) hp.1 ?_
  intro y
  rw [(hp.2 y).deriv]
  exact sub_le_sub le_rfl hc

lemma profile_wave (hc : leastSpeed g s ≤ c) : Wave g s c (profile g s c) :=
  Classical.epsilon_spec (h.speed_mem.mpr hc)

lemma frozen_eq (hc : leastSpeed g s ≤ c) : frozenSlope g s c = movingSlope g s c := by
  have hw := h.profile_wave hc
  ext y
  rw [frozenSlope,hw.flux_eq h,hw.inverse,movingSlope]

lemma slope (hc : leastSpeed g s ≤ c) : SlopeODE g s c (frozenSlope g s c) := by
  rw [h.frozen_eq hc]
  exact h.moving (h.speed_mem.mpr hc)

lemma star : SlopeODE g s (leastSpeed g s) (leastSlope g s) := h.slope le_rfl

lemma ordered (hc : 0 ≤ c) (hcd : c ≤ d) (y : ℝ) :
    movingSlope g s d y ≤ movingSlope g s c y :=
  phase_compare h (h.moving_deriv (hc.trans hcd)) (h.moving_bot (hc.trans hcd))
    (h.moving_pos hc) (fun x => (h.moving_deriv hc x).differentiableAt)
    (fun x => (h.moving_deriv hc x).deriv.ge) hcd y

lemma strict (hc : 0 ≤ c) (hcd : c < d) (y : ℝ) :
    movingSlope g s d y < movingSlope g s c y := by
  have hle := h.ordered hc hcd.le
  refine (hle y).lt_of_ne fun he => ?_
  have hm : IsLocalMin (movingSlope g s c - movingSlope g s d) y := by
    apply Eventually.of_forall
    intro z
    simp only [Pi.sub_apply,he,sub_self]
    exact sub_nonneg.mpr (hle z)
  have he' := hm.hasDerivAt_eq_zero ((h.moving_deriv hc y).sub
    (h.moving_deriv (hc.trans hcd.le) y))
  rw [he] at he'
  linarith only [he',hcd]

lemma decreasing (hc : leastSpeed g s ≤ c) (hcd : c < d) (y : ℝ) :
    frozenSlope g s d y < frozenSlope g s c y := by
  rw [h.frozen_eq hc,h.frozen_eq (hc.trans hcd.le)]
  exact h.strict (h.least_pos.le.trans hc) hcd y

lemma slope_unique (hp : SlopeODE g s c P) : P = movingSlope g s c := by
  obtain ⟨S,hg,hs⟩ := h
  have h := hg.frozen hs
  have hc := (h.speed_positive (hp.speed hg hs)).le
  ext y
  apply le_antisymm
  · exact phase_compare h hp.2 (upper_flux_bot hp.1) (h.moving_pos hc)
      (fun x => (h.moving_deriv hc x).differentiableAt)
      (fun x => (h.moving_deriv hc x).deriv.ge) le_rfl y
  exact phase_compare h (h.moving_deriv hc) (h.moving_bot hc) hp.pos
    (fun x => (hp.2 x).differentiableAt) (fun x => (hp.2 x).deriv.ge) le_rfl y

end Frozen

end FrontSelection
