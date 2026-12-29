module

public import Solutions.Support.ObservedProfile
public import Solutions.Support.Envelopes
public import Solutions.Support.UniformLevels

/-! # The selection law and limits from a specified cost -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {S : ℝ} {g : Medium} {v : Traces} {u : Fields} {H K : Cost}
local notation "X" => upperPath g v
local notation "Z" => lowerPath g v

lemma Admissible.on_window {P : Fields → Prop} (hg : Admissible S g)
    (hv : ∀ T > (0:ℝ), Trace (v T)) (h : ∀ u, Evolves S g v u → P u) :
    OnWindow S g v P := by
  have hw (T) (hT : 0 < T) := hg.well_posed hT (hv T hT)
  refine ⟨hw,?_,h⟩
  choose! U hU _ using hw
  exact ⟨U,hU⟩

lemma Admissible.selection (hg : Admissible S g) (hv : SeedFamily v) (hr : RegularTails v) :
    WaveLaw S g ∧
    (∀ s ∈ Icc 0 S, Z s ≤ X s) ∧
    (∀ H : Cost, Regular H → PathLaw S (growth g) (leastSpeed g) H) ∧
    OnWindow S g v (fun u =>
      Envelopes S u X Z ∧
      (OneHeight u (Ioc 0 S) ↔ Agreement S g v) ∧
      (Agreement S g v → AllHeights u (Ioc 0 S) X ∧
        UniformPosition S v u X ∧ SelectsWave g u X (Ioo 0 S))) := by
  refine ⟨hg.wave_law,fun _ hs => path_cost_anti hg.geometry hr.2.general hr.1.general
    (cost_order v) hs,fun _ hh => path_law hg.geometry hh,hg.on_window hv.trace ?_⟩
  intro u hu
  refine ⟨hg.envelopes hv hr hu,hg.criterion hv hr hu,fun he => ?_⟩
  have hc : CommonPath S g v u := ⟨hg,hv,hr,hu,he⟩
  exact ⟨hc.all_heights,hc.uniform,hc.selects⟩

lemma position_congr (g : Medium) (he : EqOn H K (Ioi 0)) : position g H = position g K := by
  have hl : Launch H = Launch K := by
    ext r l h
    by_cases hp : 0 < l
    · simp only [Launch,he hp]
    simp [Launch,hp]
  unfold position path sums Segment
  rw [hl]

lemma Regular.transfer (hr : Regular H) (he : EqOn H K (Ici 0)) : Regular K := by
  obtain ⟨d,h,h₁,h₂⟩ := hr
  refine ⟨d,⟨(he (show (0:ℝ) ∈ Ici 0 from le_rfl)).symm.trans h.1,
    fun _ hx => (h.2 _ hx).trans_eq (he hx.le)⟩,h₁,?_⟩
  rcases h₂ with hh|⟨hh,hc,hd⟩
  · exact .inl (fun _ hx => (he hx.le).symm.trans (hh _ hx))
  refine .inr ⟨fun _ hx => (he hx.le).symm.trans_lt (hh _ hx),
    hc.congr (fun _ hx => congrArg EReal.toReal (he (le_of_lt hx)).symm),?_⟩
  intro x y hx hxy
  rw [← he hx,← he (hx.trans hxy.le)]
  exact hd x y hx hxy

lemma HasCost.envelopes (h : HasCost v H) (h₀ : H 0 = 0) :
    EqOn (lowerCost v) H (Ici 0) ∧ EqOn (upperCost v) H (Ici 0) := by
  constructor
  · intro x hx
    rcases (show 0 ≤ x from hx).eq_or_lt with rfl|hp
    · simp [lowerCost,h₀]
    rw [lowerCost,ite_eq_left hp,(h x hp).liminf_eq]
  intro x hx
  rcases (show 0 ≤ x from hx).eq_or_lt with rfl|hp
  · simp [upperCost,h₀]
  rw [upperCost,ite_eq_left hp,(h x hp).limsup_eq]

lemma HasCost.limits (h : HasCost v H) (hg : Admissible S g) (hv : SeedFamily v)
    (hr : Regular H) :
    OnWindow S g v (fun u =>
      AllHeights u (Ioc 0 S) (position g H) ∧ UniformPosition S v u (position g H) ∧
      SelectsWave g u (position g H) (Ioo 0 S)) := by
  obtain ⟨hl,hu⟩ := h.envelopes hr.general.1.1
  have h₁ : X = position g H := position_congr g (hl.mono Ioi_subset_Ici_self)
  have h₂ : Z = position g H := position_congr g (hu.mono Ioi_subset_Ici_self)
  have he : Agreement S g v := fun _ _ => congrFun (h₂.trans h₁.symm) _
  refine hg.on_window hv.trace (fun u hw => ?_)
  have hc : CommonPath S g v u :=
    ⟨hg,hv,⟨hr.transfer hl.symm,hr.transfer hu.symm⟩,hw,he⟩
  rw [← h₁]
  exact ⟨hc.all_heights,hc.uniform,hc.selects⟩


lemma step_family : SeedFamily (fixed step) := by
  have he : (∫ x in (-1:ℝ)..0, step x) = 1 := by
    have he : EqOn step (fun _ => (1:ℝ)) (uIcc (-1) 0) := by
      rw [uIcc_of_le (by norm_num)]
      exact fun _ hx => ite_eq_left hx.2
    rw [intervalIntegral.integral_congr he,intervalIntegral.integral_const,smul_eq_mul]
    norm_num
  refine ⟨1,one_pos,1,one_pos,fun _ _ => ⟨step_trace,?_⟩⟩
  change 1 ≤ ∫ x in (-1:ℝ)..1, step x
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (step_trace.intervalIntegrable (-1) 0) (step_trace.intervalIntegrable 0 1),he]
  exact le_add_of_nonneg_right (step_trace.integral_nonneg zero_le_one)

lemma step_left : UniformLeft (fixed step) := by
  refine ⟨fun _ _ => step_anti,fun ε hε => ?_⟩
  filter_upwards [eventually_le_atBot (0:ℝ)] with x hx T _
  simpa [fixed,step,hx] using hε

lemma step_has_cost : HasCost (fixed step) stepCost := by
  intro l hl
  rw [stepCost,ite_eq_left hl]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  have hp := mul_pos hT hl
  have he := (step_trace.antitone_bounds step_anti (T*l)).2
  rw [step,ite_eq_right hp.not_ge] at he
  have hm : unitMass step (T*l) = 0 :=
    (ENNReal.toReal_eq_zero_iff _).mp (le_antisymm he ENNReal.toReal_nonneg) |>.resolve_right
      (step_trace.unitMass_ne_top _)
  simp [scaleCost,hl,fixed,hm,negLog_zero hT]

lemma Admissible.step_experiment (hg : Admissible S g) : StepExperiment S g := by
  obtain ⟨hw,he,hh⟩ := step_has_cost.limits hg step_family ⟨1,step_regular one_pos⟩
  refine ⟨hw,he,fun u hu => ?_⟩
  obtain ⟨ha,hb,hc⟩ := hh u hu
  exact ⟨ha,fun a b hab => (hb a b hab).2 step_left,hc⟩

end FrontSelection
