module

public import Solutions.Support.SpatialShift

/-! # Sharp heat bounds for the step and its derivative -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {S T L t x : ℝ} {g : Medium} {u : Field}

lemma step_trace : Trace step := by
  refine ⟨(measurable_const.ite measurableSet_Iic measurable_const).aemeasurable,fun y => ?_⟩
  unfold step
  split <;> simp [unitI]

lemma step_anti : Antitone step := by
  intro x y h
  unfold step
  split_ifs <;> linarith

lemma heat_step (t x : ℝ) : heat t step x = ∫ y in Ioi x, kernel t y := by
  rw [heat_reflect,← integral_Ici_eq_integral_Ioi,← integral_indicator measurableSet_Ici]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases h : x ≤ y
  · simp [indicator_of_mem (show y ∈ Ici x from h),step,sub_nonpos.mpr h]
  simp [step,h]

lemma heat_step_deriv (ht : 0 < t) (x : ℝ) :
    HasDerivAt (heat t step) (-kernel t x) x := by
  have he (y : ℝ) (hy : x-1 ≤ y) :
      heat t step y = heat t step (x-1) - ∫ z in x-1..y, kernel t z := by
    have hi := kernel_int ht
    have hd : Disjoint (Ioc (x-1) y) (Ioi y) :=
      disjoint_left.mpr fun _ h h' => not_lt.mpr h.2 h'
    rw [heat_step,heat_step,intervalIntegral.integral_of_le hy,← Ioc_union_Ioi_eq_Ioi hy,
      setIntegral_union hd measurableSet_Ioi hi.integrableOn hi.integrableOn,
      add_sub_cancel_left]
  have h := intervalIntegral.integral_hasDerivAt_right ((kernel_cont t).intervalIntegrable (x-1) x)
    (kernel_cont t).stronglyMeasurable.stronglyMeasurableAtFilter (kernel_cont t).continuousAt
  exact (h.const_sub (heat t step (x-1))).congr_of_eventuallyEq
    ((eventually_ge_nhds (show x-1 < x by linarith)).mono he)

lemma kernel_off (ht : 0 < t) {y : ℝ} (h : x*y ≤ 0) :
    kernel t (x-y) ≤ Real.exp (-(x^2)/(4*t))*kernel t y := by
  rw [kernel,kernel,← mul_div_assoc,← Real.exp_add,← add_div]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  rw [Real.exp_le_exp]
  exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)

lemma heat_step_upper (ht : 0 < t) (hx : 0 ≤ x) :
    heat t step x ≤ Real.exp (-(x^2)/(4*t)) := by
  refine le_trans (integral_mono (step_trace.bdd.heat_int ht x)
    ((kernel_int ht).const_mul (Real.exp (-(x^2)/(4*t)))) (fun y => ?_)) ?_
  · unfold heatTerm step
    split
    · rw [mul_one]
      exact kernel_off ht (mul_nonpos_of_nonneg_of_nonpos hx (by assumption))
    rw [mul_zero]
    exact mul_nonneg (Real.exp_pos _).le (kernel_nonneg _ _)
  rw [integral_const_mul,kernel_mass ht,mul_one]

lemma heat_step_lower (ht : 0 < t) (hx : x ≤ 0) :
    heat t (fun y => 1-step y) x ≤ Real.exp (-(x^2)/(4*t)) := by
  have hv := (const_data 1).sub step_trace.bdd
  refine le_trans (integral_mono (hv.heat_int ht x)
    ((kernel_int ht).const_mul (Real.exp (-(x^2)/(4*t)))) (fun y => ?_)) ?_
  · simp only [heatTerm,step]
    split
    · rw [sub_self,mul_zero]
      exact mul_nonneg (Real.exp_pos _).le (kernel_nonneg _ _)
    rw [sub_zero,mul_one]
    exact kernel_off ht (mul_nonpos_of_nonpos_of_nonneg hx (by linarith))
  rw [integral_const_mul,kernel_mass ht,mul_one]

namespace Parabolic

variable (p : Parabolic S T g step u)
include p

lemma step_gradient (hF : ReactionLaw S L (extendedReaction g)) (ht : t ∈ Ioc 0 (S*T)) (x : ℝ) :
    kernel t x ≤ Real.exp (L*t)*(-dx u t x) := by
  have h : deriv (fun y => Real.exp (L*t)*u t y - heat t step y) x ≤ 0 :=
    (p.anti_shift hF step_anti ht).deriv_nonpos
  have hd := (((p.path.diff ht x).hasDerivAt.const_mul (Real.exp (L*t))).sub
    (heat_step_deriv ht.1 x)).deriv
  have he := hd.symm.trans_le h
  change Real.exp (L*t)*dx u t x - -kernel t x ≤ 0 at he
  linarith

lemma step_neg (ht : t ∈ Ioc 0 (S*T)) (x : ℝ) : dx u t x < 0 := by
  obtain ⟨L,hF⟩ := p.adm.extension
  exact neg_pos.mp (pos_of_mul_pos_right
    ((kernel_pos ht.1 x).trans_le (p.step_gradient hF ht x)) (Real.exp_pos _).le)

lemma step_strict (ht : t ∈ Ioc 0 (S*T)) : StrictAnti (u t) :=
  strictAnti_of_deriv_neg (p.step_neg ht)

lemma step_mem (ht : t ∈ Ioc 0 (S*T)) (x : ℝ) : u t x ∈ Ioo (0:ℝ) 1 := by
  have hr := p.range t (Ioc_subset_Icc_self ht)
  exact ⟨(hr _).1.trans_lt (p.step_strict ht (lt_add_one x)),
    (p.step_strict ht (sub_one_lt x)).trans_le (hr _).2⟩

lemma step_right (hF : ReactionLaw S L (extendedReaction g)) (ht : t ∈ Ioc 0 (S*T))
    (hx : 0 ≤ x) : u t x ≤ Real.exp (L*t)*Real.exp (-(x^2)/(4*t)) := by
  have h := (p.relative hF).upper le_rfl ht x
  rw [sub_zero,p.mild.1] at h
  exact h.trans (mul_le_mul_of_nonneg_left (heat_step_upper ht.1 hx) (Real.exp_pos _).le)

lemma step_left (hF : ReactionLaw S L (extendedReaction g)) (ht : t ∈ Ioc 0 (S*T))
    (hx : x ≤ 0) : 1-u t x ≤ Real.exp (L*t)*Real.exp (-(x^2)/(4*t)) := by
  have h := (p.complement hF).upper le_rfl ht x
  simp only [sub_zero,p.mild.1] at h
  exact h.trans (mul_le_mul_of_nonneg_left (heat_step_lower ht.1 hx) (Real.exp_pos _).le)

lemma step_factor (hF : ReactionLaw S L (extendedReaction g)) (ht : t ∈ Ioc 0 (S*T))
    (ht' : t ≤ 1) (x : ℝ) :
    u t x*(1-u t x) ≤ (Real.exp L)^2*Real.sqrt (4*Real.pi)*(-dx u t x) := by
  have hv := p.step_mem ht x
  have hd := neg_pos.mpr (p.step_neg ht x)
  have he := Real.exp_le_exp.mpr (mul_le_of_le_one_right hF.pos.le ht')
  have hs : Real.sqrt (4*Real.pi*t) ≤ Real.sqrt (4*Real.pi) :=
    Real.sqrt_le_sqrt (mul_le_of_le_one_right (by positivity) ht')
  have hp := ht.1
  have hk := p.step_gradient hF ht x
  rw [kernel,div_le_iff₀ (by positivity)] at hk
  calc
    _ ≤ Real.exp (L*t)*Real.exp (-(x^2)/(4*t)) := by
      rcases le_total x 0 with hx|hx
      · exact (mul_le_of_le_one_left (sub_nonneg.mpr hv.2.le) hv.2.le).trans (p.step_left hF ht hx)
      exact (mul_le_of_le_one_right hv.1.le (sub_le_self _ hv.1.le)).trans (p.step_right hF ht hx)
    _ ≤ Real.exp L*(Real.exp L*(-dx u t x)*Real.sqrt (4*Real.pi)) := by
      refine mul_le_mul he (hk.trans ?_) (Real.exp_pos _).le (Real.exp_pos _).le
      exact mul_le_mul (mul_le_mul_of_nonneg_right he hd.le) hs
        (Real.sqrt_nonneg _) (mul_nonneg (Real.exp_pos _).le hd.le)
    _ = _ := by ring

lemma step_ends (ht : t ∈ Ioc 0 (S*T)) :
    Tendsto (u t) atBot (𝓝 1) ∧ Tendsto (u t) atTop (𝓝 0) := by
  obtain ⟨L,hF⟩ := p.adm.extension
  have hp := ht.1
  have h : Tendsto (fun x : ℝ => Real.exp (L*t)*Real.exp (-(x^2)/(4*t))) atTop (𝓝 0) := by
    have hf : Tendsto (fun x : ℝ => -(x^2)/(4*t)) atTop atBot := by
      simp_rw [neg_div]
      exact tendsto_neg_atTop_atBot.comp
        ((tendsto_pow_atTop (by decide : 2 ≠ 0)).atTop_div_const (by positivity : 0 < 4*t))
    simpa using (Real.tendsto_exp_atBot.comp hf).const_mul (Real.exp (L*t))
  have hl : Tendsto (fun x => 1-u t x) atBot (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun x => sub_nonneg.mpr (p.step_mem ht x).2.le)
      ((eventually_le_atBot 0).mono fun _ hx => p.step_left hF ht hx)
    simpa [Function.comp_def] using h.comp tendsto_neg_atBot_atTop
  exact ⟨by simpa using hl.const_sub 1,
    squeeze_zero' (Eventually.of_forall fun x => (p.step_mem ht x).1.le)
      ((eventually_ge_atTop 0).mono fun _ hx => p.step_right hF ht hx) h⟩

lemma step_height (ht : t ∈ Ioc 0 (S*T)) (y : ℝ) : ∃! x, u t x = logistic y := by
  obtain ⟨hl,hr⟩ := p.step_ends ht
  obtain ⟨x,hx⟩ := (hl.eventually (lt_mem_nhds (logistic_lt y))).exists
  obtain ⟨z,hz⟩ := (hr.eventually (gt_mem_nhds (logistic_pos y))).exists
  obtain ⟨a,ha⟩ := intermediate_value_univ z x (p.joint.slice ht)
    (show logistic y ∈ Icc _ _ from ⟨le_of_lt hz,le_of_lt hx⟩)
  exact ⟨a,ha,fun b hb => (p.step_strict ht).injective (hb.trans ha.symm)⟩

end Parabolic

end FrontSelection
