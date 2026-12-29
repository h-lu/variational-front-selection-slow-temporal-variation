module

public import Solutions.Support.SlopeConvergence
public import Solutions.Support.StepWidth

/-! # Comparing level slopes on a finite interval of logarithmic heights -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {N s H t a b c C : ℝ} {g : Medium} {u : Field} {P Q U V : Scalar}

structure PhaseSlice (g : Medium) (s : ℝ) (U P : Scalar) : Prop where
  pos : ∀ y, 0 < P y
  ode : ∀ y, HasDerivAt P (skew y * P y + g s (logistic y)/P y - U y) y

lemma Frozen.phase_slice (h : Frozen g s) (hc : 0 ≤ c) :
    PhaseSlice g s (fun _ => c) (movingSlope g s c) :=
  ⟨h.moving_pos hc,h.moving_deriv hc⟩

lemma Autonomous.phase_slice (p : Parabolic H 1 (freeze g s) step u)
    (ht : t ∈ Ioo 0 (H*1)) :
    PhaseSlice g s (stepSpeed g s u t) (rightSlope u t) := by
  have h (y : ℝ) : (t,y) ∈ Ioo 0 (H*1) ×ˢ (univ : Set ℝ) := ⟨ht,mem_univ _⟩
  refine ⟨fun _ => p.step_branch.pos (h _),fun y => ?_⟩
  have hd : DifferentiableAt ℝ (rightSlope u t) y :=
    (p.step_branch.smooth (h y)).differentiableAt (by norm_num)
  convert! hd.hasDerivAt using 1
  unfold stepSpeed heightSpeed heightSpeedAt freeze
  ring

lemma PhaseSlice.cont (h : PhaseSlice g s U P) : Continuous P :=
  continuous_iff_continuousAt.mpr fun _ => (h.ode _).continuousAt

lemma PhaseSlice.compare (p : PhaseSlice g s U P) (q : PhaseSlice g s V Q)
    (h : Frozen g s) (hab : a ≤ b) (hle : ∀ y ∈ Icc a b, V y ≤ U y) :
    jac b * P b ≤ jac b * Q b + jac a * P a := by
  have h₀ := (mul_pos (jac_pos a) (p.pos a)).le
  have hc : Continuous (fun y => jac y * Q y + jac a * P a) :=
    (jac_continuous.mul q.cont).add continuous_const
  refine scalar_compare (jac_continuous.mul p.cont).continuousOn hc.continuousOn
    (le_add_of_nonneg_left (mul_pos (jac_pos a) (q.pos a)).le) ?_ (right_mem_Icc.mpr hab)
  intro y hy hy'
  have hj := (jac_pos y).le
  have ht : Q y < P y :=
    lt_of_mul_lt_mul_left ((le_add_of_nonneg_right h₀).trans_lt hy') hj
  have hg := h.pos (Ioo_subset_Ioc_self (logistic_mem y))
  have h₁ := div_le_div_of_nonneg_left hg.le (q.pos y) ht.le
  refine ⟨_,_,(jac_deriv y).mul (p.ode y),((jac_deriv y).mul (q.ode y)).add_const _,?_⟩
  linarith only [mul_le_mul_of_nonneg_left h₁ hj,
    mul_le_mul_of_nonneg_left (hle y (Ioo_subset_Icc_self hy)) hj]

lemma jac_neg (y : ℝ) : jac (-y) = jac y := by
  rw [jac,logistic_neg,sub_sub_cancel,mul_comm,jac]

lemma flux_cutoff (C : ℝ) : Tendsto (fun y => jac y*(C*Real.sqrt (1+|y|))) atTop (𝓝 0) := by
  have he : Tendsto (fun y => (1+y)*Real.exp (-y)) atTop (𝓝 0) := by
    simpa [add_mul] using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).add
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)
  have ht : Tendsto (fun y => jac y * Real.sqrt (1+|y|)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun y => mul_nonneg
      (jac_pos _).le (Real.sqrt_nonneg _)) ?_ he
    filter_upwards [eventually_ge_atTop (0:ℝ)] with y hy
    rw [mul_comm,abs_of_nonneg hy]
    exact mul_le_mul (Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩)
      ((mul_le_of_le_one_right (logistic_pos _).le (sub_le_self _ (logistic_pos _).le)).trans
        (logi_bound y)) (jac_pos _).le (by positivity)
  simpa only [mul_left_comm _ C, mul_zero] using ht.const_mul C

lemma Frozen.subcritical_flux (h : Frozen g s) (hc : 0 ≤ c)
    (hcl : c < leastSpeed g s) (C : ℝ) :
    ∀ᶠ N in atTop, jac N*(C*Real.sqrt (1+|N|)) + jac (-N)*movingSlope g s c (-N) <
      jac N* movingSlope g s c N := by
  have hpos : 0 < flux g s c 1 := (Real.sqrt_nonneg _).lt_of_ne fun e =>
    hcl.not_ge (h.least.2 (h.speed_of_flux hc e.symm))
  have hu : Tendsto (fun y => 1-logistic y) atTop (𝓝[unitI] 1) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using logistic_top.const_sub 1,
      Eventually.of_forall fun _ => unit_flip (logistic_unit _)⟩
  have ht := (h.flux_cont hc 1 (right_mem_Icc.mpr zero_le_one)).tendsto.comp hu
  have hh := (flux_cutoff C).add ((h.moving_bot hc).comp tendsto_neg_atTop_atBot)
  filter_upwards [hh.eventually_lt ht (by simpa using hpos)] with y hy
  rw [h.moving_mul hc y]
  exact hy

variable {R ε d : ℝ}

lemma PhaseSlice.compare_cutoff (p : PhaseSlice g s U P) (h : Frozen g s)
    (hc : 0 ≤ c) (hcd : c < d) (hm : Monotone U)
    (hp : ∀ y, P y ≤ C*Real.sqrt (1+|y|))
    (hf : U N - U (-N) ≤ d-c)
    (hb : jac N*(C*Real.sqrt (1+|N|)) + jac (-N)*movingSlope g s d (-N) <
      jac N* movingSlope g s d N)
    {y : ℝ} (hy : y ∈ Icc (-N) N) :
    jac y * P y ≤ jac y * movingSlope g s c y + jac N*(C*Real.sqrt (1+|N|)) := by
  have hv : d < U N := by
    by_contra! he
    have h' := (h.phase_slice (hc.trans hcd.le)).compare p h (hy.1.trans hy.2)
      (fun _ hz => (hm hz.2).trans he)
    exact hb.not_ge (h'.trans (add_le_add_left
      (mul_le_mul_of_nonneg_left (hp N) (jac_pos N).le) _))
  have hw := p.compare (h.phase_slice hc) h hy.1
    (fun _ hz => le_trans (show c ≤ U (-N) by linarith only [hv,hf]) (hm hz.1))
  refine hw.trans (add_le_add le_rfl ?_)
  simpa only [jac_neg,abs_neg] using (mul_le_mul_of_nonneg_left (hp (-N)) (jac_pos (-N)).le)

lemma Frozen.near_subcritical (h : Frozen g s) (R : ℝ) (hε : 0 < ε) :
    ∃ c ∈ Ioo 0 (leastSpeed g s), ∀ y ∈ Icc (-R) R,
      movingSlope g s c y ≤ leastSlope g s y + ε := by
  obtain ⟨S,hg,hs⟩ := h
  have h := hg.frozen hs
  let l := 𝓝[<] (leastSpeed g s)
  have hm : ∀ᶠ c in l, c ∈ Ioo 0 (leastSpeed g s) := Ioo_mem_nhdsLT h.least_pos
  have he : ∀ᶠ c in l, ∀ y ∈ Icc (-R) R, |movingSlope g s c y - leastSlope g s y| < ε := by
    refine compact_uniform isCompact_Icc h.star.cont.continuousOn ?_ hε
    intro y _
    rw [leastSlope,h.frozen_eq le_rfl]
    exact hg.moving_tendsto hs h.least_pos.le
      (tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds,Eventually.of_forall fun _ => hs⟩)
      (tendsto_fst.mono_right nhdsWithin_le_nhds)
      (tendsto_fst.eventually (hm.mono fun _ hi => hi.1.le))
      (tendsto_snd.mono_right nhdsWithin_le_nhds)
  obtain ⟨c,hc,hc'⟩ := (hm.and he).exists
  exact ⟨c,hc,fun y hy => by linarith only [(abs_lt.mp (hc' y hy)).2]⟩

lemma Frozen.select_cutoff (h : Frozen g s) (hR : 0 < R) (hε : 0 < ε) (C : ℝ) :
    ∃ N > (0:ℝ), ∃ δ > (0:ℝ), ∀ U P, PhaseSlice g s U P → Monotone U →
      (∀ y, P y ≤ C*Real.sqrt (1+|y|)) → U N - U (-N) ≤ δ →
      ∀ y ∈ Icc (-R) R, P y ≤ leastSlope g s y + ε := by
  obtain ⟨c,hc,he⟩ := h.near_subcritical R (half_pos hε)
  obtain ⟨d,hd,hd'⟩ := exists_between hc.2
  obtain ⟨x,_,hx⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (show -R ≤ R by linarith)) jac_continuous.continuousOn
  have hsmall := (flux_cutoff C).eventually (gt_mem_nhds (mul_pos (jac_pos x) (half_pos hε)))
  obtain ⟨N,hN,hb,hN'⟩ := ((eventually_ge_atTop R).and
    ((h.subcritical_flux (hc.1.trans hd).le hd' C).and hsmall)).exists
  refine ⟨N,hR.trans_le hN,d-c,sub_pos.mpr hd,fun U P p hm hp hf y hy => ?_⟩
  have h₀ := p.compare_cutoff h hc.1.le hd hm hp hf hb
    (Icc_subset_Icc (neg_le_neg hN) hN hy)
  apply le_of_mul_le_mul_left _ (jac_pos y)
  have h₁ := mul_le_mul_of_nonneg_left (he y hy) (jac_pos y).le
  have h₂ := mul_le_mul_of_nonneg_right (show jac x ≤ jac y from hx hy) (half_pos hε).le
  linarith only [h₀,h₁,h₂,hN']

end FrontSelection
