module

public import Solutions.Support.WaveLaw

/-! # Compact dependence of the slope on the medium and speed -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {ι : Type*} {l : Filter ι} {u : ι → Scalar} {f : Scalar} {K : Set ℝ}

lemma compact_eventually {p : ι → ℝ → Prop} (hK : IsCompact K)
    (h : ∀ y ∈ K, ∀ᶠ z in l ×ˢ 𝓝[K] y, p z.1 z.2) :
    ∀ᶠ i in l, ∀ x ∈ K, p i x := by
  refine hK.induction_on (p := fun A => ∀ᶠ i in l, ∀ x ∈ A, p i x) ?_ ?_ ?_ ?_
  · simp
  · exact fun _ _ hab hb => hb.mono fun _ hi x hx => hi x (hab hx)
  · intro a b ha hb
    filter_upwards [ha,hb] with i hi hi' x hx
    exact hx.elim (hi _) (hi' _)
  intro y hy
  obtain ⟨s,hs,t,ht,hst⟩ := mem_prod_iff.mp (h y hy)
  exact ⟨t,ht,mem_of_superset hs fun i hi x hx => hst (show (i,x) ∈ s ×ˢ t from ⟨hi,hx⟩)⟩

lemma compact_uniform (hK : IsCompact K) (hf : ContinuousOn f K)
    (h : ∀ y ∈ K, Tendsto (fun z : ι × ℝ => u z.1 z.2) (l ×ˢ 𝓝[K] y) (𝓝 (f y)))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ i in l, ∀ x ∈ K, |u i x - f x| < ε := by
  apply compact_eventually hK
  intro y hy
  have ha := (h y hy).sub ((hf y hy).tendsto.comp tendsto_snd)
  simpa [Function.comp_def] using ha.abs.eventually (gt_mem_nhds (show |f y - f y| < ε by simpa))

variable {S s c y : ℝ} {g : Medium} {r v z : ι → ℝ}

lemma Admissible.moving_tendsto (hg : Admissible S g) (hs : s ∈ Icc 0 S) (hc : 0 ≤ c)
    (hr : Tendsto r l (𝓝[Icc 0 S] s)) (hv : Tendsto v l (𝓝 c)) (hn : ∀ᶠ i in l, 0 ≤ v i)
    (hz : Tendsto z l (𝓝 y)) :
    Tendsto (fun i => movingSlope g (r i) (v i) (z i)) l (𝓝 (movingSlope g s c y)) := by
  obtain ⟨E,he,hb⟩ := hg.g_error hs hr
  have hu : Tendsto (fun i => 1-logistic (z i)) l (𝓝[unitI] (1-logistic y)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(logistic_continuous.continuousAt.tendsto.comp hz).const_sub 1,
      Eventually.of_forall fun _ => unit_flip (logistic_unit _)⟩
  have hm := hr.eventually self_mem_nhdsWithin
  have ht := tendsto_flux (G := fun _ => g) (R := r) (hg.frozen hs) hc
    (unit_flip (logistic_unit y)) (hm.mono fun _ hi => hg.frozen hi) hv hn hu he hb
  exact ht.div (jac_continuous.continuousAt.tendsto.comp hz) (jac_pos y).ne'

lemma SlopeODE.c1 (hp : SlopeODE g s c f) (hg : Frozen g s) : ContDiff ℝ 1 f := by
  obtain ⟨S,hg,hs⟩ := hg
  rw [contDiff_one_iff_deriv]
  refine ⟨fun y => (hp.2 y).differentiableAt,?_⟩
  rw [show deriv f = _ from funext fun y => (hp.2 y).deriv]
  exact ((skew_continuous.mul hp.cont).add ((hg.logistic_cont hs).div hp.cont
    fun y => (hp.pos y).ne')).sub continuous_const

lemma Admissible.slope_tendsto (hg : Admissible S g) (hs : s ∈ Icc 0 S)
    (hc : leastSpeed g s ≤ c) (hr : Tendsto r l (𝓝 s)) (hv : Tendsto v l (𝓝 c))
    (hm : ∀ᶠ i in l, r i ∈ Icc 0 S ∧ leastSpeed g (r i) ≤ v i)
    (hz : Tendsto z l (𝓝 y)) (j : ℕ) (hj : j ≤ 1) :
    Tendsto (fun i => iteratedDeriv j (frozenSlope g (r i) (v i)) (z i))
      l (𝓝 (iteratedDeriv j (frozenSlope g s c) y)) := by
  have h := hg.frozen hs
  have hr' := tendsto_nhdsWithin_iff.mpr ⟨hr,hm.mono fun _ hi => hi.1⟩
  have ht : Tendsto (fun i => frozenSlope g (r i) (v i) (z i)) l (𝓝 (frozenSlope g s c y)) := by
    rw [h.frozen_eq hc]
    refine (hg.moving_tendsto hs (h.least_pos.le.trans hc) hr' hv
      (hm.mono fun _ hi => (hg.frozen hi.1).least_pos.le.trans hi.2) hz).congr' ?_
    filter_upwards [hm] with i hi
    rw [(hg.frozen hi.1).frozen_eq hi.2]
  interval_cases j
  · simpa using ht
  have hg' : Tendsto (fun i => g (r i) (logistic (z i))) l (𝓝 (g s (logistic y))) := by
    apply (hg.continuous (s,logistic y) ⟨hs,logistic_unit _⟩).tendsto.comp
      (f := fun i => (r i,logistic (z i)))
    exact tendsto_nhdsWithin_iff.mpr ⟨hr.prodMk_nhds
      (logistic_continuous.continuousAt.tendsto.comp hz),
      hm.mono fun _ hi => ⟨hi.1,logistic_unit _⟩⟩
  simp only [iteratedDeriv_one,(h.slope hc).2 y |>.deriv]
  refine ((((skew_continuous.continuousAt.tendsto.comp hz).mul ht).add
    (hg'.div ht ((h.slope hc).pos y).ne')).sub hv).congr' ?_
  filter_upwards [hm] with i hi
  exact (((hg.frozen hi.1).slope hi.2).2 _).deriv.symm

lemma Admissible.slope_continuity (hg : Admissible S g) : SlopeContinuity S g := by
  intro s hs c hc r v hr hv hm
  have h := hg.frozen hs
  have hp := (h.slope hc).c1 h
  refine ⟨by simpa using hp,Eventually.of_forall fun i => ?_,?_⟩
  · have hi := hg.frozen (hm i).1
    simpa using (hi.slope (hm i).2).c1 hi
  intro j hj R _ ε hε
  refine compact_uniform isCompact_Icc (hp.continuous_iteratedDeriv j (by simpa)).continuousOn
    (fun y _ => ?_) hε
  exact hg.slope_tendsto hs hc (hr.comp tendsto_fst) (hv.comp tendsto_fst)
    (Eventually.of_forall fun i => hm i.1) (tendsto_snd.mono_right nhdsWithin_le_nhds) j hj

end FrontSelection
