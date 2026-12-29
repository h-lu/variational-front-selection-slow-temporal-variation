module

public import Solutions.Support.PushResidual
public import Solutions.Support.LowerSolution

/-! # Persistence of the strict lower inequality under a change of slow time -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {g : Medium} {W : Scalar} {S s c v r x δ ε : ℝ}

lemma push_near (hg : Admissible S g) (hs : s ∈ Icc 0 S) (hw : Wave g s c W)
    (hv : v < c) (hδ : δ ∈ Ioo (0:ℝ) 1)
    (hcut : ∀ᶠ x in atTop, W x < δ*tailWeight c x)
    (hp : ∀ x, 0 ≤ W x - δ*tailWeight c x → 0 < pushResidual g s c v W δ s x) :
    ∀ᶠ r in 𝓝[Icc 0 S] s, ∀ x, 0 < pushedTrial W (tailWeight c) δ x →
      0 < pushResidual g s c v W δ r x := by
  have h := hg.frozen hs
  have h₀ (x : ℝ) (hx : 0 < pushedTrial W (tailWeight c) δ x) :
      δ*tailWeight c x < W x := sub_pos.mp ((lt_max_iff.mp hx).resolve_right (lt_irrefl _))
  let l := 𝓝[Icc 0 S] s
  apply global_eventually
  · have h₁ : Tendsto (pushedTrial W (tailWeight c) δ) atBot (𝓝 (1-δ)) := by
      refine (hw.2.2.2.1.sub_const δ).congr' ?_
      filter_upwards [tail_left c,hw.2.2.2.1.eventually_const_lt hδ.2] with x hx hx'
      rw [pushedTrial,hx,mul_one,max_eq_left (sub_nonneg.mpr hx'.le)]
    have h₂ : 1-δ ∈ Ioo (0:ℝ) 1 := open_flip hδ
    have ht := push_react_tendsto hg hs (l := l ×ˢ atBot)
      (Ioo_subset_Icc_self h₂) (f := Prod.fst)
      (tendsto_fst.mono_right nhdsWithin_le_nhds) (h₁.comp tendsto_snd)
      (by
        filter_upwards [tendsto_fst.eventually self_mem_nhdsWithin] with z hz
        exact ⟨hz,push_unit hw hδ.1.le _⟩)
    have hu : Tendsto (fun x => reaction g s (W x)) atBot (𝓝 0) := by
      rw [← reaction_one g s]
      exact push_react_tendsto hg hs (right_mem_Icc.mpr zero_le_one)
        tendsto_const_nhds hw.2.2.2.1 (Eventually.of_forall fun _ =>
          ⟨hs,Ioo_subset_Icc_self (hw.range _)⟩)
    filter_upwards [(hu.comp tendsto_snd).eventually_lt ht (hg.reaction_pos hs h₂),
      tendsto_snd.eventually (tailJet_left c v)] with z hz hj _
    rw [pushResidual,hj,mul_zero,sub_zero]
    exact add_pos (mul_pos_of_neg_of_neg (sub_neg.mpr hv) (hw.neg h _)) (sub_pos.mpr hz)
  · filter_upwards [tendsto_snd.eventually hcut] with z hz he
    exact (hz.not_ge (h₀ _ he).le).elim
  intro x
  rcases le_or_gt (δ*tailWeight c x) (W x) with he|he
  · have ht := push_residual_limit hg hs hw (l := l ×ˢ 𝓝 x) (d := fun _ => δ)
      (y := Prod.snd) (k := Prod.fst) tendsto_const_nhds (Eventually.of_forall fun _ => hδ.1.le)
      hδ.1.le tendsto_snd tendsto_fst v
    exact (ht.eventually_const_lt (hp x (sub_nonneg.mpr he))).mono fun _ h' _ => h'
  have he' := hw.2.diff.continuous.continuousAt.tendsto.eventually_lt
    ((tail_smooth c).continuous.continuousAt.tendsto.const_mul δ) he
  filter_upwards [tendsto_snd.eventually he'] with z hz hz'
  exact (hz.not_ge (h₀ _ hz').le).elim

lemma push_jets (hw : Wave g s c W) (hx : 0 < pushedTrial W (tailWeight c) δ x)
    (v r : ℝ) :
    let V := pushedTrial W (tailWeight c) δ
    ContDiffAt ℝ 2 V x ∧
    deriv (deriv V) x + v*deriv V x + reaction g r (V x) = pushResidual g s c v W δ r x := by
  have hc : ContDiffAt ℝ 2 (tailWeight c) x := ((tail_smooth c).of_le (by norm_num)).contDiffAt
  have hd : ContDiffAt ℝ 2 (fun z => δ*tailWeight c z) x := contDiffAt_const.mul hc
  have he : pushedTrial W (tailWeight c) δ =ᶠ[𝓝 x] fun z => W z-δ*tailWeight c z := by
    have ht := (hw.2.1.contDiffAt (x := x)).sub hd
    have h₀ := (lt_max_iff.mp hx).resolve_right (lt_irrefl _)
    filter_upwards [ht.continuousAt.eventually (lt_mem_nhds h₀)] with y hy
    exact max_eq_left (le_of_lt hy)
  refine ⟨(hw.2.1.contDiffAt.sub hd).congr_of_eventuallyEq he,?_⟩
  rw [he.deriv.deriv_eq,he.deriv_eq,second_sub hw.2.1.contDiffAt hd,
    scale_second hc]
  erw [deriv_sub (hw.2.diff _) (hd.differentiableAt (by norm_num)),
    deriv_const_mul_field,pushResidual,tailJet]
  linarith only [hw.2.2.2.2.2 x]

lemma push_bound (hw : Wave g s c W) (hδ : 0 < δ) :
    ∃ z < (1:ℝ), ∀ x, pushedTrial W (tailWeight c) δ x ∈ Icc 0 z := by
  refine ⟨max (1-δ) (W 0),max_lt (sub_lt_self _ hδ) (hw.range 0).2,fun x => ?_⟩
  refine ⟨le_max_right _ _,max_le ?_ (le_max_of_le_right (hw.range 0).1.le)⟩
  rcases le_total x 0 with h|h
  · apply le_max_of_le_left
    simpa [tailWeight,Real.smoothTransition.zero_of_nonpos h] using (hw.range x).2.le
  exact le_max_of_le_right ((sub_le_self _ (mul_pos hδ (tail_pos c x)).le).trans (hw.1.antitone h))

lemma push_speed (hc : 0 < c) (ha : 4*growth g s < c^2) (hε : 0 < ε) :
    ∃ v ∈ Ioo (max 0 (c-ε)) c, c^2/4-v*c/2+growth g s < 0 := by
  have hm : ∀ᶠ v in 𝓝[<] c, v ∈ Ioo (max 0 (c-ε)) c :=
    Ioo_mem_nhdsLT (max_lt hc (sub_lt_self _ hε))
  have ht : Continuous (fun v => c^2/4-v*c/2+growth g s) := by fun_prop
  exact (hm.and (ht.continuousWithinAt.tendsto.eventually
    (gt_mem_nhds (show c^2/4-c*c/2+growth g s < 0 by linarith)))).exists

lemma pushed_estimate_proof : PushedEstimate := by
  intro S g hg s hs c W hp ε hε
  have h := hg.frozen hs
  have hw : Wave g s c W := h.profile_wave le_rfl
  have ha : 4*growth g s < c^2 := by
    nlinarith only [Real.sq_sqrt h.growth_nonneg,
      pow_lt_pow_left₀ hp (by positivity) (show 2 ≠ (0:ℕ) by decide)]
  obtain ⟨v,hv,hgap⟩ := push_speed (show 0 < c from h.least_pos) ha hε
  have hb : c/2 < betaStar g s := by
    unfold betaStar nuPlus
    change c/2 < (c + Real.sqrt (c^2-4*growth g s))/2
    linarith only [Real.sqrt_pos.mpr (sub_pos.mpr ha)]
  have he : RightExponent W (betaStar g s) := hw.spatial_exponent h
    (by rw [← h.frozen_eq le_rfl]; exact h.star_top)
  refine ⟨v,hv,tailWeight c,tail_smooth c,tail_pos c,tail_left c,tail_right c,?_⟩
  filter_upwards [push_static hg hs hw hv.2 hgap,Ioo_mem_nhdsGT (hw.range 0).1]
    with δ hδ hd
  have hcut := hw.tail_cut he hb hd.1
  have h₀ : 0 < pushedTrial W (tailWeight c) δ 0 := by
    apply lt_max_of_lt_left
    simpa [tailWeight] using hd.2
  refine ⟨h₀,push_bound hw hd.1,hcut.mono (fun _ h' => max_eq_right (sub_nonpos.mpr h'.le)),?_⟩
  filter_upwards [push_near hg hs hw hv.2 ⟨hd.1,hd.2.trans (hw.range _).2⟩ hcut hδ] with r hr x hx
  exact ⟨(push_jets hw hx v r).1,(hr x hx).trans_eq (push_jets hw hx v r).2.symm⟩

end FrontSelection
