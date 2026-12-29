module

public import Solutions.Support.WaveCutoff
public import Solutions.Support.ReactionSecant

/-! # A strictly positive residual up to the cutoff of the pushed profile -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {g : Medium} {W : Scalar} {S s c v r x δ a : ℝ} {ι : Type*} {l : Filter ι}

lemma Admissible.mean_limit (hg : Admissible S g) (hs : s ∈ Icc 0 S)
    {f k : ι → ℝ} (ha : a ∈ unitI) (hf : Tendsto f l (𝓝 a)) (hk : Tendsto k l (𝓝 a))
    (hm : ∀ᶠ i in l, f i ∈ unitI ∧ k i ∈ unitI) :
    Tendsto (fun i => meanDerivative g s (f i) (k i)) l (𝓝 (reactionD g s a)) := by
  have h (ε : ℝ) (hε : 0 < ε) : ∀ᶠ i in l, ∀ θ ∈ unitI,
      |reactionD g s (θ*(f i-k i)+k i) - reactionD g s a| < ε := by
    refine compact_eventually isCompact_Icc ?_
    intro θ _
    have hu : Tendsto (fun z : ι × ℝ => z.2) (l ×ˢ 𝓝[unitI] θ) (𝓝 θ) :=
      tendsto_snd.mono_right nhdsWithin_le_nhds
    have hz : Tendsto (fun z => z.2*(f z.1-k z.1)+k z.1)
        (l ×ˢ 𝓝[unitI] θ) (𝓝 a) := by
      simpa [Function.comp_def] using
        (hu.mul ((hf.comp tendsto_fst).sub (hk.comp tendsto_fst))).add (hk.comp tendsto_fst)
    have ht : Tendsto (fun z => reactionD g s (z.2*(f z.1-k z.1)+k z.1))
        (l ×ˢ 𝓝[unitI] θ) (𝓝 (reactionD g s a)) := by
      refine (hg.reactD_cont (s,a) ⟨hs,ha⟩).tendsto.comp
        (f := fun z : ι × ℝ => (s,z.2*(f z.1-k z.1)+k z.1))
        (tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.prodMk_nhds hz,?_⟩)
      filter_upwards [tendsto_fst.eventually hm,tendsto_snd.eventually self_mem_nhdsWithin]
        with z h₁ h₂
      exact ⟨hs,unit_segment h₁.1 h₁.2 h₂⟩
    simpa [Real.dist_eq] using (Metric.tendsto_nhds.mp ht ε hε)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hm,h _ (half_pos hε)] with i hi he
  have hc : ContinuousOn (fun θ => reactionD g s (θ*(f i-k i)+k i)) unitI :=
    hg.reactD_cont.comp (continuousOn_const.prodMk
      ((continuousOn_id.mul_const _).add_const _)) (fun _ hθ => ⟨hs,unit_segment hi.1 hi.2 hθ⟩)
  have hd := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun θ => reactionD g s (θ*(f i-k i)+k i)-reactionD g s a)
    (a := 0) (b := 1) (C := ε/2) (by
      rw [uIoc_of_le zero_le_one]
      intro θ hθ
      rw [Real.norm_eq_abs]
      exact (he θ (Ioc_subset_Icc_self hθ)).le)
  rw [intervalIntegral.integral_sub
    ((hc.mono (by rw [uIcc_of_le zero_le_one]; exact Subset.rfl)).intervalIntegrable)
    intervalIntegrable_const] at hd
  exact lt_of_le_of_lt (by simpa [Real.dist_eq,meanDerivative] using hd) (half_lt_self hε)

def pushResidual (g : Medium) (s c v : ℝ) (W : Scalar) (δ r x : ℝ) :=
  (v-c)*deriv W x - δ*tailJet c v x +
    (reaction g r (pushedTrial W (tailWeight c) δ x) - reaction g s (W x))

lemma push_cont (hw : Wave g s c W) (δ : ℝ) : Continuous (pushedTrial W (tailWeight c) δ) :=
  (hw.2.diff.continuous.sub (continuous_const.mul (tail_smooth c).continuous)).max continuous_const

lemma push_unit (hw : Wave g s c W) (hδ : 0 ≤ δ) (x : ℝ) :
    pushedTrial W (tailWeight c) δ x ∈ unitI :=
  ⟨le_max_right _ _,max_le ((sub_le_self _ (mul_nonneg hδ (tail_pos c x).le)).trans
    (hw.range x).2.le) zero_le_one⟩

lemma push_limit (_hw : Wave g s c W) {d y : ι → ℝ} {b : ℝ}
    (hd : Tendsto d l (𝓝 0)) (hy : Tendsto (fun i => W (y i)) l (𝓝 a))
    (ha : 0 ≤ a) (hb : Tendsto (fun i => tailWeight c (y i)) l (𝓝 b)) :
    Tendsto (fun i => pushedTrial W (tailWeight c) (d i) (y i)) l (𝓝 a) := by
  simpa [max_eq_left ha] using!
    (hy.sub (hd.mul hb)).max (tendsto_const_nhds (x := (0:ℝ)))

lemma push_residual_pos (hg : Admissible S g) (hs : s ∈ Icc 0 S)
    (hw : Wave g s c W) (hv : v < c) (hδ : 0 < δ)
    (hp : 0 ≤ W x-δ*tailWeight c x)
    (he : tailJet c v x +
      meanDerivative g s (pushedTrial W (tailWeight c) δ x) (W x) * tailWeight c x ≤ 0) :
    0 < pushResidual g s c v W δ s x := by
  have hh := hg.meanDerivative_mul hs (push_unit hw hδ.le x) (Ioo_subset_Icc_self (hw.range x))
  rw [show pushedTrial W (tailWeight c) δ x = _ from max_eq_left hp] at hh he
  rw [pushResidual,show pushedTrial W (tailWeight c) δ x = _ from max_eq_left hp,← hh]
  have h₁ := mul_pos_of_neg_of_neg (sub_neg.mpr hv) (hw.neg (hg.frozen hs) x)
  linarith only [h₁,mul_nonpos_of_nonneg_of_nonpos hδ.le he]

lemma push_mean (hg : Admissible S g) (hs : s ∈ Icc 0 S) (hw : Wave g s c W)
    {d y : ι → ℝ} {b : ℝ} (hd : Tendsto d l (𝓝[>] 0))
    (ha : a ∈ unitI) (hy : Tendsto (fun i => W (y i)) l (𝓝 a))
    (hb : Tendsto (fun i => tailWeight c (y i)) l (𝓝 b)) :
    Tendsto (fun i => meanDerivative g s (pushedTrial W (tailWeight c) (d i) (y i)) (W (y i)))
      l (𝓝 (reactionD g s a)) := by
  refine hg.mean_limit hs ha (push_limit hw (hd.mono_right nhdsWithin_le_nhds) hy ha.1 hb) hy ?_
  filter_upwards [hd.eventually self_mem_nhdsWithin] with i hi
  exact ⟨push_unit hw (le_of_lt hi) _,Ioo_subset_Icc_self (hw.range _)⟩

lemma push_react_tendsto (hg : Admissible S g) {f k : ι → ℝ} (hs : s ∈ Icc 0 S)
    (ha : a ∈ unitI) (hf : Tendsto f l (𝓝 s)) (hk : Tendsto k l (𝓝 a))
    (hm : ∀ᶠ i in l, f i ∈ Icc 0 S ∧ k i ∈ unitI) :
    Tendsto (fun i => reaction g (f i) (k i)) l (𝓝 (reaction g s a)) :=
  (hg.react_cont (s,a) ⟨hs,ha⟩).tendsto.comp (f := fun i => (f i,k i))
    (tendsto_nhdsWithin_iff.mpr ⟨hf.prodMk_nhds hk,hm⟩)

lemma push_residual_limit (hg : Admissible S g) (hs : s ∈ Icc 0 S)
    (hw : Wave g s c W) {d y k : ι → ℝ}
    (hd : Tendsto d l (𝓝 δ)) (hm : ∀ᶠ i in l, 0 ≤ d i) (hδ : 0 ≤ δ)
    (hy : Tendsto y l (𝓝 x)) (hk : Tendsto k l (𝓝[Icc 0 S] s)) (v : ℝ) :
    Tendsto (fun i => pushResidual g s c v W (d i) (k i) (y i)) l
      (𝓝 (pushResidual g s c v W δ s x)) := by
  have h₁ := hw.2.diff.continuous.continuousAt.tendsto.comp hy
  have h₂ := hw.2.diff'.continuous.continuousAt.tendsto.comp hy
  have h₃ := (tailJet_cont c v).continuousAt.tendsto.comp hy
  have h₄ := (tail_smooth c).continuous.continuousAt.tendsto.comp hy
  have he := (h₁.sub (hd.mul h₄)).max (tendsto_const_nhds (x := (0:ℝ)))
  have hf := push_react_tendsto hg hs (push_unit hw hδ x) (hk.mono_right nhdsWithin_le_nhds)
    he (by
      filter_upwards [hm,hk.eventually self_mem_nhdsWithin] with i hi hi'
      exact ⟨hi',push_unit hw hi _⟩)
  have hj := push_react_tendsto hg hs (Ioo_subset_Icc_self (hw.range x)) tendsto_const_nhds h₁
    (Eventually.of_forall fun _ => ⟨hs,Ioo_subset_Icc_self (hw.range _)⟩)
  exact ((h₂.const_mul (v-c)).sub (hd.mul h₃)).add (hf.sub hj)

lemma push_static (hg : Admissible S g) (hs : s ∈ Icc 0 S) (hw : Wave g s c W)
    (hv : v < c) (hgap : c^2/4-v*c/2 + growth g s < 0) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ x, 0 ≤ W x - δ*tailWeight c x →
      0 < pushResidual g s c v W δ s x := by
  have h := hg.frozen hs
  let l := 𝓝[>] (0:ℝ)
  have hd : ∀ᶠ d in l, 0 < d := self_mem_nhdsWithin
  apply global_eventually
  · have hψ : Tendsto (tailWeight c) atBot (𝓝 1) :=
      tendsto_const_nhds.congr' ((tail_left c).mono fun _ he => he.symm)
    have ht := push_mean hg hs hw (l := l ×ˢ atBot) (d := Prod.fst) (y := Prod.snd)
      tendsto_fst (right_mem_Icc.mpr zero_le_one) (hw.2.2.2.1.comp tendsto_snd)
      (hψ.comp tendsto_snd)
    have hn : reactionD g s 1 < 0 := by
      norm_num [reactionD]
      exact h.pos (right_mem_Ioc.mpr zero_lt_one)
    filter_upwards [tendsto_fst.eventually hd,tendsto_snd.eventually (tailJet_left c v),
      ht.eventually (gt_mem_nhds hn)] with z hz hj ht' hp
    apply push_residual_pos hg hs hw hv hz hp
    rw [hj,zero_add]
    exact mul_nonpos_of_nonpos_of_nonneg ht'.le (tail_pos _ _).le
  · have ht := push_mean hg hs hw (l := l ×ˢ atTop) (d := Prod.fst) (y := Prod.snd)
      tendsto_fst (left_mem_Icc.mpr zero_le_one) (hw.2.2.2.2.1.comp tendsto_snd)
      ((tail_limit (hw.speed_pos h)).comp tendsto_snd)
    have hn : c^2/4-v*c/2 + reactionD g s 0 < 0 := by simpa [reactionD,growth] using hgap
    filter_upwards [tendsto_fst.eventually hd,tendsto_snd.eventually (tailJet_right c v),
      (ht.const_add _).eventually (gt_mem_nhds hn)] with z hz hj ht' hp
    apply push_residual_pos hg hs hw hv hz hp
    rw [hj,← add_mul]
    exact mul_nonpos_of_nonpos_of_nonneg ht'.le (tail_pos _ _).le
  intro x
  have h₀ : 0 < pushResidual g s c v W 0 s x := by
    simpa [pushResidual,pushedTrial,max_eq_left (hw.range x).1.le] using
      mul_pos_of_neg_of_neg (sub_neg.mpr hv) (hw.neg h x)
  have ht := push_residual_limit hg hs hw (l := l ×ˢ 𝓝 x) (d := Prod.fst) (y := Prod.snd)
    (k := fun _ => s) (tendsto_fst.mono_right nhdsWithin_le_nhds)
    (tendsto_fst.eventually (hd.mono fun _ hi => hi.le)) le_rfl tendsto_snd
    (tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds,Eventually.of_forall fun _ => hs⟩) v
  exact (ht.eventually_const_lt h₀).mono fun _ he _ => he

end FrontSelection
