module

public import Solutions.Support.FlowStability
public import Solutions.Support.SlopeConvergence

/-! # Uniform approximation by the frozen flow on a fixed physical window -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {S T H s a t δ L ε : ℝ} {g : Medium} {u w : Field} {v : Scalar}

lemma Parabolic.freeze_compare (p : Parabolic S T g v u)
    (ha : 0 ≤ a) (hH : 0 < H) (ht : H+a ≤ S*T) (hs : s ∈ Icc 0 S)
    (q : Parabolic H 1 (FrontSelection.freeze g s) (u a) w)
    (hF : ReactionLaw S L (extendedReaction g)) (hδ : 0 ≤ δ)
    (h : ∀ r ∈ Icc 0 H, ∀ z ∈ unitI, |reaction g ((r+a)/T) z - reaction g s z| ≤ δ)
    (x : ℝ) : |u (H+a) x - w H x| ≤ flowError H L δ ∧
      |dx u (H+a) x - dx w H x| ≤ flowGradError H L δ := by
  have ha' : a ∈ Icc 0 (S*T) := ⟨ha,(le_add_of_nonneg_left hH.le).trans ht⟩
  have hp := (p.restart ha').slide ht
  have hf := (p.ext_force hF).slide ha ht
  have hq := q.mild.law
  have hk := q.ext_force (hF.freeze hs H)
  rw [mul_one] at hk hq
  have hu (r : ℝ) (hr : r ∈ Ioc 0 H) := p.range (r+a)
    ⟨add_nonneg hr.1.le ha,(add_le_add_left hr.2 a).trans ht⟩
  have hw (r : ℝ) (hr : r ∈ Ioc 0 H) := q.range r
    (show r ∈ Icc 0 (H*1) by rw [mul_one]; exact Ioc_subset_Icc_self hr)
  refine hp.stability_c1 hq (p.trace ha') hf hk
    (fun r hr y => unit_dist (hu _ hr y) (hw _ hr y)) hH hF.pos hδ ?_ x
  intro r hr y
  have he := hF.lip s hs (u (r+a) y) (w r y)
  rw [extended_eq g _ (hu _ hr y),extended_eq g _ (hw _ hr y)] at he
  exact (abs_sub_le _ (reaction g s (u (r+a) y)) _).trans
    ((add_le_add (h r (Ioc_subset_Icc_self hr) _ (hu _ hr y)) he).trans_eq (add_comm _ _))

lemma Observes.late {T t : ℕ → ℝ} (h : Observes T t s) (hs : 0 < s) :
    Tendsto t atTop atTop := by
  refine (h.2.pos_mul_atTop hs h.1).congr' ?_
  filter_upwards [h.1.eventually (eventually_gt_atTop (0:ℝ))] with i hi
  exact div_mul_cancel₀ _ hi.ne'

lemma Admissible.freeze_error (hg : Admissible S g) (hs : s ∈ Ioc 0 S)
    {T t : ℕ → ℝ} (ho : Observes T t s) (ht : ∀ᶠ i in atTop, t i ∈ Ioc 0 (S*T i))
    (H : ℝ) (hδ : 0 < δ) :
    ∀ᶠ i in atTop, ∀ r ∈ Icc 0 H, ∀ z ∈ unitI,
      |reaction g ((r+(t i-H))/T i) z - reaction g s z| ≤ δ := by
  refine compact_eventually isCompact_Icc ?_
  intro r hr
  let l := (atTop : Filter ℕ) ×ˢ 𝓝[Icc 0 H] r
  let a := fun p : ℕ × ℝ => (p.2+(t p.1-H))/T p.1
  have hT : Tendsto (fun p => T p.1) l atTop := ho.1.comp tendsto_fst
  have hm : ∀ᶠ p in l, a p ∈ Icc 0 S := by
    filter_upwards [tendsto_snd.eventually self_mem_nhdsWithin,
      hT.eventually (eventually_gt_atTop (0:ℝ)),tendsto_fst.eventually ht,
      tendsto_fst.eventually ((ho.late hs.1).eventually (eventually_ge_atTop H))]
      with p hp hp' ht' hh
    exact div_mem_window hp' ⟨add_nonneg hp.1 (sub_nonneg.mpr hh),
      (add_le_add_left hp.2 _).trans (by simpa using ht'.2)⟩
  have ha : Tendsto a l (𝓝[Icc 0 S] s) := by
    have hu : Tendsto (fun p : ℕ × ℝ => p.2) l (𝓝 r) :=
      tendsto_snd.mono_right nhdsWithin_le_nhds
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,hm⟩
    have hh : Tendsto (fun p : ℕ × ℝ => (p.2-H)/T p.1) l (𝓝 0) :=
      (hu.sub_const H).div_atTop hT
    simpa only [a,show ∀ z b : ℝ, z+(b-H) = (z-H)+b by intros; ring,add_div,zero_add,
      Function.comp_def] using! hh.add (ho.2.comp tendsto_fst)
  obtain ⟨E,he,hb⟩ := hg.g_error (Ioc_subset_Icc_self hs) ha
  filter_upwards [hb,he.eventually (gt_mem_nhds hδ)] with p hp hp' z hz
  have hx : z*(1-z) ≤ 1 := (mul_le_of_le_one_right hz.1 (sub_le_self _ hz.1)).trans hz.2
  rw [reaction,reaction,← mul_sub,abs_mul,abs_of_nonneg (mul_nonneg hz.1 (sub_nonneg.mpr hz.2))]
  exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans ((hp z hz).trans hp'.le)

lemma Admissible.freeze_c1 (hg : Admissible S g) (hs : s ∈ Ioc 0 S)
    {T t : ℕ → ℝ} (ho : Observes T t s) (ht : ∀ᶠ i in atTop, t i ∈ Ioc 0 (S*T i))
    (hH : 0 < H) (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ v u, Trace v → Solves S (T i) g v u →
      ∃ w, Parabolic H 1 (FrontSelection.freeze g s) (u (t i-H)) w ∧
        ∀ x, |u (t i) x - w H x| < ε ∧ |dx u (t i) x - dx w H x| < ε := by
  obtain ⟨L,hF⟩ := hg.extension
  have h₁ : Tendsto (flowError H L) (𝓝[>] 0) (𝓝 0) := by
    simpa [flowError] using! ((show Continuous (flowError H L) by unfold flowError; fun_prop).continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have h₂ : Tendsto (flowGradError H L) (𝓝[>] 0) (𝓝 0) := by
    simpa [flowGradError,flowError] using! ((show Continuous (flowGradError H L) by
      unfold flowGradError flowError; fun_prop).continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  obtain ⟨δ,hδ,h₁',h₂'⟩ := (eventually_mem_nhdsWithin.and
    ((h₁.eventually (gt_mem_nhds hε)).and (h₂.eventually (gt_mem_nhds hε)))).exists
  filter_upwards [hg.freeze_error hs ho ht H hδ,ht,ho.1.eventually (eventually_gt_atTop (0:ℝ)),
    (ho.late hs.1).eventually (eventually_ge_atTop H)] with i hi hi' hT hti v u hv hu
  have p := hu.regular hg hT hv
  have ha : t i - H ∈ Icc 0 (S*T i) :=
    ⟨sub_nonneg.mpr hti,(sub_le_self _ hH.le).trans hi'.2⟩
  have hG := hg.freeze (Ioc_subset_Icc_self hs) hH
  obtain ⟨w,hw,_⟩ := hG.well_posed zero_lt_one (p.trace ha)
  have q := hw.regular hG zero_lt_one (p.trace ha)
  refine ⟨w,q,fun x => ?_⟩
  have hh := p.freeze_compare ha.1 hH (by simpa using hi'.2) (Ioc_subset_Icc_self hs)
    q hF (show 0 ≤ δ from le_of_lt hδ) hi x
  rw [add_sub_cancel] at hh
  exact ⟨hh.1.trans_lt h₁',hh.2.trans_lt h₂'⟩

end FrontSelection
