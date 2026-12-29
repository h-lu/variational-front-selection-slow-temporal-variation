module

public import Solutions.Support.PathLip

/-! # Attainment of the start formula by a compact set of triples -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {a c : Scalar} {S s d r l h : ℝ} {H : Cost}

lemma ereal_embedding_cont : Continuous (fun x : ℝ => (x:EReal)) :=
  continuous_iff_continuousAt.mpr fun _ => EReal.tendsto_coe.mpr tendsto_id

lemma GeneralCost.epigraph (hH : GeneralCost H) :
    IsClosed {q : ℝ × ℝ | 0 ≤ q.1 ∧ H q.1 ≤ ↑q.2} :=
  ((lowerSemicontinuousOn_iff_isClosed_epigraph isClosed_Ici).mp hH.2.2.1).preimage
    (continuous_fst.prodMk (ereal_embedding_cont.comp continuous_snd))

def startSet (a : Scalar) (H : Cost) (s : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | p.1 ∈ Icc 0 s ∧ 0 ≤ p.2.1 ∧ H p.2.1 ≤ ↑p.2.2 ∧ p.2.2 ∈ Icc 0 (primitive a p.1)}

def startPay (a c : Scalar) (s : ℝ) (p : ℝ × ℝ × ℝ) :=
  p.2.1 + effective a 0 p.1 p.2.2 + ordinary a c p.1 s

lemma startSet_compact (A : GrowthWindow S a) (hH : GeneralCost H) (hs : s ≤ S) :
    IsCompact (startSet a H s) := by
  obtain ⟨d,hd,hf⟩ := hH.floor
  let K := Icc 0 s ×ˢ Icc 0 (primitive a s/d) ×ˢ Icc 0 (primitive a s)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hp : ContinuousOn (fun p : ℝ × ℝ × ℝ => primitive a p.1) K :=
    (primitive_continuous A.cont).comp continuous_fst.continuousOn
      (fun _ (h : _ ∈ K) => Icc_subset_Icc_right hs h.1)
  have he : startSet a H s = {p ∈ K | p.2.2 ≤ primitive a p.1} ∩
      {p | 0 ≤ p.2.1 ∧ H p.2.1 ≤ ↑p.2.2} := by
    ext p
    constructor
    · rintro ⟨hr,hl,he,hh⟩
      have hle := hh.2.trans (A.mono (Icc_subset_Icc_right hs hr)
        ⟨hr.1.trans hr.2,hs⟩ hr.2)
      have hb : p.2.1 ≤ primitive a s/d := by
        rw [le_div_iff₀ hd,mul_comm]
        exact (EReal.coe_le_coe_iff.mp ((hf _ hl).trans he)).trans hle
      exact ⟨⟨⟨hr,⟨hl,hb⟩,⟨hh.1,hle⟩⟩,hh.2⟩,hl,he⟩
    rintro ⟨⟨hk,hh⟩,hl,he⟩
    exact ⟨hk.1,hl,he,hk.2.2.1,hh⟩
  rw [he]
  refine hK.of_isClosed_subset ((hK.isClosed.isClosed_le
    (continuous_snd.comp continuous_snd).continuousOn hp).inter
      (hH.epigraph.preimage continuous_snd)) ?_
  exact fun _ hp => hp.1.1

lemma startPay_continuous (hg : Geometry S a c) (hs : s ≤ S) (H : Cost) :
    ContinuousOn (startPay a c s) (startSet a H s) := by
  obtain ⟨L,B⟩ := motion_bound hg one_pos
  have hc := (B.ordinary_lipschitz hg one_pos).continuousOn
  have hm : MapsTo (fun p : BudgetPoint => (0,p.1,p.2.2)) (startSet a H s)
      (budget S a) := by
    intro p hp
    exact ⟨⟨le_rfl,hp.1.1.trans (hp.1.2.trans hs)⟩,Icc_subset_Icc_right hs hp.1,
      by simpa using hp.2.2.2⟩
  exact (((continuous_fst.comp continuous_snd).continuousOn).add
    (hg.window.effective_continuous.comp
      (continuous_const.prodMk (continuous_fst.prodMk
        (continuous_snd.comp continuous_snd))).continuousOn hm)).add
    (hc.comp (continuous_fst.prodMk continuous_const).continuousOn
      (fun _ h => ⟨Icc_subset_Icc_right hs h.1,h.1.2,hs⟩))

lemma startPay_le (A : GrowthWindow S a) (hH : IsCost H) (hs : s ≤ S)
    {p : BudgetPoint} (hp : p ∈ startSet a H s) (c : Scalar) :
    Feasible a H s p.1 p.2.1 ∧ startPay a c s p ≤ startValue a c H s p.1 p.2.1 := by
  have hf : Feasible a H s p.1 p.2.1 := ⟨hp.1,hp.2.1,
    hp.2.2.1.trans (EReal.coe_le_coe_iff.mpr hp.2.2.2.2)⟩
  refine ⟨hf,add_le_add (add_le_add le_rfl ?_) le_rfl⟩
  rcases hp.1.1.eq_or_lt with e|e
  · simp [← e]
  have hm := A.effective_strict le_rfl e (hp.1.2.trans hs)
  rw [primitive_zero,sub_zero] at hm
  have h := hp.2.2.1
  rw [hf.finite hH] at h
  exact hm.antitoneOn (hf.price hH) hp.2.2.2 (EReal.coe_le_coe_iff.mp h)

lemma starts_greatest (hg : Geometry S a c) (hH : GeneralCost H) (hs : s ∈ Icc 0 S) :
    IsGreatest (starts a c H s) (path a c H s) := by
  have h0 : (0,0,0) ∈ startSet a H s := by
    exact ⟨left_mem_Icc.mpr hs.1,le_rfl,by simp [hH.1.1],le_rfl,by simp⟩
  obtain ⟨p,hp,hm⟩ := (startSet_compact hg.window hH hs.2).exists_isMaxOn ⟨_,h0⟩
    (startPay_continuous hg hs.2 H)
  obtain ⟨hf,hle⟩ := startPay_le hg.window hH.1 hs.2 hp c
  have he : path a c H s ≤ startPay a c s p := by
    apply (starts_lub hg hH hs).2
    rintro _ ⟨r,l,h,rfl⟩
    exact hm (show (r,l,(H l).toReal) ∈ startSet a H s from
      ⟨h.1,h.2.1,(h.finite hH.1).le,h.price hH.1⟩)
  exact ⟨⟨_,_,hf,le_antisymm (he.trans hle) (hf.start_le hg hH hs.2)⟩,(starts_lub hg hH hs).1⟩

end FrontSelection
