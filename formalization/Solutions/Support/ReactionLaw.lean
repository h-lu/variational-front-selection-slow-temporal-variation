module

public import Solutions.Support.ReactionJets
public import Solutions.Support.HeatMultiplier

/-! # Lipschitz estimates and bounded joint forcing -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

def forcing (F : Medium) (T : ℝ) (u : Field) : Field := fun t x => F (t/T) (u t x)

structure ReactionLaw (S L : ℝ) (F : Medium) : Prop where
  pos : 0 < L
  cont : ContinuousOn (Function.uncurry F) (Icc 0 S ×ˢ univ)
  bound : ∀ s ∈ Icc 0 S, ∀ z, |F s z| ≤ L
  lip : ∀ s ∈ Icc 0 S, ∀ y z, |F s y - F s z| ≤ L * |y-z|

variable {S T L M s t a : ℝ} {F g : Medium} {v : Scalar} {u : Field}

lemma Admissible.extension (hg : Admissible S g) :
    ∃ L, ReactionLaw S L (extendedReaction g) := by
  obtain ⟨L,hL,hl⟩ := hg.lipschitz_reaction
  refine ⟨L,hL,?_,?_,fun _ hs y z => (hl _ hs _ (clip_mem y) _ (clip_mem z)).trans
    (mul_le_mul_of_nonneg_left (clip_dist y z) hL.le)⟩
  · exact hg.react_cont.comp (continuous_fst.continuousOn.prodMk
      (continuous_const.max (continuous_const.min continuous_snd)).continuousOn)
      (fun _ h => ⟨h.1,clip_mem _⟩)
  intro s hs z
  have h := hl _ hs _ (clip_mem z) _ (left_mem_Icc.mpr zero_le_one)
  rw [reaction_zero,sub_zero,sub_zero,abs_of_nonneg (clip_mem z).1] at h
  exact h.trans (mul_le_of_le_one_right hL.le (clip_mem z).2)

namespace ReactionLaw
variable (hF : ReactionLaw S L F)
include hF

lemma data (hT : 0 < T) (ht : t ∈ Icc 0 (S*T)) (hv : AEMeasurable v volume) :
    BoundedData L (fun x => F (t/T) (v x)) := by
  have hs := div_mem_window hT ht
  have hc : Continuous (F (t/T)) :=
    hF.cont.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨hs,mem_univ _⟩)
  exact ⟨hc.measurable.comp_aemeasurable hv,fun x => hF.bound _ hs _⟩

lemma strip (hT : 0 < T) (hu : JointOn 0 (S*T) u) :
    StripData 0 (S*T) L (forcing F T u) :=
  ⟨hF.cont.comp ((continuous_fst.continuousOn.div_const T).prodMk hu)
    (fun _ h => ⟨div_mem_window hT (Ioc_subset_Icc_self h.1),mem_univ _⟩),
    fun _ h _ => hF.bound _ (div_mem_window hT (Ioc_subset_Icc_self h)) _⟩

lemma shifted_mono (hs : s ∈ Icc 0 S) :
    Monotone fun y => L*y + F s y := by
  intro y z h
  have he := (le_abs_self _).trans (hF.lip s hs y z)
  rw [abs_of_nonpos (sub_nonpos.mpr h)] at he
  linarith

lemma shifted_lip (hs : s ∈ Icc 0 S) (y z : ℝ) :
    |(L*y+F s y)-(L*z+F s z)| ≤ (2*L)*|y-z| := by
  rw [show L*y+F s y-(L*z+F s z) = L*(y-z)+(F s y-F s z) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos hF.pos]
  linarith [hF.lip _ hs y z]

end ReactionLaw

lemma forcing_strip (hc : ContinuousOn (Function.uncurry F) (Icc 0 S ×ˢ unitI))
    (hT : 0 < T) (ha : 0 ≤ a) (hu : JointOn a (S*T) u)
    (hr : InRange S T u) : ∃ M, StripData a (S*T) M (forcing F T u) := by
  have hm : ∀ t ∈ Ioc a (S*T), t ∈ Icc 0 (S*T) :=
    fun _ h => ⟨ha.trans h.1.le,h.2⟩
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
  refine ⟨M,hc.comp ((continuous_fst.continuousOn.div_const T).prodMk hu)
    (fun p h => ⟨div_mem_window hT (hm _ h.1),hr _ (hm _ h.1) _⟩),fun t ht x => ?_⟩
  rw [← Real.norm_eq_abs]
  exact hM (t/T,u t x) ⟨div_mem_window hT (hm _ ht),hr _ (hm _ ht) _⟩

end FrontSelection
