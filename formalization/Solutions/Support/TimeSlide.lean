module

public import Solutions.Support.CrossingOrder
public import Solutions.Support.LogGradient

/-! # Restarting a parabolic solution on a translated time window -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

def freeze (g : Medium) (s : ℝ) : Medium := fun _ => g s

def timeSlide (a : ℝ) (u : Field) : Field := fun t => u (t+a)

variable {S T B a b t s L K m : ℝ} {g G : Medium} {v F : Scalar} {u w : Field}

lemma Admissible.freeze (hg : Admissible S g) (hs : s ∈ Icc 0 S) (hB : 0 < B) :
    Admissible B (FrontSelection.freeze g s) := by
  refine ⟨hB,fun _ _ => hg.2.1 _ hs,1,right_mem_Ioc.mpr zero_lt_one,1,zero_lt_one,?_⟩
  intro r _ t _ j _ z _
  simp [FrontSelection.freeze,abs_nonneg]

lemma ReactionLaw.freeze (hF : ReactionLaw S L (extendedReaction g))
    (hs : s ∈ Icc 0 S) (B : ℝ) : ReactionLaw B L (extendedReaction (FrontSelection.freeze g s)) :=
  ⟨hF.pos,hF.cont.comp (continuousOn_const.prodMk continuous_snd.continuousOn)
    (fun _ h => ⟨hs,h.2⟩),fun _ _ => hF.bound s hs,fun _ _ => hF.lip s hs⟩

lemma StepTrial.freeze (h : StepTrial S K g F m) (hs : s ∈ Icc 0 S) (B : ℝ) :
    StepTrial B K (FrontSelection.freeze g s) F m :=
  ⟨h.smooth,h.pos,h.lower,h.upper,fun _ _ => h.source s hs⟩

lemma JointOn.slide (hu : JointOn 0 b u) (ha : 0 ≤ a) (hB : B+a ≤ b) :
    JointOn 0 B (timeSlide a u) :=
  ContinuousOn.comp hu ((continuous_fst.continuousOn.add continuousOn_const).prodMk
    continuous_snd.continuousOn) (fun _ h =>
      ⟨⟨add_pos_of_pos_of_nonneg h.1.1 ha,(add_le_add_left h.1.2 a).trans hB⟩,mem_univ _⟩)

lemma StripData.slide (hu : StripData 0 b L u) (ha : 0 ≤ a) (hB : B+a ≤ b) :
    StripData 0 B L (timeSlide a u) :=
  ⟨hu.cont.slide ha hB,fun _ h => hu.bound _
    ⟨add_pos_of_pos_of_nonneg h.1 ha,(add_le_add_left h.2 a).trans hB⟩⟩

lemma HeatFlow.slide (h : HeatFlow a b v w u) (hB : B+a ≤ b) :
    HeatFlow 0 B v (timeSlide a w) (timeSlide a u) := by
  intro t ht x
  have ht' : t+a ∈ Ioc a b := ⟨lt_add_of_pos_left _ ht.1,(add_le_add_left ht.2 a).trans hB⟩
  rw [timeSlide,h _ ht',add_sub_cancel_right,sub_zero,potential,potential,
    open_integral ht.1.le,open_integral ht'.1.le]
  have he := intervalIntegral.integral_comp_add_right (a := 0) (b := t)
    (fun r => convolve kernel (t+a-r) (w r) x) a
  simpa only [zero_add,add_sub_add_right_eq_sub,timeSlide] using
    congrArg (heat t v x + ·) he.symm

namespace Parabolic

variable (p : Parabolic S T g v u)
include p

lemma restart (ha : a ∈ Icc 0 (S*T)) :
    HeatFlow a (S*T) (u a) (forcing (reaction g) T u) u := by
  rcases ha.1.eq_or_lt with h|h
  · subst a; rw [p.mild.1]; exact p.mild.law
  obtain ⟨L,hF⟩ := p.adm.extension
  exact p.mild.law.restart p.initial.bdd (p.ext_force hF) ⟨h,ha.2⟩

lemma slide (ha : 0 ≤ a) (hB : B+a ≤ S*T) (hg : Admissible B G)
    (he : ∀ r, G (r/1) = g ((r+a)/T)) : Parabolic B 1 G (u a) (timeSlide a u) := by
  have hB' : B*1+a ≤ S*T := by rwa [mul_one]
  have hm (t : ℝ) (ht : t ∈ Icc 0 (B*1)) : t+a ∈ Icc 0 (S*T) :=
    ⟨add_nonneg ht.1 ha,(add_le_add_left ht.2 a).trans hB'⟩
  have ha' : a ∈ Icc 0 (S*T) := ⟨ha,(le_add_of_nonneg_left hg.1.le).trans hB⟩
  have hr : InRange B 1 (timeSlide a u) := fun _ ht => p.range _ (hm _ ht)
  have hc := p.joint.slide ha hB'
  obtain ⟨M,hM⟩ := forcing_strip hg.react_cont zero_lt_one le_rfl hc hr
  have hflow := (p.restart ha').slide hB'
  have hwe : timeSlide a (forcing (reaction g) T u) =
      forcing (reaction G) 1 (timeSlide a u) := by
    funext r y
    simp only [timeSlide,forcing,reaction,he]
  rw [hwe] at hflow
  refine ⟨hg,zero_lt_one,p.trace ha',⟨by simp [timeSlide],
    ⟨1,fun _ ht _ => (p.trace (hm _ ht)).bdd.bound _⟩,fun _ ht => (p.trace (hm _ ht)).1,
    ?_⟩,hr,hc⟩
  intro t ht x
  refine ⟨(p.trace ha').bdd.heat_int ht.1 _,fun r hr =>
    (hM.data (open_time ht hr)).heat_int (sub_pos.mpr hr.2) x,
    gaussian_bound.time_int constant_lag hM ht x,?_⟩
  simpa only [sub_zero] using! hflow _ ht x

end Parabolic

end FrontSelection
