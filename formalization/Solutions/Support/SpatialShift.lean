module

public import Solutions.Support.HeatOrder

/-! # Spatial shifts of mild solutions and comparison of ordered differences -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

def translated (d : ℝ) (u : Field) : Field := fun t x => u t (x+d)
def translateData (d : ℝ) (v : Scalar) : Scalar := fun x => v (x+d)

variable {S T L t : ℝ} {g : Medium} {v z : Scalar} {u w : Field}

lemma Trace.translate (hv : Trace v) (d : ℝ) : Trace (translateData d v) :=
  ⟨hv.1.comp_quasiMeasurePreserving (measurePreserving_add_right volume d).quasiMeasurePreserving,
    fun _ => hv.2 _⟩

lemma heat_translate (v : Scalar) (t x d : ℝ) :
    heat t (translateData d v) x = heat t v (x+d) := by
  rw [heat,heat,← integral_add_right_eq_self (heatTerm t v (x+d)) d]
  simp only [heatTerm,translateData,add_sub_add_right_eq_sub]

lemma Parabolic.translate (p : Parabolic S T g v u) (d : ℝ) :
    Parabolic S T g (translateData d v) (translated d u) := by
  have hr : InRange S T (translated d u) := fun _ ht _ => p.range _ ht _
  have hc : JointOn 0 (S*T) (translated d u) :=
    ContinuousOn.comp p.joint (continuous_fst.continuousOn.prodMk
      (continuous_snd.continuousOn.add continuousOn_const)) (fun _ h => ⟨h.1,mem_univ _⟩)
  obtain ⟨M,hM⟩ := forcing_strip p.adm.react_cont p.scale le_rfl hc hr
  have hi : translated d u 0 = translateData d v := by
    funext x; rw [translated,p.mild.1]; rfl
  refine ⟨p.adm,p.scale,p.initial.translate d,⟨hi,
    ⟨1,fun _ ht _ => (p.trace ht).bdd.bound _⟩,fun _ ht => ((p.trace ht).translate d).1,
    ?_⟩,hr,hc⟩
  intro t ht x
  refine ⟨(p.initial.translate d).bdd.heat_int ht.1 _,fun r hr =>
    (hM.data (open_time ht hr)).heat_int (sub_pos.mpr hr.2) x,
    gaussian_bound.time_int constant_lag hM ht x,?_⟩
  rw [translated,(p.mild.2.2.2 _ ht (x+d)).2.2.2,heat_translate]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  exact (heat_translate (fun y => reaction g (r/T) (u r y)) (t-r) x d).symm

lemma Parabolic.diff_bounds (p : Parabolic S T g v u) (q : Parabolic S T g z w)
    (hF : ReactionLaw S L (extendedReaction g)) (hle : ∀ x, z x ≤ v x)
    (ht : t ∈ Ioc 0 (S*T)) (x : ℝ) :
    heat t v x - heat t z x ≤ Real.exp (L*t)*(u t x-w t x) ∧
    u t x - w t x ≤ Real.exp (L*t)*(heat t v x-heat t z x) := by
  have h := p.difference q hF hle
  simpa only [sub_zero,p.mild.1,q.mild.1,p.initial.bdd.heat_sub q.initial.bdd ht.1]
    using And.intro (h.lower le_rfl ht x) (h.upper le_rfl ht x)

lemma Parabolic.anti_shift (p : Parabolic S T g v u) (hF : ReactionLaw S L (extendedReaction g))
    (ha : Antitone v) (ht : t ∈ Ioc 0 (S*T)) :
    Antitone fun x => Real.exp (L*t)*u t x - heat t v x := by
  intro x y hxy
  have he := (p.diff_bounds (p.translate (y-x)) hF
    (fun z => ha (show z ≤ z+(y-x) by linarith)) ht x).1
  rw [heat_translate,translated,add_sub_cancel] at he
  linarith

end FrontSelection
