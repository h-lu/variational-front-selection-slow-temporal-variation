module

public import Solutions.Support.WeightedPropagation

/-! # Superposition of reflected solutions from separate inputs -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {a b L K M N P : ℝ} {B Q v z c : Scalar} {u U w W k : Field}

lemma HalfData.add (hv : HalfData M v) (hz : HalfData N z) : HalfData (M+N) (v+z) :=
  ⟨hv.meas.add hz.meas,fun _ hx => (abs_add_le _ _).trans (add_le_add (hv.bound _ hx) (hz.bound _ hx))⟩

lemma oddPart_add (v z : Scalar) : oddPart (v+z) = oddPart v + oddPart z := by
  funext x
  simp only [oddPart,Pi.add_apply,indicator]
  split_ifs <;> ring

lemma MeasStrip.sum (hw : MeasStrip a b M w) (hW : MeasStrip a b N W) :
    MeasStrip a b (M+N) (w+W) := hw.add hW

lemma GaussianBound.potential_add (hk : GaussianBound k c) (hc : integrableLag c)
    (hw : MeasStrip a b M w) (hW : MeasStrip a b N W) {t : ℝ} (ht : t ∈ Ioc a b) (x : ℝ) :
    potential k a (w+W) t x = potential k a w t x + potential k a W t x := by
  rw [potential,potential,potential,← integral_add (hk.measured_int hc hw ht x)
    (hk.measured_int hc hW ht x)]
  exact setIntegral_congr_fun measurableSet_Ioo (fun _ hr =>
    hk.conv_add (hw.data (open_time ht hr)) (hW.data (open_time ht hr)) (sub_pos.mpr hr.2) _)

lemma massSource_add (Q : Scalar) (w W u U : Field) :
    massSource Q (w+W) (u+U) = massSource Q w u + massSource Q W U := by
  funext r
  have he : (fun y => Q r * (u+U) r y + (w+W) r y) =
      (fun y => Q r * u r y + w r y) + (fun y => Q r * U r y + W r y) := by
    funext y
    simp only [Pi.add_apply]
    ring
  exact (congrArg oddPart he).trans (oddPart_add _ _)

lemma driftSource_add (B : Scalar) (u U : Field) :
    driftSource B (u+U) = driftSource B u + driftSource B U := by
  funext r y
  simp only [driftSource,evenPart,Pi.add_apply,mul_add]

namespace Reflected

lemma add (hu : Reflected a b B Q v w u) (hU : Reflected a b B Q z W U)
    (hb : DriftBounds a b L B Q) (hv : HalfData M v) (hz : HalfData N z)
    (hw : MeasStrip a b K w) (hW : MeasStrip a b P W) :
    Reflected a b B Q (v+z) (w+W) (u+U) := by
  obtain ⟨M',hm⟩ := hu.strip
  obtain ⟨N',hn⟩ := hU.strip
  refine ⟨by rw [Pi.add_apply,hu.start,hU.start,oddPart_add],⟨_,hm.add hn⟩,?_⟩
  intro t ht x
  rw [Pi.add_apply,Pi.add_apply,hu.eq _ ht,hU.eq _ ht]
  unfold halfStep
  rw [oddPart_add,show oddPart v + oddPart z = fun y => oddPart v y + oddPart z y from rfl,
    hv.odd.heat_add hz.odd (sub_pos.mpr ht.1),
    massSource_add,driftSource_add,gaussian_bound.potential_add constant_lag
      (hb.mass hw hm) (hb.mass hW hn) ht,
    dx_gaussian.potential_add gradNorm_int (hb.flux hm) (hb.flux hn) ht]
  ring

lemma congr (hu : Reflected a b B Q v w u)
    (hv : EqOn v z (Ioi 0)) (hw : EqOn w W (Ioo a b)) :
    Reflected a b B Q z W u := by
  have he : oddPart v = oddPart z := by
    funext y
    rw [oddPart,oddPart,indicator_congr hv]
  refine ⟨hu.start.trans he,hu.strip,?_⟩
  intro t ht x
  rw [hu.eq _ ht,halfStep,halfStep,he]
  congr 2
  exact setIntegral_congr_fun measurableSet_Ioo fun r hr => by
    simp only [massSource,hw (Ioo_subset_Ioo_right ht.2 hr)]

lemma trivial (a b : ℝ) (B Q : Scalar) :
    Reflected a b B Q 0 0 0 := by
  have he : oddPart 0 = 0 := by funext y; simp [oddPart]
  refine ⟨he.symm,⟨0,continuousOn_const,by simp⟩,?_⟩
  intro t ht x
  simp [halfStep,heat,heatTerm,he,potential,convolve,massSource,driftSource,evenPart,
    show oddPart (fun _ => 0) = 0 from he]

end Reflected

end FrontSelection
