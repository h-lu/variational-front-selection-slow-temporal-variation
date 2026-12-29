module

public import Solutions.Support.HalfGraph
public import Solutions.Support.HeatExchange

/-! # Semigroup identities for the reflected potentials -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {a b M t r h : ℝ} {w k : Field} {c v : Scalar}

def HeatCommutes (k : Field) : Prop :=
  ∀ {M t r : ℝ} {v : Scalar}, BoundedData M v → 0 < t → 0 < r → ∀ x,
    heat t (convolve k r v) x = convolve k (t+r) v x

lemma kernel_commutes : HeatCommutes kernel :=
  fun hv ht hr => hv.heat_comp ht hr

lemma dx_commutes : HeatCommutes (dx kernel) := by
  intro M t r v hv ht hr x
  have he : deriv (heat r v) = convolve (dx kernel) r v :=
    funext fun y => (hv.heat_dx hr y).deriv
  have hd : Differentiable ℝ (heat r v) := fun y => (hv.heat_dx hr y).differentiableAt
  have hc : Continuous (deriv (heat r v)) := he ▸ dx_gaussian.conv_cont hv hr
  have hb : ∀ y, |deriv (heat r v) y| ≤ gradNorm r*M := by
    rw [he]
    exact dx_gaussian.estimate hv hr
  have hi := (hv.heat_bdd hr).heat_dx ht x
  rw [show heat t (heat r v) = heat (t+r) v from funext (hv.heat_comp ht hr)] at hi
  rw [← he,← (hv.heat_bdd hr).heat_dx_shift hd hc hb ht]
  exact hi.unique (hv.heat_dx (add_pos ht hr) _)

namespace GaussianBound

variable (hk : GaussianBound k c)
include hk

lemma exchange (hc : integrableLag c) (hf : HeatCommutes k) (hw : MeasStrip a b M w)
    (ht : t ∈ Ioc a b) (hh : 0 < h) (x : ℝ) :
    heat h (potential k a w t) x =
      ∫ r in Ioo a t, convolve k (h+(t-r)) (w r) x := by
  let p := fun r => convolve k (t-r) (w r)
  have hm : AEStronglyMeasurable (Function.uncurry p)
      ((volume.restrict (Ioo a t)).prod volume) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact hk.meas_conv (measurableSet_Ioo.prod MeasurableSet.univ) hw.meas
      (measurable_const.sub measurable_fst) measurable_snd measurable_fst
      (fun _ hr => ⟨sub_pos.mpr hr.1.2,open_time ht hr.1⟩)
  have hi : Integrable (Function.uncurry fun r y => kernel h (x-y)*p r y)
      ((volume.restrict (Ioo a t)).prod volume) := by
    have hj := (interval_lag_int hc ht.1.le).mul_const M
    refine (hj.mul_prod ((kernel_int hh).comp_sub_left x)).mono'
      (((kernel_cont h).comp (continuous_const.sub continuous_snd)).aestronglyMeasurable.mul hm) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)]
      with q hq
    simp only [Function.uncurry,p,norm_mul,Real.norm_eq_abs,abs_of_nonneg (kernel_nonneg _ _)]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right
      (hk.estimate (hw.data (open_time ht hq)) (sub_pos.mpr hq.2) _) (kernel_nonneg _ _)
  change heat h (fun y => ∫ r in Ioo a t, p r y) x = _
  simp only [heat,heatTerm,← integral_const_mul]
  rw [← integral_integral_swap hi]
  exact setIntegral_congr_fun measurableSet_Ioo
    (fun _ hr => hf (hw.data (open_time ht hr)) hh (sub_pos.mpr hr.2) _)

lemma split_potential (hc : integrableLag c) (hf : HeatCommutes k) (hw : MeasStrip a b M w)
    (hr : r ∈ Ioc a b) (ht : t ∈ Ioc r b) (x : ℝ) :
    potential k a w t x =
      heat (t-r) (potential k a w r) x + potential k r w t x := by
  have ht' : t ∈ Ioc a b := ⟨hr.1.trans ht.1,ht.2⟩
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le ht'.1.le).mpr
    (hk.measured_int hc hw ht' x)
  rw [hk.exchange hc hf hw hr (sub_pos.mpr ht.1),potential,potential,
    open_integral ht'.1.le,open_integral ht.1.le,open_integral hr.1.le]
  simp only [sub_add_sub_cancel]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (hi.mono_set (by rw [uIcc_of_le ht'.1.le,uIcc_of_le hr.1.le]
                     exact Icc_subset_Icc_right ht.1.le))
    (hi.mono_set (by rw [uIcc_of_le ht'.1.le,uIcc_of_le ht.1.le]
                     exact Icc_subset_Icc_left hr.1.le))).symm

end GaussianBound

variable {L K N d : ℝ} {B Q : Scalar} {u : Field}

lemma DriftBounds.restrict (hb : DriftBounds a b L B Q)
    (hr : a ≤ r) (hd : d ≤ b) (hlt : r < d) : DriftBounds r d L B Q :=
  ⟨hlt,hb.drift.mono hr hd,hb.rate.mono hr hd⟩

lemma StripData.restrict (hu : StripData a b M u) (hr : a ≤ r) (hd : d ≤ b) :
    StripData r d M u :=
  ⟨ContinuousOn.mono hu.cont (prod_mono (Ioc_subset_Ioc hr hd) Subset.rfl),
    fun _ ht => hu.bound _ (Ioc_subset_Ioc hr hd ht)⟩

lemma BoundedData.half (hv : BoundedData M v) : HalfData M v :=
  ⟨hv.meas.restrict,fun _ _ => hv.bound _⟩

namespace Reflected

variable (hu : Reflected a b B Q v w u) (hb : DriftBounds a b L B Q)
    (hv : HalfData N v) (hw : MeasStrip a b K w)
include hu

lemma restrict (hd : d ≤ b) : Reflected a d B Q v w u :=
  ⟨hu.start,⟨_,hu.strip.choose_spec.restrict le_rfl hd⟩,
    fun _ ht => hu.eq _ (Ioc_subset_Ioc_right hd ht)⟩

include hb hv hw

lemma restart (hr : r ∈ Ioc a b) : Reflected r b B Q (u r) w u := by
  obtain ⟨M,hm⟩ := hu.strip
  refine ⟨(hu.reflect (Ioc_subset_Icc_self hr)).symm,⟨_,hm.mono hr.1.le⟩,?_⟩
  intro t ht x
  have ht' : t ∈ Ioc a b := ⟨hr.1.trans ht.1,ht.2⟩
  have hi := hb.mass hw hm
  have hj := hb.flux hm
  have hp := sub_pos.mpr ht.1
  have hq := sub_pos.mpr hr.1
  have h₁ := (gaussian_bound.measured_data constant_lag hi).data hr
  have h₂ := (dx_gaussian.measured_data gradNorm_int hj).data hr
  rw [hu.eq _ ht',halfStep,halfStep,hu.reflect (Ioc_subset_Icc_self hr),
    show u r = _ from funext (hu.eq _ hr)]
  unfold halfStep
  rw [((hv.odd.heat_bdd hq).add h₁).heat_add h₂ hp,
    (hv.odd.heat_bdd hq).heat_add h₁ hp,hv.odd.heat_comp hp hq,sub_add_sub_cancel,
    gaussian_bound.split_potential constant_lag kernel_commutes hi hr ht,
    dx_gaussian.split_potential gradNorm_int dx_commutes hj hr ht]
  ring

lemma smooth_eq (ht : t ∈ Ioc a b) (hh : 0 < h) (x : ℝ) :
    heat h (u t) x =
      heat (h+(t-a)) (oddPart v) x +
      (∫ r in Ioo a t, heat (h+(t-r)) (massSource Q w u r) x) +
      ∫ r in Ioo a t, convolve (dx kernel) (h+(t-r)) (driftSource B u r) x := by
  obtain ⟨M,hm⟩ := hu.strip
  have hi := hb.mass hw hm
  have hj := hb.flux hm
  have hp := sub_pos.mpr ht.1
  have h₁ := (gaussian_bound.measured_data constant_lag hi).data ht
  have h₂ := (dx_gaussian.measured_data gradNorm_int hj).data ht
  rw [show u t = _ from funext (hu.eq _ ht)]
  unfold halfStep
  rw [((hv.odd.heat_bdd hp).add h₁).heat_add h₂ hh,
    (hv.odd.heat_bdd hp).heat_add h₁ hh,hv.odd.heat_comp hh hp,
    gaussian_bound.exchange constant_lag kernel_commutes hi ht hh,
    dx_gaussian.exchange gradNorm_int dx_commutes hj ht hh]
  rfl

end Reflected

end FrontSelection
