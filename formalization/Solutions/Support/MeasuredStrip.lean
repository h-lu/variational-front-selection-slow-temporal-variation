module

public import Solutions.Support.MovingIntegral

/-! # Heat potentials from bounded measurable sources -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

def BorelField (a b : ℝ) (u : Field) :=
  ∃ w : Field, Measurable (Function.uncurry w) ∧ EqOn w u (Ioc a b)

structure MeasStrip (a b M : ℝ) (u : Field) : Prop where
  meas : BorelField a b u
  bound : ∀ t ∈ Ioc a b, ∀ x, |u t x| ≤ M

variable {a b M N t x : ℝ} {u w k : Field} {c : Scalar}

lemma JointOn.borel (hu : JointOn a b u) : BorelField a b u := by
  let s := Ioc a b ×ˢ (univ : Set ℝ)
  refine ⟨Function.curry (s.piecewise (Function.uncurry u) (fun _ => 0)),
    ContinuousOn.measurable_piecewise hu continuousOn_const
      (measurableSet_Ioc.prod MeasurableSet.univ),?_⟩
  intro r hr
  funext x
  exact ite_eq_left (show (r,x) ∈ s from ⟨hr,mem_univ _⟩)

lemma StripData.measured (hu : StripData a b M u) : MeasStrip a b M u :=
  ⟨hu.cont.borel,hu.bound⟩

namespace MeasStrip

lemma data (hu : MeasStrip a b M u) (ht : t ∈ Ioc a b) : BoundedData M (u t) := by
  refine ⟨?_,hu.bound t ht⟩
  obtain ⟨v,hv,he⟩ := hu.meas
  rw [← he ht]
  exact (hv.comp (measurable_const.prodMk measurable_id)).aemeasurable

lemma mono {d e : ℝ} (hu : MeasStrip a b M u) (hd : a ≤ d) (he : e ≤ b) :
    MeasStrip d e M u := by
  obtain ⟨v,hv,h⟩ := hu.meas
  exact ⟨⟨v,hv,h.mono (Ioc_subset_Ioc hd he)⟩,fun _ ht => hu.bound _ (Ioc_subset_Ioc hd he ht)⟩

lemma add (hu : MeasStrip a b M u) (hw : MeasStrip a b N w) :
    MeasStrip a b (M+N) (fun t x => u t x + w t x) := by
  refine ⟨?_,fun _ ht => ((hu.data ht).add (hw.data ht)).bound⟩
  obtain ⟨v,hv,h⟩ := hu.meas
  obtain ⟨p,hp,h'⟩ := hw.meas
  exact ⟨fun t x => v t x + p t x,hv.add hp,fun t ht => by simp only [h ht,h' ht]⟩

lemma mul (hu : MeasStrip a b M u) (hw : MeasStrip a b N w) :
    MeasStrip a b (M*N) (fun t x => u t x * w t x) := by
  refine ⟨?_,fun t ht x => ?_⟩
  · obtain ⟨v,hv,h⟩ := hu.meas
    obtain ⟨p,hp,h'⟩ := hw.meas
    exact ⟨fun t x => v t x * p t x,hv.mul hp,fun t ht => by simp only [h ht,h' ht]⟩
  rw [abs_mul]
  exact mul_le_mul (hu.bound _ ht x) (hw.bound _ ht x) (abs_nonneg _) (hu.data ht).nonneg

end MeasStrip

namespace GaussianBound

variable (hk : GaussianBound k c)
include hk

lemma borel : ∃ K : Field, Measurable (Function.uncurry K) ∧ EqOn K k (Ioi 0) := by
  let s := Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)
  refine ⟨Function.curry (s.piecewise (Function.uncurry k) (fun _ => 0)),
    hk.cont.measurable_piecewise continuousOn_const (measurableSet_Ioi.prod MeasurableSet.univ),?_⟩
  intro r hr
  funext x
  exact ite_eq_left (show (r,x) ∈ s from ⟨hr,mem_univ _⟩)

lemma meas_conv {α : Type*} [MeasurableSpace α] {f g h : α → ℝ} {s : Set α}
    {μ : Measure α} (hs : MeasurableSet s) (hw : BorelField a b w)
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (he : ∀ r ∈ s, 0 < f r ∧ h r ∈ Ioc a b) :
    AEStronglyMeasurable (fun r => convolve k (f r) (w (h r)) (g r)) (μ.restrict s) := by
  obtain ⟨K,hK,hk'⟩ := hk.borel
  obtain ⟨W,hW,hw'⟩ := hw
  have hm : Measurable (fun p : α × ℝ => K (f p.1) (g p.1-p.2) * W (h p.1) p.2) :=
    (hK.comp ((hf.comp measurable_fst).prodMk ((hg.comp measurable_fst).sub measurable_snd))).mul
      (hW.comp ((hh.comp measurable_fst).prodMk measurable_snd))
  refine (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem hs] with r hr
  simp only [convolve,hk' (he _ hr).1,hw' (he _ hr).2]

lemma measured_int (hc : integrableLag c) (hw : MeasStrip a b M w)
    (ht : t ∈ Ioc a b) (x : ℝ) :
    IntegrableOn (fun r => convolve k (t-r) (w r) x) (Ioo a t) := by
  refine ((interval_lag_int hc ht.1.le).mul_const M).mono'
    (hk.meas_conv measurableSet_Ioo hw.meas (measurable_const.sub measurable_id)
      measurable_const measurable_id (fun r hr => ⟨sub_pos.mpr hr.2,open_time ht hr⟩)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  rw [Real.norm_eq_abs]
  exact hk.estimate (hw.data (open_time ht hr)) (sub_pos.mpr hr.2) x

end GaussianBound

end FrontSelection
