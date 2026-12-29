module

public import Solutions.Support.DuhamelSpace

/-! # Exchange of the heat operator and a source integral -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {a b t r M N : ℝ} {w : Field} {v : Scalar}

lemma heat_integral (hw : ContinuousOn (Function.uncurry w) (Ioo a b ×ˢ univ))
    (hb : ∀ r ∈ Ioo a b, BoundedData M (w r)) (ht : 0 < t) (x : ℝ) :
    heat t (fun y => ∫ s in Ioo a b, w s y) x =
      ∫ s in Ioo a b, heat t (w s) x := by
  have hm : AEStronglyMeasurable (Function.uncurry w)
      ((volume.restrict (Ioo a b)).prod volume) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact hw.aestronglyMeasurable (measurableSet_Ioo.prod MeasurableSet.univ)
  have hk := ((kernel_int ht).comp_sub_left x)
  have hi : Integrable (Function.uncurry fun s y => kernel t (x-y)*w s y)
      ((volume.restrict (Ioo a b)).prod volume) := by
    refine (hk.comp_snd (μ := volume.restrict (Ioo a b))).mul_bdd hm (c := M) ?_
    · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)]
        with p hp
      exact (hb _ hp).norm _
  simp only [heat,heatTerm,← integral_const_mul]
  exact (integral_integral_swap hi).symm

lemma heat_potential (hw : StripData a b M w) (hr : r ∈ Ioc a b)
    (ht : r < t) (x : ℝ) :
    heat (t-r) (potential kernel a w r) x =
      ∫ s in Ioo a r, heat (t-s) (w s) x := by
  have hc : ContinuousOn (Function.uncurry fun s => heat (r-s) (w s)) (Ioo a r ×ˢ univ) := by
    intro p hp
    exact gaussian_bound.moving hw (open_time hr hp.1) (sub_pos.mpr hp.1.2)
      (continuous_fst.continuousWithinAt.const_sub _) continuous_snd.continuousWithinAt
      continuous_fst.continuousWithinAt
      (eventually_mem_nhdsWithin.mono fun _ h => open_time hr h.1)
  have hb : ∀ s ∈ Ioo a r, BoundedData M (heat (r-s) (w s)) :=
    fun _ hs => (hw.data (open_time hr hs)).heat_bdd (sub_pos.mpr hs.2)
  refine (heat_integral hc hb (sub_pos.mpr ht) x).trans ?_
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  dsimp only
  rw [(hw.data (open_time hr hs)).heat_comp (sub_pos.mpr ht) (sub_pos.mpr hs.2),
    sub_add_sub_cancel]

lemma potential_bound (hw : StripData a b M w) (ht : t ∈ Ioc a b) (x : ℝ) :
    |potential kernel a w t x| ≤ (t-a)*M := by
  have hw' : StripData a t M w :=
    ⟨ContinuousOn.mono hw.cont (prod_mono (Ioc_subset_Ioc_right ht.2) Subset.rfl),
     fun r hr => hw.bound r ⟨hr.1,hr.2.trans ht.2⟩⟩
  simpa [setIntegral_const,Real.volume_real_Ioo,max_eq_left (sub_nonneg.mpr ht.1.le)]
    using (gaussian_bound.potential_data constant_lag hw').bound t (right_mem_Ioc.mpr ht.1) x

lemma potential_bdd (hw : StripData a b M w) (ht : t ∈ Ioc a b) :
    BoundedData ((t-a)*M) (potential kernel a w t) :=
  ⟨((gaussian_bound.potential_data constant_lag hw).cont.slice ht).aemeasurable,
    potential_bound hw ht⟩

/-- A linear mild identity. No assumption on joint regularity of the initial representative. -/
def HeatFlow (a b : ℝ) (v : Scalar) (w u : Field) :=
  ∀ t ∈ Ioc a b, ∀ x, u t x = heat (t-a) v x + potential kernel a w t x

namespace HeatFlow

variable {u : Field} (hf : HeatFlow a b v w u)
include hf

lemma slice (hv : BoundedData M v) (hw : StripData a b N w) (ht : t ∈ Ioc a b) :
    BoundedData (M+(t-a)*N) (u t) := by
  rw [show u t = _ from funext (hf _ ht)]
  exact (hv.heat_bdd (sub_pos.mpr ht.1)).add (potential_bdd hw ht)

lemma back (hv : BoundedData M v) (hw : StripData a b N w)
    (hr : r ∈ Ioc a b) (ht : r < t) (x : ℝ) :
    heat (t-r) (u r) x =
      heat (t-a) v x + ∫ s in a..r, heat (t-s) (w s) x := by
  have hp := sub_pos.mpr hr.1
  rw [show u r = _ from funext (hf _ hr),
    (hv.heat_bdd hp).heat_add (potential_bdd hw hr) (sub_pos.mpr ht),
    hv.heat_comp (sub_pos.mpr ht) hp,sub_add_sub_cancel,heat_potential hw hr ht,
    open_integral hr.1.le]

lemma restart (hv : BoundedData M v) (hw : StripData a b N w)
    (hr : r ∈ Ioc a b) : HeatFlow r b (u r) w u := by
  intro t ht x
  have ht' : t ∈ Ioc a b := ⟨hr.1.trans ht.1,ht.2⟩
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le ht'.1.le).mpr
    (gaussian_bound.time_int constant_lag hw ht' x)
  rw [hf _ ht',hf.back hv hw hr ht.1 x,potential,potential,open_integral ht'.1.le,
    open_integral ht.1.le,add_assoc]
  congr 1
  change _ = (∫ s in a..r, convolve kernel (t-s) (w s) x) + _
  exact (intervalIntegral.integral_add_adjacent_intervals
    (hi.mono_set (by rw [uIcc_of_le ht'.1.le,uIcc_of_le hr.1.le]
                     exact Icc_subset_Icc_right ht.1.le))
    (hi.mono_set (by rw [uIcc_of_le ht'.1.le,uIcc_of_le ht.1.le]
                     exact Icc_subset_Icc_left hr.1.le))).symm

end HeatFlow

end FrontSelection
