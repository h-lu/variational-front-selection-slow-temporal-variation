module

public import Solutions.Support.HeatGenerator

/-! # From the right generator to the classical time derivative -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {a b t : ℝ} {u w : Field} {f g : Scalar}

lemma recover_deriv (hc : ContinuousOn f (Ioc a b)) (hg : ContinuousOn g (Ioc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivWithinAt f (g t) (Ici t) t)
    (ht : t ∈ Ioc a b) : HasDerivWithinAt f (g t) (Ioc a b) t := by
  obtain ⟨d,had,hdt⟩ := exists_between ht.1
  have hsub : Icc d b ⊆ Ioc a b := fun _ h => ⟨had.trans_le h.1,h.2⟩
  let P := fun r => f d + ∫ x in d..r, g x
  have hp (r : ℝ) (hr : r ∈ Icc d b) : HasDerivWithinAt P (g r) (Icc d b) r := by
    have : Fact (r ∈ Icc d b) := ⟨hr⟩
    apply HasDerivWithinAt.const_add
    exact intervalIntegral.integral_hasDerivWithinAt_right
      ((hg.mono (by rw [uIcc_of_le hr.1]; exact (Icc_subset_Icc_right hr.2).trans hsub)).intervalIntegrable)
      ((hg.mono hsub).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc _)
      (hg.mono hsub _ hr)
  have he := eq_of_has_deriv_right_eq (f' := g)
    (fun r (hr : r ∈ Ico d b) => hd r ⟨had.trans_le hr.1,hr.2⟩)
    (fun r hr => (hp r (Ico_subset_Icc_self hr)).mono_of_mem_nhdsWithin (s := Ici r) (by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hr.2)]
        with y hy hy'
      exact ⟨hr.1.trans hy,hy'⟩)) (hc.mono hsub) (fun _ h => (hp _ h).continuousWithinAt)
      (by simp [P])
  have ht' : t ∈ Icc d b := ⟨hdt.le,ht.2⟩
  apply ((hp t ht').congr he (he _ ht')).mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds hdt)]
    with y hy hy'
  exact ⟨hy',hy.2⟩

namespace HeatPath

variable (hp : HeatPath b w u) (hd : HeatPath b (dx w) (dx u))
include hp hd

lemma right_deriv (ht : t ∈ Ioo 0 b) (x : ℝ) :
    HasDerivWithinAt (fun r => u r x) (dxx u t x + w t x) (Ici t) t := by
  have ht' := Ioo_subset_Ioc_self ht
  obtain ⟨M,hm⟩ := hp.data.bdd ht'
  obtain ⟨N,hn⟩ := hd.data.bdd ht'
  obtain ⟨D,hD⟩ := hd.gradient.bdd ht'
  obtain ⟨W,hw⟩ := hp.force _ (half_time ht')
  have hh := hm.generator (hp.diff ht') (hd.diff ht') (hd.gradient.cont.slice ht') hn hD t x
  have hw' := hw.potential_slope ⟨half_lt_self ht.1,ht.2⟩ x
  apply HasDerivWithinAt.Ici_of_Ioi
  apply (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl _)).mpr
  apply (hh.add hw').congr'
  rw [← nhdsWithin_Ioc_eq_nhdsGT ht.2]
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [slope_def_field]
  rw [hp.start _ ht r hr,← add_div]
  ring

lemma time (ht : t ∈ Ioc 0 b) (x : ℝ) :
    HasDerivWithinAt (fun r => u r x) (dxx u t x + w t x) (Ioc 0 b) t :=
  recover_deriv (hp.data.cont.time x) ((hd.gradient.add hp.force).cont.time x)
    (fun _ hr => hp.right_deriv hd hr x) ht

end HeatPath

end FrontSelection
