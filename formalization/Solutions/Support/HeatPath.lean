module

public import Solutions.Support.MildOrder

/-! # Interior regularization by restarting at a positive time -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

/-- Uniform spatial bounds on each strip away from the initial time. -/
def RegularStrip (b : ℝ) (u : Field) :=
  ∀ a ∈ Ioo 0 b, ∃ M, StripData a b M u

/-- Restart identities with bounded, continuous data away from zero. -/
structure HeatPath (b : ℝ) (w u : Field) : Prop where
  data : RegularStrip b u
  force : RegularStrip b w
  start : ∀ a ∈ Ioo 0 b, HeatFlow a b (u a) w u

variable {a b M N t : ℝ} {u w : Field} {v : Scalar}

lemma half_time (ht : t ∈ Ioc 0 b) : t/2 ∈ Ioo 0 b :=
  ⟨half_pos ht.1,(half_lt_self ht.1).trans_le ht.2⟩

lemma half_strip (ht : t ∈ Ioc 0 b) : t ∈ Ioc (t/2) b := ⟨half_lt_self ht.1,ht.2⟩

namespace RegularStrip

lemma of_strip (hu : StripData 0 b M u) : RegularStrip b u :=
  fun _ ha => ⟨M,hu.mono ha.1.le⟩

lemma cont (hu : RegularStrip b u) : JointOn 0 b u := by
  intro p hp
  obtain ⟨M,hm⟩ := hu _ (half_time hp.1)
  apply (hm.cont _ ⟨half_strip hp.1,hp.2⟩).mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (continuous_fst.continuousAt (x := p) (lt_mem_nhds (half_lt_self hp.1.1)))]
    with q hq h
  exact ⟨⟨h,hq.1.2⟩,hq.2⟩

lemma bdd (hu : RegularStrip b u) (ht : t ∈ Ioc 0 b) : ∃ M, BoundedData M (u t) := by
  obtain ⟨M,hm⟩ := hu _ (half_time ht)
  exact ⟨M,hm.data (half_strip ht)⟩

lemma add (hu : RegularStrip b u) (hw : RegularStrip b w) :
    RegularStrip b (fun t x => u t x + w t x) := by
  intro a ha
  obtain ⟨M,hm⟩ := hu _ ha
  obtain ⟨N,hn⟩ := hw _ ha
  exact ⟨_,hm.add hn⟩

lemma mul (hu : RegularStrip b u) (hw : RegularStrip b w) :
    RegularStrip b (fun t x => u t x * w t x) := by
  intro a ha
  obtain ⟨M,hm⟩ := hu _ ha
  obtain ⟨N,hn⟩ := hw _ ha
  exact ⟨_,hm.mul hn⟩

lemma congr (hu : RegularStrip b u) (he : ∀ t ∈ Ioc 0 b, ∀ x, w t x = u t x) :
    RegularStrip b w := by
  intro a ha
  obtain ⟨M,hm⟩ := hu _ ha
  have h : ∀ t ∈ Ioc a b, t ∈ Ioc 0 b := fun _ ht => ⟨ha.1.trans ht.1,ht.2⟩
  refine ⟨M,ContinuousOn.congr hm.cont (fun p hp => he _ (h _ hp.1) _),fun t ht x => ?_⟩
  rw [he t (h _ ht)]
  exact hm.bound _ ht _

end RegularStrip

namespace HeatFlow

variable (hf : HeatFlow a b v w u)
include hf

lemma space (hv : BoundedData M v) (hw : StripData a b N w) (ht : t ∈ Ioc a b) (x : ℝ) :
    HasDerivAt (u t)
      (convolve (dx kernel) (t-a) v x + potential (dx kernel) a w t x) x := by
  rw [show u t = _ from funext (hf t ht)]
  exact (hv.heat_dx (sub_pos.mpr ht.1) x).add (potential_dx hw ht x)

lemma grad_strip (hv : BoundedData M v) (hw : StripData a b N w)
    {d : ℝ} (hd : a < d) : ∃ L, StripData d b L (dx u) := by
  have hi : StripData d b (gradNorm (d-a)*M)
      (fun t => convolve (dx kernel) (t-a) v) := by
    refine ⟨fun p h => dx_gaussian.fixed hv (sub_pos.mpr (hd.trans h.1.1))
      (continuous_fst.continuousWithinAt.sub_const a) continuous_snd.continuousWithinAt,
      fun t ht x => ?_⟩
    apply le_trans (dx_gaussian.estimate hv (sub_pos.mpr (hd.trans ht.1)) x)
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num)
      (Real.sqrt_pos.mpr (sub_pos.mpr hd))
      (Real.sqrt_le_sqrt (sub_le_sub_right ht.1.le a))) hv.nonneg
  have hq := hi.add ((dx_gaussian.potential_data gradNorm_int hw).mono hd.le)
  have he : ∀ t ∈ Ioc d b, ∀ x, dx u t x =
      convolve (dx kernel) (t-a) v x + potential (dx kernel) a w t x :=
    fun _ ht x => (hf.space hv hw ⟨hd.trans ht.1,ht.2⟩ x).deriv
  refine ⟨gradNorm (d-a)*M + ∫ r in Ioo 0 (b-a), gradNorm r*N,
    ContinuousOn.congr hq.cont (fun _ hp => he _ hp.1 _),fun t ht x => ?_⟩
  rw [he _ ht]
  exact hq.bound t ht x

end HeatFlow

namespace HeatPath

variable (hp : HeatPath b w u)
include hp

lemma gradient : RegularStrip b (dx u) := by
  intro a ha
  have h := half_time (Ioo_subset_Ioc_self ha)
  obtain ⟨M,hm⟩ := hp.data.bdd (Ioo_subset_Ioc_self h)
  obtain ⟨N,hn⟩ := hp.force _ h
  exact (hp.start _ h).grad_strip hm hn (half_lt_self ha.1)

lemma diff (ht : t ∈ Ioc 0 b) : Differentiable ℝ (u t) := by
  have h := half_time ht
  obtain ⟨M,hm⟩ := hp.data.bdd (Ioo_subset_Ioc_self h)
  obtain ⟨N,hn⟩ := hp.force _ h
  exact fun x => ((hp.start _ h).space hm hn (half_strip ht) x).differentiableAt

lemma derive (hd : ∀ t ∈ Ioc 0 b, Differentiable ℝ (w t))
    (hb : RegularStrip b (dx w)) : HeatPath b (dx w) (dx u) := by
  refine ⟨hp.gradient,hb,?_⟩
  intro a ha t ht x
  have ha' := Ioo_subset_Ioc_self ha
  obtain ⟨M,hm⟩ := hp.data.bdd ha'
  obtain ⟨D,hD⟩ := hp.gradient.bdd ha'
  obtain ⟨N,hn⟩ := hp.force _ ha
  obtain ⟨E,hE⟩ := hb _ ha
  rw [dx,((hp.start _ ha).space hm hn ht x).deriv,
    hm.heat_dx_shift (hp.diff ha') (hp.gradient.cont.slice ha') hD.bound (sub_pos.mpr ht.1),
    potential_dx_shift hn (fun _ hr => hd _ ⟨ha.1.trans hr.1,hr.2⟩) hE ht]
  rfl

lemma c2 (hd : HeatPath b (dx w) (dx u)) (ht : t ∈ Ioc 0 b) : ContDiff ℝ 2 (u t) :=
  contDiff_succ_iff_deriv.mpr ⟨hp.diff ht,by simp,contDiff_one_iff_deriv.mpr
    ⟨hd.diff ht,hd.gradient.cont.slice ht⟩⟩

end HeatPath

lemma Mild.path {S T : ℝ} {F : Medium} (hu : Mild S T F v u) (hc : JointOn 0 (S*T) u)
    (hv : Trace v) (hw : StripData 0 (S*T) N (forcing F T u)) :
    HeatPath (S*T) (forcing F T u) u := by
  obtain ⟨M,hm⟩ := hu.strip hc
  exact ⟨RegularStrip.of_strip hm,RegularStrip.of_strip hw,
    fun _ ha => hu.law.restart hv.bdd hw (Ioo_subset_Ioc_self ha)⟩

end FrontSelection
