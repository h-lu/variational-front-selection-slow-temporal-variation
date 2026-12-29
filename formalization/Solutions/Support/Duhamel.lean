module

public import Solutions.Support.StripData

/-! # Duhamel potentials on a finite time interval -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

def potential (k : Field) (a : ℝ) (w : Field) (t x : ℝ) :=
  ∫ r in Ioo a t, convolve k (t-r) (w r) x

def integrableLag (c : Scalar) := ∀ b, 0 ≤ b → IntervalIntegrable c volume 0 b

lemma constant_lag : integrableLag (fun _ => 1) := fun _ _ => intervalIntegrable_const

variable {a b M t r x : ℝ} {w k : Field} {c : Scalar}

namespace GaussianBound

variable (hk : GaussianBound k c)
include hk

lemma moving {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {f g h : α → ℝ} (hw : StripData a b M w) (hr : r ∈ Ioc a b)
    (ht : 0 < t) (hf : Tendsto f l (𝓝 t)) (hg : Tendsto g l (𝓝 x))
    (hh : Tendsto h l (𝓝 r)) (he : ∀ᶠ i in l, h i ∈ Ioc a b) :
    Tendsto (fun i => convolve k (f i) (w (h i)) (g i)) l (𝓝 (convolve k t (w r) x)) :=
  hk.tendsto ht hf hg (he.mono fun _ hi => hw.data hi)
    (Eventually.of_forall fun _ => hw.cont.tendsto hr hh tendsto_const_nhds he)

lemma time_cont (hw : StripData a b M w) (ht : t ∈ Ioc a b) (x : ℝ) :
    ContinuousOn (fun r => convolve k (t-r) (w r) x) (Ioo a t) :=
  fun _ hr => hk.moving hw (open_time ht hr) (sub_pos.mpr hr.2)
    (continuousWithinAt_id.const_sub _) tendsto_const_nhds continuousWithinAt_id
    (eventually_mem_nhdsWithin.mono fun _ h => open_time ht h)

lemma time_int (hc : integrableLag c) (hw : StripData a b M w) (ht : t ∈ Ioc a b) (x : ℝ) :
    IntegrableOn (fun r => convolve k (t-r) (w r) x) (Ioo a t) := by
  refine ((interval_lag_int hc ht.1.le).mul_const M).mono'
    ((hk.time_cont hw ht x).aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  rw [Real.norm_eq_abs]
  exact hk.estimate (hw.data (open_time ht hr)) (sub_pos.mpr hr.2) x

lemma lag_cont (hw : StripData a b M w) (ht : t ∈ Ioc a b) (x : ℝ) :
    ContinuousOn (fun r => convolve k r (w (t-r)) x) (Ioo 0 (t-a)) := by
  have he : ∀ r ∈ Ioo 0 (t-a), t-r ∈ Ioc a b := fun r hr =>
    ⟨by linarith [hr.2],by linarith [hr.1,ht.2]⟩
  exact fun r hr => hk.moving hw (he r hr) hr.1 continuousWithinAt_id tendsto_const_nhds
    (continuousWithinAt_id.const_sub t) (eventually_mem_nhdsWithin.mono he)

lemma lag_int (hc : integrableLag c) (hw : StripData a b M w) (ht : t ∈ Ioc a b) (x : ℝ) :
    IntegrableOn (fun r => convolve k r (w (t-r)) x) (Ioo 0 (t-a)) := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le
    (sub_nonneg.mpr ht.1.le)).mp (hc _ (sub_nonneg.mpr ht.1.le))
  refine (hi.mul_const M).mono' ((hk.lag_cont hw ht x).aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  rw [Real.norm_eq_abs]
  exact hk.estimate (hw.data ⟨by linarith [hr.2],by linarith [ht.2,hr.1]⟩) hr.1 x

end GaussianBound

lemma potential_lag (k : Field) (w : Field) (x : ℝ) (ht : a ≤ t) :
    potential k a w t x = ∫ r in Ioo 0 (t-a), convolve k r (w (t-r)) x := by
  rw [potential,open_lag ht]
  simp only [sub_sub_cancel]

lemma potential_ind (k : Field) (w : Field) (x : ℝ) (ht : t ∈ Ioc a b) :
    potential k a w t x = ∫ r in Ioo 0 (b-a), (Ioo 0 (t-a)).indicator
      (fun r => convolve k r (w (t-r)) x) r := by
  rw [potential_lag k w x ht.1.le,setIntegral_indicator measurableSet_Ioo,
    inter_eq_self_of_subset_right (Ioo_subset_Ioo_right (sub_le_sub_right ht.2 _))]

namespace GaussianBound

variable (hk : GaussianBound k c)
include hk

lemma potential_data (hc : integrableLag c) (hw : StripData a b M w) :
    StripData a b (∫ r in Ioo 0 (b-a), c r*M) (potential k a w) := by
  let F : ℝ × ℝ → Scalar := fun p => (Ioo 0 (p.1-a)).indicator
    (fun r => convolve k r (w (p.1-r)) p.2)
  have hi : ∀ p : ℝ × ℝ, p.1 ∈ Ioc a b → IntegrableOn (F p) (Ioo 0 (b-a)) :=
    fun p ht => ((hk.lag_int hc hw ht p.2).integrable_indicator measurableSet_Ioo).integrableOn
  have hb : ∀ p : ℝ × ℝ, p.1 ∈ Ioc a b →
      ∀ᵐ r ∂volume.restrict (Ioo 0 (b-a)), ‖F p r‖ ≤ c r*M := by
    intro p ht
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [Real.norm_eq_abs]
    unfold F
    by_cases h : r ∈ Ioo 0 (p.1-a)
    · rw [indicator_of_mem h]
      exact hk.estimate (hw.data ⟨by linarith [h.2],by linarith [ht.2,h.1]⟩) h.1 _
    rw [indicator_of_notMem h,abs_zero]
    exact mul_nonneg (hk.nonneg _ hr.1) (hw.data ht).nonneg
  have hm : ∀ _h : a < b, IntegrableOn (fun r => c r*M) (Ioo 0 (b-a)) :=
    fun h => ((intervalIntegrable_iff_integrableOn_Ioo_of_le
      (sub_nonneg.mpr h.le)).mp (hc _ (sub_nonneg.mpr h.le))).mul_const _
  refine ⟨?_,fun t ht x => ?_⟩
  · intro p hp
    let l := 𝓝[Ioc a b ×ˢ (univ : Set ℝ)] p
    have he : ∀ᶠ q in l, q.1 ∈ Ioc a b := eventually_mem_nhdsWithin.mono fun _ h => h.1
    have h₁ : Tendsto Prod.fst l (𝓝 p.1) := continuous_fst.continuousWithinAt
    have h₂ : Tendsto Prod.snd l (𝓝 p.2) := continuous_snd.continuousWithinAt
    have hlim : ∀ᵐ r ∂volume.restrict (Ioo 0 (b-a)),
        Tendsto (fun q => F q r) l (𝓝 (F p r)) := by
      have hne : ∀ᵐ r : ℝ, r ≠ p.1-a := by simp [ae_iff]
      filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae hne] with r hr hn
      unfold F
      rcases lt_or_gt_of_ne hn with h|h
      · have he' := (h₁.sub_const a).eventually (lt_mem_nhds h)
        rw [indicator_of_mem (show r ∈ Ioo 0 (p.1-a) from ⟨hr.1,h⟩)]
        have hpt : p.1-r ∈ Ioc a b := ⟨by linarith,by linarith [hr.1,hp.1.2]⟩
        refine (hk.moving hw hpt hr.1 tendsto_const_nhds h₂ (h₁.sub_const r) ?_).congr' ?_
        · filter_upwards [he,he'] with q hq hq'
          exact ⟨by linarith,by linarith [hq.2,hr.1]⟩
        filter_upwards [he'] with q hq
        exact (indicator_of_mem (show r ∈ Ioo 0 (q.1-a) from ⟨hr.1,hq⟩)
          (fun r => convolve k r (w (q.1-r)) q.2)).symm
      rw [indicator_of_notMem (show r ∉ Ioo 0 (p.1-a) from fun h' => (not_lt.mpr h.le h'.2))]
      apply tendsto_const_nhds.congr'
      filter_upwards [(h₁.sub_const a).eventually (gt_mem_nhds h)] with q hq
      exact (indicator_of_notMem (show r ∉ Ioo 0 (q.1-a) from
        fun h' => not_lt.mpr (le_of_lt hq) h'.2)
          (fun r => convolve k r (w (q.1-r)) q.2)).symm
    change Tendsto _ l (𝓝 (potential k a w p.1 p.2))
    rw [potential_ind k w p.2 hp.1]
    exact (tendsto_integral_filter_of_dominated_convergence (fun r => c r*M)
      (he.mono fun q hq => (hi q hq).aestronglyMeasurable) (he.mono hb)
      (hm (hp.1.1.trans_le hp.1.2)) hlim).congr'
      (he.mono fun q hq => (potential_ind k w q.2 hq).symm)
  rw [potential_ind k w x ht,← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono_ae (hi (t,x) ht).norm (hm (ht.1.trans_le ht.2)) (hb (t,x) ht))

end GaussianBound

end FrontSelection
