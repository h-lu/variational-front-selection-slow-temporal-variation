module

public import Solutions.Support.MeasuredStrip

/-! # Joint continuity for heat potentials without time continuity of the source -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {a b M t : ℝ} {k w : Field} {c : Scalar}

def lagMass (c : Scalar) (d : ℝ) := ∫ r in (0:ℝ)..d, c r

lemma lagMass_cont (hc : integrableLag c) {d : ℝ} (hd : 0 ≤ d) :
    ContinuousOn (lagMass c) (Icc 0 d) := by
  unfold lagMass
  simpa only [uIcc_of_le hd] using intervalIntegral.continuousOn_primitive_interval'
    (hc d hd) (left_mem_uIcc (a := 0) (b := d))

lemma lagMass_zero (c : Scalar) : lagMass c 0 = 0 := by simp [lagMass]

lemma lagMass_mono (hc : integrableLag c) (hn : ∀ r > 0, 0 ≤ c r)
    {d e : ℝ} (hd : 0 ≤ d) (he : d ≤ e) : lagMass c d ≤ lagMass c e := by
  unfold lagMass
  rw [← open_integral hd,← open_integral (hd.trans he)]
  exact setIntegral_mono_set
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le (hd.trans he)).mp (hc e (hd.trans he)))
    ((ae_restrict_mem measurableSet_Ioo).mono fun _ hr => hn _ hr.1)
    (Eventually.of_forall fun _ h => Ioo_subset_Ioo_right he h)

lemma integral_lag_mul (c : Scalar) (M : ℝ) (ht : a ≤ t) :
    (∫ r in Ioo a t, c (t-r)*M) = lagMass c (t-a)*M := by
  rw [open_lag ht,integral_mul_const,open_integral (sub_nonneg.mpr ht)]
  simp only [lagMass,sub_sub_cancel]

private lemma tendsto_time_indicator {f : ℝ × ℝ → Scalar} {p : ℝ × ℝ}
    {l : Filter (ℝ × ℝ)} (h₁ : Tendsto Prod.fst l (𝓝 p.1))
    (h : ∀ r ∈ Ioo a p.1, Tendsto (fun q => f q r) l (𝓝 (f p r))) :
    ∀ᵐ r : ℝ, Tendsto (fun q => (Ioo a q.1).indicator (f q) r)
      l (𝓝 ((Ioo a p.1).indicator (f p) r)) := by
  have hne : ∀ᵐ r : ℝ, r ≠ p.1 := by simp [ae_iff]
  filter_upwards [hne] with r hr
  by_cases ha : a < r
  · rcases lt_or_gt_of_ne hr with ht|ht
    · rw [indicator_of_mem (show r ∈ Ioo a p.1 from ⟨ha,ht⟩)]
      refine (h r ⟨ha,ht⟩).congr' ?_
      filter_upwards [h₁.eventually (lt_mem_nhds ht)] with q hq
      exact (indicator_of_mem (show r ∈ Ioo a q.1 from ⟨ha,hq⟩) (f q)).symm
    rw [indicator_of_notMem (show r ∉ Ioo a p.1 from fun h' => (not_lt.mpr ht.le h'.2))]
    apply tendsto_const_nhds.congr'
    filter_upwards [h₁.eventually (gt_mem_nhds ht)] with q hq
    exact (indicator_of_notMem (show r ∉ Ioo a q.1 from
      fun h' => not_lt.mpr (le_of_lt hq) h'.2) (f q)).symm
  have hr' : ∀ t : ℝ, r ∉ Ioo a t := fun _ h' => ha h'.1
  rw [indicator_of_notMem (hr' _)]
  exact tendsto_const_nhds.congr' (Eventually.of_forall fun _ => (indicator_of_notMem (hr' _) _).symm)

namespace GaussianBound

variable (hk : GaussianBound k c)
include hk

lemma measured_bound (hc : integrableLag c) (hw : MeasStrip a b M w)
    (ht : t ∈ Ioc a b) (x : ℝ) :
    |potential k a w t x| ≤ lagMass c (t-a)*M := by
  rw [potential,← Real.norm_eq_abs,← integral_lag_mul c M ht.1.le]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono_ae (hk.measured_int hc hw ht x).norm
      ((interval_lag_int hc ht.1.le).mul_const M) ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  rw [Real.norm_eq_abs]
  exact hk.estimate (hw.data (open_time ht hr)) (sub_pos.mpr hr.2) x

lemma measured_data (hc : integrableLag c) (hw : MeasStrip a b M w) :
    StripData a b (lagMass c (b-a)*M) (potential k a w) := by
  refine ⟨?_,fun _ ht x => (hk.measured_bound hc hw ht x).trans
    (mul_le_mul_of_nonneg_right (lagMass_mono hc hk.nonneg (sub_nonneg.mpr ht.1.le)
      (sub_le_sub_right ht.2 _)) (hw.data ht).nonneg)⟩
  intro p hp
  let l := 𝓝[Ioc a b ×ˢ (univ : Set ℝ)] p
  have he : ∀ᶠ q in l, q.1 ∈ Ioc a b := eventually_mem_nhdsWithin.mono fun _ h => h.1
  have h₁ : Tendsto Prod.fst l (𝓝 p.1) := continuous_fst.continuousWithinAt
  have h₂ : Tendsto Prod.snd l (𝓝 p.2) := continuous_snd.continuousWithinAt
  let F : ℝ × ℝ → Scalar := fun q r => convolve k (q.1-r) (w r) q.2
  let G : ℝ × ℝ → Scalar := fun q r => c (q.1-r)*M
  let K := fun (q : ℝ × ℝ) => (Ioo a q.1).indicator (F q)
  let H := fun (q : ℝ × ℝ) => (Ioo a q.1).indicator (G q)
  have hi : ∀ q : ℝ × ℝ, q.1 ∈ Ioc a b →
      Integrable (K q) ∧ Integrable (H q) ∧ ∀ᵐ r, |K q r| ≤ H q r := by
    intro q hq
    refine ⟨(hk.measured_int hc hw hq _).integrable_indicator measurableSet_Ioo,
      IntegrableOn.integrable_indicator ((interval_lag_int hc hq.1.le).mul_const M) measurableSet_Ioo,
      Eventually.of_forall fun r => ?_⟩
    unfold K H
    by_cases hr : r ∈ Ioo a q.1
    · rw [indicator_of_mem hr,indicator_of_mem hr]
      exact hk.estimate (hw.data (open_time hq hr)) (sub_pos.mpr hr.2) _
    rw [indicator_of_notMem hr,indicator_of_notMem hr,abs_zero]
  have hF : ∀ᵐ r, Tendsto (fun q => K q r) l (𝓝 (K p r)) :=
    tendsto_time_indicator (f := F) h₁ (fun r hr =>
      hk.fixed (hw.data (open_time hp.1 hr)) (sub_pos.mpr hr.2) (h₁.sub_const _) h₂)
  have hG : ∀ᵐ r, Tendsto (fun q => H q r) l (𝓝 (H p r)) :=
    tendsto_time_indicator (f := G) h₁ (fun r hr =>
      ((((hk.coeff _ (sub_pos.mpr hr.2)).continuousAt
        (Ioi_mem_nhds (sub_pos.mpr hr.2))).tendsto.comp (h₁.sub_const r))).mul_const _)
  have hI : Tendsto (fun q => ∫ r, H q r) l (𝓝 (∫ r, H p r)) := by
    have hab := hp.1.1.trans_le hp.1.2
    have hm : ∀ q : ℝ × ℝ, q.1 ∈ Ioc a b → q.1-a ∈ Icc 0 (b-a) :=
      fun q hq => ⟨sub_nonneg.mpr hq.1.le,sub_le_sub_right hq.2 _⟩
    have hj : ∀ q : ℝ × ℝ, q.1 ∈ Ioc a b → (∫ r, H q r) = lagMass c (q.1-a)*M :=
      fun q hq => (integral_indicator measurableSet_Ioo).trans (integral_lag_mul c M hq.1.le)
    rw [hj _ hp.1]
    exact (((lagMass_cont hc (sub_nonneg.mpr hab.le) _ (hm p hp.1)).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨h₁.sub_const a,he.mono hm⟩)).mul_const M).congr'
        (he.mono fun q hq => (hj q hq).symm)
  have hd := moving_integral (he.mono hi) (hi p hp.1).1 (hi p hp.1).2.1 (hi p hp.1).2.2 hF hG hI
  simp only [K,integral_indicator measurableSet_Ioo] at hd
  exact hd

end GaussianBound

end FrontSelection
