module

public import Solutions.Support.TimeProbe

/-! # Spatial smoothing and the source terms at a time probe -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

def smoothHeat (h : ℝ) (u : Field) : Field := fun t => heat h (u t)

def smoothSource (h t x : ℝ) (w : Field) (r : ℝ) :=
  heat (h+(t-r)) (oddPart (w r)) x

variable {a b h L K M N t d : ℝ} {v B Q : Scalar} {w u k : Field} {c : Scalar}

lemma StripData.even (hu : StripData a b M u) :
    StripData a b M (fun t => evenPart (u t)) := by
  refine ⟨?_,hu.measured.even.bound⟩
  exact ContinuousOn.comp hu.cont (continuous_fst.prodMk continuous_snd.abs).continuousOn
    (fun p hp => ⟨hp.1,mem_univ _⟩)

lemma GaussianBound.smooth_cont (hk : GaussianBound k c) (hh : 0 < h)
    (hu : StripData a b M u) (ht : t ∈ Ioc a b) (x : ℝ) :
    ContinuousOn (fun r => convolve k (h+(t-r)) (u r) x) (Ioc a t) := by
  intro r hr
  have hp := add_pos_of_pos_of_nonneg hh (sub_nonneg.mpr hr.2)
  exact hk.moving hu (Ioc_subset_Ioc_right ht.2 hr) hp
    ((continuousWithinAt_id.const_sub t).const_add h) tendsto_const_nhds continuousWithinAt_id
    (eventually_mem_nhdsWithin.mono fun _ hj => Ioc_subset_Ioc_right ht.2 hj)

lemma StripData.smooth (hu : StripData a b M u) (hh : 0 < h) :
    StripData a b M (smoothHeat h u) :=
  ⟨fun _ hp => gaussian_bound.moving hu hp.1 hh tendsto_const_nhds
    continuous_snd.continuousWithinAt continuous_fst.continuousWithinAt
    (eventually_mem_nhdsWithin.mono fun _ hq => hq.1),
    fun _ ht => (hu.data ht).abs_heat hh⟩

lemma smooth_dx (hv : BoundedData M v) (hh : 0 < h) :
    deriv (heat h v) = convolve (dx kernel) h v :=
  funext fun x => (hv.heat_dx hh x).deriv

lemma smooth_dxx (hv : BoundedData M v) (hh : 0 < h) :
    deriv (deriv (heat h v)) = convolve (dxx kernel) h v := by
  rw [smooth_dx hv hh]
  exact funext fun x => (hv.heat_dxx hh x).deriv

lemma TimeProbe.heat_increment (p : TimeProbe a b B Q t) (hu : StripData a b M u)
    (hh : 0 < h) (x : ℝ) :
    Tendsto (fun n => (heat (h+(t-p.prev n)) (u (p.prev n)) x -
      heat h (u (p.prev n)) x)/(t-p.prev n)) atTop (𝓝 (dxx (smoothHeat h u) t x)) := by
  have he : ∀ n, ∃ r ∈ Ioo h (h+(t-p.prev n)),
      convolve (dxx kernel) r (u (p.prev n)) x =
        (heat (h+(t-p.prev n)) (u (p.prev n)) x - heat h (u (p.prev n)) x)/(t-p.prev n) := by
    intro n
    simpa only [add_sub_cancel_left] using exists_hasDerivAt_eq_slope
      (fun r => heat r (u (p.prev n)) x)
      (fun r => convolve (dxx kernel) r (u (p.prev n)) x) (lt_add_of_pos_right h (p.lag n))
      (fun _ hr => ((hu.data (p.mem n)).heat_time (hh.trans_le hr.1) x).continuousAt.continuousWithinAt)
      (fun _ hr => (hu.data (p.mem n)).heat_time (hh.trans hr.1) x)
  choose r hr he using he
  have ht : Tendsto r atTop (𝓝 h) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (p.tend.const_sub t).const_add h :
        Tendsto (fun n => h+(t-p.prev n)) atTop (𝓝 h))
      (fun n => (hr n).1.le) (fun n => (hr n).2.le)
  change Tendsto _ _ (𝓝 (_root_.deriv (_root_.deriv (heat h (u t))) x))
  rw [smooth_dxx (hu.data p.time) hh]
  exact (dxx_gaussian.moving hu p.time hh ht tendsto_const_nhds p.tend
    (Eventually.of_forall p.mem)).congr' (Eventually.of_forall he)

lemma MeasStrip.source_int (hw : MeasStrip a b K w) (ht : t ∈ Ioc a b)
    (hd : d ∈ Ico a t) (hh : 0 < h) (x : ℝ) :
    IntervalIntegrable (smoothSource h t x w) volume d t := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hd.2.le]
  have hs : Ioo d t ⊆ Ioc a b :=
    Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc hd.1 ht.2)
  refine (integrableOn_const (C := K) (by simp)).mono'
    (gaussian_bound.meas_conv measurableSet_Ioo hw.odd.meas
      (measurable_const.add (measurable_const.sub measurable_id))
      measurable_const measurable_id (fun r hr =>
        ⟨add_pos hh (sub_pos.mpr hr.2),hs hr⟩)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  rw [Real.norm_eq_abs]
  exact (hw.odd.data (hs hr)).abs_heat (add_pos hh (sub_pos.mpr hr.2)) _

lemma Reflected.mass_eq (hu : Reflected a b B Q v w u)
    (ht : t ∈ Ioc a b) :
    massSource Q w u t = fun y => Q t * u t y + oddPart (w t) y := by
  funext y
  have he := hu.reflect (Ioc_subset_Icc_self ht)
  have hh : massSource Q w u t y = Q t * oddPart (u t) y + oddPart (w t) y := by
    unfold massSource oddPart
    simp only [indicator]
    split_ifs <;> ring
  rwa [he] at hh

lemma convolve_smul (k : Field) (d t : ℝ) (v : Scalar) (x : ℝ) :
    convolve k t (fun y => d*v y) x = d * convolve k t v x := by
  simp only [convolve,mul_left_comm _ d,integral_const_mul]

lemma Reflected.split_smooth (hu : Reflected a b B Q v w u)
    (hb : DriftBounds a b L B Q) (hw : MeasStrip a b K w)
    (hm : StripData a b M u) (ht : t ∈ Ioc a b) (hd : d ∈ Ico a t)
    (hh : 0 < h) (x : ℝ) :
    (∫ r in Ioo d t, heat (h+(t-r)) (massSource Q w u r) x) =
      (∫ r in d..t, Q r * heat (h+(t-r)) (u r) x) +
      ∫ r in d..t, smoothSource h t x w r := by
  have hj := gaussian_bound.smooth_cont hh hm ht x
  have hi := hb.rate.time_int hd.1 ⟨hd.2.le,ht.2⟩ 0
  have h₁ : IntervalIntegrable (fun r => Q r * heat (h+(t-r)) (u r) x) volume d t := by
    rcases hd.1.eq_or_lt with e|e
    · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hd.2.le]
      refine (integrableOn_const (C := L*M) (by simp)).mono' ?_ ?_
      · have h₁ := (intervalIntegrable_iff_integrableOn_Ioo_of_le hd.2.le).mp hi
        exact h₁.aestronglyMeasurable.mul ((hj.mono (Ioo_subset_Ioc_self.trans
          (Ioc_subset_Ioc_left hd.1))).aestronglyMeasurable measurableSet_Ioo)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      have hr' := open_time ht (Ioo_subset_Ioo_left hd.1 hr)
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul (hb.qdd hr') ((hm.data hr').abs_heat (add_pos hh (sub_pos.mpr hr.2)) x)
        (abs_nonneg _) hb.nonneg
    exact hi.mul_continuousOn (hj.mono (by
      rw [uIcc_of_le hd.2.le]
      exact fun _ hr => ⟨e.trans_le hr.1,hr.2⟩))
  rw [← intervalIntegral.integral_add h₁ (hw.source_int ht hd hh x),← open_integral hd.2.le]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro r hr
  have hr' := open_time ht (Ioo_subset_Ioo_left hd.1 hr)
  dsimp only
  rw [hu.mass_eq hr',((hm.data hr').smul (Q r)).heat_add (hw.odd.data hr')
    (add_pos hh (sub_pos.mpr hr.2)),heat_smul]
  rfl

def TimeProbe.delta (p : TimeProbe a b B Q t) (f : Scalar) (n : ℕ) :=
  (f t - f (p.prev n))/(t-p.prev n)

lemma Reflected.increment (hu : Reflected a b B Q v w u)
    (hb : DriftBounds a b L B Q) (hv : HalfData N v) (hw : MeasStrip a b K w)
    (p : TimeProbe a b B Q t) (hh : 0 < h) (x : ℝ) :
    Tendsto (fun n => p.delta (fun r => smoothHeat h u r x) n -
      meanOn (p.prev n) t (smoothSource h t x w)) atTop
      (𝓝 (dxx (smoothHeat h u) t x + p.q * smoothHeat h u t x +
        p.β * convolve (dx kernel) h (evenPart (u t)) x)) := by
  obtain ⟨M,hm⟩ := hu.strip
  have hq := p.mean_product hb.rate (gaussian_bound.smooth_cont hh hm p.time x) p.rate
  have hc := p.mean_product hb.drift (dx_gaussian.smooth_cont hh hm.even p.time x) p.drift
  simp only [sub_self,add_zero] at hq hc
  refine (((p.heat_increment hm hh x).add hq).add hc).congr' ?_
  refine Eventually.of_forall fun n => ?_
  have hr := p.mem n
  have ht : t ∈ Ioc (p.prev n) b := ⟨(p.inside n).2,p.time.2⟩
  have he := (hu.restart hb hv hw hr).smooth_eq
    (hb.restrict hr.1.le le_rfl (ht.1.trans_le ht.2)) (hm.data hr).half
    (hw.mono hr.1.le le_rfl) ht hh x
  rw [hu.reflect (Ioc_subset_Icc_self hr),hu.split_smooth hb hw hm p.time
    (Ioo_subset_Ico_self (p.inside n)) hh x,open_integral ht.1.le] at he
  have hf (r : ℝ) : convolve (dx kernel) (h+(t-r)) (driftSource B u r) x =
      B r * convolve (dx kernel) (h+(t-r)) (evenPart (u r)) x :=
    convolve_smul _ _ _ _ _
  simp_rw [hf] at he
  simp only [TimeProbe.delta,smoothHeat,meanOn,he]
  change (_ + ((∫ r in p.prev n..t, Q r * heat (h+(t-r)) (u r) x)/(t-p.prev n))) + _ = _
  ring

end FrontSelection
