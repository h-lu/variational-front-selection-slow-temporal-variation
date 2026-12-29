module

public import Solutions.Support.ReflectedExchange

/-! # One-sided time probes at an arbitrary comparison point -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

def meanOn (a b : ℝ) (f : Scalar) :=
  (∫ r in a..b, f r)/(b-a)

structure TimeProbe (a b : ℝ) (B Q : Scalar) (t : ℝ) where
  time : t ∈ Ioc a b
  prev : ℕ → ℝ
  inside : ∀ n, prev n ∈ Ioo a t
  tend : Tendsto prev atTop (𝓝 t)
  β : ℝ
  q : ℝ
  drift : Tendsto (fun n => meanOn (prev n) t B) atTop (𝓝 β)
  rate : Tendsto (fun n => meanOn (prev n) t Q) atTop (𝓝 q)

variable {a b L t m d : ℝ} {B Q f g : Scalar}

lemma abs_meanOn (hd : d < t) (h : ∀ r ∈ Ioc d t, |f r| ≤ L) :
    |meanOn d t f| ≤ L := by
  rw [meanOn,abs_div,abs_of_pos (sub_pos.mpr hd),div_le_iff₀ (sub_pos.mpr hd),← Real.norm_eq_abs]
  exact (intervalIntegral.norm_integral_le_of_norm_le_const (f := f) (C := L)
    (fun r hr => by rw [uIoc_of_le hd.le] at hr; rw [Real.norm_eq_abs]; exact h _ hr)).trans_eq
      (by rw [abs_of_pos (sub_pos.mpr hd)])

lemma MeasStrip.time_int {w : Field} (hw : MeasStrip a b L w)
    (hd : a ≤ d) (ht : t ∈ Icc d b) (x : ℝ) :
    IntervalIntegrable (fun r => w r x) volume d t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
  obtain ⟨W,hW,he⟩ := hw.meas
  have hs := Ioc_subset_Ioc hd ht.2
  refine (integrableOn_const (C := L) (by simp)).mono' ?_ ?_
  · refine (hW.comp (measurable_id.prodMk (measurable_const (a := x)))).aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact congrFun (he (hs hr)) x
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  rw [Real.norm_eq_abs]
  exact hw.bound _ (hs hr) _

lemma DriftBounds.probe (h : DriftBounds a b L B Q) (ht : t ∈ Ioc a b) :
    Nonempty (TimeProbe a b B Q t) := by
  obtain ⟨v,_,hv,hv'⟩ := exists_seq_strictMono_tendsto' ht.1
  let z := fun n => (meanOn (v n) t B,meanOn (v n) t Q)
  have hz : ∀ n, z n ∈ Icc (-L) L ×ˢ Icc (-L) L := fun n =>
    ⟨abs_le.mp (abs_meanOn (hv n).2 (fun r hr => h.bdd (Ioc_subset_Ioc (hv n).1.le ht.2 hr))),
      abs_le.mp (abs_meanOn (hv n).2 (fun r hr => h.qdd (Ioc_subset_Ioc (hv n).1.le ht.2 hr)))⟩
  obtain ⟨p,_,φ,hφ,hp⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hz
  exact ⟨ht,v ∘ φ,fun _ => hv _,hv'.comp hφ.tendsto_atTop,p.1,p.2,
    (continuous_fst.tendsto p).comp hp,(continuous_snd.tendsto p).comp hp⟩

namespace TimeProbe

variable (p : TimeProbe a b B Q t)

lemma lag (n : ℕ) : 0 < t - p.prev n := sub_pos.mpr (p.inside n).2

lemma mem (n : ℕ) : p.prev n ∈ Ioc a b := open_time p.time (p.inside n)

lemma left : Tendsto p.prev atTop (𝓝[<] t) :=
  tendsto_nhdsWithin_iff.mpr ⟨p.tend,Eventually.of_forall fun n => (p.inside n).2⟩

lemma beta_bound (h : DriftBounds a b L B Q) : |p.β| ≤ L :=
  le_of_tendsto p.drift.abs (Eventually.of_forall fun n =>
    abs_meanOn (p.inside n).2 (fun _ hr => h.bdd (Ioc_subset_Ioc (p.mem n).1.le p.time.2 hr)))

lemma rate_bound (h : DriftBounds a b L B Q) : |p.q| ≤ L :=
  le_of_tendsto p.rate.abs (Eventually.of_forall fun n =>
    abs_meanOn (p.inside n).2 (fun _ hr => h.qdd (Ioc_subset_Ioc (p.mem n).1.le p.time.2 hr)))

def Slope (f : Scalar) (m : ℝ) :=
  Tendsto (fun n => (f t - f (p.prev n))/(t - p.prev n)) atTop (𝓝 m)

lemma deriv (h : HasDerivWithinAt f m (Iic t) t) : p.Slope f m := by
  refine (((hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)).mp
    (h.mono Iio_subset_Iic_self)).comp p.left).congr' ?_
  exact Eventually.of_forall fun n => by
    rw [Function.comp_apply,slope_def_field,← neg_div_neg_eq,neg_sub,neg_sub]

variable {p}

lemma Slope.add (hf : p.Slope f m) (hg : p.Slope g d) :
    p.Slope (fun r => f r + g r) (m+d) :=
  (Tendsto.add hf hg).congr' (Eventually.of_forall fun _ => by dsimp only; ring)

lemma Slope.sub (hf : p.Slope f m) (hg : p.Slope g d) :
    p.Slope (fun r => f r - g r) (m-d) :=
  (Tendsto.sub hf hg).congr' (Eventually.of_forall fun _ => by dsimp only; ring)

lemma Slope.le (hf : p.Slope f m) (hg : p.Slope g d) (he : f t = g t)
    (h : ∀ᶠ n in atTop, g (p.prev n) ≤ f (p.prev n)) : m ≤ d := by
  refine le_of_tendsto_of_tendsto hf hg ?_
  filter_upwards [h] with n hn
  rw [he]
  exact div_le_div_of_nonneg_right (sub_le_sub_left hn _) (p.lag n).le

lemma mean_product (p : TimeProbe a b B Q t)
    (hf : MeasStrip a b L (fun r _ => f r)) (hg : ContinuousOn g (Ioc a t))
    (hm : Tendsto (fun n => meanOn (p.prev n) t f) atTop (𝓝 m)) :
    Tendsto (fun n => meanOn (p.prev n) t (fun r => f r * g r)) atTop (𝓝 (m*g t)) := by
  have he : Tendsto (fun n => meanOn (p.prev n) t (fun r => f r * g r) -
      meanOn (p.prev n) t f * g t) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hL := (hf.data p.time).nonneg
    let δ := ε/(L+1)
    have hδ : 0 < δ := by unfold δ; positivity
    have hsmall : L*δ < ε := by
      unfold δ
      rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
      nlinarith
    have ht := hg t (right_mem_Ioc.mpr p.time.1)
    obtain ⟨d,hd,h⟩ := Metric.continuousWithinAt_iff.mp ht δ hδ
    filter_upwards [p.tend.eventually (Metric.ball_mem_nhds _ hd)] with n hn
    rw [Real.dist_eq,sub_zero]
    have hi := hf.time_int (p.mem n).1.le ⟨(p.inside n).2.le,p.time.2⟩ 0
    have hj : ContinuousOn g (uIcc (p.prev n) t) := by
      rw [uIcc_of_le (p.inside n).2.le]
      exact hg.mono fun r hr => ⟨(p.mem n).1.trans_le hr.1,hr.2⟩
    have hid : meanOn (p.prev n) t (fun r => f r * g r) - meanOn (p.prev n) t f * g t =
        meanOn (p.prev n) t (fun r => f r * g r - f r * g t) := by
      change IntervalIntegrable f volume (p.prev n) t at hi
      rw [meanOn,meanOn,meanOn,intervalIntegral.integral_sub (hi.mul_continuousOn hj)
        (hi.mul_const _),intervalIntegral.integral_mul_const]
      ring
    rw [hid]
    refine lt_of_le_of_lt (abs_meanOn (p.inside n).2 (L := L*δ) ?_) hsmall
    intro r hr
    have hr' : r ∈ Ioc a t := ⟨(p.mem n).1.trans hr.1,hr.2⟩
    have hr'' : dist r t < d := by
      rw [Real.dist_eq,abs_of_neg (sub_neg.mpr (p.inside n).2)] at hn
      rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hr.2)]
      linarith [hr.1]
    have hh := h hr' hr''
    rw [Real.dist_eq] at hh
    rw [← mul_sub,abs_mul]
    exact mul_le_mul (hf.bound _ (Ioc_subset_Ioc_right p.time.2 hr') 0)
      hh.le (abs_nonneg _) hL
  simpa only [zero_add,sub_add_cancel] using he.add (hm.mul_const (g t))

lemma mean_cont (p : TimeProbe a b B Q t) (hg : ContinuousOn g (Ioc a t)) :
    Tendsto (fun n => meanOn (p.prev n) t g) atTop (𝓝 (g t)) := by
  have hf : MeasStrip a b 1 (fun _ _ => 1) :=
    ⟨⟨fun _ _ => 1,measurable_const,fun _ _ => rfl⟩,fun _ _ _ => by simp⟩
  have hm : Tendsto (fun n => meanOn (p.prev n) t (fun _ => 1)) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' (Eventually.of_forall fun n => by
      simp [meanOn,(p.lag n).ne'])
  simpa only [one_mul] using p.mean_product hf hg hm

lemma rate_eq (p : TimeProbe a b B Q t) (hq : ContinuousOn Q (Ioc a b)) :
    p.q = Q t :=
  tendsto_nhds_unique p.rate (p.mean_cont (hq.mono (Ioc_subset_Ioc_right p.time.2)))

end TimeProbe

end FrontSelection
