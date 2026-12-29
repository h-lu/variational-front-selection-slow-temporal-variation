module

public import Solutions.Support.ReflectedComparison

/-! # Positivity for bounded rough data and nonnegative measurable forcing -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {a b L M N K h t x : ℝ} {B Q v : Scalar} {u w : Field}

def PositiveSource (a b : ℝ) (w : Field) := ∀ t ∈ Ioc a b, ∀ x > 0, 0 ≤ w t x

lemma source_zero (a b : ℝ) : MeasStrip a b 0 (fun _ _ => 0) :=
  ⟨⟨fun _ _ => 0,measurable_const,fun _ _ => rfl⟩,fun _ _ _ => by simp⟩

lemma positive_zero (a b : ℝ) : PositiveSource a b (fun _ _ => 0) := fun _ _ _ _ => le_rfl

lemma PositiveSource.cap (hp : PositiveSource a b w)
    (hw : MeasStrip a b K w) (p : TimeProbe a b B Q t) (hh : 0 < h) (hx : 0 ≤ x) :
    SourceCap p (-1) h x w 0 := by
  refine ⟨fun _ => 0,tendsto_const_nhds,Eventually.of_forall fun n => ?_⟩
  rw [neg_one_mul,neg_nonpos,meanOn,intervalIntegral.integral_of_le (p.inside n).2.le]
  refine div_nonneg (setIntegral_nonneg measurableSet_Ioc (fun r hr => ?_)) (p.lag n).le
  have hr' := Ioc_subset_Ioc (p.mem n).1.le p.time.2 hr
  exact (hw.data hr').half.nonneg (hp _ hr')
    (add_pos_of_pos_of_nonneg hh (sub_nonneg.mpr hr.2)) hx

lemma DriftBounds.positive_test (hb : DriftBounds a b L B Q)
    (hw : MeasStrip a b K w) (hp : PositiveSource a b w) (u : Field)
    {ε : ℝ} (he : 0 < ε) (hh : 0 < h) :
    ReflectedTest a b B Q w u (fun _ _ => 0) (-1) L h ε := by
  intro t ht x hx hg
  refine ⟨contDiffAt_const,fun p => ⟨0,0,?_,hp.cap hw p hh hx.le,?_⟩⟩
  · exact p.deriv (hasDerivWithinAt_const _ _ _)
  have hi := mul_le_mul_of_nonneg_right ((le_abs_self _).trans (p.rate_bound hb)) hg.le
  change _root_.deriv (_root_.deriv (fun _ : ℝ => (0:ℝ))) x + _ + _ + _ - _ ≤ _
  simp only [dx,deriv_const',mul_zero,zero_add,add_zero,sub_zero]
  exact hi.trans (le_add_of_nonneg_right he.le)

lemma tendsto_lagMass {c : Scalar} (hc : integrableLag c) (a : ℝ) :
    Tendsto (fun t => lagMass c (t-a)) (𝓝[>] a) (𝓝 0) := by
  have ht : Tendsto (fun t => t-a) (𝓝[>] a) (𝓝[Icc 0 1] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (continuousWithinAt_id (s := Ioi a) (x := a)).tendsto.sub_const a
    filter_upwards [Ioo_mem_nhdsGT (lt_add_one a)] with t ht
    exact ⟨sub_nonneg.mpr ht.1.le,by linarith [ht.2]⟩
  simpa only [lagMass_zero,Function.comp_def] using
    (lagMass_cont hc zero_le_one 0 (left_mem_Icc.mpr zero_le_one)).tendsto.comp ht

namespace Reflected

variable (hu : Reflected a b B Q v w u) (hb : DriftBounds a b L B Q)
    (hv : HalfData N v) (hw : MeasStrip a b K w)
include hu hb hw

lemma initial_error {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ r in 𝓝[>] a, ∀ y, |u r y - heat (r-a) (oddPart v) y| < ε := by
  obtain ⟨M,hm⟩ := hu.strip
  have hh := ((tendsto_lagMass constant_lag a).mul_const (L*M+K)).add
    ((tendsto_lagMass gradNorm_int a).mul_const (L*M))
  simp only [zero_mul,add_zero] at hh
  filter_upwards [Ioc_mem_nhdsGT hb.lt,hh.eventually (gt_mem_nhds he)] with r hr h y
  rw [hu.eq _ hr,halfStep,add_assoc,add_sub_cancel_left]
  exact lt_of_le_of_lt ((abs_add_le _ _).trans (add_le_add
    (gaussian_bound.measured_bound constant_lag (hb.mass hw hm) hr y)
    (dx_gaussian.measured_bound gradNorm_int (hb.flux hm) hr y))) h

include hv

lemma nonneg (hp : ∀ y > 0, 0 ≤ v y) (hq : PositiveSource a b w)
    (ht : t ∈ Ioc a b) (hx : 0 ≤ x) : 0 ≤ u t x := by
  rcases hx.eq_or_lt with h|h
  · rw [← h,hu.zero (Ioc_subset_Icc_self ht)]
  have hi : InitialOrder a (heatGap (-1) u (fun _ _ => 0)) := by
    intro ε he
    filter_upwards [self_mem_nhdsWithin,hu.initial_error hb hw he] with r hr herr y hy
    have hj := (abs_lt.mp (herr y)).1
    have h₁ := hv.nonneg hp (sub_pos.mpr (show a < r from hr)) hy
    rw [heatGap]
    linarith
  have hd := hu.compare hb hv hw (f := fun _ _ => 0) continuousOn_const
    (P := 0) (fun _ _ _ _ => by simp) (fun _ _ => le_rfl) hi hb.nonneg
    (fun _ he => eventually_mem_nhdsWithin.mono fun _ hh => hb.positive_test hw hq _ he hh) ht h
  simpa using hd

end Reflected

lemma half_exists {F a : Scalar} {r s T σ : ℝ}
    (hT : 0 < T) (hrs : r < s) (ha : ContinuousOn a (Icc r s))
    (hF : ∃ C, LipschitzOnWith C F (Icc r s)) (hv : HalfData N v) (hp : ∀ y > 0, 0 ≤ v y)
    (hw : MeasStrip (r*T) (s*T) K w) (hq : PositiveSource (r*T) (s*T) w) :
    ∃ u, HalfHeat F a T σ r s v w u := by
  obtain ⟨L,hb⟩ := drift_bounds hT hrs ha hF σ
  obtain ⟨u,hu⟩ := hb.exists_reflected hv hw
  exact ⟨u,hu.half hb hv hw (fun _ ht _ hx => hu.nonneg hb hv hw hp hq ht hx)⟩

lemma half_unique {F a : Scalar} {r s T σ : ℝ} {z : Field}
    (hT : 0 < T) (hrs : r < s) (ha : ContinuousOn a (Icc r s))
    (hF : ∃ C, LipschitzOnWith C F (Icc r s)) (hv : HalfData N v)
    (hw : MeasStrip (r*T) (s*T) K w)
    (hu : HalfHeat F a T σ r s v w u) (hz : HalfHeat F a T σ r s v w z)
    (ht : t ∈ Icc (r*T) (s*T)) (hx : 0 < x) : u t x = z t x := by
  obtain ⟨L,hb⟩ := drift_bounds hT hrs ha hF σ
  have he := hb.unique hw (hu.reflected hb hv hw) (hz.reflected hb hv hw) ht
  simpa only [oddPart_pos _ hx] using congrFun he x

end FrontSelection
