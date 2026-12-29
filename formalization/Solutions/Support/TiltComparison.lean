module

public import Solutions.Support.HalfPositive

/-! # Exponential upper solutions for constant spatial weights -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

def expTrial (E : Scalar) (k : ℝ) : Field := fun t x => E t * Real.exp (-k*x)

structure ExpEnvelope (a b : ℝ) (B Q E : Scalar) (k D : ℝ) : Prop where
  cont : ContinuousOn E (Icc a b)
  pos : ∀ r ∈ Icc a b, 0 ≤ E r
  slope : ∀ {t} (p : TimeProbe a b B Q t), ∃ m,
    p.Slope E m ∧ (k^2 - k*p.β + p.q) * E t + D ≤ m

variable {a b L K N h t x k D C : ℝ} {B Q E v : Scalar} {u w : Field}

lemma expTrial_joint (he : ContinuousOn E (Icc a b)) (k : ℝ) : JointOn a b (expTrial E k) := by
  change ContinuousOn (fun p : ℝ × ℝ => E p.1 * Real.exp (-k*p.2)) (Ioc a b ×ˢ univ)
  apply ContinuousOn.mul _ (continuousOn_const.mul continuous_snd.continuousOn).rexp
  exact he.comp continuous_fst.continuousOn (fun _ hp => Ioc_subset_Icc_self hp.1)

lemma expTrial_dx (E : Scalar) (k t x : ℝ) : dx (expTrial E k) t x =
    E t * (-k * Real.exp (-k*x)) := by
  unfold dx expTrial
  simp [mul_comm (-k)]

lemma expTrial_dxx (E : Scalar) (k t x : ℝ) : dxx (expTrial E k) t x =
    E t * (k^2 * Real.exp (-k*x)) := by
  rw [dxx,show dx (expTrial E k) t = _ from funext (expTrial_dx _ _ _)]
  have hd := ((((hasDerivAt_id' x).const_mul (-k)).exp.const_mul (-k)).const_mul (E t)).deriv
  exact hd.trans (by ring)

lemma MeasStrip.exp_cap (hw : MeasStrip a b K w) (hp : PositiveSource a b w)
    (p : TimeProbe a b B Q t) (hh : 0 < h) (x : ℝ) (hd : 0 ≤ D)
    (hw' : ∀ r ∈ Ioc a b, ∀ y > 0, w r y ≤ D*Real.exp (-k*y)) :
    SourceCap p 1 h x w (D*Real.exp (k^2*h-k*x)) := by
  let g := fun r => D*Real.exp (k^2*(h+(t-r))-k*x)
  have hg : Continuous g := by unfold g; fun_prop
  have he : g t = D*Real.exp (k^2*h-k*x) := by simp [g]
  refine ⟨_,he ▸ p.mean_cont hg.continuousOn,Eventually.of_forall fun n => ?_⟩
  rw [one_mul,meanOn,meanOn]
  refine div_le_div_of_nonneg_right (intervalIntegral.integral_mono_on (p.inside n).2.le
    (hw.source_int p.time (Ioo_subset_Ico_self (p.inside n)) hh x) (hg.intervalIntegrable _ _)
    (fun r hr => ?_)) (p.lag n).le
  have hr' : r ∈ Ioc a b := ⟨(p.mem n).1.trans_le hr.1,hr.2.trans p.time.2⟩
  exact (hw.data hr').half.tilt (hp _ hr') hd
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ hy => hw' _ hr' _ hy)
    (add_pos_of_pos_of_nonneg hh (sub_nonneg.mpr hr.2)) _

lemma exp_unit (hk : 0 ≤ k) (hx : 0 ≤ x) : Real.exp (-k*x) ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) hx)

lemma exp_error {d ε : ℝ} (hk : 0 ≤ k) (hx : 0 ≤ x) (he : 0 < ε)
    (hd : C*Real.exp (k^2*d) - D < ε) :
    C*Real.exp (k^2*d-k*x) - D*Real.exp (-k*x) < ε := by
  rw [sub_eq_add_neg (k^2*d),← neg_mul,Real.exp_add,← mul_assoc,← sub_mul]
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hd (Real.exp_pos _))
    (mul_le_of_le_one_right he.le (exp_unit hk hx))

lemma ExpEnvelope.test (hE : ExpEnvelope a b B Q E k D) (hb : DriftBounds a b L B Q)
    (hw : MeasStrip a b K w) (hp : PositiveSource a b w) (u : Field)
    (hk : 0 ≤ k) (hd : 0 ≤ D) (hw' : ∀ r ∈ Ioc a b, ∀ y > 0, w r y ≤ D*Real.exp (-k*y))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ReflectedTest a b B Q w u (expTrial E k) 1 L h ε := by
  have hlim : Tendsto (fun h => D*Real.exp (k^2*h)-D) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using ((((continuousWithinAt_id (x := 0) (s := Ioi (0:ℝ))).tendsto.const_mul
      (k^2)).rexp.const_mul D).sub_const D)
  filter_upwards [self_mem_nhdsWithin,hlim.eventually (gt_mem_nhds he)] with h hh herr
  intro t ht x hx hg
  refine ⟨by unfold expTrial; fun_prop,fun p => ?_⟩
  obtain ⟨m,hm,hm'⟩ := hE.slope p
  refine ⟨m * Real.exp (-k*x),_,?_,hw.exp_cap hp p hh x hd hw',?_⟩
  · unfold TimeProbe.Slope at hm ⊢
    refine (hm.mul_const _).congr' (Eventually.of_forall fun _ => ?_)
    dsimp only [expTrial]
    ring
  have h₁ := exp_error hk hx.le he herr
  have h₂ := mul_le_mul_of_nonneg_right ((le_abs_self _).trans (p.rate_bound hb))
    (sub_nonneg.mpr hg.le)
  have h₃ := mul_le_mul_of_nonneg_right hm' (Real.exp_pos (-k*x)).le
  rw [expTrial_dx,expTrial_dxx,expTrial]
  unfold expTrial at h₂
  linarith only [h₁,h₂,h₃]

lemma Reflected.exponential (hu : Reflected a b B Q v w u)
    (hb : DriftBounds a b L B Q) (hv : HalfData N v) (hw : MeasStrip a b K w)
    (hp : ∀ y > 0, 0 ≤ v y) (hq : PositiveSource a b w)
    (hE : ExpEnvelope a b B Q E k D) (hk : 0 ≤ k) (hd : 0 ≤ D)
    (hv' : ∀ᵐ y ∂volume.restrict (Ioi 0), v y ≤ E a*Real.exp (-k*y))
    (hw' : ∀ r ∈ Ioc a b, ∀ y > 0, w r y ≤ D*Real.exp (-k*y))
    (ht : t ∈ Ioc a b) (hx : 0 < x) : u t x ≤ E t * Real.exp (-k*x) := by
  have hi : InitialOrder a (heatGap 1 u (expTrial E k)) := by
    intro ε he
    have ht₀ : Tendsto (fun r => E r) (𝓝[>] a) (𝓝 (E a)) :=
      (hE.cont a (left_mem_Icc.mpr hb.lt.le)).tendsto.mono_left
        (nhdsWithin_le_of_mem (mem_of_superset (Ioc_mem_nhdsGT hb.lt) Ioc_subset_Icc_self))
    have ht₁ : Tendsto (fun r => E a * Real.exp (k^2*(r-a)) - E r) (𝓝[>] a) (𝓝 0) := by
      simpa using (((((continuousWithinAt_id (s := Ioi a) (x := a)).tendsto.sub_const a).const_mul
        (k^2)).rexp.const_mul (E a)).sub ht₀)
    have h₁ := half_pos he
    filter_upwards [self_mem_nhdsWithin,hu.initial_error hb hw h₁,
      ht₁.eventually (gt_mem_nhds h₁)] with r hr herr hr' y hy
    have h₂ := hv.tilt hp (hE.pos _ (left_mem_Icc.mpr hb.lt.le)) hv'
      (sub_pos.mpr (show a < r from hr)) y
    have h₃ := exp_error hk hy h₁ hr'
    simp only [heatGap,expTrial,one_mul]
    linarith only [h₂,h₃,(abs_lt.mp (herr y)).2]
  have hm : ∀ r ∈ Ioc a b, ∀ y, 0 ≤ expTrial E k r y :=
    fun _ hr _ => mul_nonneg (hE.pos _ (Ioc_subset_Icc_self hr)) (Real.exp_pos _).le
  have hh := hu.compare hb hv hw (expTrial_joint hE.cont k)
    (P := 0) (fun _ hr _ _ => by rw [neg_zero]; exact hm _ hr _) (fun _ hr => hm _ hr 0) hi hb.nonneg
    (fun _ he => hE.test hb hw hq u hk hd hw' he) ht hx
  rwa [one_mul] at hh

end FrontSelection
