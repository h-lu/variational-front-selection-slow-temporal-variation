module

public import Solutions.Support.TiltAmplitude
public import Solutions.Support.Weights
public import Solutions.Support.IntervalChain

/-! # Step approximation of the weight with a telescoping error -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

def weightedRate (B Q k : Scalar) : Scalar :=
  fun r => tiltRate B Q (k r) r

variable {a b L N r s C δ : ℝ} {B Q v k : Scalar} {u : Field}

namespace Weight

lemma restrict (hk : Weight a b k) (hr : a ≤ r) (hs : s ≤ b) : Weight r s k :=
  ⟨hk.1.mono (Icc_subset_Icc hr hs),fun _ ht => hk.2 _ (Icc_subset_Icc hr hs ht)⟩

lemma ends (hk : Weight a b k) (hab : a < b) :
    0 ≤ finalWeight k b ∧ finalWeight k b ≤ initialWeight k a ∧ initialWeight k a ≤ k a :=
  ⟨(hk.2 _ (right_mem_Icc.mpr hab.le)).trans (hk.final hab).2,hk.order hab,(hk.initial hab).2⟩

lemma trimmed (hk : Weight a b k) (hab : a < b) :
    ∃ j, Weight a b j ∧ j a = initialWeight k a ∧ j b = finalWeight k b ∧ EqOn j k (Ioo a b) := by
  let j := fun x => min (initialWeight k a) (max (finalWeight k b) (k x))
  have he := hk.ends hab
  refine ⟨j,⟨fun _ hx _ hy hxy =>
    min_le_min le_rfl (max_le_max le_rfl (hk.1 hx hy hxy)),
    fun _ _ => le_min (he.1.trans he.2.1) (he.1.trans (le_max_left _ _))⟩,
    min_eq_left (he.2.2.trans (le_max_right _ _)),?_,?_⟩
  · unfold j
    rw [max_eq_left (hk.final hab).2, min_eq_right he.2.1]
  intro x hx
  unfold j
  rw [max_eq_right ((hk.final hab).1.1 ⟨x,hx,rfl⟩),min_eq_right ((hk.initial hab).1.1 ⟨x,hx,rfl⟩)]

lemma weighted_int (hk : Weight a b k) (hb : DriftBounds a b L B Q) :
    IntervalIntegrable (weightedRate B Q k) volume a b :=
  ((hk.sq_int hb.lt).sub (hk.mul_int hb.lt (hb.drift.time_int le_rfl
    (right_mem_Icc.mpr hb.lt.le) 0))).add (hb.rate.time_int le_rfl (right_mem_Icc.mpr hb.lt.le) 0)

lemma step_error (hk : Weight a b k) (hb : DriftBounds a b L B Q) (hr : r ∈ Icc a b)
    (hs : s ∈ Ioc r b) (hδ : s-r ≤ δ) :
    (∫ y in r..s, tiltRate B Q (k r) y) ≤ (∫ y in r..s, weightedRate B Q k y) +
      δ * (2*k a+L)*(k r-k s) := by
  let H := (2*k a+L)*(k r-k s)
  have hbt := hb.restrict hr.1 hs.2 hs.1
  have hks := hk.restrict hr.1 hs.2
  have hn := hk.2 _ (left_mem_Icc.mpr hb.lt.le)
  have hL := hb.nonneg
  have h₁ : 0 ≤ k r-k s :=
    sub_nonneg.mpr (hk.1 hr ⟨hr.1.trans hs.1.le,hs.2⟩ hs.1.le)
  have h₂ : 0 ≤ H := by unfold H; positivity
  have hi := hb.rate_int (k r) hr.1 (Ioc_subset_Icc_self hs)
  have hj := hks.weighted_int hbt
  have hh : (∫ y in r..s, tiltRate B Q (k r) y - weightedRate B Q k y) ≤
      (∫ _ in r..s, H) := by
    rw [← open_integral hs.1.le,← open_integral hs.1.le]
    refine setIntegral_mono_on
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hs.1.le).mp (hi.sub hj))
      (integrableOn_const (by simp)) measurableSet_Ioo (fun y hy => ?_)
    have hy' := Icc_subset_Icc hr.1 hs.2 (Ioo_subset_Icc_self hy)
    have h₃ := hk.1 hr hy' hy.1.le
    have h₄ := hk.1 hy' ⟨hr.1.trans hs.1.le,hs.2⟩ hy.2.le
    have h₅ := hk.1 (left_mem_Icc.mpr hb.lt.le) hr hr.1
    have h₆ := (neg_le_abs (B y)).trans (hbt.bdd (Ioo_subset_Ioc_self hy))
    calc
      _ = (k r+k y-B y)*(k r-k y) := by unfold weightedRate tiltRate; ring
      _ ≤ (2*k a+L)*(k r-k y) :=
        mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr h₃)
      _ ≤ H := mul_le_mul_of_nonneg_left (sub_le_sub_left h₄ _) (by positivity)
  rw [intervalIntegral.integral_sub hi hj,intervalIntegral.integral_const,smul_eq_mul] at hh
  rw [mul_assoc δ]
  exact sub_le_iff_le_add'.mp (hh.trans (mul_le_mul_of_nonneg_right hδ h₂))

end Weight

namespace Reflected

variable {K : ℝ} {w : Field} (hu : Reflected a b B Q v w u)
    (hb : DriftBounds a b L B Q) (hv : HalfData N v)

include hu hv

lemma at_time (hr : r ∈ Icc a b) : ∃ M, BoundedData M (u r) := by
  rcases hr.1.eq_or_lt with he|he
  · rw [← he,hu.start]; exact ⟨_,hv.odd⟩
  exact ⟨_,hu.strip.choose_spec.data ⟨he,hr.2⟩⟩

include hb

lemma between (hw : MeasStrip a b K w) (hr : r ∈ Icc a b) (hs : s ∈ Ioc r b) :
    Reflected r s B Q (u r) w u := by
  rcases hr.1.eq_or_lt with he|he
  · subst r
    refine ⟨(hu.reflect hr).symm,(hu.restrict hs.2).strip,fun t ht x => ?_⟩
    rw [(hu.restrict hs.2).eq _ ht,halfStep,halfStep,hu.reflect hr,hu.start]
  exact (hu.restart hb hv hw ⟨he,hr.2⟩).restrict hs.2

omit hu in
lemma one_weight (hu : Reflected a b B Q v (fun _ _ => 0) u)
    (hp : ∀ y > 0, 0 ≤ v y) (hr : r ∈ Icc a b) (hs : s ∈ Ioc r b)
    {p : ℝ} (hk : 0 ≤ p) (hc : 0 ≤ C)
    (hi : ∀ᵐ y ∂volume.restrict (Ioi 0), u r y ≤ C*Real.exp (-p*y)) (x : ℝ) (hx : 0 < x) :
    u s x ≤ C * Real.exp (∫ t in r..s, tiltRate B Q p t) * Real.exp (-p*x) := by
  have h := hu.between hb hv (source_zero a b) hr hs
  have h₁ := hb.restrict hr.1 hs.2 hs.1
  obtain ⟨M,hm⟩ := hu.at_time hv hr
  have h₂ : ∀ y > 0, 0 ≤ u r y := by
    intro y hy
    rcases hr.1.eq_or_lt with he|he
    · rw [← he,hu.start,oddPart_pos _ hy]
      exact hp _ hy
    exact hu.nonneg hb hv (source_zero a b) hp (positive_zero a b) ⟨he,hr.2⟩ hy.le
  apply h.exponential h₁ hm.half (source_zero r s) h₂ (positive_zero r s)
    (h₁.homogeneous p hc) hk le_rfl _ (fun _ _ _ _ => by simp) (right_mem_Ioc.mpr hs.1) hx
  simpa [tiltAmp] using hi

end Reflected

end FrontSelection
