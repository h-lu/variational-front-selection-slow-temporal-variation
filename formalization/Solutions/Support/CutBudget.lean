module

public import Solutions.Support.SlopeFormula

/-! # Exact loss identities on a shortened chord -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {a : Scalar} {S r b u h k : ℝ}

namespace Chord

variable (C : Chord a r b h k)
include C

lemma budget : k^2 * (b-r) = primitive a b - primitive a r - h := C.2.2.2.1

lemma affordable : h ≤ primitive a b - primitive a r := sub_nonneg.mp C.2.2.1

lemma prefix_bound (hh : 0 ≤ h) (hu : u ∈ Icc r b) :
    primitive a u - primitive a r - h ≤ k^2*(u-r) := by
  rcases hu.1.eq_or_lt with e|e
  · simp [← e,hh]
  rcases hu.2.eq_or_lt with e'|e'
  · rw [e',C.budget]
  exact C.2.2.2.2 u ⟨e,e'⟩

lemma suffix (hh : 0 ≤ h) (hu : u ∈ Icc r b) :
    k^2*(b-u) ≤ primitive a b - primitive a u := by
  linarith only [C.budget,C.prefix_bound hh hu]

lemma cap_upper (A : GrowthWindow S a) (hr : 0 ≤ r) (hb : b ≤ S)
    (hh : 0 ≤ h) (hu : u ∈ Ioc r b) : cap a r u h ≤ k^2 :=
  A.cap_le hr hu.1 (hu.2.trans hb) hh fun _ hv => C.prefix_bound hh ⟨hv.1.le,hv.2.trans hu.2⟩

lemma cap_eq_sq (A : GrowthWindow S a) (hr : 0 ≤ r) (hb : b ≤ S)
    (hh : 0 ≤ h) : cap a r b h = k^2 := by
  refine le_antisymm (C.cap_upper A hr hb hh ⟨C.1,le_rfl⟩) ?_
  have hl : (primitive a b - primitive a r - h) / (b - r) ≤ cap a r b h :=
    (A.cap_lub hr C.1 hb hh).1 ⟨b,⟨C.1,le_rfl⟩,rfl⟩
  rwa [← C.budget,mul_div_cancel_right₀ _ (sub_ne_zero.mpr C.1.ne')] at hl

lemma cut_slopes (A : GrowthWindow S a) (hr : 0 ≤ r) (hb : b ≤ S)
    (hh : 0 ≤ h) (hu : u ∈ Ioc r b) (ha : h ≤ primitive a u - primitive a r) :
    ∀ᵐ v ∂volume.restrict (Icc r u), paidSlope a r u h v ∈ Icc 0 (k^2) := by
  filter_upwards [A.paid_bounds hr hu.1 (hu.2.trans hb) ⟨hh,ha⟩] with v hv
  exact ⟨hv.1,hv.2.trans (C.cap_upper A hr hb hh hu)⟩

lemma cut_budget (A : GrowthWindow S a) (hr : 0 ≤ r) (hb : b ≤ S)
    (hh : 0 ≤ h) (hu : u ∈ Ioc r b) :
    (∫ v in r..u, k^2 - paidSlope a r u h v) = ∫ v in u..b, a v - k^2 := by
  have hu' : u ∈ Icc 0 S := ⟨hr.trans hu.1.le,hu.2.trans hb⟩
  have hb' : b ∈ Icc 0 S := ⟨hr.trans C.1.le,hb⟩
  rw [intervalIntegral.integral_sub intervalIntegrable_const (A.paid_int hr hu.1 hu'.2 hh),
    intervalIntegral.integral_sub (window_integrable A.cont hu' hb') intervalIntegrable_const,
    intervalIntegral.integral_const,intervalIntegral.integral_const,smul_eq_mul,smul_eq_mul,
    A.paid_mass hr hu.1 hu'.2 hh,← primitive_sub A.cont hu' hb']
  linarith only [C.budget]

omit C in
lemma cut_difference (A : GrowthWindow S a) (hr : 0 ≤ r) (hb : b ≤ S)
    (hh : 0 ≤ h) (hu : u ∈ Ioc r b) (ha : h ≤ primitive a u - primitive a r) :
    2*k*(b-r) - effective a r u h =
      2*k*(b-u) + 2*(∫ v in r..u, k - Real.sqrt (paidSlope a r u h v)) := by
  rw [effective,intervalIntegral.integral_sub intervalIntegrable_const
    (A.sqrt_int hr hu.1 (hu.2.trans hb) ⟨hh,ha⟩),intervalIntegral.integral_const,smul_eq_mul]
  ring

lemma cut_identity (A : GrowthWindow S a) (hr : 0 ≤ r) (hb : b ≤ S)
    (hh : 0 ≤ h) (hk : 0 < k) (hu : u ∈ Ioc r b) (ha : h ≤ primitive a u - primitive a r) :
    2*k*(b-r) - effective a r u h =
      2*k*(b-u) + 2*(∫ v in r..u, (k^2 - paidSlope a r u h v) /
        (k + Real.sqrt (paidSlope a r u h v))) := by
  rw [cut_difference (k := k) A hr hb hh hu ha]
  congr 2
  apply integral_congr_closed hu.1.le
  filter_upwards [C.cut_slopes A hr hb hh hu ha] with v hv
  apply (eq_div_iff (add_pos_of_pos_of_nonneg hk (Real.sqrt_nonneg _)).ne').mpr
  rw [mul_comm,← sq_sub_sq,Real.sq_sqrt hv.1]

end Chord

end FrontSelection
