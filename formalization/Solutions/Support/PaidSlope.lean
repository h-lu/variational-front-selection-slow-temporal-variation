module

public import Solutions.Support.GrowthWindow

/-! # Derivative bounds, caps and mass identities for a paid majorant -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {a : Scalar} {S r s t x y h k M : ℝ}

lemma slope_initial_eq (a : Scalar) (r s h : ℝ) :
    initialSlopes r s (paidGrowth a r h) =
      (fun v => (primitive a v - primitive a r - h) / (v-r)) '' Ioc r s := by
  apply image_congr
  intro v hv
  simp only [paid_value _ _ hv.1,paid_zero,sub_zero]

lemma cap_eq (a : Scalar) (r s h : ℝ) :
    sSup (initialSlopes r s (paidGrowth a r h)) = cap a r s h := by
  rw [slope_initial_eq,cap]

lemma HullData.fst_bound {B : Scalar} (D : HullData r s B)
    (hx : x ∈ Ioo r s) (hd : DifferentiableAt ℝ (hull r s B) x) :
    deriv (hull r s B) x ≤ sSup (initialSlopes r s B) :=
  (D.concave.deriv_le_slope (left_mem_Icc.mpr D.lt.le) (Ioo_subset_Icc_self hx) hx.1 hd).trans
    (D.upper _ ⟨hx.1,hx.2.le⟩)

lemma HullData.last_bound {B : Scalar} (D : HullData r s B)
    (hx : x ∈ Ioo r s) (hd : DifferentiableAt ℝ (hull r s B) x) :
    sInf (finalSlopes r s B) ≤ deriv (hull r s B) x :=
  (D.lower _ ⟨hx.1.le,hx.2⟩).trans
    (D.concave.slope_le_deriv (Ioo_subset_Icc_self hx) (right_mem_Icc.mpr D.lt.le) hx.2 hd)

namespace GrowthWindow

variable (A : GrowthWindow S a)
include A

lemma cap_lub (hr : 0 ≤ r) (hrs : r < s) (hs : s ≤ S) (hh : 0 ≤ h) :
    IsLUB ((fun v => (primitive a v - primitive a r - h) / (v-r)) '' Ioc r s) (cap a r s h) := by
  rw [← slope_initial_eq, ← cap_eq]
  exact (A.paid_data hr hrs hs hh).lub

lemma cap_le (hr : 0 ≤ r) (hrs : r < s) (hs : s ≤ S) (hh : 0 ≤ h)
    (hb : ∀ v ∈ Ioc r s, primitive a v - primitive a r - h ≤ k*(v-r)) :
    cap a r s h ≤ k := by
  apply (A.cap_lub hr hrs hs hh).2
  rintro _ ⟨v,hv,rfl⟩
  exact (div_le_iff₀ (sub_pos.mpr hv.1)).mpr (hb v hv)

lemma cap_bound (hr : 0 ≤ r) (hrs : r < s) (hs : s ≤ S) (hh : 0 ≤ h)
    (hm : ∀ v ∈ Icc r s, a v ≤ M) : cap a r s h ≤ M := by
  apply A.cap_le hr hrs hs hh
  intro v hv
  exact (sub_le_self _ hh).trans (A.bound hr hv.1.le (hv.2.trans hs)
    (fun _ h => hm _ (Icc_subset_Icc_right hv.2 h)))

lemma cap_anti (hr : 0 ≤ r) (hrs : r < s) (hs : s ≤ S) (hh : 0 ≤ h) (hk : h ≤ k) :
    cap a r s k ≤ cap a r s h := by
  apply (A.cap_lub hr hrs hs (hh.trans hk)).2
  rintro _ ⟨v,hv,rfl⟩
  refine le_trans ?_ ((A.cap_lub hr hrs hs hh).1 ⟨v,hv,rfl⟩)
  exact div_le_div_of_nonneg_right (sub_le_sub le_rfl hk) (sub_pos.mpr hv.1).le

lemma paid_last (hr : 0 ≤ r) (hrs : r < s) (hs : s ≤ S)
    (hh : h ∈ Icc 0 (primitive a s - primitive a r)) :
    0 ≤ sInf (finalSlopes r s (paidGrowth a r h)) := by
  apply (A.paid_data hr hrs hs hh.1).glb.2
  rintro _ ⟨v,hv,rfl⟩
  refine div_nonneg (sub_nonneg.mpr ?_) (sub_pos.mpr hv.2).le
  rw [paid_value a h hrs]
  rcases hv.1.eq_or_lt with e|e
  · rw [← e,paid_zero]
    exact sub_nonneg.mpr hh.2
  rw [paid_value a h e]
  exact sub_le_sub (sub_le_sub
    (A.mono ⟨hr.trans e.le,hv.2.le.trans hs⟩ ⟨hr.trans hrs.le,hs⟩ hv.2.le) le_rfl) le_rfl

lemma paid_bounds (hr : 0 ≤ r) (hrs : r < s) (hs : s ≤ S)
    (hh : h ∈ Icc 0 (primitive a s - primitive a r)) :
    ∀ᵐ x ∂volume.restrict (Icc r s), 0 ≤ paidSlope a r s h x ∧
      paidSlope a r s h x ≤ cap a r s h := by
  have D := A.paid_data hr hrs hs hh.1
  filter_upwards [ae_Icc_open r s,D.ae_diff] with x hx hd
  exact ⟨(A.paid_last hr hrs hs hh).trans (D.last_bound hx hd),
    (D.fst_bound hx hd).trans_eq (cap_eq a r s h)⟩

lemma paid_int (hr : 0 ≤ r) (hrs : r < s) (hs : s ≤ S) (hh : 0 ≤ h) :
    IntervalIntegrable (paidSlope a r s h) volume r s :=
  (A.paid_data hr hrs hs hh).ac.intervalIntegrable_deriv

lemma sqrt_int (hr : 0 ≤ r) (hrs : r < s) (hs : s ≤ S)
    (hh : h ∈ Icc 0 (primitive a s - primitive a r)) :
    IntervalIntegrable (fun x => Real.sqrt (paidSlope a r s h x)) volume r s := by
  apply ii_of_ae_bound (M := Real.sqrt (cap a r s h)) hrs.le (measurable_deriv _).sqrt
  filter_upwards [A.paid_bounds hr hrs hs hh] with v hv
  exact (abs_of_nonneg (Real.sqrt_nonneg _)).trans_le (Real.sqrt_le_sqrt hv.2)

lemma paid_mass (hr : 0 ≤ r) (hrs : r < s) (hs : s ≤ S) (hh : 0 ≤ h) :
    (∫ x in r..s, paidSlope a r s h x) = primitive a s - primitive a r - h := by
  rw [paidSlope,(A.paid_data hr hrs hs hh).integral_deriv,paid_zero,paid_value a h hrs,sub_zero]

lemma mass_difference (hr : 0 ≤ r) (hrs : r < s) (hs : s ≤ S) (hh : 0 ≤ h) :
    (∫ v in r..s, hullSlope a r s v - paidSlope a r s h v) = h := by
  have D := A.ordinary_data hr hrs hs
  rw [hullSlope,intervalIntegral.integral_sub D.ac.intervalIntegrable_deriv (A.paid_int hr hrs hs hh),
    A.paid_mass hr hrs hs hh,D.integral_deriv]
  ring

end GrowthWindow

end FrontSelection
