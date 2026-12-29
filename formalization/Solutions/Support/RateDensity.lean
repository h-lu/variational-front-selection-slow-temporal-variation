module

public import Solutions.Support.AffineCostHull

/-! # Optimizing the capped square root at a fixed rate -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {a : Scalar} {S s k h p w : ℝ}

def bestDensity (k w : ℝ) := 2*Real.sqrt w + (max (Real.sqrt w - k) 0)^2/k

lemma density_bound (hk : 0 < k) (hp : 0 ≤ p) (hpw : p ≤ w) :
    (w-p)/k + 2*Real.sqrt p ≤ bestDensity k w := by
  have hsq := Real.sq_sqrt (hp.trans hpw)
  have hsq' := Real.sq_sqrt hp
  unfold bestDensity
  rcases le_total (Real.sqrt w) k with hle|hle
  · rw [max_eq_right (sub_nonpos.mpr hle)]
    have h := Real.sqrt_le_sqrt hpw
    have h₁ := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hle)
    field_simp
    nlinarith only [hsq,hsq',h₁,sq_nonneg (Real.sqrt w - Real.sqrt p)]
  rw [max_eq_left (sub_nonneg.mpr hle)]
  field_simp
  nlinarith only [hsq,hsq',sq_nonneg (k-Real.sqrt p)]

lemma density_eq (hk : 0 < k) (hw : 0 ≤ w) (he : p = min w (k^2)) :
    (w-p)/k + 2*Real.sqrt p = bestDensity k w := by
  unfold bestDensity
  rcases le_total w (k^2) with hle|hle
  · rw [he,min_eq_left hle,max_eq_right (sub_nonpos.mpr (Real.sqrt_le_iff.mpr ⟨hk.le,hle⟩))]
    simp
  rw [he,min_eq_right hle,Real.sqrt_sq hk.le,
    max_eq_left (sub_nonneg.mpr (Real.le_sqrt_of_sq_le hle))]
  field_simp
  nlinarith only [Real.sq_sqrt hw]

def paidDensity (a : Scalar) (k s h t : ℝ) :=
  (hullSlope a 0 s t - paidSlope a 0 s h t)/k + 2*Real.sqrt (paidSlope a 0 s h t)

namespace GrowthWindow

variable (A : GrowthWindow S a) (hs : s ∈ Ioc 0 S)
include A hs

lemma rate_zero : (0:ℝ) ∈ Icc 0 (primitive a s - primitive a 0) :=
  left_mem_Icc.mpr (sub_nonneg.mpr (A.mono (left_mem_Icc.mpr (hs.1.le.trans hs.2))
    (Ioc_subset_Icc_self hs) hs.1.le))

lemma paid_int_value (k : ℝ) (hh : h ∈ Icc 0 (primitive a s)) :
    IntervalIntegrable (paidDensity a k s h) volume 0 s ∧
      (∫ t in (0:ℝ)..s, paidDensity a k s h t) = h/k + effective a 0 s h := by
  have hi : IntervalIntegrable (hullSlope a 0 s) volume 0 s :=
    (A.ordinary_data le_rfl hs.1 hs.2).ac.intervalIntegrable_deriv
  have hi₁ := (hi.sub (A.paid_int le_rfl hs.1 hs.2 hh.1)).div_const k
  have hi₂ := (A.sqrt_int le_rfl hs.1 hs.2 (by simpa using hh)).const_mul 2
  refine ⟨hi₁.add hi₂,?_⟩
  unfold paidDensity
  rw [intervalIntegral.integral_add hi₁ hi₂,intervalIntegral.integral_div,
    intervalIntegral.integral_const_mul,A.mass_difference le_rfl hs.1 hs.2 hh.1,effective]

lemma paid_density_le (hk : 0 < k) (hh : h ∈ Icc 0 (primitive a s)) :
    paidDensity a k s h ≤ᵐ[volume.restrict (Icc 0 s)] rateIntegrand a k s := by
  filter_upwards [A.paid_bounds le_rfl hs.1 hs.2 (by simpa using hh),
    A.ae_cap le_rfl hs.1 hs.2 hh.1] with t ht he
  exact density_bound hk ht.1 (he.trans_le (min_le_left _ _))

lemma best_price (hk : 0 < k) :
    ∃ h ∈ Icc 0 (primitive a s),
      paidDensity a k s h =ᵐ[volume.restrict (Icc 0 s)] rateIntegrand a k s := by
  obtain ⟨v,hv,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hs.1.le)
    (((primitive_continuous A.cont).mono (Icc_subset_Icc_right hs.2)).sub
      (continuousOn_const.mul continuousOn_id (f := fun x : ℝ => k^2)))
  let h := primitive a v - k^2*v
  have hm' (x : ℝ) (hx : x ∈ Icc 0 s) : primitive a x - k^2*x ≤ h := hm hx
  have hn : 0 ≤ h := by simpa using hm' 0 (left_mem_Icc.mpr hs.1.le)
  have hle := (sub_le_self (primitive a v) (mul_nonneg (sq_nonneg k) hv.1)).trans
    (A.mono (Icc_subset_Icc_right hs.2 hv) (Ioc_subset_Icc_self hs) hv.2)
  have hcap : cap a 0 s h ≤ k^2 := A.cap_le le_rfl hs.1 hs.2 hn
    (fun x hx => by rw [primitive_zero,sub_zero,sub_zero]; linarith only [hm' x (Ioc_subset_Icc_self hx)])
  refine ⟨h,⟨hn,hle⟩,?_⟩
  filter_upwards [A.paid_bounds le_rfl hs.1 hs.2 (A.rate_zero hs),
    A.ae_cap le_rfl hs.1 hs.2 hn,A.slope_free le_rfl hs.1 hs.2] with t ht he hf
  rw [hf] at ht
  apply density_eq hk ht.1
  rcases hn.eq_or_lt with e|e
  · rw [← e] at hcap ⊢
    exact hf.trans (min_eq_left (ht.2.trans hcap)).symm
  have hv' : 0 < v := hv.1.lt_of_ne (by rintro rfl; simp [h] at e)
  have h' := (A.cap_lub le_rfl hs.1 hs.2 hn).1 ⟨v,⟨hv',hv.2⟩,rfl⟩
  have hge : k^2 ≤ cap a 0 s h := by
    dsimp only [h] at h'
    rwa [primitive_zero,sub_zero,sub_zero,sub_sub_cancel,mul_div_cancel_right₀ _ hv'.ne'] at h'
  rw [he,hcap.antisymm hge]

end GrowthWindow

end FrontSelection
