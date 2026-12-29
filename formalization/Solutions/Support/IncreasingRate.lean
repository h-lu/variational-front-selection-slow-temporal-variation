module

public import Solutions.Support.RateCriterion

/-! # Closed threshold for nondecreasing linear growth -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {s k q W : ℝ} {g : Medium} {a : Scalar}

def rateRoot (s W q : ℝ) := (W - Real.sqrt (W^2-4*s*(q^2*s))) / (2*s)

lemma rateRoot_bounds (hs : 0 < s) (hq : 0 ≤ q) (hw : 2*s*q ≤ W) :
    rateRoot s W q ∈ Icc 0 q := by
  have hw' := (show 0 ≤ 2*s*q by positivity).trans hw
  have hd : (W-2*s*q)^2 ≤ W^2-4*s*(q^2*s) := by
    linarith only [mul_nonneg (show 0 ≤ s*q by positivity) (sub_nonneg.mpr hw)]
  unfold rateRoot
  constructor
  · exact div_nonneg (sub_nonneg.mpr (Real.sqrt_le_iff.mpr
      ⟨hw',sub_le_self _ (by positivity)⟩)) (by positivity)
  rw [div_le_iff₀ (by positivity : 0 < 2*s)]
  linarith only [Real.le_sqrt_of_sq_le hd]

lemma rateRoot_iff (hs : 0 < s) (hq : 0 ≤ q) (hw : 2*s*q ≤ W) (hk : 0 < k) :
    s * (2*q + (Max.max (q-k) 0)^2/k) ≤ W ↔ rateRoot s W q ≤ k := by
  rcases le_total q k with h|h
  · rw [max_eq_right (sub_nonpos.mpr h),zero_pow (by decide : 2 ≠ 0),zero_div,add_zero]
    exact iff_of_true (by linarith only [hw]) ((rateRoot_bounds hs hq hw).2.trans h)
  have hh : 0 ≤ W-2*s*k := sub_nonneg.mpr
    ((mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*s)).trans hw)
  have hD : 0 ≤ W^2-4*s*(q^2*s) := by
    linarith only [sq_nonneg (W-2*s*q),
      mul_nonneg (show 0 ≤ s*q by positivity) (sub_nonneg.mpr hw)]
  rw [rateRoot,div_le_iff₀ (by positivity : 0 < 2*s),mul_comm k,
    sub_le_comm,Real.le_sqrt hh hD,max_eq_left (sub_nonneg.mpr h)]
  field_simp
  constructor
  · intro h₁
    linarith only [mul_le_mul_of_nonneg_left h₁ hs.le]
  intro h₁
  apply le_of_mul_le_mul_left _ hs
  linarith only [h₁]

lemma GrowthWindow.gain_increasing {S : ℝ} (A : GrowthWindow S a)
    (hm : MonotoneOn a (Icc 0 S)) (hs : s ∈ Ioc 0 S) (k : ℝ) :
    let q := chordRoot a 0 s
    gain a k s = s * (2*q + (Max.max (q-k) 0)^2/k) := by
  intro q
  have C := chord_of_monotone A.cont hm le_rfl hs.1 hs.2
    (A.nonneg 0 (left_mem_Icc.mpr (hs.1.le.trans hs.2)))
  have he : rateIntegrand a k s =ᵐ[volume.restrict (Icc 0 s)]
      fun _ => 2*q + (Max.max (q-k) 0)^2/k := by
    filter_upwards [C.slope_eq A le_rfl hs.2 le_rfl,A.slope_free le_rfl hs.1 hs.2]
      with t ht he
    rw [he] at ht
    simp only [rateIntegrand,ht,Real.sqrt_sq C.2.1,q]
  rw [gain,integral_congr_closed hs.1.le he,intervalIntegral.integral_const,
    sub_zero,smul_eq_mul]

lemma inf_positive_ray {R : Set EReal} (hq : 0 ≤ q)
    (he : ∀ z, z ∈ R ↔ ∃ k > (0:ℝ), z = ↑k ∧ q ≤ k) : sInf R = ↑q := by
  apply le_antisymm
  · apply ge_of_tendsto (ereal_embedding_cont.continuousAt (x := q) |>.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi q)))
    filter_upwards [self_mem_nhdsWithin] with k hk using
      sInf_le ((he _).mpr ⟨k,hq.trans_lt hk,rfl,le_of_lt hk⟩)
  apply le_sInf
  intro z hz
  obtain ⟨k,_,rfl,hk⟩ := (he z).mp hz
  exact EReal.coe_le_coe_iff.mpr hk

lemma GlobalMedium.rate_inf (hg : GlobalMedium g) (hm : MonotoneOn (growth g) (Ici 0))
    (hs : 0 < s) : sInf (sufficientRates g s) =
      (↑((stepPath g s - Real.sqrt ((stepPath g s)^2 - 4*s*primitive (growth g) s))/(2*s)) : EReal) := by
  have H := (hg s hs).geometry
  have hm' := hm.mono (show Icc 0 s ⊆ Ici 0 from Icc_subset_Ici_self)
  let q := chordRoot (growth g) 0 s
  have C := chord_of_monotone H.2.1 hm' le_rfl hs le_rfl
    (H.window.nonneg 0 (left_mem_Icc.mpr hs.le))
  have he : primitive (growth g) s = q^2*s := by
    simpa [q] using C.budget.symm
  have hw : 2*s*q ≤ stepPath g s := by
    have hle := hg.free_le hs.le
    rw [C.effective_eq H.window le_rfl le_rfl le_rfl,sub_zero,mul_right_comm] at hle
    exact hle
  rw [he]
  apply inf_positive_ray (rateRoot_bounds hs C.2.1 hw).1
  intro z
  unfold sufficientRates
  simp only [mem_ofPred_eq]
  apply exists_congr
  intro k
  apply and_congr_right
  intro hk
  rw [H.window.gain_increasing hm' ⟨hs,le_rfl⟩ k,rateRoot_iff hs C.2.1 hw hk]

end FrontSelection
