module

public import Solutions.Support.BetaComparison

/-! # Small perturbations and amplitude-normalized forcing -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

namespace Perturbation

variable {a b c u v : ℝ} {h : Scalar} (H : Perturbation a b h)
include H

lemma ratio : 2-a/b^2 ∈ Ioc (0:ℝ) 2 := ⟨sub_pos.mpr H.2.1.2,sub_le_self _ H.2.1.1⟩

lemma nonneg : 0 ≤ a := by
  simpa using (le_div_iff₀ (sq_pos_of_pos H.1)).mp H.2.1.1

lemma larger (hle : b ≤ c) : Perturbation a c h := by
  have hc := H.1.trans_le hle
  have hb := pow_le_pow_left₀ H.1.le hle 2
  refine ⟨hc,⟨div_nonneg H.nonneg (sq_nonneg _),
    (div_le_div_of_nonneg_left H.nonneg (sq_pos_of_pos H.1) hb).trans_lt H.2.1.2⟩,
    H.2.2.1,H.2.2.2.1,H.2.2.2.2.1,?_⟩
  intro u hu
  obtain ⟨d,hd,he⟩ := H.2.2.2.2.2 u hu
  exact ⟨d,hd,he.trans (by linarith only [hb])⟩

lemma quotient_lip (hu : u ∈ unitI) (hv : v ∈ unitI) :
    |quotientH h u - quotientH h v| ≤ b^2/20 * |u-v| := by
  have hd (w : ℝ) (hw : w ∈ unitI) :
      HasDerivWithinAt (quotientH h) (derivWithin (quotientH h) unitI w) unitI w ∧
      ‖derivWithin (quotientH h) unitI w‖ ≤ b^2/20 := by
    obtain ⟨d,hd,he⟩ := H.2.2.2.2.2 w hw
    rw [hd.derivWithin (uniqueDiffOn_Icc zero_lt_one _ hw),Real.norm_eq_abs]
    exact ⟨hd,he⟩
  simpa only [Real.norm_eq_abs] using
    (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun _ hx => (hd _ hx).1) (fun _ hx => (hd _ hx).2) hv hu

lemma quotient_bound (hu : u ∈ unitI) : |quotientH h u| ≤ b^2/20 * u := by
  simpa only [show quotientH h 0 = 0 by simp [quotientH],sub_zero,abs_of_nonneg hu.1] using
    H.quotient_lip hu (left_mem_Icc.mpr zero_le_one)

lemma small (hu : u ∈ unitI) : |h u| ≤ b^2/20*u := by
  rcases hu.1.eq_or_lt with h₀|hp
  · rw [← h₀,H.2.2.2.1,abs_zero,mul_zero]
  have he := H.quotient_bound hu
  rw [quotientH,ite_eq_right hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp] at he
  exact he.trans (mul_le_of_le_one_right (by positivity) hu.2)

end Perturbation

namespace Shooting

def base (b : ℝ) (h : Scalar) (y : ℝ) := h (logistic y) / (b^2*logistic y)
def error (a b : ℝ) (h : Scalar) (p : ℝ × Scalar) (y : ℝ) :=
  shootingForce a b h p y - base b h y

lemma base_eq (b : ℝ) (h : Scalar) (y : ℝ) :
    base b h y = quotientH h (logistic y) / b^2 := by
  rw [base,quotientH,ite_eq_right (logistic_pos _).ne']
  ring

variable {a b d y : ℝ} {h : Scalar} {p z : ℝ × Scalar} (H : Perturbation a b h)
include H

lemma base_lip (v z : ℝ) :
    |base b h v-base b h z| ≤ 1/20 * |logistic v-logistic z| := by
  rw [base_eq,base_eq,← sub_div,abs_div,abs_of_pos (sq_pos_of_pos H.1),
    div_le_iff₀ (sq_pos_of_pos H.1)]
  exact (H.quotient_lip (logistic_unit _) (logistic_unit _)).trans_eq (by ring)

lemma base_bound (y : ℝ) : |base b h y| ≤ 1/20 * logistic y := by
  rw [base_eq,abs_div,abs_of_pos (sq_pos_of_pos H.1),div_le_iff₀ (sq_pos_of_pos H.1)]
  exact (H.quotient_bound (logistic_unit _)).trans_eq (by ring)

lemma base_data : Beta.Data (base b h) := by
  have hh := H.2.2.1.continuousOn.comp_continuous logistic_continuous logistic_unit
  refine ⟨hh.div (continuous_const.mul logistic_continuous)
    (fun x => (mul_pos (sq_pos_of_pos H.1) (logistic_pos x)).ne'),1/20,fun y =>
      (base_bound H _).trans (mul_le_of_le_one_right (by norm_num) (logistic_lt _).le)⟩

end Shooting

end FrontSelection
