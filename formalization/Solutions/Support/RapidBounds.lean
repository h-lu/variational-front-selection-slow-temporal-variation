module

public import Solutions.Support.ShootingRecovery
public import Solutions.Support.Cubic

/-! # Positivity, normalization and terminal control of the rapid pair -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {a b : ℝ} {h : Scalar} {p : ℝ × Scalar}

lemma Perturbation.growth (H : Perturbation a b h) (B s : ℝ) :
    growth (perturbed a B h) s = a := by simp [FrontSelection.growth,perturbed,H.2.2.2.1]

namespace RapidPair
variable (hp : RapidPair a b h p)
include hp

lemma coeff_bounds (hb : 0 < b) : 197/100*b^2 ≤ 2*p.1^2 ∧ p.1 ≤ 2*b := by
  have h := abs_le.mp hp.2.2.1
  have h₁ := (le_div_iff₀ (sq_pos_of_pos hb)).mp
    (show 197/100 ≤ 2*p.1^2/b^2 by linarith only [h.1])
  have h₂ := (div_le_iff₀ (sq_pos_of_pos hb)).mp
    (show 2*p.1^2/b^2 ≤ 203/100 by linarith only [h.2])
  exact ⟨h₁,by nlinarith [hp.1]⟩

lemma slope_bounds (hb : 0 < b) (y : ℝ) :
    97/100*b ≤ p.2 y ∧ p.2 y ≤ b*(1+3/100*logistic y) := by
  obtain ⟨hl,he⟩ := hp.2.2.2 y
  rw [he,mul_comm (97/100)]
  exact ⟨mul_le_mul_of_nonneg_left (Shooting.denominator (logistic_unit y) hl).1 hb.le,
    mul_le_mul_of_nonneg_left (add_le_add le_rfl
      ((mul_comm _ _).trans_le (mul_le_mul_of_nonneg_right
        ((le_abs_self _).trans hl) (logistic_pos y).le))) hb.le⟩

lemma slope_pos (y : ℝ) : 0 < p.2 y := by
  obtain ⟨_,hh⟩ := hp.2.1.1
  exact (hh y).1

lemma deviation (hb : 0 < b) (y : ℝ) : |p.2 y-b| ≤ b*logistic y*(3/100) := by
  obtain ⟨hl,he⟩ := hp.2.2.2 y
  rw [show p.2 y-b = b*logistic y*correction b p.2 y by linarith only [he],
    abs_mul,abs_of_pos (mul_pos hb (logistic_pos _))]
  exact mul_le_mul_of_nonneg_left hl (mul_pos hb (logistic_pos _)).le

lemma limit (hb : 0 < b) : Tendsto p.2 atTop (𝓝 b) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [Real.dist_eq]
  refine squeeze_zero (fun _ => abs_nonneg _) (hp.deviation hb) ?_
  simpa using (logistic_top.const_mul b).mul_const (3/100:ℝ)

variable (H : Perturbation a b h)
include H

lemma growth_lower {u : ℝ} (hu : u ∈ unitI) :
    a+192/100*b^2*u ≤ perturbed a p.1 h 0 u := by
  rw [perturbed]
  linarith only [mul_le_mul_of_nonneg_right (hp.coeff_bounds H.1).1 hu.1,
    (abs_le.mp (H.small hu)).1]

lemma dominates {u : ℝ} (hu : u ∈ unitI) : a ≤ perturbed a p.1 h 0 u := by
  have := hu.1
  exact le_trans (le_add_of_nonneg_right (by positivity)) (hp.growth_lower H hu)

lemma frozen : Frozen (perturbed a p.1 h) 0 := by
  refine frozen_const (f := fun u => a+2*p.1^2*u+h u) ?_ ?_ ?_ ?_
  · exact (contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id)).add H.2.2.1
  · intro u hu
    have := H.nonneg
    have := hu.1
    have := H.1
    exact lt_of_lt_of_le (by positivity) (hp.growth_lower H (Ioc_subset_Icc_self hu))
  · simpa [H.2.2.2.1] using H.nonneg
  intro _
  have hu : (0:ℝ) ∈ unitI := left_mem_Icc.mpr zero_le_one
  have hd := (((hasDerivAt_id' (0:ℝ)).const_mul (2*p.1^2)).const_add a).hasDerivWithinAt.add
    ((H.2.2.1.differentiableOn (by norm_num) _ hu).hasDerivWithinAt)
  change 0 < derivWithin ((fun x => a + 2 * p.1 ^ 2 * x) + h) unitI 0
  rw [hd.derivWithin (uniqueDiffOn_Icc zero_lt_one _ hu),H.2.2.2.2.1]
  have := hp.1
  positivity

end RapidPair

end FrontSelection
