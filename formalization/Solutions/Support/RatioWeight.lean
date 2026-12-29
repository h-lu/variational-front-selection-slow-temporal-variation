module

public import Solutions.Support.StepTrial

/-! # A comparison weight for the normalized derivative near zero -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

structure RatioWeight (S : ℝ) (g : Medium) (F : Scalar) (k d m : ℝ) : Prop where
  smooth : ContDiff ℝ 2 F
  rate : 0 < k
  coeff : 0 < d
  height : 0 < m
  lower : ∀ z ∈ Ioo (0:ℝ) 1, d*(z*(1-z)) ≤ F z
  upper : ∀ z ∈ Ioo (0:ℝ) 1, F z ≤ z
  drift : ∀ z ∈ Ioo (0:ℝ) 1, ∀ r ∈ Icc 0 m, 2*deriv F z*r ≤ k
  source : ∀ s ∈ Icc 0 S, ∀ z ∈ Ioo (0:ℝ) 1, ∀ r ∈ Icc 0 m,
    0 ≤ deriv (fun y => reaction g s y/F y) z + deriv (deriv F) z*r^2

variable {S k d m M z : ℝ} {g : Medium} {F : Scalar}

lemma RatioWeight.pos (w : RatioWeight S g F k d m) (hz : z ∈ Ioo (0:ℝ) 1) : 0 < F z :=
  (mul_pos w.coeff (mul_pos hz.1 (sub_pos.mpr hz.2))).trans_le (w.lower _ hz)

lemma Admissible.ratio_weight (hg : Admissible S g) (hk : 0 < k) (hM : 0 < M) :
    ∃ F d m, RatioWeight S g F k d m ∧ m ≤ M := by
  obtain ⟨L,hL,c,hc,hw⟩ := hg.slope_weight
  have hs := slopeTrial_smooth L
  have h₂ : Continuous (deriv (deriv (slopeTrial L))) :=
    (hs.deriv' (n := 1)).continuous_deriv le_rfl
  obtain ⟨C,hC,hb⟩ := bound_amplitude (hs.continuous_deriv (by decide)).continuousOn
  obtain ⟨D,hD,ha⟩ := bound_amplitude h₂.continuousOn
  obtain ⟨m,hm,hm'⟩ := exists_between (lt_min hM (lt_min (div_pos hk (by positivity : 0 < 2*C))
    (lt_min one_pos (div_pos hc hD))))
  obtain ⟨h₀,h₁⟩ := lt_min_iff.mp hm'
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp h₁
  obtain ⟨h₅,h₆⟩ := lt_min_iff.mp h₄
  refine ⟨_,_,m,⟨hs,hk,Real.exp_pos (-L),hm,?_,?_,?_,?_⟩,h₀.le⟩
  · intro z hz
    rw [slopeTrial,mul_comm (Real.exp _)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hz.2]))
      (mul_nonneg hz.1.le (sub_nonneg.mpr hz.2.le))
  · intro z hz
    have he := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hL.le) hz.1.le)
    exact (mul_le_of_le_one_right (mul_nonneg hz.1.le (sub_nonneg.mpr hz.2.le)) he).trans
      (mul_le_of_le_one_right hz.1.le (sub_le_self _ hz.1.le))
  · intro z hz r hr
    have h₇ := (le_abs_self _).trans (hb _ (Ioo_subset_Icc_self hz))
    exact (mul_le_mul (mul_le_mul_of_nonneg_left h₇ (by norm_num : (0:ℝ) ≤ 2))
      hr.2 hr.1 (by positivity)).trans ((lt_div_iff₀' (by positivity : 0 < 2*C)).mp h₃).le
  intro s h z hz r hr
  have he := hg.trial_deriv h hz L 1
  simp only [one_mul,div_one] at he
  rw [he]
  have h₇ := hw _ h _ (Ioo_subset_Icc_self hz)
  have h₈ := h₇.trans (le_mul_of_one_le_right (hc.le.trans h₇)
    (Real.one_le_exp_iff.mpr (mul_nonneg hL.le hz.1.le)))
  have h₉ : r^2 ≤ m := by
    rw [sq]
    exact (mul_le_of_le_one_right hr.1 (hr.2.trans h₅.le)).trans hr.2
  have h₁₀ := mul_le_mul ((neg_le_abs _).trans (ha z (Ioo_subset_Icc_self hz))) h₉
    (sq_nonneg _) hD.le
  linarith only [h₈,h₁₀,(lt_div_iff₀' hD).mp h₆]

end FrontSelection
