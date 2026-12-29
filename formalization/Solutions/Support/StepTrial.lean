module

public import Solutions.Support.SlopeIdentities
public import Solutions.Support.StepHeat
public import Solutions.Support.MaximumPrinciple

/-! # A positive comparison function in amplitude space -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

def slopeTrial (L z : ℝ) := z*(1-z)*Real.exp (-L*z)

lemma slopeTrial_smooth (L : ℝ) : ContDiff ℝ 2 (slopeTrial L) := by
  unfold slopeTrial
  fun_prop

variable {S L m s z δ K : ℝ} {g : Medium} {F : Scalar}

lemma bound_amplitude (hc : ContinuousOn F unitI) : ∃ C > (0:ℝ), ∀ z ∈ unitI, |F z| ≤ C := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨|C|+1,by positivity,fun z hz => ?_⟩
  rw [← Real.norm_eq_abs]
  exact (hC _ hz).trans ((le_abs_self C).trans (le_add_of_nonneg_right one_pos.le))

lemma Admissible.trial_deriv (hg : Admissible S g) (hs : s ∈ Icc 0 S)
    (hz : z ∈ Ioo (0:ℝ) 1) (L δ : ℝ) :
    deriv (fun y => reaction g s y / (δ*slopeTrial L y)) z =
      (derivWithin (g s) unitI z + L*g s z)*Real.exp (L*z)/δ := by
  have he : (fun y => reaction g s y / (δ*slopeTrial L y)) =ᶠ[𝓝 z]
      (fun y => g s y * Real.exp (L*y)/δ) := by
    filter_upwards [Ioo_mem_nhds hz.1 hz.2] with y hy
    have hp := hy.1
    have hq := sub_pos.mpr hy.2
    simp only [reaction,slopeTrial,neg_mul,Real.exp_neg]
    rcases eq_or_ne δ 0 with h|h
    · simp [h]
    field_simp
  have hd := (hg.amp_deriv hs (Ioo_subset_Icc_self hz)).hasDerivAt (Icc_mem_nhds hz.1 hz.2)
  refine he.deriv_eq.trans ?_
  convert! ((hd.mul ((hasDerivAt_id' z).const_mul L).exp).div_const δ).deriv using 1
  ring

structure StepTrial (S K : ℝ) (g : Medium) (F : Scalar) (m : ℝ) : Prop where
  smooth : ContDiff ℝ 2 F
  pos : 0 < m
  lower : ∀ z ∈ Ioo (0:ℝ) 1, m*(z*(1-z)) ≤ F z
  upper : ∀ z ∈ Ioo (0:ℝ) 1, F z*K ≤ z*(1-z)
  source : ∀ s ∈ Icc 0 S, ∀ z ∈ Ioo (0:ℝ) 1,
    0 ≤ deriv (fun y => reaction g s y/F y) z + deriv (deriv F) z

lemma StepTrial.positive (h : StepTrial S K g F m) (hz : z ∈ Ioo (0:ℝ) 1) : 0 < F z :=
  (mul_pos h.pos (mul_pos hz.1 (sub_pos.mpr hz.2))).trans_le (h.lower _ hz)

lemma Admissible.step_trial (hg : Admissible S g) (hK : 0 < K) :
    ∃ F m, StepTrial S K g F m := by
  obtain ⟨L,hL,c,hc,hw⟩ := hg.slope_weight
  have h₁ := slopeTrial_smooth L
  have h₂ : Continuous (deriv (deriv (slopeTrial L))) :=
    (h₁.deriv' (n := 1)).continuous_deriv le_rfl
  obtain ⟨C,hC,hb⟩ := bound_amplitude h₂.continuousOn
  obtain ⟨δ,hδ,hδ'⟩ := exists_between (lt_min one_pos (lt_min
    (inv_pos.mpr hK) (div_pos hc hC)))
  have h₃ := (lt_min_iff.mp hδ').1
  obtain ⟨h₄,h₅⟩ := lt_min_iff.mp (lt_min_iff.mp hδ').2
  have hδK : δ*K ≤ 1 := by rw [← le_div_iff₀ hK,one_div]; exact h₄.le
  have hδC : δ*C ≤ c := (lt_div_iff₀ hC).mp h₅ |>.le
  refine ⟨fun z => δ*slopeTrial L z,δ*Real.exp (-L),contDiff_const.mul h₁,by positivity,?_,?_,?_⟩
  · intro z hz
    have he := Real.exp_le_exp.mpr
      (show -L ≤ -L*z by nlinarith [hz.2])
    unfold slopeTrial
    rw [mul_assoc,mul_comm (Real.exp (-L))]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he
      (mul_nonneg hz.1.le (sub_nonneg.mpr hz.2.le))) hδ.le
  · intro z hz
    have he := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hL.le) hz.1.le)
    have hp := mul_nonneg hz.1.le (sub_nonneg.mpr hz.2.le)
    unfold slopeTrial
    rw [show δ*(z*(1-z)*Real.exp (-L*z))*K = (δ*K)*(z*(1-z)*Real.exp (-L*z)) by ring]
    exact (mul_le_of_le_one_left (mul_nonneg hp (Real.exp_pos _).le) hδK).trans
      (mul_le_of_le_one_right hp he)
  intro s hs z hz
  rw [hg.trial_deriv hs hz,scale_second h₁.contDiffAt]
  have he : c ≤ (derivWithin (g s) unitI z + L*g s z)*Real.exp (L*z) :=
    (hw _ hs _ (Ioo_subset_Icc_self hz)).trans (le_mul_of_one_le_right
      (hc.le.trans (hw _ hs _ (Ioo_subset_Icc_self hz)))
      (Real.one_le_exp_iff.mpr (mul_nonneg hL.le hz.1.le)))
  have hl := (neg_le_abs _).trans (hb z (Ioo_subset_Icc_self hz))
  have hh := mul_le_mul_of_nonneg_left hl hδ.le
  linarith [he.trans (le_div_self (hc.le.trans he) hδ h₃.le)]

end FrontSelection
