module

public import Solutions.Support.Travel

/-! # The compact sine profile and both one-sided derivatives -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {v R z a m : ℝ}

def sineCore (v R z : ℝ) := Real.exp (-v*z/2) * Real.sin (Real.pi*z/R)
def sineProfile (v R z : ℝ) := if z ∈ Ioo 0 R then sineCore v R z else 0

lemma sineCore_smooth (v R : ℝ) : ContDiff ℝ 2 (sineCore v R) := by unfold sineCore; fun_prop

lemma sineCore_deriv (v R z : ℝ) : HasDerivAt (sineCore v R)
    (Real.exp (-v*z/2) * ((Real.pi/R)*Real.cos (Real.pi*z/R) - v/2*Real.sin (Real.pi*z/R))) z := by
  have hi := hasDerivAt_id' z
  convert! (((hi.const_mul (-v)).div_const 2).exp.mul
    ((hi.const_mul Real.pi).div_const R).sin) using 1
  ring

lemma sineCore_ode (v R z : ℝ) :
    deriv (deriv (sineCore v R)) z + v*deriv (sineCore v R) z =
      -(v^2/4+Real.pi^2/R^2)*sineCore v R z := by
  have h := show deriv (sineCore v R) = _ from funext fun y => (sineCore_deriv v R y).deriv
  rw [h]
  have hi := hasDerivAt_id' z
  have hs := (hi.const_mul Real.pi).div_const R
  erw [((((hi.const_mul (-v)).div_const 2).exp).mul
    ((hs.cos.const_mul (Real.pi/R)).sub (hs.sin.const_mul (v/2)))).deriv]
  simp only [sineCore,Pi.sub_apply]
  ring

lemma sineCore_zero (v R : ℝ) : sineCore v R 0 = 0 := by simp [sineCore]

lemma sineCore_end (v : ℝ) (hR : 0 < R) : sineCore v R R = 0 := by
  simp [sineCore,mul_div_cancel_right₀ _ hR.ne']

lemma sine_cont (v : ℝ) (hR : 0 < R) : Continuous (sineProfile v R) := by
  refine Continuous.if ?_ (sineCore_smooth _ _).continuous continuous_const
  intro z hz
  change z ∈ frontier (Ioo 0 R) at hz
  rw [frontier_Ioo hR,mem_insert_iff,mem_singleton_iff] at hz
  rcases hz with rfl|rfl
  · exact sineCore_zero _ _
  exact sineCore_end _ hR

lemma sine_pos (v : ℝ) (hz : z ∈ Ioo 0 R) : 0 < sineProfile v R z := by
  have hr := hz.1.trans hz.2
  rw [sineProfile,ite_eq_left hz,sineCore]
  exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi
    (div_pos (mul_pos Real.pi_pos hz.1) hr)
    ((div_lt_iff₀ hr).mpr (mul_lt_mul_of_pos_left hz.2 Real.pi_pos)))

lemma sine_unit (hv : 0 ≤ v) (R z : ℝ) : sineProfile v R z ∈ unitI := by
  by_cases hz : z ∈ Ioo 0 R
  · refine ⟨(sine_pos v hz).le,?_⟩
    rw [sineProfile,ite_eq_left hz,sineCore]
    exact (mul_le_of_le_one_right (Real.exp_pos _).le (Real.sin_le_one _)).trans
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hv) hz.1.le) zero_le_two))
  rw [sineProfile,ite_eq_right hz]
  exact left_mem_Icc.mpr zero_le_one

lemma sine_mem (h : 0 < sineProfile v R z) : z ∈ Ioo 0 R := by
  by_contra h'
  simp [sineProfile,h'] at h

lemma sine_jets (v : ℝ) (hz : z ∈ Ioo 0 R) :
    ContDiffAt ℝ 2 (sineProfile v R) z ∧
    deriv (deriv (sineProfile v R)) z + v*deriv (sineProfile v R) z =
      -(v^2/4+Real.pi^2/R^2)*sineProfile v R z := by
  have he : sineProfile v R =ᶠ[𝓝 z] sineCore v R :=
    (eventually_mem_set.mpr (Ioo_mem_nhds hz.1 hz.2)).mono fun _ h => ite_eq_left h
  refine ⟨(sineCore_smooth _ _).contDiffAt.congr_of_eventuallyEq he,?_⟩
  rw [he.deriv.deriv_eq,he.deriv_eq,he.eq_of_nhds,sineCore_ode]

lemma sine_edges (v a : ℝ) (hR : 0 < R) (hm : 0 < m) :
    (∃ j > (0:ℝ), HasDerivWithinAt (fun x => m*sineProfile v R (x-a)) j (Ioi a) a) ∧
    (∃ j < (0:ℝ), HasDerivWithinAt (fun x => m*sineProfile v R (x-a)) j
      (Iio (a+R)) (a+R)) := by
  have hd (x : ℝ) := ((sineCore_deriv v R (x-a)).comp x
    ((hasDerivAt_id' x).sub_const a)).const_mul m
  have hab : a < a+R := lt_add_of_pos_right _ hR
  have he (x : ℝ) (hx : x ∈ Ioo a (a+R)) :
      m*sineProfile v R (x-a) = m*sineCore v R (x-a) := by
    rw [sineProfile,ite_eq_left (show x-a ∈ Ioo 0 R from ⟨sub_pos.mpr hx.1,by linarith [hx.2]⟩)]
  constructor
  · refine ⟨_,?_,(hd a).hasDerivWithinAt.congr_of_eventuallyEq
      ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hab)).mono he) ?_⟩
    · simp only [sub_self,mul_zero,zero_div,Real.exp_zero,Real.cos_zero,Real.sin_zero,
        sub_zero,mul_one,one_mul]
      positivity
    simp [sineProfile,sineCore_zero]
  refine ⟨_,?_,(hd (a+R)).hasDerivWithinAt.congr_of_eventuallyEq
    ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hab)).mono he) ?_⟩
  · simp only [add_sub_cancel_left,mul_div_cancel_right₀ _ hR.ne',Real.cos_pi,
      Real.sin_pi,mul_zero,sub_zero,mul_one,mul_neg_one]
    exact mul_neg_of_pos_of_neg hm (mul_neg_of_pos_of_neg (Real.exp_pos _)
      (neg_neg_of_pos (div_pos Real.pi_pos hR)))
  simp [sineProfile,sineCore_end _ hR]

end FrontSelection
