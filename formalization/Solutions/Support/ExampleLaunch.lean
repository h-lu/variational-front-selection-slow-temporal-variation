module

public import Solutions.Support.ExampleMedium
public import Solutions.Support.EarlyPath
public import Solutions.Support.InteriorLaunch
public import Solutions.Support.RecordReturn
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Exact affine launch tests and the early departure -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

namespace Three

variable {κ r s : ℝ} {B : Scalar}

lemma first : (4:ℝ)/5 ∈ indices := by simp [indices]
lemma second : (1:ℝ)/4 ∈ indices := by simp [indices]
lemma third : (0:ℝ) ∈ indices := by simp [indices]

lemma primitive_eq (s : ℝ) : primitive exampleGrowth s = s/4+s^2/2 := by
  unfold primitive exampleGrowth
  rw [intervalIntegral.integral_add (f := fun _ => (1:ℝ)/4) (g := fun x => x) intervalIntegrable_const
    (continuous_id.intervalIntegrable _ _)]
  simp
  ring

lemma average_eq (r s : ℝ) : average exampleGrowth r s = 1/4+(r+s)/2 := by
  by_cases he : r = s
  · rw [he,average_diag,exampleGrowth]; ring
  rw [average,ite_eq_right he,primitive_eq,primitive_eq,div_eq_iff (sub_ne_zero.mpr (Ne.symm he))]
  ring

lemma launch_eq (B : Scalar) (hκ : κ ∈ indices) (hr : r ∈ unitI) (s : ℝ) :
    testG (growth (exampleG B)) (exampleExponent κ) r s =
      (κ-1/2)*r+(2/5-κ*(2/5)-s/2) := by
  rw [growth_eq,testG,exponent_sq hκ hr,average_eq]
  ring

lemma launch_deriv (B : Scalar) (hκ : κ ∈ indices) (hr : r ∈ Ioo (0:ℝ) 1) (s : ℝ) :
    HasDerivAt (fun z => testG (growth (exampleG B)) (exampleExponent κ) z s) (κ-1/2) r := by
  have hd := ((hasDerivAt_id' r).const_mul (κ-1/2)).add_const (2/5-κ*(2/5)-s/2)
  rw [mul_one] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds hr.1 hr.2] with z hz
  exact launch_eq B hκ hz s

lemma negative (B : Scalar) (hκ : κ ∈ indices) (h : κ < 1/2) :
    LaunchSign 1 (2/5) (growth (exampleG B)) (exampleExponent κ) false := by
  intro s hs r hr
  exact ⟨_,launch_deriv B hκ ⟨hr.1,(lt_min_iff.mp hr.2).1.trans_le hs.2⟩ s,sub_neg.mpr h⟩

lemma arrival_change (B : Scalar) :
    SignChange (testR (growth (exampleG B)) (exampleExponent (4/5))) 0 (2/5) := by
  let F := fun s : ℝ => 3/5*s^2+27/200*s-1/50
  have heq (s : ℝ) (hs : s ∈ Icc (0:ℝ) (2/5)) :
      testR (growth (exampleG B)) (exampleExponent (4/5)) s = F s := by
    rw [growth_eq,testR,exponent_sq first ⟨hs.1,hs.2.trans (by norm_num)⟩,average_eq,exampleGrowth]
    unfold F
    ring
  have hm : StrictMonoOn F (Icc 0 (2/5)) := by
    intro x hx y _ hxy
    unfold F
    nlinarith only [hxy,pow_le_pow_left₀ hx.1 hxy.le 2]
  have hc : Continuous F := by unfold F; fun_prop
  have hl : F 0 < 0 := by norm_num [F]
  have hu : 0 < F (2/5) := by norm_num [F]
  obtain ⟨d,hd,he⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 2/5) hc.continuousOn
    (show 0 ∈ Icc _ _ from ⟨hl.le,hu.le⟩)
  have hd' : d ∈ Ioo (0:ℝ) (2/5) :=
    ⟨hd.1.lt_of_ne (fun h => hl.ne (h.symm ▸ he)),hd.2.lt_of_ne (fun h => hu.ne' (h ▸ he))⟩
  refine ⟨d,hd',(heq _ hd).trans he,fun s hs => ?_,fun s hs => ?_⟩
  · have hs' : s ∈ Icc (0:ℝ) (2/5) := ⟨hs.1.le,hs.2.le.trans hd.2⟩
    rw [heq _ hs']
    exact (hm hs' hd hs.2).trans_eq he
  have hs' : s ∈ Icc (0:ℝ) (2/5) := ⟨hd.1.trans hs.1.le,hs.2.le⟩
  rw [heq _ hs']
  exact he.symm.trans_lt (hm hd hs' hs.1)

lemma early (hB : ExampleCoefficient (4/5) B) :
    Early 1 (2/5) exampleGrowth (exampleExponent (4/5)) (stepPath (exampleG B)) := by
  rw [← growth_eq B]
  apply (ramp first hB).positive_test _ (arrival_change B)
  intro s hs r hr
  exact ⟨_,launch_deriv B first ⟨hr.1,(lt_min_iff.mp hr.2).1.trans_le hs.2⟩ s,by norm_num⟩

end Three

end FrontSelection
