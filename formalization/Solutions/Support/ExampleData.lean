module

public import Solutions.Support.SmoothShooting
public import Solutions.Support.RapidBranch
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # The three prescribed exponent paths and their common perturbation -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

namespace Three

def indices : Set ℝ := {(4:ℝ)/5,1/4,0}

variable {κ s u : ℝ}

lemma amplitude (hu : u ∈ unitI) : |Real.cos u - u*Real.sin u| ≤ 1 := by
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi hu.1
    (hu.2.trans (by linarith [Real.two_le_pi]))
  have hc := Real.cos_nonneg_of_mem_Icc (x := u)
    ⟨(neg_nonpos.mpr Real.pi_div_two_pos.le).trans hu.1,hu.2.trans Real.one_le_pi_div_two⟩
  have h := (mul_le_of_le_one_right hu.1 (Real.sin_le_one u)).trans hu.2
  rw [abs_le]
  constructor <;> linarith only [h,hc,mul_nonneg hu.1 hs,Real.cos_le_one u]

lemma perturb_smooth (s : ℝ) : ContDiffOn ℝ 2 (exampleH s) unitI := by
  unfold exampleH
  fun_prop

lemma quotient (s : ℝ) : quotientH (exampleH s) = fun u => 3/200*(1+s)*u*Real.cos u := by
  ext u
  rw [quotientH,exampleH]
  split
  next he => simp [he]
  next hn => field_simp

lemma quotient_deriv (s u : ℝ) :
    HasDerivAt (quotientH (exampleH s)) (3/200*(1+s)*(Real.cos u-u*Real.sin u)) u := by
  rw [quotient]
  convert! ((hasDerivAt_id' u).const_mul (3/200*(1+s))).mul (Real.hasDerivAt_cos u) using 1
  ring

lemma flat (s : ℝ) : derivWithin (exampleH s) unitI 0 = 0 := by
  have hd : HasDerivAt (exampleH s) 0 0 := by
    convert! (((hasDerivAt_id' (0:ℝ)).pow 2).const_mul
      (3/200*(1+s))).mul (Real.hasDerivAt_cos 0) using 1
    simp
  exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one 0
    (left_mem_Icc.mpr zero_le_one))

lemma bounds (hκ : κ ∈ indices) (hs : s ∈ unitI) :
    0 < 13/20+κ*(s-2/5) ∧ exampleGrowth s < 2*(13/20+κ*(s-2/5)) ∧
      3/200*(1+s) ≤ (13/20+κ*(s-2/5))/20 := by
  simp only [indices,mem_insert_iff,mem_singleton_iff] at hκ
  unfold exampleGrowth
  rcases hκ with rfl|rfl|rfl <;> constructor <;> try constructor
  all_goals linarith only [hs.1,hs.2]

lemma exponent_sq (hκ : κ ∈ indices) (hs : s ∈ unitI) :
    exampleExponent κ s ^ 2 = 13/20+κ*(s-2/5) :=
  Real.sq_sqrt (bounds hκ hs).1.le

lemma exponent_smooth (hκ : κ ∈ indices) (hs : s ∈ unitI) :
    ContDiffAt ℝ ∞ (exampleExponent κ) s := by
  unfold exampleExponent
  apply ContDiffAt.sqrt (f := fun t => 13/20+κ*(t-2/5)) _ (bounds hκ hs).1.ne'
  fun_prop

lemma perturbation (hκ : κ ∈ indices) (hs : s ∈ unitI) :
    Perturbation (exampleGrowth s) (exampleExponent κ s) (exampleH s) := by
  obtain ⟨hb,ha,hc⟩ := bounds hκ hs
  have hs' := hs.1
  have hp : 0 < exampleExponent κ s := Real.sqrt_pos.mpr hb
  refine ⟨hp,⟨div_nonneg (by unfold exampleGrowth; positivity) (sq_nonneg _),?_⟩,
    perturb_smooth s,by simp [exampleH],flat s,?_⟩
  · rwa [div_lt_iff₀ (sq_pos_of_pos hp),exponent_sq hκ hs]
  intro u hu
  refine ⟨_,(quotient_deriv s u).hasDerivWithinAt,?_⟩
  have hn : 0 ≤ 3/200*(1+s) := by positivity
  rw [abs_mul,abs_of_nonneg hn,exponent_sq hκ hs]
  exact (mul_le_of_le_one_right hn (amplitude hu)).trans hc

end Three

end FrontSelection
