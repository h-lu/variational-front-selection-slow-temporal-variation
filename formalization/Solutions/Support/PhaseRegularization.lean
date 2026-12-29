module

public import Solutions.Support.Barrier
public import Mathlib.Analysis.ODE.ExistUnique

/-! # Regularized phase equation for the squared spatial derivative -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {x y c ε δ t : ℝ} {F Z V : Scalar}

def rootCut (ε x : ℝ) := Real.sqrt (max x (ε^2))

lemma rootCut_ge (he : 0 ≤ ε) (x : ℝ) : ε ≤ rootCut ε x :=
  (Real.sqrt_sq he).symm.trans_le (Real.sqrt_le_sqrt (le_max_right _ _))

lemma rootCut_le (he : 0 ≤ ε) (x : ℝ) : rootCut ε x ≤ Real.sqrt x + ε := by
  unfold rootCut
  rcases le_total x (ε^2) with h|h
  · rw [max_eq_right h,Real.sqrt_sq he]
    exact le_add_of_nonneg_left (Real.sqrt_nonneg _)
  rw [max_eq_left h]
  exact le_add_of_nonneg_right he

lemma rootCut_lower (ε x : ℝ) : Real.sqrt x ≤ rootCut ε x :=
  Real.sqrt_le_sqrt (le_max_left _ _)

lemma rootCut_dist (he : 0 < ε) (x y : ℝ) :
    |rootCut ε x - rootCut ε y| ≤ |x-y|/ε := by
  have hs (x : ℝ) : (rootCut ε x)^2 = max x (ε^2) :=
    Real.sq_sqrt (le_max_of_le_right (sq_nonneg _))
  have hle := (rootCut_ge he.le x).trans
    (le_add_of_nonneg_right (he.le.trans (rootCut_ge he.le y)))
  rw [le_div_iff₀ he]
  apply (mul_le_mul_of_nonneg_left hle (abs_nonneg _)).trans
  rw [← abs_of_nonneg (he.le.trans hle),← abs_mul,mul_comm,← sq_sub_sq,hs,hs]
  exact abs_max_sub_max_le_abs _ _ _

@[simp] lemma rootCut_zero (x : ℝ) : rootCut 0 x = Real.sqrt x := by
  simpa using le_antisymm (rootCut_le le_rfl x) (by simpa using rootCut_lower 0 x)

structure PhaseEq (F : Scalar) (c ε : ℝ) (Z : Scalar) : Prop where
  zero : Z 0 = 0
  cont : ContinuousOn Z unitI
  ode : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt Z (F t - 2*c*rootCut ε (Z t)) t

lemma phase_cut_exists (hF : ContinuousOn F unitI) (hc : 0 ≤ c) (he : ε ∈ Ioc (0:ℝ) 1) :
    ∃ Z, PhaseEq F c ε Z := by
  obtain ⟨t,_,ht⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hF.abs
  let M := |F t| + 2*c + 1
  have hm : 1 ≤ M := by unfold M; linarith [abs_nonneg (F t)]
  have hm' : 0 ≤ M := zero_le_one.trans hm
  let L : ℝ≥0 := ⟨M^2,sq_nonneg _⟩
  let K : ℝ≥0 := ⟨2*c/ε,div_nonneg (by positivity) he.1.le⟩
  let f (u z : ℝ) := F u - 2*c*rootCut ε z
  let t₀ : unitI := ⟨0,left_mem_Icc.mpr zero_le_one⟩
  have h : IsPicardLindelof f t₀ 0 L 0 L K := by
    refine ⟨fun u _ => LipschitzOnWith.of_dist_le_mul ?_,fun z _ => hF.sub continuousOn_const,
      fun u hu z hz => ?_,by simp [t₀]⟩
    · intro z _ w _
      rw [Real.dist_eq,Real.dist_eq]
      unfold f
      rw [sub_sub_sub_cancel_left,abs_sub_comm (2*c*rootCut ε w),
        ← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*c)]
      change _ ≤ 2*c/ε*|z-w|
      rw [div_mul_eq_mul_div,mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (rootCut_dist he.1 z w) (by positivity)
    have hz' : |z| ≤ M^2 := by simpa [Metric.mem_closedBall,Real.norm_eq_abs,L] using! hz
    have hcut : rootCut ε z ≤ M := Real.sqrt_le_iff.mpr
      ⟨hm',max_le ((le_abs_self z).trans hz') (pow_le_pow_left₀ he.1.le (he.2.trans hm) 2)⟩
    rw [Real.norm_eq_abs]
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg (mul_nonneg (by positivity : 0 ≤ 2*c)
      (he.1.le.trans (rootCut_ge he.1.le z)))]
    change _ ≤ M^2
    have hu' : |F u| ≤ |F t| := ht hu
    have heq : M = |F t| + 2*c + 1 := rfl
    nlinarith only [hu',mul_le_mul_of_nonneg_left hcut (by positivity : 0 ≤ 2*c),
      mul_le_mul_of_nonneg_left hm (abs_nonneg (F t)),congrArg (· * M) heq,hm']
  obtain ⟨Z,hz,hd⟩ := h.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨Z,hz,fun _ hu => (hd _ hu).continuousWithinAt,fun _ hu =>
    (hd _ (Ioo_subset_Icc_self hu)).hasDerivAt (Icc_mem_nhds hu.1 hu.2)⟩

end FrontSelection
