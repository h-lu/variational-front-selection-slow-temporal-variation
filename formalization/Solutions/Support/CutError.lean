module

public import Solutions.Support.StripCut

/-! # Pointwise cutoff error in the adjoint inequality -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {γ κ A ρ Y H N B L t y r m : ℝ} {one plus : Bool} {χ φ Q : Scalar} {p : Field}

def testWeight (χ φ : Scalar) (one : Bool) (N x : ℝ) := stripCutoff χ one N x*φ x

lemma Cutoff.test_smooth (hc : Cutoff χ) (hφ : ContDiff ℝ 2 φ) (one : Bool) (N : ℝ) :
    ContDiff ℝ 2 (testWeight χ φ one N) := (hc.strip_smooth one N).mul hφ

lemma Cutoff.test_pos (hc : Cutoff χ) (hp : 0 < φ y) (one : Bool) (N : ℝ) :
    0 ≤ testWeight χ φ one N y := mul_nonneg (hc.strip_unit _ _ _).1 hp.le

lemma reference_pos (one : Bool) (γ y : ℝ) : 0 < referenceWeight one γ y := by
  cases one <;> exact Real.exp_pos _

lemma signedGap_bound (hp : p t y ∈ Icc m (B*Real.sqrt (1+|y|))) (hq : Q y ∈ Icc m B)
    (hm : 0 < m) (hy : y ∈ Icc (-N) N) (plus : Bool) :
    max (signedGap plus p Q t y) 0 ≤ 2*B*Real.sqrt (1+N) := by
  have hB := (hm.le.trans hq.1).trans hq.2
  have h₁ := hp.2.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (add_le_add le_rfl (abs_le.mpr hy))) hB)
  have h₂ := (abs_nonneg y).trans (abs_le.mpr hy)
  have h₃ : B ≤ B*Real.sqrt (1+N) :=
    le_mul_of_one_le_right hB (Real.one_le_sqrt.mpr (le_add_of_nonneg_right h₂))
  refine (max_le (le_abs_self _) (abs_nonneg _)).trans ?_
  rw [signedGap,abs_partSign,abs_le]
  constructor <;> linarith only [hp.1,hq.1,hq.2,hm,h₁,h₃,hB]

lemma end_reference (hg : 0 < γ) (one : Bool)
    (he : ¬ (1 < y+N ∧ (one = false → 1 < N-y))) :
    referenceWeight one γ y ≤ Real.exp γ * Real.exp (-γ*N) := by
  rw [← Real.exp_add]
  cases one
  · change Real.exp (-γ*|y|) ≤ _
    have hy : 1 < y+N → 1 < N-y → False := fun h h' => he ⟨h,fun _ => h'⟩
    have h₁ : N-1 ≤ |y| := by
      by_contra! h
      exact hy (by linarith [neg_le_abs y]) (by linarith [le_abs_self y])
    rw [Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left h₁ hg.le]
  change Real.exp (γ*y) ≤ _
  have hy : y+N ≤ 1 := le_of_not_gt (fun h => he ⟨h,by simp⟩)
  rw [Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hy hg.le]

def endError (χ φ : Scalar) (one : Bool) (N y r : ℝ) :=
  let c := stripCutoff χ one N
  deriv (deriv c) y*φ y + 2*deriv c y*deriv φ y - deriv c y*φ y*r

lemma adjoint_cut (hc : Cutoff χ) (hφ : ContDiff ℝ 2 φ) (one : Bool) (N y : ℝ) (R : Scalar) :
    SpaceKato.adjoint (testWeight χ φ one N) R y =
      stripCutoff χ one N y * SpaceKato.adjoint φ R y + endError χ φ one N y (R y) := by
  have h := (hc.strip_smooth one N).contDiffAt (x := y)
  unfold SpaceKato.adjoint testWeight endError
  rw [second_mul h hφ.contDiffAt,((has_first h).fun_mul (has_first hφ.contDiffAt)).deriv]
  ring

def endCoeff (L A H γ B : ℝ) := (L*A + 2*L*A + L*A*H)*Real.exp γ*(2*B)

namespace AdjointWeight

variable (w : AdjointWeight one H ρ Y γ κ A φ)
include w

lemma error_cap (hL : |deriv (stripCutoff χ one N) y| ≤ L ∧
    |deriv (deriv (stripCutoff χ one N)) y| ≤ L) (hr : |r| ≤ H) :
    endError χ φ one N y r ≤ (L*A + 2*L*A + L*A*H)*referenceWeight one γ y := by
  have hl := (abs_nonneg _).trans hL.1
  have hf : |φ y| ≤ A * referenceWeight one γ y := by rw [abs_of_pos (w.pos y)]; exact w.upper _
  have h := mul_le_mul hL.1 hf (abs_nonneg _) hl
  have h₁ := mul_le_mul hL.2 hf (abs_nonneg _) hl
  have h₂ := mul_le_mul (mul_le_mul_of_nonneg_left hL.1 zero_le_two) (w.slope y) (abs_nonneg _)
    (by positivity)
  have h₃ := mul_le_mul h hr (abs_nonneg _) (mul_nonneg hl ((abs_nonneg _).trans hf))
  unfold endError
  refine (le_abs_self _).trans ((abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_))
  simp only [abs_mul,abs_of_pos (zero_lt_two (α := ℝ))]
  linarith only [h₁,h₂,h₃]


lemma cutoff_estimate {R : Scalar} (hc : Cutoff χ) (hg : 0 < γ)
    (hL : |deriv (stripCutoff χ one N) y| ≤ L ∧
      |deriv (deriv (stripCutoff χ one N)) y| ≤ L)
    (hr : TailDrift one H ρ Y y (R y)) (hy : y ∈ Icc (-N) N)
    (hm : 0 < m) (hp : p t y ∈ Icc m (B*Real.sqrt (1+|y|))) (hq : Q y ∈ Icc m B)
    (plus : Bool) (s : ℝ) :
    let F := testWeight χ φ one N
    let e := SpaceKato.adjoint F R y * max (signedGap plus p Q t y) 0 + F y*|s| -
      (-(κ*m^2)*(F y*positivePart plus (reciprocal p Q) t y) + φ y*|s|)
    e ≤ endCoeff L A H γ B * Real.sqrt (1+N)*Real.exp (-γ*N) ∧
    (y ∈ Ioo (-N+1) (N-1) → e ≤ 0) := by
  intro F e
  have hB := hm.trans_le (hq.1.trans hq.2)
  have hl := (abs_nonneg _).trans hL.1
  have hH := (abs_nonneg _).trans hr.bound
  have ha := w.factor
  have hk := w.decay
  have h₁ : e ≤ endError χ φ one N y (R y) * max (signedGap plus p Q t y) 0 := by
    have h₂ := hc.strip_unit one N y
    have h₃ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (w.bound y (R y) hr) h₂.1)
      (le_max_right (signedGap plus p Q t y) 0)
    rw [signedGap_max (hm.trans_le hp.1) (hm.trans_le hq.1)] at h₃
    have h₄ : m^2 ≤ heightDiffusion p Q t y := by
      rw [sq]
      exact mul_le_mul hp.1 hq.1 hm.le (hm.trans_le hp.1).le
    have h₅ : 0 ≤ positivePart plus (reciprocal p Q) t y := le_max_right _ _
    have h₆ := mul_le_mul_of_nonneg_right h₄
      (mul_nonneg (mul_nonneg hk.le (hc.test_pos (w.pos y) one N)) h₅)
    have h₇ := mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (w.pos y).le h₂.2) (abs_nonneg s)
    unfold e F
    rw [adjoint_cut hc w.smooth,signedGap_max (hm.trans_le hp.1) (hm.trans_le hq.1)]
    unfold SpaceKato.adjoint
    unfold testWeight at *
    linarith only [h₃,h₆,h₇]
  have h₈ (he : 1 < y+N ∧ (one = false → 1 < N-y)) : e ≤ 0 := by
    obtain ⟨hf,hg⟩ := hc.strip_mid one he.1 he.2
    exact h₁.trans (by simp [endError,hf,hg])
  refine ⟨?_,fun h => h₈ ⟨by linarith only [h.1],fun _ => by linarith only [h.2]⟩⟩
  by_cases he : 1 < y+N ∧ (one = false → 1 < N-y)
  · exact (h₈ he).trans (by unfold endCoeff; positivity)
  have h₉ := (w.error_cap hL hr.bound).trans (mul_le_mul_of_nonneg_left
    (end_reference hg one he) (by positivity))
  refine h₁.trans ((mul_le_mul h₉ (signedGap_bound hp hq hm hy plus) (le_max_right _ _)
    (by positivity)).trans_eq ?_)
  unfold endCoeff
  ring

end AdjointWeight

end FrontSelection
