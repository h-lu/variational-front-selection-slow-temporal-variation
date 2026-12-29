module

public import Solutions.Support.FoldedWeight

/-! # Uniform first and second derivative bounds for the strip cutoff -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {χ φ : Scalar} {one : Bool} {N x y C L : ℝ}

lemma locally_const_derivs {f : Scalar} {c : ℝ} (he : f =ᶠ[𝓝 x] fun _ => c) :
    deriv f x = 0 ∧ deriv (deriv f) x = 0 := by
  simp [he.deriv_eq,he.deriv.deriv_eq]

namespace Cutoff

variable (hc : Cutoff χ)
include hc

lemma c2 : ContDiff ℝ 2 χ := hc.1.of_le (by simp)

lemma strip_unit (one : Bool) (N x : ℝ) : stripCutoff χ one N x ∈ Icc (0:ℝ) 1 := by
  cases one
  · have h₁ := hc.unit (x+N)
    have h₂ := hc.unit (N-x)
    exact ⟨mul_nonneg h₁.1 h₂.1,(mul_le_of_le_one_right h₁.1 h₂.2).trans h₁.2⟩
  exact hc.unit _

lemma strip_smooth (one : Bool) (N : ℝ) : ContDiff ℝ 2 (stripCutoff χ one N) := by
  have h := hc.c2
  have h₁ := h.comp (contDiff_id.add (contDiff_const (c := N)))
  have h₂ := h.comp ((contDiff_const (c := N)).sub contDiff_id)
  cases one
  · exact h₁.mul h₂
  exact h₁

lemma strip_left (one : Bool) (hx : x+N ≤ 1/4) : stripCutoff χ one N x = 0 := by
  cases one <;> simp [stripCutoff,hc.2.2.1 _ hx]

lemma strip_right (hx : N-x ≤ 1/4) : stripCutoff χ false N x = 0 := by
  simp [stripCutoff,hc.2.2.1 _ hx]

lemma strip_one (one : Bool) (hx : 1 ≤ x+N) (hr : one = false → 1 ≤ N-x) :
    stripCutoff χ one N x = 1 := by
  cases one
  · simp [stripCutoff,hc.2.2.2 _ hx,hc.2.2.2 _ (hr rfl)]
  simp [stripCutoff,hc.2.2.2 _ hx]

lemma strip_mid (one : Bool) (hx : 1 < x+N) (hr : one = false → 1 < N-x) :
    deriv (stripCutoff χ one N) x = 0 ∧ deriv (deriv (stripCutoff χ one N)) x = 0 := by
  have he : ∀ᶠ z in 𝓝 x, 1 ≤ z+N :=
    ((continuousAt_id.add_const N).eventually (lt_mem_nhds hx)).mono fun _ h => le_of_lt h
  apply locally_const_derivs (c := 1)
  cases one
  · filter_upwards [he,(continuousAt_id.const_sub N).eventually (lt_mem_nhds (hr rfl))]
      with z hz hz' using hc.strip_one _ hz (fun _ => le_of_lt hz')
  filter_upwards [he] with z hz using hc.strip_one _ hz (by simp)

lemma bounds : ∃ C > (0:ℝ), ∀ x, |deriv χ x| ≤ C ∧ |deriv (deriv χ) x| ≤ C := by
  have h := hc.c2
  have hj := (h.continuous_deriv (by decide)).abs.add
    ((h.deriv' (n := 1)).continuous_deriv le_rfl).abs
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hj.continuousOn (s := Icc (1/4) 1))
  refine ⟨|M|+1,by positivity,fun x => ?_⟩
  have he (c : ℝ) (hx : χ =ᶠ[𝓝 x] fun _ => c) : |deriv χ x| ≤ |M|+1 ∧
      |deriv (deriv χ) x| ≤ |M|+1 := by
    obtain ⟨ha,hb⟩ := locally_const_derivs hx
    rw [ha,hb,abs_zero]
    constructor <;> positivity
  rcases lt_or_ge x (1/4) with hx|hx
  · exact he 0 ((eventually_lt_nhds hx).mono fun _ hz => hc.2.2.1 _ hz.le)
  rcases le_or_gt x 1 with hy|hy
  · have h₁ := hM x ⟨hx,hy⟩
    rw [Real.norm_eq_abs,Pi.add_apply] at h₁
    have h₂ := (le_abs_self _).trans (h₁.trans (le_abs_self M))
    exact ⟨by linarith [abs_nonneg (deriv (deriv χ) x)],by linarith [abs_nonneg (deriv χ x)]⟩
  exact he 1 ((eventually_gt_nhds hy).mono fun _ hz => hc.2.2.2 _ hz.le)


lemma strip_bounds : ∃ L > (0:ℝ), ∀ one N y, |deriv (stripCutoff χ one N) y| ≤ L ∧
    |deriv (deriv (stripCutoff χ one N)) y| ≤ L := by
  obtain ⟨C,hC,hj⟩ := hc.bounds
  refine ⟨C+2*C*C+C,by positivity,fun one N y => ?_⟩
  let f := fun x => χ (x+N)
  let g := fun x => χ (N-x)
  have h₁ : ContDiffAt ℝ 2 (fun x => x+N) y := by fun_prop
  have h₂ : ContDiffAt ℝ 2 (fun x => N-x) y := by fun_prop
  have hf : ContDiffAt ℝ 2 f y := hc.c2.contDiffAt.comp y h₁
  have hg : ContDiffAt ℝ 2 g y := hc.c2.contDiffAt.comp y h₂
  have h₃ : |deriv f y| ≤ C := by
    have h := ((has_first hc.c2.contDiffAt).comp y ((hasDerivAt_id' y).add_const N)).deriv
    change deriv f y = _ at h
    rw [h,mul_one]
    exact (hj _).1
  have h₄ : |deriv g y| ≤ C := by
    have h := ((has_first hc.c2.contDiffAt).comp y ((hasDerivAt_id' y).const_sub N)).deriv
    change deriv g y = _ at h
    rw [h,mul_neg_one,abs_neg]
    exact (hj _).1
  have h₅ : |deriv (deriv f) y| ≤ C := by
    unfold f
    rw [second_comp hc.c2 h₁]
    simpa using (hj (y+N)).2
  have h₆ : |deriv (deriv g) y| ≤ C := by
    unfold g
    rw [second_comp hc.c2 h₂]
    simpa using (hj (N-y)).2
  have hf' : |f y| ≤ 1 := by rw [abs_of_nonneg (hc.unit _).1]; exact (hc.unit _).2
  have hg' : |g y| ≤ 1 := by rw [abs_of_nonneg (hc.unit _).1]; exact (hc.unit _).2
  cases one
  · change |deriv (fun z => f z*g z) y| ≤ _ ∧ |deriv (deriv (fun z => f z*g z)) y| ≤ _
    rw [((has_first hf).fun_mul (has_first hg)).deriv,second_mul hf hg]
    constructor
    · refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul]
      linarith only [mul_le_mul h₃ hg' (abs_nonneg _) hC.le,
        mul_le_mul hf' h₄ (abs_nonneg _) zero_le_one,mul_pos hC hC]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_pos (zero_lt_two (α := ℝ))]
    exact add_le_add (add_le_add ((mul_le_mul h₅ hg' (abs_nonneg _) hC.le).trans_eq (mul_one _))
      (mul_le_mul (mul_le_mul_of_nonneg_left h₃ zero_le_two) h₄ (abs_nonneg _) (by positivity)))
      ((mul_le_mul hf' h₆ (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hh : C ≤ C+2*C*C+C := by nlinarith
  exact ⟨h₃.trans hh,h₅.trans hh⟩

end Cutoff

end FrontSelection
