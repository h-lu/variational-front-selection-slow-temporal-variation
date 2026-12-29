module

public import Solutions.Support.TestingPoint

/-! # Uniform second derivatives on compact inverse height intervals -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {S T t x y m K A B M N R D : ℝ} {g : Medium} {u X : Field} {v : Scalar}

lemma Parabolic.space_third (p : Parabolic S T g v u)
    (hN : ∀ s ∈ Icc 0 S, ∀ z ∈ unitI, |reactionD g s z| ≤ N)
    (hR : ∀ s ∈ Icc 0 S, ∀ z ∈ unitI, |reactionDD g s z| ≤ R)
    (hA : ∀ t ∈ Icc 1 (S*T), ∀ x, |dx u t x| ≤ A)
    (hB : ∀ t ∈ Icc 2 (S*T), ∀ x, |dxx u t x| ≤ B)
    (ht : t ∈ Icc 3 (S*T)) (x : ℝ) :
    |dx (dxx u) t x| ≤ spaceBound (1/2) B (R*A*A+N*B) := by
  have ha : 2 ≤ t-1/2 := by linarith [ht.1]
  have hr : t ∈ Ioc (t-1/2) (S*T) := ⟨by linarith,ht.2⟩
  rw [← sub_sub_cancel t (1/2)]
  refine p.second.space_bound (by linarith only [ha]) hr
    (hB _ ⟨ha,hr.1.le.trans ht.2⟩) ?_ x
  intro s hs z
  have hs' : s ∈ Icc 2 (S*T) := ⟨ha.trans hs.1.le,hs.2.trans ht.2⟩
  have hs₀ : s ∈ Ioc 0 (S*T) := ⟨by linarith [hs'.1],hs'.2⟩
  have hn := hN _ (div_mem_window p.scale (Ioc_subset_Icc_self hs₀))
    _ (p.range s (Ioc_subset_Icc_self hs₀) z)
  have hh := hR _ (div_mem_window p.scale (Ioc_subset_Icc_self hs₀))
    _ (p.range s (Ioc_subset_Icc_self hs₀) z)
  have hx := hA _ ⟨by linarith [hs'.1],hs'.2⟩ z
  have h₁ := (abs_nonneg _).trans hh
  rw [dxx,(p.force_second hs₀ z).deriv]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_mul]
  exact add_le_add (mul_le_mul (mul_le_mul hh hx (abs_nonneg _) h₁) hx (abs_nonneg _)
    (mul_nonneg h₁ ((abs_nonneg _).trans hx)))
    (mul_le_mul hn (hB _ hs' z) (abs_nonneg _) ((abs_nonneg _).trans hn))

lemma Admissible.third_bound (hg : Admissible S g) :
    ∃ M > (0:ℝ), ∀ {T t : ℝ} {u : Field} {v : Scalar}, Parabolic S T g v u →
      t ∈ Icc 3 (S*T) → ∀ x, |dxx u t x| ≤ M ∧ |dx (dxx u) t x| ≤ M := by
  obtain ⟨C,_,hC⟩ := field_bound hg.react_cont
  obtain ⟨N,_,hN⟩ := field_bound hg.reactD_cont
  obtain ⟨R,_,hR⟩ := field_bound hg.reactDD_cont
  let A := spaceBound (1/2) 1 C
  let B := spaceBound (1/2) A (N*A)
  let E := spaceBound (1/2) B (R*A*A+N*B)
  refine ⟨|B|+|E|+1,by positivity,?_⟩
  intro T t u v p ht x
  obtain ⟨h₁,h₂⟩ := p.space_bounds hC hN
  exact ⟨(h₂ t ⟨by linarith [ht.1],ht.2⟩ x).trans
    ((le_abs_self B).trans (by linarith [abs_nonneg E])),
      (p.space_third hN hR h₁ h₂ ht x).trans
        ((le_abs_self E).trans (by linarith [abs_nonneg B]))⟩

lemma OpenBranch.slope_second {U : Set (ℝ × ℝ)} (h : OpenBranch S T g v u X U)
    (hu : (t,y) ∈ U) :
    let p := branchSlope u X t
    deriv (deriv p) y = 2*jac y*p y + skew y*deriv p y -
      (dx (dxx u) t (X t y)*(p y)⁻¹*(p y*jac y) -
        dxx u t (X t y)*(deriv p y*jac y + p y*(-skew y*jac y))) / (p y*jac y)^2 := by
  intro p
  have hp : DifferentiableAt ℝ p y := (h.smooth hu).differentiableAt (by decide)
  have hx := ((h.pde.second.diff (Ioo_subset_Ioc_self (h.time hu)) (X t y)).hasDerivAt).comp
    y (h.derivative hu)
  have hq := (hp.hasDerivAt.mul (jac_deriv y))
  have h₁ := ((skew_deriv y).mul hp.hasDerivAt).sub (hx.div hq (mul_pos (h.pos hu) (jac_pos y)).ne')
  apply HasDerivAt.deriv
  apply h₁.congr_of_eventuallyEq
  filter_upwards [h.section_mem hu] with z hz using h.slope_space hz


lemma Admissible.branch_second (hg : Admissible S g) (hK : 0 < K) (hm : 0 < m) (hB : 0 < B) :
    ∃ C > (0:ℝ), ∀ {T t y : ℝ} {v : Scalar} {u X : Field} {U : Set (ℝ × ℝ)},
      OpenBranch S T g v u X U → (t,y) ∈ U → 3 ≤ t → y ∈ Icc (-K) K →
      branchSlope u X t y ∈ Icc m B → |deriv (deriv (branchSlope u X t)) y| ≤ C := by
  obtain ⟨M,hM,h₁⟩ := hg.third_bound
  obtain ⟨D,hD,h₂⟩ := hg.branch_deriv hK hm
  obtain ⟨z,_,hj⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (neg_le_self hK.le)) jac_continuous.continuousOn
  have hz := jac_pos z
  refine ⟨2*B+D+(M*m⁻¹*B+M*(D+B))/(m*jac z)^2,by positivity,?_⟩
  intro T t y v u X U h hu ht hy hp
  obtain ⟨h₃,h₄⟩ := h₁ h.pde ⟨ht,(h.time hu).2.le⟩ (X t y)
  have h₅ := h₂ h hu (by linarith) hy hp.1
  have h₆ := h.pos hu
  have h₇ := jac_pos y
  have h₈ := (jac_small y).2
  have hf := skew_abs y
  have h₉ := mul_le_mul hp.1 (hj hy) hz.le h₆.le
  have hl := mul_le_mul hp.2 h₈ h₇.le hB.le
  rw [mul_one] at hl
  rw [h.slope_second hu]
  apply (abs_sub _ _).trans
  refine add_le_add ((abs_add_le _ _).trans ?_) ?_
  · rw [abs_mul,abs_mul,abs_mul,abs_of_pos h₆,abs_of_pos h₇,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact add_le_add
      (mul_le_mul ((mul_le_of_le_one_right zero_le_two h₈)) hp.2 h₆.le zero_le_two)
      ((mul_le_of_le_one_left (abs_nonneg _) hf).trans h₅)
  rw [abs_div,abs_of_pos (sq_pos_of_pos (mul_pos h₆ h₇))]
  refine div_le_div₀ (by positivity) ((abs_sub _ _).trans ?_)
    (sq_pos_of_pos (mul_pos hm hz)) (pow_le_pow_left₀ (mul_pos hm hz).le h₉ 2)
  rw [abs_mul,abs_mul,abs_inv,abs_of_pos h₆,abs_of_pos (mul_pos h₆ h₇),abs_mul]
  refine add_le_add (mul_le_mul (mul_le_mul h₄ (inv_anti₀ hm hp.1) (by positivity) hM.le)
    hl (by positivity) (by positivity))
    (mul_le_mul h₃ ((abs_add_le _ _).trans ?_) (abs_nonneg _) hM.le)
  rw [abs_mul,abs_mul,abs_mul,abs_neg,abs_of_pos h₇,abs_of_pos h₆]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) h₈).trans h₅)
    ((mul_le_of_le_one_right h₆.le ((mul_le_of_le_one_right (abs_nonneg _) h₈).trans hf)).trans hp.2)

end FrontSelection
