module

public import Solutions.Support.ExampleData

/-! # Smooth paths of amplitude jets on the closed unit interval -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

namespace Represents

variable {J K : JetSpace} {f g : Scalar}

lemma scale (c : ℝ) (hf : Represents J f) : Represents (c • J) (fun u => c*f u) := by
  intro j u
  rw [jet,iteratedDerivWithin_const_mul_field]
  exact congrArg (c * ·) (hf j u)

lemma plus (hf : Represents J f) (hg : Represents K g)
    (hc : ContDiffOn ℝ 2 f unitI) (hd : ContDiffOn ℝ 2 g unitI) :
    Represents (J+K) (fun u => f u+g u) := by
  intro j u
  have hj : (j.val : WithTop ℕ∞) ≤ 2 := by exact_mod_cast (show j.val ≤ 2 by omega)
  change J j u+K j u = iteratedDerivWithin j.val (f+g) (Icc 0 1) u.val
  rw [hf j u,hg j u,iteratedDerivWithin_add u.property (uniqueDiffOn_Icc zero_lt_one)
    ((hc _ u.property).of_le hj) ((hd _ u.property).of_le hj)]
  rfl

lemma unique (hf : Represents J f) (hg : Represents K f) : J = K := by
  ext j u
  exact (hf j u).trans (hg j u).symm

end Represents

namespace Three

lemma h_jets : ∃ J : ℝ → JetSpace, ContDiff ℝ ∞ J ∧ ∀ s, Represents (J s) (exampleH s) := by
  obtain ⟨K,hK⟩ := Shooting.represent (perturb_smooth 0)
  refine ⟨fun s => (1+s) • K,by fun_prop,fun s => ?_⟩
  rw [show exampleH s = fun u => (1+s)*exampleH 0 u by ext; unfold exampleH; ring]
  exact hK.scale _

lemma g_jets {B : Scalar} (hc : ContDiffOn ℝ ∞ B unitI) :
    ∃ J : ℝ → JetSpace, ContDiffOn ℝ ∞ J unitI ∧ ∀ s, Represents (J s) (exampleG B s) := by
  obtain ⟨H,hs,hh⟩ := h_jets
  obtain ⟨J,hj⟩ := Shooting.represent (h := fun _ => 1) contDiffOn_const
  obtain ⟨K,hk⟩ := Shooting.represent (h := fun u => u) contDiffOn_id
  refine ⟨fun s => exampleGrowth s • J + (2*B s^2) • K + H s,?_,fun s => ?_⟩
  · exact (((contDiffOn_const.add contDiffOn_id).smul contDiffOn_const).add
      ((contDiffOn_const.mul (hc.pow 2)).smul contDiffOn_const)).add hs.contDiffOn
  have hj' : Represents (exampleGrowth s • J) (fun _ => exampleGrowth s) := by
    simpa only [mul_one] using hj.scale (exampleGrowth s)
  exact (hj'.plus (hk.scale _) contDiffOn_const (by fun_prop)).plus (hh s)
    (by fun_prop) (perturb_smooth s)

lemma jet_bound {B : Scalar} (hc : ContDiffOn ℝ ∞ B unitI) :
    ∃ C > (0:ℝ), ∀ s ∈ unitI, ∀ t ∈ unitI, ∀ j : ℕ, j ≤ 2 → ∀ u ∈ unitI,
    |jet j (exampleG B s) u - jet j (exampleG B t) u| ≤ C * |s-t| := by
  obtain ⟨J,hs,h⟩ := g_jets hc
  obtain ⟨K,hk⟩ := hs.exists_lipschitzOnWith (by simp) (convex_Icc _ _) isCompact_Icc
  refine ⟨K+1,by positivity,?_⟩
  intro s hs t ht j hj u hu
  let i : Fin 3 := ⟨j,by omega⟩
  have h₁ := ((J s-J t) i).norm_coe_le_norm ⟨u,hu⟩
  have h₂ := h₁.trans (norm_le_pi_norm (J s-J t) i)
  have hd := hk.dist_le_mul s hs t ht
  rw [dist_eq_norm,Real.dist_eq] at hd
  change ‖J s i ⟨u,hu⟩ - J t i ⟨u,hu⟩‖ ≤ _ at h₂
  rw [Real.norm_eq_abs,h s,h t] at h₂
  exact (h₂.trans hd).trans (mul_le_mul_of_nonneg_right (by simp) (abs_nonneg _))

end Three

end FrontSelection
