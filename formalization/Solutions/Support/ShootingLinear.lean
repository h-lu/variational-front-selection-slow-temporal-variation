module

public import Solutions.Support.ShootingBall

/-! # The bounded inverse as a continuous linear operator on the whole line -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

namespace Shooting

abbrev Func := ℝ →ᵇ ℝ

lemma data (f : Func) : Beta.Data f :=
  ⟨f.continuous,‖f‖,fun y => by rw [← Real.norm_eq_abs]; exact f.norm_coe_le_norm y⟩

lemma elem (f : Func) (y : ℝ) : |f y| ≤ ‖f‖ := by
  rw [← Real.norm_eq_abs]; exact f.norm_coe_le_norm _

variable {γ : ℝ} (hγ : γ ∈ Ioc (0:ℝ) 2)

def solve (f : Func) : Space :=
  ((betaInverse γ f).1,
    BoundedContinuousFunction.ofNormedAddCommGroup (betaInverse γ f).2
      (Beta.solves hγ (data f)).cont (8/γ*‖f‖)
      (fun y => by
        rw [Real.norm_eq_abs]
        exact Beta.general hγ (data f) (norm_nonneg f) (elem f) y))

lemma solve_eq (f : Func) : raw (solve hγ f) = betaInverse γ f := rfl

lemma solve_ode (f : Func) : BoundedCorrection γ f (raw (solve hγ f)) :=
  Beta.solves hγ (data f)

def solveLinear : Func →ₗ[ℝ] Space where
  toFun := solve hγ
  map_add' f g := by
    have he := Beta.unique hγ (data g) (p :=
      ((solve hγ (f+g)).1-(solve hγ f).1,fun y => (solve hγ (f+g)).2 y-(solve hγ f).2 y))
    have hc := (solve_ode hγ (f+g)).diff (solve_ode hγ f)
    have hf : (fun y => (f+g) y-f y) = g := by ext; simp
    rw [hf] at hc
    have ht : solve hγ (f+g) - solve hγ f = solve hγ g := raw_injective (he hc)
    exact (sub_eq_iff_eq_add.mp ht).trans (add_comm _ _)
  map_smul' c f := by
    exact raw_injective (Beta.unique hγ (data (c • f)) ((solve_ode hγ f).scale c)).symm

def inverseOp : Func →L[ℝ] Space :=
  (solveLinear hγ).mkContinuous (8/γ) fun f => by
    change ‖solve hγ f‖ ≤ _
    have hm := hγ.1
    simp only [Prod.norm_def,max_le_iff,Real.norm_eq_abs,BoundedContinuousFunction.norm_le
      (show 0 ≤ 8/γ*‖f‖ by positivity)]
    constructor
    · change |-betaMean γ f| ≤ _
      rw [abs_neg]
      apply (Beta.mean_bound hγ (data f) (elem f)).trans
      exact le_mul_of_one_le_left (norm_nonneg f)
        ((one_le_div hγ.1).mpr (by linarith [hγ.2]))
    intro y
    exact Beta.general hγ (data f) (norm_nonneg _) (elem f) y

lemma inverse_eq (f : Func) : raw (inverseOp hγ f) = betaInverse γ f := rfl

lemma inverse_ode (f : Func) : BoundedCorrection γ f (raw (inverseOp hγ f)) :=
  solve_ode hγ f

end Shooting

end FrontSelection
