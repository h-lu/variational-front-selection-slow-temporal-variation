/- SPDX-License-Identifier: Apache-2.0
Mathematics adapted from Haibo Lu, A variational law for front selection under
slow temporal variation, 27 December 2026, 37-page edition (CC BY 4.0). -/
module

public import Statement
public import Solutions.Support.ShootingRecovery
public import Solutions.Support.BetaComparison

/-! # Bounded inverse and nonlinear contraction for the prescribed exponent -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

/-- (A.3)–(A.4), uniqueness and the two operator bounds in Appendix A,
Step 1. The Lipschitz condition uses the amplitude coordinate U(y). -/
theorem shooting_inverse :
  ∀ γ ∈ Ioc (0 : ℝ) 2,
    Integrable (betaDensity γ) ∧ 0 < (∫ y, betaDensity γ y) ∧
    betaMean γ logistic = γ/5 ∧
    ∀ F : Scalar, Continuous F → (∃ M, ∀ y, |F y| ≤ M) →
      let p := betaInverse γ F
      Integrable (fun y => betaDensity γ y * F y) ∧
      BoundedCorrection γ F p ∧ (∀ z, BoundedCorrection γ F z → z = p) ∧
      ∀ L ≥ (0 : ℝ),
        ((∀ v z, |F v - F z| ≤ L * |logistic v - logistic z|) → ∀ y, |p.2 y| ≤ L/5) ∧
        ((∀ y, |F y| ≤ L * logistic y) → ∀ y, |p.2 y| ≤ 2*L) := by
  intro γ hγ
  refine ⟨Beta.integrable hγ,Beta.mass_pos hγ,Beta.mean hγ,?_⟩
  intro F hc hb p
  have h : Beta.Data F := ⟨hc,hb⟩
  exact ⟨h.int hγ,Beta.solves hγ h,fun _ => Beta.unique hγ h,
    fun _ hL => ⟨Beta.lipschitz hγ h,Beta.weighted_bound hγ h hL⟩⟩

/-- The contraction bound and correspondence of fixed points with (A.2).
All parameters are quantified over the entire domain of Proposition A.1. -/
theorem shooting_contraction :
  ∀ (a b : ℝ) (h : Scalar), Perturbation a b h →
    let D := correctionBall (3/100)
    let F := shootingMap a b h
    (∃ m ∈ Ioo (0 : ℝ) (3/100), MapsTo F D (correctionBall m)) ∧
    (∃ k ∈ Ico (0 : ℝ) (37/50), ∀ p ∈ D, ∀ z ∈ D, ∀ d ≥ (0 : ℝ),
      ApartAtMost p z d → ApartAtMost (F p) (F z) (k*d)) ∧
    (∃! p, p ∈ D ∧ F p = p) ∧
    ∀ z, RapidPair a b h z ↔ ∃ p ∈ D, F p = p ∧ recoverPair b p = z := by
  intro a b h H D F
  exact ⟨⟨1/40,by constructor <;> norm_num,Shooting.inside H⟩,
    ⟨369/500,by constructor <;> norm_num,fun _ hp _ hz _ => Shooting.contracts H hp hz⟩,
    Shooting.fixedPoint H,Shooting.correspondence H⟩

end FrontSelection
