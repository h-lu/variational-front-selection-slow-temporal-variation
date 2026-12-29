module

public import Solutions.Support.ShootingForce

/-! # Strict invariance of the shooting ball and contraction in the maximum norm -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

namespace Shooting

local notation "D" => correctionBall (3/100)

variable {a b d : ℝ} {h : Scalar} {p z : ℝ × Scalar} (H : Perturbation a b h)
include H

lemma solves (hp : p ∈ D) :
    BoundedCorrection (2-a/b^2) (shootingForce a b h p) (shootingMap a b h p) :=
  Beta.solves H.ratio (force_data H hp)

lemma sigma (hp : p ∈ D) : |(shootingMap a b h p).1| ≤ 1/40 := by
  simp only [shootingMap,betaInverse,abs_neg]
  apply (Beta.mean_weighted H.ratio (force_data H hp) (force_bound H hp)).trans
  linarith only [H.ratio.2]

lemma w_bound (hp : p ∈ D) (y : ℝ) : |(shootingMap a b h p).2 y| ≤ 1/40 := by
  let γ := 2-a/b^2
  let z := betaInverse γ (base b h)
  let q := shootingMap a b h p
  have hd := (solves H hp).diff (Beta.solves H.ratio (base_data H))
  have he : (q.1-z.1,fun y => q.2 y-z.2 y) = betaInverse γ (error a b h p) :=
    Beta.unique H.ratio (error_data H hp) hd
  have h₁ : |q.2 y-z.2 y| ≤ 2*(7/1000) := by
    have h₂ := Beta.weighted_bound H.ratio (error_data H hp) (by norm_num : (0:ℝ) ≤ 7/1000)
      (error_le H hp) y
    rw [← he] at h₂
    exact h₂
  have h₂ : |z.2 y| ≤ 1/20/5 := Beta.lipschitz H.ratio (base_data H) (base_lip H) y
  rw [← sub_add_cancel ((shootingMap a b h p).2 y) (z.2 y)]
  exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans (by norm_num))

lemma inside : MapsTo (shootingMap a b h) D (correctionBall (1/40)) :=
  fun _ hp => ⟨sigma H hp,(solves H hp).cont,w_bound H hp⟩

lemma self : MapsTo (shootingMap a b h) D D := by
  intro p hp
  have hi := inside H hp
  exact ⟨hi.1.trans (by norm_num),hi.2.1,fun y => (hi.2.2 y).trans (by norm_num)⟩

lemma contracts (hp : p ∈ D) (hz : z ∈ D) (hd : 0 ≤ d) (he : ApartAtMost p z d) :
    ApartAtMost (shootingMap a b h p) (shootingMap a b h z) (369/500*d) := by
  let γ := 2-a/b^2
  let G := fun y => shootingForce a b h p y-shootingForce a b h z y
  have hg : Beta.Data G := (force_data H hp).sub (force_data H hz)
  have hh : ∀ y, |G y| ≤ 369/1000*d*logistic y := force_diff H hp hz hd he
  have hm : 0 ≤ 369/1000*d := by positivity
  have hq := Beta.unique H.ratio hg ((solves H hp).diff (solves H hz))
  have h₁ : |(betaInverse γ G).1| ≤ 369/500*d := by
    rw [betaInverse,abs_neg]
    exact (Beta.mean_weighted H.ratio hg hh).trans
      (by linarith only [mul_le_mul_of_nonneg_right H.ratio.2 hd,hd])
  have h₂ (y) : |(betaInverse γ G).2 y| ≤ 369/500*d :=
    (Beta.weighted_bound H.ratio hg hm hh y).trans_eq (by ring)
  rw [← hq] at h₁ h₂
  exact ⟨h₁,h₂⟩

end Shooting

end FrontSelection
