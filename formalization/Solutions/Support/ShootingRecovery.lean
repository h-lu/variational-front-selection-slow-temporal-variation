module

public import Solutions.Support.ShootingBall

/-! # Equivalence of the correction equation with the normalized slope equation -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

namespace Shooting

local notation "D" => correctionBall (3/100)

variable {a b B : ℝ} {h : Scalar} {p z : ℝ × Scalar} {P : Scalar}

lemma recovered_pos (hb : 0 < b) (hp : p ∈ D) : 0 < (recoverPair b p).1 := by
  have hs := (abs_le.mp hp.1).1
  exact mul_pos hb (Real.sqrt_pos.mpr (by linarith))

lemma recovered_sigma (hb : 0 < b) (hp : p ∈ D) :
    2*(recoverPair b p).1^2/b^2-2 = p.1 := by
  have hs := (abs_le.mp hp.1).1
  simp only [recoverPair,mul_pow,Real.sq_sqrt (show 0 ≤ 1+p.1/2 by linarith)]
  field_simp
  ring

lemma corrected (hb : 0 < b) (p : ℝ × Scalar) :
    correction b (recoverPair b p).2 = p.2 := by
  funext y
  have hu := logistic_pos y
  simp only [correction,recoverPair]
  field_simp
  ring

def rhs (a b : ℝ) (h : Scalar) (p : ℝ × Scalar) (y : ℝ) :=
  (2-a/b^2-5*logistic y)*p.2 y+p.1+shootingForce a b h p y

lemma ode_identity (a : ℝ) (h : Scalar) (hb : 0 < b)
    (hp : p ∈ D) (hB : 2*B^2/b^2-2 = p.1) (y : ℝ) :
    b*(-jac y*p.2 y+logistic y*rhs a b h p y) =
      skew y*(b*(1+logistic y*p.2 y)) +
        perturbed a B h 0 (logistic y)/(b*(1+logistic y*p.2 y)) - (b+a/b) := by
  have he : 2*B^2 = (p.1+2)*b^2 := (div_eq_iff (by positivity)).mp (sub_eq_iff_eq_add.mp hB)
  have hp' := den_pos hp y
  have hu := logistic_pos y
  rw [perturbed,he]
  unfold rhs shootingForce skew jac
  field_simp
  ring

lemma recovered_rapid (hb : 0 < b) (hp : p ∈ D)
    (hd : ∀ y, HasDerivAt p.2 (rhs a b h p y) y) :
    RapidPair a b h (recoverPair b p) := by
  have hs := recovered_sigma hb hp
  refine ⟨recovered_pos hb hp,⟨⟨b*(103/100),fun y =>
    ⟨mul_pos hb (den_pos hp y),mul_le_mul_of_nonneg_left
      (denominator (logistic_unit _) (hp.2.2 _)).2 hb.le⟩⟩,fun y => ?_⟩,
    hs.symm ▸ hp.1,fun y => ?_⟩
  · have h₁ := (((logistic_deriv y).mul (hd y)).const_add 1).const_mul b
    rw [ode_identity a h hb hp hs y] at h₁
    exact h₁
  rw [corrected hb p]
  exact ⟨hp.2.2 _,rfl⟩

def extract (b : ℝ) (z : ℝ × Scalar) : ℝ × Scalar :=
  (2*z.1^2/b^2 - 2,correction b z.2)

lemma extract_ball (hz : RapidPair a b h z) : extract b z ∈ D := by
  have hc : Continuous z.2 := continuous_iff_continuousAt.mpr
    fun y => (hz.2.1.2 y).continuousAt
  exact ⟨hz.2.2.1,((hc.div_const b).sub continuous_const).div logistic_continuous
    (fun _ => (logistic_pos _).ne'),fun _ => (hz.2.2.2 _).1⟩

lemma extract_recovers (hb : 0 < b) (hz : RapidPair a b h z) :
    recoverPair b (extract b z) = z := by
  refine Prod.ext ?_ (funext fun y => (hz.2.2.2 y).2.symm)
  have he := recovered_sigma hb (extract_ball hz)
  change 2*(recoverPair b (extract b z)).1^2/b^2-2 = 2*z.1^2/b^2-2 at he
  have hh := recovered_pos hb (extract_ball hz)
  field_simp at he
  nlinarith [hz.1]

lemma extract_solves (hb : 0 < b) (hz : RapidPair a b h z) :
    BoundedCorrection (2-a/b^2) (shootingForce a b h (extract b z)) (extract b z) := by
  let p := extract b z
  have hp := extract_ball hz
  refine ⟨⟨_,hp.2.2⟩,fun y => ?_⟩
  have hu := logistic_pos y
  have hh := hz.2.1.2 y
  have hc : DifferentiableAt ℝ p.2 y :=
    ((hh.differentiableAt.div_const b).sub_const 1).div
      (logistic_deriv _).differentiableAt hu.ne'
  have he : z.2 = fun t => b*(1+logistic t*p.2 t) := funext fun t => (hz.2.2.2 t).2
  have hd : HasDerivAt z.2 (b*(-jac y*p.2 y+logistic y*deriv p.2 y)) y := by
    rw [he]
    exact (((logistic_deriv _).mul hc.hasDerivAt).const_add 1).const_mul b
  have hq := hd.unique hh
  erw [congrFun he y,← ode_identity a h hb hp (B := z.1) rfl y] at hq
  have he' : deriv p.2 y = rhs a b h p y := mul_left_cancel₀ hu.ne'
    (add_left_cancel (mul_left_cancel₀ hb.ne' hq))
  have hd' := hc.hasDerivAt
  rw [he'] at hd'
  exact hd'

variable (H : Perturbation a b h)
include H

lemma correspondence (z : ℝ × Scalar) :
    RapidPair a b h z ↔ ∃ p ∈ D, shootingMap a b h p = p ∧ recoverPair b p = z := by
  constructor
  · intro hz
    have hp := extract_ball hz
    exact ⟨_,hp,(Beta.unique H.ratio (force_data H hp) (extract_solves H.1 hz)).symm,
      extract_recovers H.1 hz⟩
  rintro ⟨p,hp,he,rfl⟩
  have hc := solves H hp
  rw [he] at hc
  exact recovered_rapid H.1 hp hc.2

lemma rapid : ∃! z, RapidPair a b h z := by
  obtain ⟨p,hp,hu⟩ := fixedPoint H
  refine ⟨recoverPair b p,(correspondence H _).mpr ⟨_,hp.1,hp.2,rfl⟩,?_⟩
  intro q hq
  obtain ⟨r,hr,he,rfl⟩ := (correspondence H _).mp hq
  exact congrArg (recoverPair b) (hu _ ⟨hr,he⟩)

end Shooting

end FrontSelection
