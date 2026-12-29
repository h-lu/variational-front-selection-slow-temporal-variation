module

public import Solutions.Support.ShootingData

/-! # Pointwise bounds on the nonlinear shooting map -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

namespace Shooting

local notation "D" => correctionBall (3/100)

variable {a b d u σ w : ℝ} {h : Scalar} {p z : ℝ × Scalar}

lemma denominator (hu : u ∈ unitI) (hw : |w| ≤ 3/100) :
    97/100 ≤ 1+u*w ∧ 1+u*w ≤ 103/100 := by
  have hm := mul_le_of_le_one_left (abs_nonneg w) hu.2
  have he : |u*w| ≤ 3/100 := by rw [abs_mul,abs_of_nonneg hu.1]; exact hm.trans hw
  constructor <;> linarith only [(abs_le.mp he).1,(abs_le.mp he).2]

lemma den_pos (hp : p ∈ D) (y : ℝ) : 0 < 1 + logistic y * p.2 y :=
  lt_of_lt_of_le (by norm_num) (denominator (logistic_unit _) (hp.2.2 _)).1

lemma coefficient (hη : u ∈ Ico (0:ℝ) 2) (y : ℝ) : |u+2*logistic y| ≤ 4 := by
  have := logistic_pos y
  rw [abs_of_nonneg (by have := hη.1; positivity)]
  linarith [hη.2,logistic_lt y]

lemma times_bound {M : ℝ} (hη : u ∈ Ico (0:ℝ) 2) (y : ℝ)
    (hw : |w| ≤ M) (hσ : |σ| ≤ M) :
    |(u+2*logistic y)*w-σ| ≤ 5*M := by
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  linarith only [hσ,mul_le_mul (coefficient hη y) hw (abs_nonneg _) (by norm_num)]

lemma force_id (a b : ℝ) (h : Scalar) (hp : p ∈ D) (y : ℝ) :
    shootingForce a b h p y = base b h y + logistic y * p.2 y *
      ((a/b^2 + 2*logistic y)*p.2 y - p.1 - shootingForce a b h p y) := by
  have aux (r v x : ℝ) (hx : 0 < 1+x) :
      r+x/(1+x)*(v-r) = r+x*(v-(r+x/(1+x)*(v-r))) := by
    field_simp
    ring
  exact aux _ _ _ (den_pos hp y)

variable (H : Perturbation a b h)
include H

lemma force_cont (hp : p ∈ D) : Continuous (shootingForce a b h p) := by
  have hb := (base_data H).cont
  have ht := logistic_continuous.mul hp.2.1
  exact hb.add ((ht.div (continuous_const.add ht) (fun y => (den_pos hp y).ne')).mul
    (((continuous_const.add (continuous_const.mul logistic_continuous)).mul hp.2.1).sub
      continuous_const |>.sub hb))

lemma error_le (hp : p ∈ D) (y : ℝ) : |error a b h p y| ≤ 7/1000*logistic y := by
  have h₀ := logistic_pos y
  have h₁ := hp.2.2 y
  have h₂ := (denominator (logistic_unit y) h₁).1
  have h₃ : |(a/b^2+2*logistic y)*p.2 y - p.1 - base b h y| ≤ 1/5 := by
    refine (abs_sub _ _).trans ?_
    linarith only [times_bound H.2.1 y h₁ hp.1,base_bound H y,logistic_lt y]
  have he : error a b h p y = logistic y * p.2 y / (1 + logistic y * p.2 y) *
      ((a/b^2+2*logistic y)*p.2 y - p.1 - base b h y) := by
    unfold error shootingForce base
    exact add_sub_cancel_left _ _
  rw [he,abs_mul,abs_div,abs_mul,abs_of_pos h₀,abs_of_pos (den_pos hp y),div_mul_eq_mul_div,
    div_le_iff₀ (den_pos hp y)]
  have hh := mul_le_mul (mul_le_mul_of_nonneg_left h₁ h₀.le) h₃ (abs_nonneg _) (by positivity)
  exact hh.trans (by linarith only [mul_le_mul_of_nonneg_left h₂ h₀.le,h₀])

lemma force_bound (hp : p ∈ D) (y : ℝ) : |shootingForce a b h p y| ≤ 57/1000*logistic y := by
  rw [← sub_add_cancel (shootingForce _ _ _ _ _) (base b h y)]
  exact (abs_add_le _ _).trans ((add_le_add (error_le H hp y) (base_bound H y)).trans_eq (by ring))

lemma force_data (hp : p ∈ D) : Beta.Data (shootingForce a b h p) :=
  ⟨force_cont H hp,57/1000,fun y => (force_bound H hp y).trans
    (mul_le_of_le_one_right (by norm_num) (logistic_lt _).le)⟩

lemma error_data (hp : p ∈ D) : Beta.Data (error a b h p) :=
  (force_data H hp).sub (base_data H)


lemma force_diff (hp : p ∈ D) (hz : z ∈ D) (hd : 0 ≤ d) (he : ApartAtMost p z d)
    (y : ℝ) : |shootingForce a b h p y-shootingForce a b h z y| ≤ 369/1000*d*logistic y := by
  let r := logistic y
  let A := a/b^2+2*r
  let P := shootingForce a b h p y
  let Z := shootingForce a b h z y
  have hid : (1+r*z.2 y)*(P-Z) = r*((p.2 y-z.2 y)*(A*p.2 y-p.1-P) +
      z.2 y*(A*(p.2 y-z.2 y)-(p.1-z.1))) := by
    have h₁ : P = base b h y+r*p.2 y*(A*p.2 y-p.1-P) := force_id a b h hp _
    have h₂ : Z = base b h y+r*z.2 y*(A*z.2 y-z.1-Z) := force_id a b h hz _
    linarith only [h₁,h₂]
  have hp' : |A*p.2 y-p.1-P| ≤ 207/1000 := by
    apply (abs_sub _ _).trans
    have hi : |A*p.2 y-p.1| ≤ 5*(3/100) := times_bound H.2.1 y (hp.2.2 y) hp.1
    have hh : |P| ≤ 57/1000*logistic y := force_bound H hp _
    linarith only [hi,hh,logistic_lt y]
  have hm : |(p.2 y-z.2 y)*(A*p.2 y-p.1-P) + z.2 y*(A*(p.2 y-z.2 y)-(p.1-z.1))| ≤
      357/1000*d := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    have hh : |A*(p.2 y-z.2 y)-(p.1-z.1)| ≤ 5*d := times_bound H.2.1 y (he.2 y) he.1
    linarith only [mul_le_mul (he.2 y) hp' (abs_nonneg _) hd,
      mul_le_mul (hz.2.2 y) hh (abs_nonneg _) (by norm_num)]
  have hr : 0 < r := logistic_pos _
  have hz' : 0 < 1+r*z.2 y := den_pos hz y
  have ht : 97/100 ≤ 1+r*z.2 y := (denominator (logistic_unit _) (hz.2.2 _)).1
  change |P-Z| ≤ 369/1000*d*r
  apply le_of_mul_le_mul_left _ hz'
  rw [← abs_of_pos hz',← abs_mul,hid,abs_mul,abs_of_pos hr,abs_of_pos hz']
  exact (mul_le_mul_of_nonneg_left hm hr.le).trans
    (by linarith only [mul_le_mul_of_nonneg_right ht (mul_nonneg hd hr.le),mul_nonneg hd hr.le])

end Shooting

end FrontSelection
