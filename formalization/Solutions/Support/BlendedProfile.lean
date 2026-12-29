module

public import Solutions.Support.SpatialFamily

/-! # The physical profile reconstructed from interpolated height slopes -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

def blendProfile (P : Field) : Field := fun s x => logistic (invCoord P s x)

variable {P : Field} {s x y m C p Y : ℝ}

namespace SlopeFamily

variable (hp : SlopeFamily P)
include hp

lemma profile_cont : Continuous (Function.uncurry (blendProfile P)) :=
  logistic_continuous.comp hp.inverse_cont

lemma profile_normal (s y : ℝ) : blendProfile P s (spatial (P s) y) = logistic y :=
  congrArg logistic (hp.inverse_left _ _)

lemma profile_dx (s x : ℝ) :
    HasDerivAt (blendProfile P s) (-jac (invCoord P s x)*P s (invCoord P s x)) x :=
  (logistic_deriv _).comp _ (hp.inv_dx _ _)

lemma profile_dxx (s x : ℝ) :
    let y := invCoord P s x
    HasDerivAt (dx (blendProfile P) s)
      (jac y * (skew y * P s y - dx P s y) * P s y) x := by
  intro y
  rw [show dx (blendProfile P) s = _ from funext fun x => (hp.profile_dx s x).deriv]
  have h := (((jac_deriv y).neg.mul
    ((hp.space s).differentiable one_ne_zero y).hasDerivAt).comp x (hp.inv_dx s x))
  convert! h using 1
  simp only [dx,Pi.neg_apply,y]
  ring

lemma profile_smooth (s : ℝ) : ContDiff ℝ 2 (blendProfile P s) := by
  have h₁ : Continuous (invCoord P s) := hp.inverse_cont.comp
    (continuous_const.prodMk continuous_id)
  have h₂ : Continuous (dx P s) := (hp.space s).continuous_deriv le_rfl
  refine (contDiff_succ_iff_deriv (n := 1)).mpr
    ⟨fun x => (hp.profile_dx _ _).differentiableAt,by simp,?_⟩
  refine contDiff_one_iff_deriv.mpr ⟨fun x => (hp.profile_dxx s x).differentiableAt,?_⟩
  change Continuous (deriv (dx (blendProfile P) s))
  rw [show deriv (dx (blendProfile P) s) = _ from funext fun x => (hp.profile_dxx s x).deriv]
  exact ((jac_continuous.comp h₁).mul (((skew_continuous.comp h₁).mul
    ((hp.space s).continuous.comp h₁)).sub (h₂.comp h₁))).mul ((hp.space s).continuous.comp h₁)

lemma profile_time (s x : ℝ) :
    HasDerivAt (fun t => blendProfile P t x)
      (-jac (invCoord P s x)*deriv (fun r => invCoord P r x) s) s :=
  (logistic_deriv _).comp s (hp.inv_dt s x).differentiableAt.hasDerivAt

lemma profile_time_bound (hm : 0 < m) (hC : 0 < C)
    (hb : ∀ s y, P s y ∈ Icc m C ∧ |dx P s y| ≤ C ∧ |deriv (fun r => P r y) s| ≤ C)
    (s x : ℝ) :
    |deriv (fun r => blendProfile P r x) s| ≤ C/m^2*C*C*|x| * jac (invCoord P s x) := by
  rw [(hp.profile_time _ _).deriv,abs_mul,abs_neg,abs_of_pos (jac_pos _),mul_comm]
  exact mul_le_mul_of_nonneg_right (hp.inv_dt_bound hm hC hb _ _) (jac_pos _).le

lemma right_weight (hm : 0 < m) (hC : 0 < C)
    (hb : ∀ s y, P s y ∈ Icc m C)
    (h : ∀ y ≥ Y, p ≤ P s y) (hx : 0 ≤ x) :
    p*x ≤ invCoord P s x + C*(max Y 0 / m) := by
  let R := max Y 0/m
  have hr : 0 ≤ R := div_nonneg (le_max_right _ _) hm.le
  have hu : p ≤ C := (h Y le_rfl).trans (hb _ _).2
  have hk (z : ℝ) (hz : 0 ≤ z) : m*z ≤ invCoord P s z := by
    simpa [hp.inverse_zero] using (hp.inv_secant hb s hz).1
  rcases le_or_gt x R with h₁|h₁
  · exact le_add_of_nonneg_of_le ((mul_nonneg hm.le hx).trans (hk _ hx)) (mul_le_mul hu h₁ hx hC.le)
  have hl : Y ≤ m*R := by unfold R; rw [mul_div_cancel₀ _ hm.ne']; exact le_max_left _ _
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope _ _ h₁
    (fun _ _ => (hp.inv_dx s _).continuousAt.continuousWithinAt) (fun _ _ => hp.inv_dx s _)
  rw [eq_div_iff (sub_pos.mpr h₁).ne'] at he
  have hz' := hr.trans hz.1.le
  have hj := h _ (hl.trans ((mul_le_mul_of_nonneg_left hz.1.le hm.le).trans (hk z hz')))
  change p*x ≤ invCoord P s x + C*R
  linarith only [he,mul_le_mul_of_nonneg_right hj (sub_nonneg.mpr h₁.le),
    mul_le_mul_of_nonneg_right hu hr,(mul_nonneg hm.le hr).trans (hk _ hr)]

lemma profile_right (hm : 0 < m) (hC : 0 < C)
    (hb : ∀ s y, P s y ∈ Icc m C ∧ |dx P s y| ≤ C ∧ |deriv (fun r => P r y) s| ≤ C)
    (h : ∀ y ≥ Y, p ≤ P s y) (hx : 0 ≤ x) :
    blendProfile P s x + |dx (blendProfile P) s x| + |dxx (blendProfile P) s x| ≤
      ((1+C+2*C^2)*Real.exp (C*(max Y 0/m))) * Real.exp (-p*x) := by
  let y := invCoord P s x
  have h₁ : jac y ≤ logistic y := mul_le_of_le_one_right
    (logistic_pos _).le (sub_le_self _ (logistic_pos _).le)
  have h₂ := ((abs_of_pos (hp.pos s y)).trans_le (hb s y).1.2)
  have h₃ := (hb s y).2.1
  have h₄ : |skew y * P s y - dx P s y| ≤ C+C := by
    refine (abs_sub _ _).trans (add_le_add ?_ h₃)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (skew_abs _)).trans h₂
  rw [dxx,show dx (blendProfile P) s x = _ from (hp.profile_dx s x).deriv,(hp.profile_dxx _ _).deriv]
  have h₅ : |-jac y * P s y| ≤ logistic y * C := by
    rw [abs_mul,abs_neg,abs_of_pos (jac_pos _)]
    exact mul_le_mul h₁ h₂ (abs_nonneg _) (logistic_pos _).le
  have h₆ : |jac y * (skew y * P s y - dx P s y) * P s y| ≤ logistic y*(C+C)*C := by
    rw [abs_mul,abs_mul,abs_of_pos (jac_pos _)]
    exact mul_le_mul (mul_le_mul h₁ h₄ (abs_nonneg _) (logistic_pos _).le) h₂
      (abs_nonneg _) (by have := logistic_pos y; positivity)
  have h₇ := hp.right_weight hm hC (fun s y => (hb s y).1) h hx
  rw [mul_assoc (1+C+2*C^2),← Real.exp_add]
  refine le_trans (b := (1+C+2*C^2)*logistic y) ?_ (mul_le_mul_of_nonneg_left
    ((logi_bound y).trans (Real.exp_le_exp.mpr (by unfold y; linarith only [h₇]))) (by positivity))
  change logistic y + _ + _ ≤ _
  linarith only [h₅,h₆]

end SlopeFamily

end FrontSelection
