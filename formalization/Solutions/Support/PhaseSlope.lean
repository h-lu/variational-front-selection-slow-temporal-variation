module

public import Solutions.Support.Phase

/-! # Normalized slope and the terminal condition of the phase equation -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {g : Medium} {s t c M y : ℝ}

lemma interval_lower {f : Scalar} {a b m : ℝ} (hc : ContinuousOn f (Icc a b))
    (h : ∀ x ∈ Ioo a b, ∃ d ≥ m, HasDerivAt f d x)
    (ht : t ∈ Icc a b) : m*(b-t) ≤ f b - f t := by
  rcases ht.2.eq_or_lt with e|e
  · simp [e]
  obtain ⟨x,hx,he⟩ := exists_deriv_eq_slope f e (hc.mono (Icc_subset_Icc ht.1 le_rfl))
    (fun z hz => (h z (Ioo_subset_Ioo ht.1 le_rfl hz)).choose_spec.2.differentiableAt.differentiableWithinAt)
  obtain ⟨d,hd,hder⟩ := h x (Ioo_subset_Ioo ht.1 le_rfl hx)
  exact (le_div_iff₀ (sub_pos.mpr e)).mp (hd.trans_eq (hder.deriv.symm.trans he))

namespace Frozen

variable (h : Frozen g s) (hc : 0 ≤ c)
include h hc

lemma flux_left (hM : 0 ≤ M) (hb : ∀ u ∈ unitI, g s u ≤ M^2) (ht : t ∈ unitI) :
    flux g s c t ≤ M*t := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨mul_nonneg hM ht.1,scalar_compare (h.sol hc).cont
    (v := fun x => (M*x)^2) (by fun_prop) (by simp [h.phase_zero hc]) ?_ ht⟩
  intro x hx _
  have hp := h.flux_pos hc hx
  have hu := hb (1-x) (unit_flip (Ioo_subset_Icc_self hx))
  have hq := h.nonneg (unit_flip (Ioo_subset_Icc_self hx))
  have hd : HasDerivAt (fun z => (M*z)^2) (2*(M*x)*M) x := by
    convert! ((hasDerivAt_id' x).const_mul M).pow 2 using 1
    norm_num
  refine ⟨_,_,h.phase_deriv hc hx,hd,?_⟩
  rw [phaseForce,reaction,sub_sub_cancel]
  nlinarith only [mul_nonneg hc hp.le,mul_le_mul_of_nonneg_left hu hx.1.le,
    mul_nonneg (sq_nonneg x) hq]

lemma flux_right (ht : t ∈ unitI) :
    flux g s c t ≤ flux g s c 1 + c*(1-t) := by
  have h' := interval_lower (h.flux_cont hc) (m := -c) (fun x hx => by
    refine ⟨_,?_,h.flux_deriv hc hx⟩
    have hp := h.force_pos hx
    unfold phaseForce at hp
    rw [ge_iff_le,le_sub_iff_add_le,neg_add_cancel]
    exact div_nonneg (by linarith only [hp]) (h.flux_pos hc hx).le) ht
  linarith only [h']

lemma moving_pos (y : ℝ) : 0 < movingSlope g s c y :=
  div_pos (h.flux_pos hc (open_flip (logistic_mem y))) (jac_pos y)

lemma moving_deriv (y : ℝ) : HasDerivAt (movingSlope g s c)
    (skew y * movingSlope g s c y + g s (logistic y)/movingSlope g s c y - c) y := by
  have ht := open_flip (logistic_mem y)
  have hj := jac_pos y
  have hf := h.flux_pos hc ht
  have hd := (h.flux_deriv hc ht).comp y ((logistic_deriv y).const_sub 1)
  rw [sub_sub_cancel,neg_neg] at hd
  convert! hd.div (jac_deriv y) hj.ne' using 1
  simp only [Function.comp_apply,movingSlope,reaction]
  rw [show logistic y * (1 - logistic y) = jac y from rfl]
  field_simp
  ring

lemma moving_mul (y : ℝ) : jac y * movingSlope g s c y = flux g s c (1-logistic y) := by
  have := h.moving_pos hc y
  exact mul_div_cancel₀ _ (jac_pos y).ne'

lemma speed_pos (he : flux g s c 1 = 0) : 0 < c := by
  refine hc.lt_of_ne fun eq => ?_
  have hp := h.flux_pos hc (logistic_mem 0)
  have hle := h.flux_right hc (logistic_unit 0)
  rw [he,← eq,zero_mul,add_zero] at hle
  rw [← eq] at hp
  exact hp.not_ge hle

lemma moving_ode (he : flux g s c 1 = 0) : SlopeODE g s c (movingSlope g s c) := by
  obtain ⟨M,hM,hb⟩ := h.bound
  refine ⟨⟨2*(Real.sqrt M+c),fun y => ⟨h.moving_pos hc y,?_⟩⟩,h.moving_deriv hc⟩
  have h₁ := h.flux_left hc (Real.sqrt_nonneg M) (fun u hu => by
    rw [Real.sq_sqrt hM.le]; exact hb u hu) (unit_flip (logistic_unit y))
  have h₂ := h.flux_right hc (unit_flip (logistic_unit y))
  rw [he,zero_add,sub_sub_cancel] at h₂
  have h₃ := Real.sqrt_nonneg M
  apply (div_le_iff₀ (jac_pos y)).mpr
  unfold jac
  have hu := logistic_pos y
  have hv := sub_pos.mpr (logistic_lt y)
  rcases le_total (1/2 : ℝ) (logistic y) with h'|h'
  · apply h₁.trans
    have ht : Real.sqrt M ≤ 2*(Real.sqrt M+c)*logistic y := by
      nlinarith only [hc,mul_le_mul_of_nonneg_left h' (add_nonneg h₃ hc)]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ht hv.le
  apply h₂.trans
  have ht : c ≤ 2*(Real.sqrt M+c)*(1-logistic y) := by
    nlinarith only [h₃,mul_le_mul_of_nonneg_left h' (add_nonneg h₃ hc)]
  rw [mul_comm (logistic y),← mul_assoc]
  exact mul_le_mul_of_nonneg_right ht hu.le

lemma speed_of_flux (he : flux g s c 1 = 0) : c ∈ speeds g s := by
  obtain ⟨S,hg,hs⟩ := h
  exact ((hg.frozen hs).moving_ode hc he).speed hg hs

end Frozen

end FrontSelection
