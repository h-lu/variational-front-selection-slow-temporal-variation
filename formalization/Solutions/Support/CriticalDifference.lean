module

public import Solutions.Support.RapidTail

/-! # Strict separation of two slopes at the linear speed -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

namespace Tail

/-- Data for comparing two slopes at speed twice the common limiting
exponent. The larger reaction differs by precisely δ times the amplitude. -/
structure ComparedSlopes (r δ : ℝ) (P Q G : Scalar) : Prop where
  pos : 0 < r
  gap : 0 < δ
  positive : ∀ y, 0 < P y
  positive' : ∀ y, 0 < Q y
  cont : Continuous P
  tend : Tendsto P atTop (𝓝 r)
  tend' : Tendsto Q atTop (𝓝 r)
  growth : Tendsto G atTop (𝓝 (r^2))
  fast : Tendsto (fun y => (Q y-r)*wt y) atTop (𝓝 0)
  fastG : Tendsto (fun y => (G y-r^2)*wt y) atTop (𝓝 0)
  left : ∀ᶠ y in atBot, P y < Q y
  equation : ∀ y, HasDerivAt (fun z => Q z-P z)
    ((skew y-G y/(Q y*P y))*(Q y-P y)+δ*logistic y/Q y) y

namespace ComparedSlopes

variable {r δ : ℝ} {P Q G : Scalar} (h : ComparedSlopes r δ P Q G)
include h

lemma strict (y : ℝ) : 0 < Q y-P y := by
  have hc : Continuous (fun z => Q z-P z) :=
    continuous_iff_continuousAt.mpr fun z => (h.equation z).continuousAt
  have hd (z : ℝ) (he : Q z-P z = 0) : 0 < deriv (fun t => Q t-P t) z := by
    rw [(h.equation z).deriv,he,mul_zero,zero_add]
    exact div_pos (mul_pos h.gap (logistic_pos _)) (h.positive' _)
  have hn (t : ℝ) : 0 ≤ Q t-P t := by
    obtain ⟨x,hx,hxt⟩ := (h.left.and (eventually_le_atBot t)).exists
    apply barrier_up hc (sub_nonneg.mpr hx.le) _ hxt
    exact fun z _ he => ⟨_,hd z he,(h.equation z).differentiableAt.hasDerivAt⟩
  apply (hn y).lt_of_ne
  intro he
  have hm : IsLocalMin (fun t => Q t-P t) y :=
    Eventually.of_forall fun t => he.symm.trans_le (hn t)
  exact (hd y he.symm).ne hm.deriv_eq_zero.symm

lemma coef_zero : Tendsto (fun y => skew y-G y/(Q y*P y)) atTop (𝓝 0) := by
  have hr := h.pos
  have ht := skew_top.sub (h.growth.div (h.tend'.mul h.tend) (by positivity))
  rw [← sq,div_self (sq_pos_of_pos hr).ne',sub_self] at ht
  exact ht

/-- The inverse gap grows more slowly than the exponential of half the
height. This uses only the sign of the forcing and the limiting coefficient. -/
lemma slow_inverse : Tendsto (fun y => (wt y)⁻¹ / (Q y-P y)) atTop (𝓝 0) := by
  let f := fun y => Real.log (Q y-P y)+y/2
  let v := fun y => ((skew y-G y/(Q y*P y))*(Q y-P y)+δ*logistic y/Q y)/(Q y-P y)+1/2
  have hd (y : ℝ) : HasDerivAt f (v y) y :=
    ((h.equation y).log (h.strict y).ne').add ((hasDerivAt_id' y).div_const 2)
  have hv : ∀ᶠ y in atTop, 1/4 < v y := by
    filter_upwards [h.coef_zero.eventually (lt_mem_nhds (by norm_num : -(1:ℝ)/4 < 0))]
      with y hy
    unfold v
    rw [add_div,mul_div_cancel_right₀ _ (h.strict y).ne']
    have hp := div_pos (div_pos (mul_pos h.gap (logistic_pos y)) (h.positive' y)) (h.strict y)
    linarith only [hy,hp]
  obtain ⟨A,hA⟩ := affine_lower hd hv
  have hf : Tendsto f atTop atTop :=
    tendsto_atTop_mono' _ hA (tendsto_atTop_add_const_right _ A
      (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 1/4)))
  refine (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hf)).congr'
    (Eventually.of_forall fun y => ?_)
  simp only [Function.comp_apply,f,Real.exp_neg,Real.exp_add,Real.exp_log (h.strict y),wt]
  simp only [mul_inv_rev,div_eq_mul_inv]

end ComparedSlopes
end Tail

end FrontSelection
