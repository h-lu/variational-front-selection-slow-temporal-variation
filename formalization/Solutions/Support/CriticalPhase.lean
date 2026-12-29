module

public import Solutions.Support.CriticalDifference

/-! # A convergent logarithmic correction at the double root -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

namespace Tail
namespace ComparedSlopes

variable {r δ : ℝ} {P Q G : Scalar} (h : ComparedSlopes r δ P Q G)
include h

lemma small_forcing : Tendsto (fun y => logistic y*wt y/(Q y-P y)) atTop (𝓝 0) :=
  squeeze_zero (fun y => div_nonneg (mul_pos (logistic_pos y) (wt_pos y)).le
    (h.strict y).le) (fun y => div_le_div_of_nonneg_right (logistic_wt y) (h.strict y).le)
    h.slow_inverse

/-- In the derivative, the first-order term in the gap cancels. No
second-order asymptotic expansion of the inverse slope is needed. -/
lemma phase_limit : ∃ K, Tendsto
    (fun y => r*spatial P y-y+Real.log (Q y-P y)) atTop (𝓝 K) := by
  let v := fun y => r*(P y)⁻¹-1+
    ((skew y-G y/(Q y*P y))*(Q y-P y)+δ*logistic y/Q y)/(Q y-P y)
  have hd (y : ℝ) : HasDerivAt (fun z => r*spatial P z-z+Real.log (Q z-P z)) (v y) y :=
    (((spatial_deriv h.cont h.positive y).const_mul r).sub (hasDerivAt_id' y)).add
      ((h.equation y).log (h.strict y).ne')
  apply limit_of_deriv hd
  have hr := h.pos
  have ht := ((((h.fast.const_mul r).sub h.fastG).div (h.tend'.mul h.tend)
    (by positivity)).sub (logistic_half.const_mul 2)).add
      ((h.small_forcing.const_mul δ).div h.tend' hr.ne')
  simp only [mul_zero,sub_self,zero_div,add_zero] at ht
  refine ht.congr' (Eventually.of_forall fun y => ?_)
  simp only [v,Pi.div_apply,skew]
  have hp := h.positive y
  have hq := h.positive' y
  have hd' := h.strict y
  field_simp
  ring

lemma inverse_deriv : Tendsto (fun y => deriv (fun z => (Q z-P z)⁻¹) y) atTop (𝓝 r⁻¹) := by
  have hr := h.pos
  have ht := (h.tend.inv₀ hr.ne').add ((((logistic_half.const_mul 2).sub
    (((h.fast.mul (h.tend'.add_const r)).sub h.fastG).div (h.tend'.mul h.tend)
      (by positivity))).sub ((h.small_forcing.const_mul δ).div h.tend' hr.ne')).mul h.slow_inverse)
  simp only [mul_zero,add_zero] at ht
  refine ht.congr' (Eventually.of_forall fun y => ?_)
  refine Eq.trans ?_ ((h.equation y).inv (h.strict y).ne').deriv.symm
  simp only [Pi.div_apply,skew]
  have hp := h.positive y
  have hq := h.positive' y
  have hd' := h.strict y
  have hw := wt_pos y
  field_simp
  ring


lemma inverse_ratio :
    Tendsto (fun y => (Q y-P y)⁻¹ / spatial P y) atTop (𝓝 1) := by
  have hd (y : ℝ) : HasDerivAt (fun z => (Q z-P z)⁻¹)
      (deriv (fun z => (Q z-P z)⁻¹) y) y :=
    ((h.equation y).inv (h.strict y).ne').differentiableAt.hasDerivAt
  have ht := ratio hd h.inverse_deriv
  have hu := ratio (spatial_deriv h.cont h.positive) (h.tend.inv₀ h.pos.ne')
  have hv := ht.div hu (inv_ne_zero h.pos.ne')
  rw [div_self (inv_ne_zero h.pos.ne')] at hv
  refine hv.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
  rw [Pi.div_apply,div_div_div_cancel_right₀ hy.ne']

lemma linear_tail : ∃ K > (0:ℝ),
    Tendsto (fun y => Real.exp (r*spatial P y-y)/spatial P y) atTop (𝓝 K) := by
  obtain ⟨K,hK⟩ := h.phase_limit
  have ht := hK.rexp.mul h.inverse_ratio
  rw [mul_one] at ht
  refine ⟨_,Real.exp_pos K,ht.congr' (Eventually.of_forall fun y => ?_)⟩
  rw [Real.exp_add,Real.exp_log (h.strict y),← mul_div_assoc,mul_assoc,mul_inv_cancel₀
    (h.strict y).ne',mul_one]

end ComparedSlopes
end Tail

end FrontSelection
