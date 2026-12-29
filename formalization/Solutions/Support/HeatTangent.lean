module

public import Solutions.Support.RelativeHeat

/-! # A quadratic upper tangent for the negative logarithm of a heat convolution -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {t x y d T s h ξ a : ℝ} {v A : Scalar} {u : Field}

lemma kernel_tangent (ht : 0 < t) (z d a : ℝ) :
    Real.exp (a*d-d^2/(4*t))*((1-a*d)*kernel t z+d*dx kernel t z) ≤ kernel t (z+d) := by
  let r := -z*d/(2*t)-a*d
  have h : (1-a*d)*kernel t z+d*dx kernel t z = (r+1)*kernel t z := by
    rw [dx,kernel_deriv_eq]
    unfold r
    ring
  rw [h]
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Real.add_one_le_exp r) (kernel_nonneg _ _)) (Real.exp_pos _).le) ?_
  rw [kernel,kernel,← mul_assoc,← Real.exp_add,← mul_div_assoc,← Real.exp_add]
  exact le_of_eq (by unfold r; congr 2; field_simp; ring)

lemma Trace.heat_tangent (hv : Trace v) (ht : 0 < t) (x d a : ℝ) :
    Real.exp (a*d-d^2/(4*t))*((1-a*d)*heat t v x+d*convolve (dx kernel) t v x)
      ≤ heat t v (x+d) := by
  have hi := (hv.bdd.heat_int ht x).const_mul (1-a*d)
  have hj := (dx_gaussian.conv_int hv.bdd ht x).const_mul d
  rw [heat,convolve,heat,← integral_const_mul,← integral_const_mul,← integral_add hi hj,
    ← integral_const_mul]
  refine integral_mono ((hi.add hj).const_mul _) (hv.bdd.heat_int ht _) (fun y => ?_)
  simp only [heatTerm,← mul_assoc,← add_mul,show x+d-y = x-y+d by ring]
  exact mul_le_mul_of_nonneg_right (kernel_tangent ht (x-y) d a) (hv.2 y).1

lemma last_tangent (hv : Trace (u ((s-h)*T))) (ht : 0 < T) (hh : 0 < h)
    (A : Scalar) (ξ d a : ℝ) :
    let f := lastHeat A u T s h
    Real.exp (a*(d*T)-(d*T)^2/(4*(h*T)))*((1-a*(d*T))*f (ξ*T)+d*T*deriv f (ξ*T))
      ≤ f ((ξ+d)*T) := by
  intro f
  have hp := mul_pos hh ht
  let m := Real.exp (T*(primitive A s - primitive A (s-h)))
  have hd : deriv f (ξ*T) = m*convolve (dx kernel) (h*T) (u ((s-h)*T)) (ξ*T) :=
    ((hv.bdd.heat_dx hp (ξ*T)).const_mul m).deriv
  rw [hd,add_mul]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (hv.heat_tangent hp (ξ*T) (d*T) a) (Real.exp_pos (T*(primitive A s - primitive A (s-h)))).le)
  unfold f lastHeat m
  ring

lemma last_log_tangent (hv : Trace (u ((s-h)*T))) (ht : 0 < T) (hh : 0 < h)
    {f : Scalar} (he : f = lastHeat A u T s h)
    (hf : 0 < f (ξ*T)) (d : ℝ) :
    -Real.log (f ((ξ+d)*T))/T - (-Real.log (f (ξ*T))/T) - d^2/(4*h) ≤
      d*(-deriv f (ξ*T)/f (ξ*T)) := by
  let a := deriv f (ξ*T)/f (ξ*T)
  have H := last_tangent hv ht hh A ξ d a
  dsimp only at H
  rw [← he,show (1-a*(d*T))*f (ξ*T)+d*T*deriv f (ξ*T) = f (ξ*T) by
    unfold a; field_simp; ring] at H
  have hl := Real.log_le_log (mul_pos (Real.exp_pos _) hf) H
  rw [Real.log_mul (Real.exp_ne_zero _) hf.ne',Real.log_exp] at hl
  rw [show -deriv f (ξ*T)/f (ξ*T) = -a from neg_div _ _]
  rw [show (d*T)^2/(4*(h*T)) = d^2/(4*h)*T by field_simp] at hl
  apply le_of_mul_le_mul_right _ ht
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ ht.ne',div_mul_cancel₀ _ ht.ne']
  linarith only [hl]

end FrontSelection
