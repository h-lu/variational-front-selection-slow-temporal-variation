module

public import Solutions.Support.SpaceKato

/-! # Removal of the convex regularization in the spatial inequality -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {φ Z R V S χ : Scalar} {a b x ε : ℝ}

lemma measurable_posGate : Measurable posGate := by
  unfold posGate
  exact Measurable.ite measurableSet_Ioi measurable_const measurable_const

lemma gate_integrable (hab : a ≤ b) (hz : ContinuousOn Z (Icc a b)) (hv : ContinuousOn V (Icc a b)) :
    IntervalIntegrable (fun y => posGate (Z y)*V y) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have hm := measurable_posGate.comp_aemeasurable
    ((hz.mono Ioc_subset_Icc_self).aemeasurable (μ := volume) measurableSet_Ioc)
  exact (hv.integrableOn_Icc.mono_set Ioc_subset_Icc_self).bdd_mul (c := 1) hm.aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (posGate_unit _).1]
      exact (posGate_unit _).2)

namespace SpaceKato

def adjoint (φ R : Scalar) (y : ℝ) := deriv (deriv φ) y - deriv φ y*R y

lemma gate_algebra (f g h r v w z s : ℝ) :
    f*posGate z*(v-s-w*z) + (g*r+f*w-h)*max z 0 =
    posGate z*(f*v) - ((h-g*r)*max z 0 + posGate z*(f*s)) := by
  rw [← posGate_mul]
  ring

lemma lower_limit (hc : Cutoff χ) (φ Z R V S : Scalar) (x : ℝ) :
    Tendsto (fun ε => lower χ ε φ Z R V S x) (𝓝[>] 0)
      (𝓝 (posGate (Z x)*(φ x*V x) -
        (adjoint φ R x*max (Z x) 0 + posGate (Z x)*(φ x*S x)))) := by
  unfold adjoint
  rw [← gate_algebra _ _ _ _ _ (deriv R x)]
  exact (((hc.gate_limit _).const_mul _).mul_const _).add ((hc.smooth_limit _).const_mul _)

lemma lower_bound (hc : Cutoff χ) (he : 0 < ε) (φ Z R V S : Scalar) (x : ℝ) :
    ‖lower χ ε φ Z R V S x‖ ≤ |φ x| * |V x-S x-deriv R x*Z x| +
      |deriv φ x*R x + φ x*deriv R x - deriv (deriv φ) x| * max (Z x) 0 := by
  have h₁ : gateFun χ ε (Z x) ∈ Icc (0:ℝ) 1 := hc.unit _
  have h₂ := hc.smooth_bounds he (Z x)
  rw [Real.norm_eq_abs]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg h₁.1,abs_of_nonneg h₂.1]
  exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _) h₁.2)
    (abs_nonneg _)) (mul_le_mul_of_nonneg_left h₂.2.1 (abs_nonneg _))

namespace Slice
variable (h : Slice a b φ Z R V S)
include h

lemma z_cont : ContinuousOn Z (Icc a b) := fun _ hx => (h.smooth _ hx).continuousAt.continuousWithinAt
lemma r_cont : ContinuousOn R (Icc a b) := fun _ hx => (h.drift _ hx).continuousAt.continuousWithinAt

lemma estimate (hc : Cutoff χ) :
    (∫ y in a..b, posGate (Z y)*(φ y*V y)) ≤
      ∫ y in a..b, adjoint φ R y*max (Z y) 0 + φ y*|S y| := by
  have hφ := h.weight.continuous.continuousOn (s := Icc a b)
  have hφ' := (h.weight.continuous_deriv (by decide)).continuousOn (s := Icc a b)
  have hφ'' := ((h.weight.deriv' (n := 1)).continuous_deriv le_rfl).continuousOn (s := Icc a b)
  have hr' : ContinuousOn (deriv R) (Icc a b) :=
    fun _ hx => ((h.drift _ hx).derivWithin (m := 0) le_rfl).continuousAt.continuousWithinAt
  have hj := h.order
  have hb := (hφ.abs.fun_mul ((h.rate.fun_sub h.source).fun_sub
    (hr'.fun_mul h.z_cont)).abs).fun_add
    ((((hφ'.fun_mul h.r_cont).fun_add (hφ.fun_mul hr')).fun_sub hφ'').abs.fun_mul
      (h.z_cont.sup (continuousOn_const (c := 0))))
  have h₁ := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (F := fun ε => lower χ ε φ Z R V S) (l := 𝓝[>] 0)
    (f := fun y => posGate (Z y)*(φ y*V y) -
      (adjoint φ R y*max (Z y) 0 + posGate (Z y)*(φ y*S y)))
    (μ := volume) _ (Eventually.of_forall fun ε => by
      rw [uIoc_of_le hj]
      exact ((h.lower_cont hc ε).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (eventually_mem_nhdsWithin.mono fun _ he => Eventually.of_forall fun _ _ =>
      lower_bound hc he _ _ _ _ _ _)
    (hb.intervalIntegrable_of_Icc hj) (Eventually.of_forall fun y _ => lower_limit hc _ _ _ _ _ y)
  have h₂ := le_of_tendsto h₁ (eventually_mem_nhdsWithin.mono fun _ he => h.regular hc he)
  have h₃ : ContinuousOn (fun y => adjoint φ R y*max (Z y) 0) (Icc a b) :=
    (hφ''.sub (hφ'.mul h.r_cont)).mul (h.z_cont.sup continuousOn_const)
  have h₄ := (h₃.intervalIntegrable_of_Icc hj).add (gate_integrable hj h.z_cont (hφ.fun_mul h.source))
  rw [intervalIntegral.integral_sub (gate_integrable hj h.z_cont (hφ.fun_mul h.rate)) h₄] at h₂
  refine (sub_nonpos.mp h₂).trans (intervalIntegral.integral_mono_on hj h₄
    ((h₃.fun_add (hφ.fun_mul h.source.abs)).intervalIntegrable_of_Icc hj) ?_)
  intro y hy
  rw [mul_left_comm (posGate _)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((posGate_le _ _).trans (max_le (le_abs_self _) (abs_nonneg _))) (h.pos _ hy))

end Slice

end SpaceKato

end FrontSelection
