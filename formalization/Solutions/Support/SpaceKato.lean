module

public import Solutions.Support.Gate

/-! # A one-dimensional Kato inequality tested against a weight -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

namespace SpaceKato

variable {φ Z R V S χ : Scalar} {a b x ε : ℝ}

/-- V is the prescribed rate of change in time. Z is the signed product DW. -/
structure Slice (a b : ℝ) (φ Z R V S : Scalar) : Prop where
  order : a ≤ b
  weight : ContDiff ℝ 2 φ
  pos : ∀ y ∈ Icc a b, 0 ≤ φ y
  smooth : ∀ y ∈ Icc a b, ContDiffAt ℝ 2 Z y
  drift : ∀ y ∈ Icc a b, ContDiffAt ℝ 1 R y
  rate : ContinuousOn V (Icc a b)
  source : ContinuousOn S (Icc a b)
  eqn : ∀ y ∈ Icc a b, V y = deriv (deriv Z) y + deriv (fun z => R z*Z z) y + S y
  left : φ a = 0 ∧ deriv φ a = 0 ∨ Z a ≤ 0
  right : φ b = 0 ∧ deriv φ b = 0 ∨ Z b ≤ 0

def boundary (χ : Scalar) (ε : ℝ) (φ Z R : Scalar) (x : ℝ) :=
  φ x*gateFun χ ε (Z x)*deriv Z x +
    (φ x*R x - deriv φ x)*posSmooth χ ε (Z x)

def lower (χ : Scalar) (ε : ℝ) (φ Z R V S : Scalar) (x : ℝ) :=
  φ x*gateFun χ ε (Z x)*(V x-S x-deriv R x*Z x) +
    (deriv φ x*R x + φ x*deriv R x - deriv (deriv φ) x)*posSmooth χ ε (Z x)

lemma boundary_zero (hc : Cutoff χ) (he : 0 < ε) (R : Scalar)
    (h : φ x = 0 ∧ deriv φ x = 0 ∨ Z x ≤ 0) :
    boundary χ ε φ Z R x = 0 := by
  rcases h with h|h
  · simp [boundary,h.1,h.2]
  simp [boundary,hc.gate_eq_zero he h,hc.smooth_zero he h]

namespace Slice
variable (h : Slice a b φ Z R V S)
include h

lemma flux (hc : Cutoff χ) (he : 0 < ε) (hx : x ∈ Icc a b) :
    DifferentiableAt ℝ (boundary χ ε φ Z R) x ∧
    lower χ ε φ Z R V S x ≤ deriv (boundary χ ε φ Z R) x := by
  have hφ := has_first (h.weight.contDiffAt (x := x))
  have hz := has_first (h.smooth _ hx)
  have hr := ((h.drift _ hx).differentiableAt one_ne_zero).hasDerivAt
  have h₁ := (hc.gate_deriv ε _).comp x hz
  have h₂ := (hc.smooth_deriv ε _).comp x hz
  have h₃ := ((hφ.fun_mul h₁).fun_mul (has_second (h.smooth _ hx))).fun_add
    (((hφ.fun_mul hr).fun_sub (has_second h.weight.contDiffAt)).fun_mul h₂)
  have h₄ := mul_nonneg (mul_nonneg (h.pos _ hx)
    ((hc.gate_mono he).deriv_nonneg (x := Z x))) (sq_nonneg (deriv Z x))
  refine ⟨h₃.differentiableAt,?_⟩
  unfold boundary lower
  simp only [Function.comp_def] at h₃
  rw [h₃.deriv,h.eqn x hx,(hr.fun_mul hz).deriv]
  linarith only [h₄]

lemma lower_cont (hc : Cutoff χ) (ε : ℝ) :
    ContinuousOn (lower χ ε φ Z R V S) (Icc a b) := by
  have hφ := h.weight.continuous
  have hφ' := h.weight.continuous_deriv (by decide)
  have hφ'' := (h.weight.deriv' (n := 1)).continuous_deriv le_rfl
  have hz : ContinuousOn Z (Icc a b) := fun _ hx => (h.smooth _ hx).continuousAt.continuousWithinAt
  have hr : ContinuousOn R (Icc a b) := fun _ hx => (h.drift _ hx).continuousAt.continuousWithinAt
  have hr' : ContinuousOn (deriv R) (Icc a b) :=
    fun _ hx => ((h.drift _ hx).derivWithin (m := 0) le_rfl).continuousAt.continuousWithinAt
  have hf : Continuous (posSmooth χ ε) :=
    continuous_iff_continuousAt.mpr fun _ => (hc.smooth_deriv ε _).continuousAt
  exact ((hφ.continuousOn.mul ((hc.cont_gate ε).comp_continuousOn hz)).mul
    ((h.rate.sub h.source).sub (hr'.mul hz))).add
    (((hφ'.continuousOn.mul hr).add (hφ.continuousOn.mul hr')).sub
      hφ''.continuousOn |>.mul (hf.comp_continuousOn hz))

lemma regular (hc : Cutoff χ) (he : 0 < ε) :
    (∫ y in a..b, lower χ ε φ Z R V S y) ≤ 0 := by
  have hf {z : ℝ} (hz : z ∈ Icc a b) := h.flux hc he hz
  have he' := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le
    (g := boundary χ ε φ Z R) (g' := deriv (boundary χ ε φ Z R)) h.order
    (fun _ hx => (hf hx).1.continuousAt.continuousWithinAt)
    (fun _ hx => (hf (Ioo_subset_Icc_self hx)).1.hasDerivAt.hasDerivWithinAt)
    (h.lower_cont hc ε).integrableOn_Icc
    (fun _ hx => (hf (Ioo_subset_Icc_self hx)).2)
  rwa [boundary_zero hc he R h.right,boundary_zero hc he R h.left,sub_self] at he'

end Slice

end SpaceKato

end FrontSelection
