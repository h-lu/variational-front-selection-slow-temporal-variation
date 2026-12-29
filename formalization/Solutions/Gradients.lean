/- SPDX-License-Identifier: Apache-2.0
Mathematics adapted from Haibo Lu, A variational law for front selection under
slow temporal variation, 27 December 2026, 37-page edition (CC BY 4.0). -/
module

public import Statement
public import Solutions.Support.CrossingOrder
public import Solutions.Support.LogGradient
public import Solutions.Support.SlopeIdentities
public import Solutions.Support.KernelBounds

/-! # Gradient estimates and slope comparisons
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

/-- The heat gradient estimate (4.4) for any measurable input between zero and one. -/
theorem kernel_gradient :
  ∃ C > (0 : ℝ), ∀ v : Scalar, Trace v → ∀ h > (0 : ℝ), ∀ x : ℝ, ∀ b ∈ Ioc (0 : ℝ) 1,
    heat h v x ≤ b →
      let k := fun y => |deriv (kernel h) (x-y)| * v y
      Integrable k ∧ (∫ y, k y) ≤ C / Real.sqrt h * b * Real.sqrt (1 + |Real.log b|) := by
  exact ⟨10,by norm_num,fun _ hv _ ht x _ hb h => hv.kernel_gradient ht x hb.1 h⟩

/-- Differential identities (4.5) and (8.2) at all intermediate heights.
The positive test is arbitrary. A common L for both comparisons exists
even on intervals of zero linear growth. -/
theorem slope_identities :
  ∀ (S : ℝ) (g : Medium), Admissible S g →
    (∃ L > (0 : ℝ), ∃ m > (0 : ℝ), ∀ s ∈ Icc 0 S, ∀ z ∈ unitI,
      m ≤ derivWithin (g s) unitI z + L*g s z) ∧
    ∀ T > (0 : ℝ), ∀ (v : Scalar) (u : Field), Trace v → Solves S T g v u →
    ∀ F : Scalar, ContDiff ℝ 2 F → (∀ z ∈ Ioo (0 : ℝ) 1, 0 < F z) →
    ∀ t ∈ Ioo 0 (S*T), ∀ x, u t x ∈ Ioo (0 : ℝ) 1 →
      let z := u t x
      let f := reaction g (t/T)
      let w := slopeDefect u F
      let R := slopeRatio u F
      let h := deriv (fun y => f y / F y) z
      let F₂ := deriv (deriv F) z
      ContDiffAt ℝ 2 (w t) x ∧ ContDiffAt ℝ 2 (R t) x ∧
      HasDerivAt (fun τ => w τ x)
        (dxx w t x + (deriv f z + F₂*(w t x + 2*F z))*w t x + (F z)^2*(h + F₂)) t ∧
      HasDerivAt (fun τ => R τ x)
        (dxx R t x - 2*deriv F z*R t x*dx R t x + R t x*F z*(h + F₂*(R t x)^2)) t := by
  intro S g hg
  refine ⟨hg.slope_weight,?_⟩
  intro T hT v u hv hu F hF hpos t ht x hz
  exact (hu.regular hg hT hv).identities hF ht hz (hpos _ hz).ne'

/-- Lemma 4.1. Constants are chosen before the scale, trace or crossing.
Constant-in-s fields are included. -/
theorem lemma_4_1 :
  ∀ (S : ℝ) (g : Medium), Admissible S g →
    ∃ C > (0 : ℝ), ∃ m > (0 : ℝ), ∀ T > (0 : ℝ),
      (∀ (v : Scalar) (u : Field), Trace v → Solves S T g v u →
        ∀ t ∈ Icc 1 (S*T), ∀ x : ℝ,
          (∀ z ∈ ({u t x, 1 - u t x} : Set ℝ), z ∈ Ioo (0 : ℝ) 1 →
            |dx u t x| ≤ C * z * Real.sqrt (1 + |Real.log z|)) ∧
          ∀ y, u t x = logistic y → |slopeAt u t x y| ≤ C * Real.sqrt (1 + |y|)) ∧
      ∀ w : Field, Solves S T g step w → ∀ t ∈ Ioc 0 (S*T),
        StrictAnti (w t) ∧ Tendsto (w t) atBot (𝓝 1) ∧ Tendsto (w t) atTop (𝓝 0) ∧
        ∀ y : ℝ, (∃! x, w t x = logistic y) ∧ ∀ x, w t x = logistic y →
          m ≤ slopeAt w t x y ∧
          ∀ (v : Scalar) (u : Field), Trace v → Solves S T g v u →
            ∀ z, u t z = w t x → -dx u t z ≤ -dx w t x := by
  intro S g hg
  obtain ⟨L,hF⟩ := hg.extension
  have hK : 0 < (Real.exp L)^2*Real.sqrt (4*Real.pi) := by positivity
  obtain ⟨F,m,q⟩ := hg.step_trial hK
  refine ⟨4*gradientConstant L,mul_pos (by norm_num) (gradientConstant_pos hF.pos),
    m,q.pos,fun T hT => ⟨?_,?_⟩⟩
  · exact fun _ _ hv hu _ ht x => (hu.regular hg hT hv).gradient_estimate hF ht x
  intro w hw t ht
  have p := hw.regular hg hT step_trace
  refine ⟨p.step_strict ht,(p.step_ends ht).1,(p.step_ends ht).2,fun y =>
    ⟨p.step_height ht y,fun x hx => ⟨q.at_height p hF rfl ht hx,?_⟩⟩⟩
  exact fun _ _ hv hu _ he => p.step_steepest (hu.regular hg hT hv) ht he

end FrontSelection
