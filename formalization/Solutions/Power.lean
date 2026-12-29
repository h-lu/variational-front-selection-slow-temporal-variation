/- SPDX-License-Identifier: Apache-2.0
Mathematics adapted from Haibo Lu, A variational law for front selection under
slow temporal variation, 27 December 2026, 37-page edition (CC BY 4.0). -/
module

public import Statement
public import Solutions.Support.PowerLinear
public import Solutions.Support.SelectionLaw

/-! # Three regimes for the power-law ramp -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

/-- The three regimes of the analytical example (9.9) for the step.
This example is separate from the noncubic paths of Corollary 9.4. -/
theorem power_ramp :
  ∀ α > (0 : ℝ),
    let a := powerGrowth α
    let b := powerExponent α
    let g := powerG α
    let C := continued a b
    let X := stepPath g
    let e := ((1+α)/2)^(1/α)
    GlobalMedium g ∧ (∀ S > (0 : ℝ), Branch S g b ∧ StepExperiment S g) ∧
    (∀ S > (1 : ℝ), FrozenCrossing S a b 1) ∧
    (α < 1 → ∀ S > (1 : ℝ), Early S 1 a b X) ∧
    (α = 1 → EqOn X C (Icc 0 1) ∧ EqOn X (linear a 0) (Ici 1) ∧
      (∀ r ∈ Icc (0 : ℝ) 1, C r + linear a r 1 = C 1) ∧
      departure (Ici 0) X C = 1 ∧ HasDerivWithinAt X 2 (Iio 1) 1 ∧
      HasDerivWithinAt X (3/Real.sqrt 2) (Ioi 1) 1) ∧
    (1 < α → 1 < e ∧ EqOn X C (Icc 0 1) ∧ departure (Ici 0) X C = 1 ∧
      HasDerivAt X 2 1 ∧ ContinuousAt (deriv X) 1 ∧
      (∀ s ≥ e, StepLaunch g 0 s ∧ X s = linear a 0 s) ∧
      ∃ r : Scalar, StrictAntiOn r (Ioo 1 e) ∧ Tendsto r (𝓝[>] 1) (𝓝 1) ∧
        Tendsto r (𝓝[<] e) (𝓝 0) ∧
        ∀ s ∈ Ioo 1 e, UniqueRoot (Ioo 0 1) (fun v => testG a b v s) (r s) ∧
          StepLaunch g (r s) s ∧ chordRoot a (r s) s = b (r s) ∧
          b (r s) < b s ∧ b s < Real.sqrt (a s) ∧
          C s < X s ∧ linear a 0 s < X s ∧
          DifferentiableAt ℝ X s ∧ branchSpeed a b s < deriv X s) := by
  intro α hα a b g C X e
  have hg := Power.medium hα
  refine ⟨hg,fun S hS => ⟨Power.branch hα _,(hg _ hS).step_experiment⟩,
    fun _ hS => Power.crossing hα hS,fun h _ hS => Power.early hα h hS,?_,Power.late⟩
  intro h
  subst α
  have hl := Power.linear_pre
  have hr := Power.linear_post
  have hf := Power.flat
  have hd := Power.linear_corner
  rw [Power.growth_eq] at hl hr hf hd
  exact ⟨hl,hr,hf,hd⟩

end FrontSelection
