/- SPDX-License-Identifier: Apache-2.0
Mathematics adapted from Haibo Lu, A variational law for front selection under
slow temporal variation, 27 December 2026, 37-page edition (CC BY 4.0). -/
module

public import Statement
public import Solutions.Support.ExampleDeparture
public import Solutions.Support.SelectionLaw

/-! # Early, immediate and delayed departure for the three noncubic paths -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

/-- Corollary 9.4, pp. 29–30. The three paths are real functions on [0,1].
All data, the coefficient construction, frozen crossing and step motion
are included. The speed signs are stated on the intervals in the proof. -/
theorem corollary_9_4 :
  ∀ κ ∈ ({(4:ℝ)/5, 1/4, 0} : Set ℝ),
    let a := exampleGrowth
    let b := exampleExponent κ
    let C := continued a b
    let c := branchSpeed a b
    (∀ s ∈ unitI, Perturbation (a s) (b s) (exampleH s)) ∧
    ∃ B : Scalar, ExampleCoefficient κ B ∧ ContDiffOn ℝ ∞ B unitI ∧
      (∀ B', ExampleCoefficient κ B' → EqOn B' B unitI) ∧
      let g := exampleG B
      let X := stepPath g
      Admissible 1 g ∧ Branch 1 g b ∧ FrozenCrossing 1 a b (2/5) ∧ StepExperiment 1 g ∧
      (κ = 4/5 → Early 1 (2/5) a b X) ∧
      (κ = 1/4 → ContinuousDeparture X C c (2/5) ∧
        ∀ s ∈ Ioo (2/5 : ℝ) (3/5), DifferentiableAt ℝ X s ∧ c s < deriv X s) ∧
      (κ = 0 → ContinuousDeparture X C c (4/5) ∧
        ∀ s ∈ Ioo (4/5 : ℝ) 1, DifferentiableAt ℝ X s ∧ deriv X s < c s) := by
  intro κ hκ a b C c
  obtain ⟨B,hB⟩ := Three.coefficient hκ
  have hg := Three.medium hκ hB
  refine ⟨fun _ hs => Three.perturbation hκ hs,B,hB,Three.smooth hκ hB,
    fun _ => Three.unique hκ hB,?_⟩
  intro g X
  refine ⟨hg,Three.branch hκ hB,Three.crossing hκ,hg.step_experiment,?_,?_,?_⟩
  · rintro rfl
    exact Three.early hB
  · rintro rfl
    exact Three.immediate hB
  rintro rfl
  exact Three.delayed hB

end FrontSelection
