/- SPDX-License-Identifier: Apache-2.0
Mathematics adapted from Haibo Lu, A variational law for front selection under
slow temporal variation, 27 December 2026, 37-page edition (CC BY 4.0). -/
module

public import Statement
public import Solutions.Support.SelectionLaw

/-! # Selection for measurable traces and the step specialization -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

/-- Theorem 2.3, p. 6. The deterministic velocity clauses apply to
every regular H regardless of agreement. -/
theorem theorem_2_3 :
  ∀ (S : ℝ) (g : Medium) (v : Traces),
    Admissible S g → SeedFamily v → RegularTails v →
    let X := upperPath g v
    let Z := lowerPath g v
    WaveLaw S g ∧
    (∀ s ∈ Icc 0 S, Z s ≤ X s) ∧
    (∀ H : Cost, Regular H → PathLaw S (growth g) (leastSpeed g) H) ∧
    OnWindow S g v (fun u =>
      Envelopes S u X Z ∧
      (OneHeight u (Ioc 0 S) ↔ Agreement S g v) ∧
      (Agreement S g v → AllHeights u (Ioc 0 S) X ∧
        UniformPosition S v u X ∧ SelectsWave g u X (Ioo 0 S))) := by
  intro S g v hg hv hr
  exact hg.selection hv hr

/-- Step specialization of Theorem 2.3, with actual infinite unit-mass cost. -/
theorem step_selection :
  ∀ (S : ℝ) (g : Medium), Admissible S g →
    EqOn (lowerCost (fixed step)) stepCost (Ici 0) ∧
    EqOn (upperCost (fixed step)) stepCost (Ici 0) ∧ StepExperiment S g := by
  intro S g hg
  obtain ⟨hl,hu⟩ := step_has_cost.envelopes (by simp [stepCost])
  exact ⟨hl,hu,hg.step_experiment⟩

end FrontSelection
