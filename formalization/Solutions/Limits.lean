/- SPDX-License-Identifier: Apache-2.0
Mathematics adapted from Haibo Lu, A variational law for front selection under
slow temporal variation, 27 December 2026, 37-page edition (CC BY 4.0). -/
module

public import Statement
public import Solutions.Support.SelectionLaw

/-! # The single-cost specialization with a possible jump at zero -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

/-- The single-cost specialization for arbitrary families, including those
with a positive jump at zero. No assertion of equality on physical scales. -/
theorem single_cost_limit :
  ∀ (S : ℝ) (g : Medium) (v : Traces) (H : Cost),
    Admissible S g → SeedFamily v → Regular H → HasCost v H →
      let Y := position g H
      OnWindow S g v (fun u =>
        AllHeights u (Ioc 0 S) Y ∧ UniformPosition S v u Y ∧ SelectsWave g u Y (Ioo 0 S)) := by
  intro S g v H hg hv hr h
  exact h.limits hg hv hr

end FrontSelection
