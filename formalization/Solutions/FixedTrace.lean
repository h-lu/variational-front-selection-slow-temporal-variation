/- SPDX-License-Identifier: Apache-2.0
Mathematics adapted from Haibo Lu, A variational law for front selection under
slow temporal variation, 27 December 2026, 37-page edition (CC BY 4.0). -/
module

public import Statement
public import Solutions.Support.FixedMotion

/-! # The all-time fixed-trace criterion -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

/-- Theorem 6.2, p. 18. All-time convergence for a single fixed height.
The positive-growth assumption is existential and the rates may be infinite. -/
theorem theorem_6_2 :
  ∀ (g : Medium) (v : Scalar), GlobalMedium g →
    (∃ s ≥ (0 : ℝ), growth g s ≠ 0) → Seeded v →
    let W := ratePath g (lowerRate v)
    OnAxis g (fixed v) (fun u =>
      (OneHeight u (Ioi 0) ↔ RateCriterion g v) ∧
      (RateCriterion g v →
        AllHeights u (Ioi 0) W ∧
        (EqOn W (stepPath g) (Ici 0) ↔ criticalRate g ≤ lowerRate v) ∧
        ∀ S > (0 : ℝ), UniformPosition S (fixed v) u W ∧ SelectsWave g u W (Ioo 0 S))) := by
  intro g v hg h₀ hv W
  apply hg.on_axis hv.family.trace
  intro u hu
  refine ⟨⟨hg.rate_necessary h₀ hv hu,fun h => (hg.fixed_heights hv hu h).one⟩,?_⟩
  intro h
  refine ⟨hg.fixed_heights hv hu h,hg.step_iff h.1,fun S hS => ?_⟩
  have hc := hg.fixed_flow hv hu h hS
  unfold W
  rw [← hv.1.upper_eq]
  exact ⟨hc.uniform,hc.selects⟩

end FrontSelection
