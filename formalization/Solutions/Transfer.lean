/- SPDX-License-Identifier: Apache-2.0
Mathematics adapted from Haibo Lu, A variational law for front selection under
slow temporal variation, 27 December 2026, 37-page edition (CC BY 4.0). -/
module

public import Statement
public import Solutions.Support.SlopeUpgrade

/-! # Compact slope and slope derivative limits at the rightmost front -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

/-- Final slope convergence of §8 on growing inverse strips. At each fixed
compact height interval both orders converge there. No global inverse for a
finite scale is required. -/
theorem slope_limit :
  ∀ (S : ℝ) (g : Medium) (v : Traces) (u : Fields), CommonPath S g v u →
    let X := upperPath g v
    ∀ s ∈ Ioo 0 S, DifferentiableAt ℝ X s →
      let c := deriv X s
      let P := frozenSlope g s c
      (growth g s = 0 → c = leastSpeed g s ∧ exponents (growth g) (leastSpeed g) (lowerCost v) s = ∅) ∧
      ∀ T t : ℕ → ℝ, Observes T t s →
        ∀ K > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ i in atTop,
          let p := rightSlope (u (T i)) (t i)
          ∀ y ∈ Icc (-K) K, InvertibleAt (u (T i)) (t i) y ∧
            DifferentiableAt ℝ p y ∧ |p y - P y| + |deriv p y - deriv P y| < ε := by
  intro S g v u hc X s hs hd c P
  refine ⟨hc.flat_speed hs hd,?_⟩
  intro T t ho K hK ε hε
  exact hc.of_observed hs hd ho (P := fun R τ =>
    ∀ y ∈ Icc (-K) K, InvertibleAt (u R) τ y ∧
      DifferentiableAt ℝ (rightSlope (u R) τ) y ∧
      |rightSlope (u R) τ y-P y|+|deriv (rightSlope (u R) τ) y-deriv P y| < ε)
    (fun h => h.c1_limit hK hε)

end FrontSelection
