/- SPDX-License-Identifier: Apache-2.0
Mathematics adapted from Haibo Lu, A variational law for front selection under
slow temporal variation, 27 December 2026, 37-page edition (CC BY 4.0). -/
module

public import Statement
public import Solutions.Support.RationalCost

/-! # Rational subsequences and exterior cost margins
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

/-- (7.1)–(7.3). Every sequence admits an extraction. Every sequence
already converging at the rationals gives the same path, with no regular-cost
assumption on its left-continuous representative. -/
theorem subsequence_cost :
  ∀ (S : ℝ) (g : Medium) (v : Traces) (u : Fields), CommonPath S g v u →
    (∀ T : ℕ → ℝ, Tendsto T atTop atTop →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ RationalLimits v (T ∘ φ)) ∧
    ∀ T : ℕ → ℝ, RationalLimits v T →
      let H := subCost v T
      let X := upperPath g v
      GeneralCost H ∧ EqOn (position g H) X (Icc 0 S) ∧
      (∀ l > (0 : ℝ), lowerCost v l ≤ H l ∧ H l ≤ upperCost v l ∧
        Tendsto H (𝓝[<] l) (𝓝 (H l)) ∧
        ∀ x : ℕ → ℝ, Tendsto (fun i => x i / T i) atTop (𝓝 l) →
          H l ≤ liminf (fun i => negLog (T i) (ENNReal.ofReal (u (T i) 1 (x i)))) atTop) ∧
      ∀ L R, SlowWindow S L R → ∃ ρ > (0 : ℝ), ∃ δ > (0 : ℝ),
        ∀ s ∈ Icc L R, ∀ l ≥ X s - ρ, ↑(primitive (growth g) s + δ) ≤ lowerCost v l ∧
          lowerCost v l ≤ H l := by
  intro S g v u h
  refine ⟨fun _ ht => rational_subseq v ht,?_⟩
  intro T ht H X
  refine ⟨ht.general h.lower,ht.path h,fun l hl => ?_,fun _ _ hw => ht.margin h hw⟩
  obtain ⟨h₁,h₂⟩ := ht.between h.lower hl.le
  exact ⟨h₁,h₂,subCost_left _ _ hl,fun _ hz => ht.point h hl hz⟩

end FrontSelection
