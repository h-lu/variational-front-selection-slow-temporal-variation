/- SPDX-License-Identifier: Apache-2.0
Mathematics adapted from Haibo Lu, A variational law for front selection under
slow temporal variation, 27 December 2026, 37-page edition (CC BY 4.0). -/
module

public import Statement
public import Solutions.Support.ExteriorMinorant

/-! # Exterior duality and a spatial minorant
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

/-- Lemma 7.1. Continuity on the band including its outer edge and the
minorant (7.6) at interior spatial points. -/
theorem lemma_7_1 :
  ∀ (S : ℝ) (g : Medium) (v : Traces) (u : Fields) (T : ℕ → ℝ),
    CommonPath S g v u → RationalLimits v T →
    let a := growth g
    let X := upperPath g v
    let H := subCost v T
    let I := exteriorRate a X H
    ∀ L R, SlowWindow S L R → ∃ z > (0 : ℝ),
      ExteriorMinima a X H L R z ∧
      ContinuousOn (Function.uncurry I)
        {p : ℝ × ℝ | p.1 ∈ Icc L R ∧ p.2 - X p.1 ∈ Ioc 0 z} ∧
      ∀ s ∈ Icc L R, ∀ ξ : ℝ, ξ - X s ∈ Ioc 0 z →
        IsGLB (dualCosts a X H s ξ) (I s ξ) ∧
        (∀ r l h, Emission X H s r l h →
          IsLUB (dualPayoff a X s ξ r l '' {k | Weight r s k}) (dual a X s ξ r l h - h)) ∧
        (ξ - X s < z → ∃ μ : Scalar,
          (∀ᶠ b in 𝓝 0, I s ξ + μ b * b ≤ I s (ξ+b)) ∧
          Tendsto (fun b => Metric.infDist (μ b) (halfSlopes a X H s ξ)) (𝓝 0) (𝓝 0)) := by
  intro S g v u T hc hT a X H I L R hw
  obtain ⟨E⟩ := ExteriorWindow.exists_window hc hT hw
  refine ⟨E.z,E.width,E.minima,E.cost_cont,?_⟩
  intro s hs ξ hx
  have hi : E.inside s ξ := ⟨hs,hx⟩
  exact ⟨E.dual_glb hi,fun _ _ _ e => E.payoff_lub (E.window hs).2 e ξ,E.minorant hi⟩

end FrontSelection
