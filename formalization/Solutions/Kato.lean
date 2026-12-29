/- SPDX-License-Identifier: Apache-2.0
Mathematics adapted from Haibo Lu, A variational law for front selection under
slow temporal variation, 27 December 2026, 37-page edition (CC BY 4.0). -/
module

public import Statement
public import Solutions.Support.KatoLaw
public import Solutions.Support.Reciprocal

/-! # Divergence form and reciprocal-slope comparison
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

/-- Reciprocal divergence form (8.5), derived on a genuine inverse branch. -/
theorem reciprocal_equation :
  ∀ (S T : ℝ) (g : Medium) (v : Scalar) (u x : Field) (O : Set (ℝ × ℝ)),
    Admissible S g → 0 < T → Trace v → Solves S T g v u →
    IsOpen O → O ⊆ Ioo 0 (S*T) ×ˢ univ → InverseOn u x O →
    ∀ Q : Scalar, ContDiff ℝ 2 Q → (∀ y, 0 < Q y) →
      let p := branchSlope u x
      let W := reciprocal p Q
      let D := heightDiffusion p Q
      let b := heightDrift g T p Q
      ∀ t y, (t,y) ∈ O →
        HasDerivAt (fun τ => W τ y)
          (dxx (fun τ z => D τ z * W τ z) t y +
           dx (fun τ z => b τ z * W τ z) t y + slopeSource g T Q t y) t := by
  intro S T g v u x O hg hT hv hu ho hs hi Q hQ hq
  have h : OpenBranch S T g v u x O := ⟨hu.regular hg hT hv,ho,hs,hi⟩
  exact fun _ _ hd => h.reciprocal_equation hQ hq hd

/-- Lemma 8.3. Uniform constants are chosen before N, the time interval,
the solution branch and the comparison slope. The derivative inequality
is almost everywhere in time, with the two-sided case free of boundary order. -/
theorem lemma_8_3 :
  ∀ (S : ℝ) (g : Medium), Admissible S g →
    ∀ (χ : Scalar), Cutoff χ → ∀ oneEnd plus : Bool,
    ∀ m > (0 : ℝ), ∀ B > (0 : ℝ), ∀ ρ > (0 : ℝ), ∀ Y₀ > (0 : ℝ),
    ∀ᶠ γ : ℝ in 𝓝[>] 0, ∃ κ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ A > (0 : ℝ),
    ∀ᶠ N : ℝ in atTop, ∃ φ : Scalar, ContDiff ℝ 2 φ ∧
      (∀ y, 0 < φ y ∧ referenceWeight oneEnd γ y / A ≤ φ y ∧
        φ y ≤ A * referenceWeight oneEnd γ y) ∧
      ∀ T > (0 : ℝ), ∀ L R : ℝ, 0 < L → L < R → R ≤ S*T →
      ∀ (v : Scalar) (u x : Field) (Q : Scalar), Trace v → Solves S T g v u →
      InverseOn u x (Icc L R ×ˢ Icc (-N) N) →
      let p := branchSlope u x
      DriftStrip g T L R N m B ρ Y₀ p Q oneEnd plus →
      let H := positivePart plus (reciprocal p Q)
      let M := weightedMass χ φ oneEnd N H
      ∀ᵐ t ∂volume.restrict (Ioo L R), ∃ d : ℝ, HasDerivAt M d t ∧
        d ≤ -κ * M t + (∫ y in -N..N, φ y * |slopeSource g T Q t y|) +
          C * Real.sqrt (1+N) * Real.exp (-γ*N) := by
  intro S g hg χ hc one plus m hm B hB ρ hr Y hy
  filter_upwards [hg.kato_law hc one hm hB hr hy] with γ hγ
  obtain ⟨κ,C,A,φ,w⟩ := hγ
  refine ⟨κ,w.decay,C,w.error,A,w.factor,?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ)] with N hN
  refine ⟨φ,w.smooth,w.weights,?_⟩
  intro T hT L R hL _ hR v u x Q hv hu hi p hd
  exact w.ae (show KatoRun S T g v u x Q L R N m B ρ Y one plus from
    ⟨⟨hu.regular hg hT hv,hL,hR,hi⟩,hd,hN,hm⟩)

end FrontSelection
