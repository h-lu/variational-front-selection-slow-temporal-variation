/- SPDX-License-Identifier: Apache-2.0
Mathematics adapted from Haibo Lu, A variational law for front selection under
slow temporal variation, 27 December 2026, 37-page edition (CC BY 4.0). -/
module

public import Statement
public import Solutions.Support.RightStrip
public import Solutions.Support.EdgeLog
public import Solutions.Support.FrontStrip

/-! # Inversion across the right front and boundary estimates in height -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

/-- Lemma 8.1. Strict decrease on the physical band is a result even for
disconnected initial data. The inverse is the rightmost one in the whole line. -/
theorem lemma_8_1 :
  ∀ (S : ℝ) (g : Medium) (v : Traces) (u : Fields) (T : ℕ → ℝ),
    CommonPath S g v u → RationalLimits v T →
    let X := upperPath g v
    ∀ L R, SlowWindow S L R →
      ∃ γ > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ m > (0 : ℝ), ∃ C > (0 : ℝ),
        ∀ᶠ i in atTop,
          let w := u (T i)
          let J := Icc (L*T i) (R*T i)
          let B := Icc (-(δ*T i)) (δ*T i)
          InverseOn w (rightInverse w) (J ×ˢ B) ∧
          ∀ t ∈ J,
            (∀ x, |x / T i - X (t / T i)| ≤ γ → dx w t x < 0) ∧
            ∀ y ∈ B, InvertibleAt w t y ∧ |rightInverse w t y / T i - X (t / T i)| ≤ γ ∧
              rightSlope w t y ∈ Icc m (C * Real.sqrt (1 + |y|)) := by
  intro S g v u T hc ht X L R hw
  obtain ⟨γ,hγ,δ,hδ,m,hm,C,hC,h⟩ := hc.strip ht hw
  exact ⟨γ,hγ,δ,hδ,m,hm,C,hC,h.mono fun _ hi =>
    ⟨hi.inv,fun t h => ⟨hi.neg t h,hi.level t h⟩⟩⟩

/-- (8.3) at height coordinate δT. Choose a small window, then a small
fixed δ, then the scale, uniformly over the window. -/
theorem edge_slope :
  ∀ (S : ℝ) (g : Medium) (v : Traces) (u : Fields) (T : ℕ → ℝ),
    CommonPath S g v u → RationalLimits v T →
    let X := upperPath g v
    ∀ s ∈ Ioo 0 S, DifferentiableAt ℝ X s → 0 < growth g s →
      let n := nuMinus (growth g) s (deriv X s)
      ∀ η > (0 : ℝ), ∀ᶠ σ : ℝ in 𝓝[>] 0, ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ᶠ i in atTop,
        ∀ t : ℝ, |t / T i - s| ≤ σ →
          let y := δ*T i
          let p := rightSlope (u (T i)) t y
          InvertibleAt (u (T i)) t y ∧ n-η < p ∧ (leastSpeed g s < deriv X s → p < n+η) := by
  intro S g v u T hc ht X s hs hd _ n η he
  obtain ⟨E⟩ := ExteriorWindow.exists_window hc ht
    (show SlowWindow S (s/2) S from ⟨half_pos hs.1,(half_lt_self hs.1).le.trans hs.2.le,le_rfl⟩)
  exact E.at_height hs ⟨half_lt_self hs.1,hs.2⟩ hd he

/-- Lemma 8.2, with Y₀ chosen before σ, δ and T. No positive-growth
hypothesis at s is needed for this one-sided estimate. -/
theorem lemma_8_2 :
  ∀ (S : ℝ) (g : Medium) (v : Traces) (u : Fields) (T : ℕ → ℝ),
    CommonPath S g v u → RationalLimits v T →
    ∀ s ∈ Ioo 0 S, DifferentiableAt ℝ (upperPath g v) s →
      ∀ η > (0 : ℝ), ∃ Y₀ : ℝ, ∀ᶠ σ : ℝ in 𝓝[>] 0, ∀ᶠ δ : ℝ in 𝓝[>] 0,
        ∀ᶠ i in atTop, ∀ t : ℝ, |t / T i - s| ≤ σ → ∀ y ∈ Icc Y₀ (δ*T i),
          InvertibleAt (u (T i)) t y ∧ rightSlope (u (T i)) t y ≤ betaStar g s + η := by
  intro S g v u T hc ht s hs _ η hη
  exact hc.right_strip ht hs hη

end FrontSelection
