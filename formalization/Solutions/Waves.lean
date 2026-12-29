/- SPDX-License-Identifier: Apache-2.0
Mathematics adapted from Haibo Lu, A variational law for front selection under
slow temporal variation, 27 December 2026, 37-page edition (CC BY 4.0). -/
module

public import Statement
public import Solutions.Support.LateSlope
public import Solutions.Support.UpperSlope

/-! # Frozen waves and reconstruction -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

/-- Lemma 4.2, pp. 12–14, with the root gap (8.7). The slope and its roots are properties of
actual waves. No least speed or slope is an input. -/
theorem lemma_4_2 :
  ∀ (S : ℝ) (g : Medium), Admissible S g →
    WaveLaw S g ∧ SlopeContinuity S g ∧ LateSlopeBound S g ∧
    (∃ m > (0 : ℝ), ∀ s ∈ Icc 0 S, ∀ y, m ≤ leastSlope g s y) ∧
    (∀ s ∈ Icc 0 S, 0 < growth g s → ∀ c > leastSpeed g s,
      betaStar g s * nuMinus (growth g) s c < growth g s ∧
      betaStar g s * nuMinus (growth g) s (leastSpeed g s) = growth g s) ∧
    ∀ s ∈ Icc 0 S, ∀ c ≥ leastSpeed g s,
      let W := profile g s c
      let P := frozenSlope g s c
      (∀ y, W (waveInverse W y) = logistic y ∧ (∃! x, W x = logistic y)) ∧
      SlopeODE g s c P ∧ (∀ v > c, ∀ y, frozenSlope g s v y < P y) ∧
      Tendsto P atBot (𝓝 (leftRoot g s c)) ∧ Tendsto P atTop (𝓝 (rightRoot g s c)) ∧
      (0 < growth g s → leastSpeed g s < c →
        ExponentialEnds P (leftRoot g s c) (rightRoot g s c)) := by
  intro S g hg
  refine ⟨hg.wave_law,hg.slope_continuity,hg.late_slope,hg.star_lower,?_,?_⟩
  · intro s hs ha c hc
    have h := hg.frozen hs
    exact ⟨h.root_gap ha hc,h.beta_product⟩
  intro s hs c hc
  have h := hg.frozen hs
  have hw := h.profile_wave hc
  exact ⟨fun y => ⟨hw.inverse y,hw.inverse_exists y⟩,h.slope hc,fun _ => h.decreasing hc,
    (h.slope hc).left_limit h,h.right_limit hc,h.faster_ends⟩

/-- Reconstruction and the upper-function test used in Lemma 4.2 and Appendix A. -/
theorem reconstruction :
  ∀ (S : ℝ) (g : Medium), Admissible S g → ∀ s ∈ Icc 0 S, ∀ c : ℝ,
    (∀ P, SlopeODE g s c P →
      ∃ W, Wave g s c W ∧ ∀ y, W (∫ z in (0 : ℝ)..y, (P z)⁻¹) = logistic y) ∧
    (∀ Q : Scalar, Differentiable ℝ Q → (∃ M : ℝ, ∀ y, Q y ∈ Ioc 0 M) →
      (∀ y, skew y * Q y + g s (logistic y) / Q y - c ≤ deriv Q y) →
      c ∈ speeds g s) := by
  intro S g hg s hs c
  exact ⟨fun _ hp => hp.reconstruct hg hs, fun _ => (hg.frozen hs).upper_test⟩

end FrontSelection
