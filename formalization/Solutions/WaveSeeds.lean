/- SPDX-License-Identifier: Apache-2.0
Mathematics adapted from Haibo Lu, A variational law for front selection under
slow temporal variation, 27 December 2026, 37-page edition (CC BY 4.0). -/
module

public import Statement
public import Solutions.Support.SeedMove

/-! # Pushed-wave truncation and propagation along frozen speeds
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

/-- A strictly slower translating lower profile. Its cutoff is on the right,
and the residual is tested where the profile is positive. -/
theorem pushed_estimate :
  ∀ (S : ℝ) (g : Medium), Admissible S g → ∀ s ∈ Icc 0 S,
    let c := leastSpeed g s
    let W := profile g s c
    2 * Real.sqrt (growth g s) < c →
    ∀ ε > (0 : ℝ), ∃ v ∈ Ioo (max 0 (c-ε)) c,
      ∃ ψ : Scalar, ContDiff ℝ ∞ ψ ∧ (∀ x, 0 < ψ x) ∧
      (∀ᶠ x in atBot, ψ x = 1) ∧ (∀ᶠ x in atTop, ψ x = Real.exp (-c*x/2)) ∧
      ∀ᶠ δ : ℝ in 𝓝[>] 0,
        let V := pushedTrial W ψ δ
        0 < V 0 ∧ (∃ z < (1 : ℝ), ∀ x, V x ∈ Icc 0 z) ∧ (∀ᶠ x in atTop, V x = 0) ∧
        ∀ᶠ r in 𝓝[Icc 0 S] s, ∀ x, 0 < V x →
          ContDiffAt ℝ 2 V x ∧ 0 < deriv (deriv V) x + v*deriv V x + reaction g r (V x) := by
  exact pushed_estimate_proof

/-- Propagation over a wave segment with an arbitrarily small displacement
error after division by T, without a half-line lower bound on the data. -/
theorem wave_seed :
  ∀ (S : ℝ) (g : Medium), Admissible S g →
    ∀ r ∈ Icc 0 S, ∀ b ∈ Ioc r S, ∀ R > (0 : ℝ), ∀ m > (0 : ℝ), ∀ ε > (0 : ℝ),
      ∃ R' > (0 : ℝ), ∃ m' > (0 : ℝ), ∀ᶠ T : ℝ in atTop,
        ∀ (w : Scalar) (u : Field), Trace w → Solves S T g w u → ∀ x₀ : ℝ,
          Seed u (r*T) x₀ R m →
          ∃ x, Seed u (b*T) x R' m' ∧
            |(x-x₀)/T - ∫ s in r..b, leastSpeed g s| < ε := by
  exact wave_seed_proof

end FrontSelection
