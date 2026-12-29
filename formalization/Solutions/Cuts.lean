/- SPDX-License-Identifier: Apache-2.0
Mathematics adapted from Haibo Lu, A variational law for front selection under
slow temporal variation, 27 December 2026, 37-page edition (CC BY 4.0). -/
module

public import Statement
public import Solutions.Support.FastFlight
public import Solutions.Support.CutBudget

/-! # Cutting a linear segment and controlling secants
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

/-- (3.7)–(3.8) on an affordable prefix of a positive-exponent segment.
The slopes w are recomputed on the shorter interval. -/
theorem cut_identity :
  ∀ (S : ℝ) (a : Scalar), 0 < S → ContinuousOn a (Icc 0 S) →
    (∀ v ∈ Icc 0 S, 0 ≤ a v) →
    ∀ r ∈ Icc 0 S, ∀ b ∈ Ioc r S, ∀ h ≥ (0 : ℝ), ∀ lam > (0 : ℝ),
    Chord a r b h lam → ∀ u ∈ Ioo r b, h ≤ primitive a u - primitive a r →
      let w := paidSlope a r u h
      (∀ᵐ v ∂volume.restrict (Icc r u), w v ∈ Icc 0 (lam^2)) ∧
      2*lam*(b-r) - effective a r u h =
        2*lam*(b-u) + 2*(∫ v in r..u, (lam^2 - w v)/(lam + Real.sqrt (w v))) ∧
      (∫ v in r..u, lam^2 - w v) = ∫ v in u..b, a v - lam^2 := by
  intro S a _ ha hn r hr b hb h hh k hk C u hu haff
  have A : GrowthWindow S a := ⟨ha,hn⟩
  have hu' := Ioo_subset_Ioc_self hu
  exact ⟨C.cut_slopes A hr.1 hb.2 hh hu' haff,C.cut_identity A hr.1 hb.2 hh hk hu' haff,
    C.cut_budget A hr.1 hb.2 hh hu'⟩

/-- (3.12) with the actual arrival deficit as error, the secant upper
bound, and the locally uniform right extension (3.13). -/
theorem secant_bounds :
  ∀ (S : ℝ) (a c : Scalar) (H : Cost) (d : ℝ), Geometry S a c → RegularWith H d →
    let Y := path a c H
    let V := velocity a c H
    ∀ s ∈ Ioo 0 S, ∀ ε > (0 : ℝ),
      (∃ δ > (0 : ℝ), ∀ b ∈ Ioc 0 S, ∀ u ∈ Ico 0 b, |u-s| < δ → |b-s| < δ →
        Y b - Y u ≤ (V s + ε)*(b-u) ∧
        ∀ r ∈ Icc 0 u, ∀ l h lam : ℝ, Launch H r l h → Chord a r b h lam →
          (if l = 0 then floorSpeed S c / 2 else d) ≤ lam →
          let error := Y b - launchPoint Y r l - 2*lam*(b-r)
          error ≤ δ → Y b - Y u ≤ (arrival a s lam + ε)*(b-u) + error) ∧
      ∀ gap > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ u ∈ Ioo 0 S, ∀ v ∈ Ioc u S,
        |u-s| < δ → v-u < δ → c u + gap ≤ V u →
          (V u - ε)*(v-u) ≤ Y v - Y u := by
  intro S a c H d hg hH Y V s hs ε hε
  exact ⟨upper_secant_facts hg hH (Ioo_subset_Ioc_self hs) hε,
    fun _ hgap => velocity_extend hg hH hs.1 hgap hε⟩

end FrontSelection
