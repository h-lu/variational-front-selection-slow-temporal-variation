/- SPDX-License-Identifier: Apache-2.0
Mathematics adapted from Haibo Lu, A variational law for front selection under
slow temporal variation, 27 December 2026, 37-page edition (CC BY 4.0). -/
module

public import Statement
public import Solutions.Support.InteriorFilling
public import Solutions.Support.UpperBounds
public import Solutions.Support.LowerBounds

/-! # Propagation estimates for the variational positions
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

/-- Lemma 5.2. The first assertion allows moving times, including approach
to the terminal slow time from within the physical window. -/
theorem lemma_5_2 :
  ∀ (S : ℝ) (g : Medium) (v : Traces) (u : Fields) (H : Cost),
    Admissible S g → SeedFamily v → Evolves S g v u → Regular H →
    ∀ s ∈ Ioc 0 S, ∀ θ ∈ Ioo (0 : ℝ) 1,
      let y : EReal := ↑(position g H s)
      ((∀ l > (0 : ℝ), upperCost v l ≤ H l) →
        ∀ T t : ℕ → ℝ, Observes T t s → (∀ᶠ i in atTop, t i ∈ Ioc 0 (S*T i)) →
          y ≤ liminf (fun i => scaled u θ (T i) (t i)) atTop) ∧
      ((∀ l > (0 : ℝ), lowerCost v l = H l) → y ≤ limsup (observed u θ s) atTop) := by
  intro S g v u H hg hv hu hH s hs θ hθ y
  constructor
  · intro hh T t ho ht
    exact lower_moving hg hv hu hH hs hθ ho.1 ho.2 ht (upper_supply ho.1 hh)
  intro hh
  refine lower_frequent hg hv hu hH hs hθ (tendsto_id (x := atTop)) ?_
  intro l hl
  simpa [lowerCost,hl] using (hh l hl).le

/-- Lemma 5.3. A seed is not required for the upper bound. -/
theorem lemma_5_3 :
  ∀ (S : ℝ) (g : Medium) (v : Traces) (u : Fields) (H : Cost),
    Admissible S g → (∀ T > (0 : ℝ), Trace (v T)) → Evolves S g v u → Regular H →
    (∀ l > (0 : ℝ), H l ≤ lowerCost v l) →
    ∀ δ > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ T : ℝ in atTop, OutsideSmall S (position g H) u δ ε T := by
  intro S g v u H hg hv hu hH hh δ hδ ε he
  exact upper_all hg hv hu hH hh hδ he

/-- The same estimates on any sequence of scales. The cost bounds use
only that sequence, including the second limsup of Lemma 5.2. -/
theorem sequence_bounds :
  ∀ (S : ℝ) (g : Medium) (v : Traces) (u : Fields) (H : Cost) (T : ℕ → ℝ),
    Admissible S g → (∀ R > (0 : ℝ), Trace (v R)) → Evolves S g v u → Regular H →
    Tendsto T atTop atTop →
    let h := fun l i => scaleCost v (T i) l
    let Y := position g H
    ((∀ l > (0 : ℝ), H l ≤ liminf (h l) atTop) →
      ∀ δ > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ i in atTop, OutsideSmall S Y u δ ε (T i)) ∧
    (SeedFamily v → ∀ s ∈ Ioc 0 S, ∀ θ ∈ Ioo (0 : ℝ) 1,
      ((∀ l > (0 : ℝ), limsup (h l) atTop ≤ H l) →
        ∀ t : ℕ → ℝ, Observes T t s → (∀ᶠ i in atTop, t i ∈ Ioc 0 (S*T i)) →
          ↑(Y s) ≤ liminf (fun i => scaled u θ (T i) (t i)) atTop) ∧
      ((∀ l > (0 : ℝ), liminf (h l) atTop = H l) →
        ↑(Y s) ≤ limsup (fun i => observed u θ s (T i)) atTop)) := by
  intro S g v u H T hg hv hu hH hT h Y
  refine ⟨fun hh δ hδ ε he => upper_moving hg hv hu hH hT hh hδ he,?_⟩
  intro hv' s hs θ hθ
  exact ⟨fun hh t ho ht => lower_moving hg hv' hu hH hs hθ hT ho.2 ht hh,
    fun hh => lower_frequent hg hv' hu hH hs hθ hT (fun l hl => (hh l hl).le)⟩

/-- (5.14), including uniformity on compact slow-time intervals and the
empty-interval convention. -/
theorem interior_filling :
  ∀ (S : ℝ) (g : Medium) (v : Traces) (u : Fields), CommonPath S g v u →
    ∀ l r, SlowWindow S l r → ∀ δ > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ T : ℝ in atTop,
      ∀ s ∈ Icc l r, ∀ x ∈ Icc 0 (T*(upperPath g v s - δ)), |u T (s*T) x - 1| < ε := by
  intro S g v u h l r hw δ hδ ε he
  exact h.filling hw hδ he

end FrontSelection
