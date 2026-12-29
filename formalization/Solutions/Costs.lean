/- SPDX-License-Identifier: Apache-2.0
Mathematics adapted from Haibo Lu, A variational law for front selection under
slow temporal variation, 27 December 2026, 37-page edition (CC BY 4.0). -/
module

public import Statement
public import Solutions.Support.Length

/-! # Interval masses and the lower and upper rates
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

/-- Definition 2.1 in ordinary finite-interval integral notation, the
antitone-trace bounds after it, and both extended logarithm conventions.
The supremum is over all real translates, with no attainment assumption. -/
theorem mass_facts :
  (∀ T > (0 : ℝ), negLog T 0 = ⊤ ∧ negLog T ⊤ = ⊥ ∧
    ∀ y > (0 : ℝ), negLog T (ENNReal.ofReal y) = ↑(-Real.log y / T)) ∧
  ∀ v : Scalar, Trace v →
    (∀ x y : ℝ, x ≤ y → IntervalIntegrable v volume x y ∧
      mass v (Icc x y) = ENNReal.ofReal (∫ z in x..y, v z)) ∧
    Antitone (unitMass v) ∧
    ∀ x : ℝ, unitMass v x ≤ 1 ∧
      IsLUB ((fun w => ∫ z in w..(w+1), v z) '' Ici x) (unitMass v x).toReal ∧
      (Antitone v → v (x+1) ≤ (unitMass v x).toReal ∧ (unitMass v x).toReal ≤ v x) := by
  refine ⟨fun T hT => ⟨negLog_zero hT, negLog_top hT, fun _ hy => negLog_ofReal T hy⟩, ?_⟩
  intro v hv
  exact ⟨fun x y h => ⟨hv.intervalIntegrable x y, hv.mass_eq h⟩, unitMass_antitone v,
    fun x => ⟨hv.unitMass_le x, hv.unitMass_lub x, fun h => hv.antitone_bounds h x⟩⟩

/-- Limiting costs after Definition 2.1, including the two extended cases. -/
theorem fixed_costs :
  ∀ v : Scalar, Trace v → 0 ≤ lowerRate v ∧ lowerRate v ≤ upperRate v ∧
    EqOn (lowerCost (fixed v)) (rateCost (lowerRate v)) (Ici 0) ∧
    EqOn (upperCost (fixed v)) (rateCost (upperRate v)) (Ici 0) := by
  intro v hv
  refine ⟨le_liminf_of_le (h := ?_), liminf_le_limsup, ?_, ?_⟩
  · filter_upwards [eventually_gt_atTop 0] with x hx
    exact negLog_nonneg hx (hv.unitMass_le x)
  · intro l hl
    rcases (show 0 ≤ l from hl).eq_or_lt with rfl | h
    · simp [lowerCost, rateCost]
    · rw [rateCost, ite_eq_left h]
      exact (fixed_cost_scaling v h).1
  · intro l hl
    rcases (show 0 ≤ l from hl).eq_or_lt with rfl | h
    · simp [upperCost, rateCost]
    · rw [rateCost, ite_eq_left h]
      exact (fixed_cost_scaling v h).2

/-- Insensitivity to any fixed positive interval length. -/
theorem mass_length :
  ∀ v : Traces, (∀ T > (0 : ℝ), Trace (v T)) → ∀ L > (0 : ℝ), ∀ l > (0 : ℝ),
    let F := fun T : ℝ => negLog T
      (⨆ w : ℝ, ⨆ _ : T*l ≤ w, mass (v T) (Icc w (w+L)))
    liminf F atTop = lowerCost v l ∧ limsup F atTop = upperCost v l := by
  intro v _ L hL l hl
  have h := window_envelopes v l hL zero_lt_one
  have k := window_envelopes v l zero_lt_one hL
  simp only [lowerCost, upperCost, scaleCost, ite_eq_left hl]
  exact ⟨le_antisymm h.1 k.1, le_antisymm h.2 k.2⟩

end FrontSelection
