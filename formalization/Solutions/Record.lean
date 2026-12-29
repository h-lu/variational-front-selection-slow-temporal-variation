/- SPDX-License-Identifier: Apache-2.0
Mathematics adapted from Haibo Lu, A variational law for front selection under
slow temporal variation, 27 December 2026, 37-page edition (CC BY 4.0). -/
module

public import Statement
public import Solutions.Support.RecordReturn

/-! # A constant exponent and nonmonotone growth
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

/-- Theorem 9.1, p. 27. No monotonicity assumption on growth.
The maximum of a in the denominator is taken over the given time range. -/
theorem theorem_9_1 :
  ∀ (S b : ℝ) (g : Medium), Admissible S g → Branch S g (fun _ => b) →
    let a := growth g
    let C := continued a (fun _ => b)
    let M := excess a b
    let W := stepPath g
    let aMax := sSup (a '' Icc 0 S)
    IsGreatest (a '' Icc 0 S) aMax ∧
    (∀ s ∈ Ioc 0 S,
      IsGreatest ((fun v => primitive a v - b^2*v) '' Icc 0 s) (M s) ∧
      (M s)^2 / (b * (b + Real.sqrt aMax)^2 * s) ≤ C s - W s ∧
      (W s = C s ↔ M s = 0)) ∧
    EqOn (ratePath g (↑b)) C (Icc 0 S) := by
  intro S b g hg hb a C M W aMax
  have hb0 : 0 < b := hb.pos 0 (left_mem_Icc.mpr hg.1.le)
  refine ⟨window_max hg.growth_continuous hg.1.le, ?_, ?_⟩
  · intro s hs
    exact ⟨Record.maximum hg.growth_continuous b (Ioc_subset_Icc_self hs),
      Record.sharp_deficit hg hb hs,Record.step_iff hg hb hs⟩
  · intro s hs
    refine le_antisymm (Record.priced_upper hg hb hs)
      (Record.persists hg hb (rate_floor hb0) hs ?_)
    intro t _ l hl _
    rw [rateCost,ite_eq_left hl,EReal.coe_mul]

end FrontSelection
