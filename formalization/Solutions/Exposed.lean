/- SPDX-License-Identifier: Apache-2.0
Mathematics adapted from Haibo Lu, A variational law for front selection under
slow temporal variation, 27 December 2026, 37-page edition (CC BY 4.0). -/
module

public import Statement
public import Solutions.Support.Exposed
public import Solutions.Support.WaveLaw

/-! # Uniqueness of the maximizing pair at a strict record
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

/-- Lemma 6.1 and the strict record (6.1). Both coordinates of the maximizing pair are forced. -/
theorem lemma_6_1 :
  ∀ (S : ℝ) (g : Medium) (v : Traces), Admissible S g → SeedFamily v →
    RegularTails v → ¬ Agreement S g v →
    let F := OptimalPair (growth g) (leastSpeed g) (lowerCost v)
    let X := upperPath g v
    let Z := lowerPath g v
    ∃ s ∈ Ioo 0 S, DifferentiableAt ℝ X s ∧ (∀ r ∈ Ico 0 s, X r - Z r < X s - Z s) ∧
      ∃ l > (0 : ℝ), lowerCost v l < upperCost v l ∧
      F s s l ∧ ∀ r z, F s r z → r = s ∧ z = l := by
  intro S g v hg _ ht hn F X Z
  obtain ⟨s,hs,hd,hr⟩ := path_record hg.geometry ht.1 ht.2 (cost_order v) hn
  exact ⟨s,hs,hd,hr,hr.unique hg.geometry ht.1 ht.2 hs hd (cost_order v)⟩

end FrontSelection
