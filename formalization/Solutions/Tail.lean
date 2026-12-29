/- SPDX-License-Identifier: Apache-2.0
Mathematics adapted from Haibo Lu, A variational law for front selection under
slow temporal variation, 27 December 2026, 37-page edition (CC BY 4.0). -/
module

public import Statement
public import Solutions.Support.NagumoRate
public import Solutions.Support.TailMass

/-! # Total tail and unit-interval rates -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

/-- Tail conversion in the proof of Corollary 10.2 and its threshold computation. -/
theorem tail_conversion :
  criticalRate nagumo = ⊤ ∧
  ∀ v : Scalar, Trace v → ∀ k : EReal, 0 < k →
    (TailRate v k ↔ lowerRate v = k ∧ upperRate v = k) := by
  exact ⟨Nagumo.critical,fun v _ _ hk => Tail.equivalence v hk⟩

end FrontSelection
