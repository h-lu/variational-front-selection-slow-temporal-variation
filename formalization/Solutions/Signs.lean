/- SPDX-License-Identifier: Apache-2.0
Mathematics adapted from Haibo Lu, A variational law for front selection under
slow temporal variation, 27 December 2026, 37-page edition (CC BY 4.0). -/
module

public import Statement
public import Solutions.Support.MovingMaximum
public import Solutions.Support.EarlyPath

/-! # Launch and arrival sign tests
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

/-- Proposition 9.3, p. 28, both tests. In case (1) the optimizing
launch is chosen separately for each arrival s, including S. -/
theorem proposition_9_3 :
  ∀ (S sf : ℝ) (g : Medium) (b : Scalar), Admissible S g → Branch S g b →
    let a := growth g
    let X := stepPath g
    let C := continued a b
    StrictMonoOn a (Icc 0 S) → ContDiffOn ℝ 1 a (Ioc 0 S) →
    ContDiffOn ℝ 1 b (Ioc 0 S) → FrozenCrossing S a b sf →
    (LaunchSign S sf a b false →
      EqOn X C (Icc 0 sf) ∧ ∀ s ∈ Ioc sf S,
        ∃ r ∈ Ico 0 sf,
          (if testG a b 0 s ≤ 0 then r = 0
           else UniqueRoot (Ioo 0 sf) (fun v => testG a b v s) r) ∧
          X s = C r + linear a r s ∧
          IsGreatest ((fun v => C v + linear a v s) '' Icc 0 sf) (X s) ∧
          SpeedAt S X s (arrival a s (chordRoot a r s))) ∧
    (LaunchSign S sf a b true → SignChange (testR a b) 0 sf → Early S sf a b X) := by
  intro S sf g b hg hb a X C hm _ _ hf
  have R : Ramp S sf g b := ⟨hg,hb,hm,hf⟩
  exact ⟨R.negative_test,R.positive_test⟩

end FrontSelection
