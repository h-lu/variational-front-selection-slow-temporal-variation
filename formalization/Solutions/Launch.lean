/- SPDX-License-Identifier: Apache-2.0
Mathematics adapted from Haibo Lu, A variational law for front selection under
slow temporal variation, 27 December 2026, 37-page edition (CC BY 4.0). -/
module

public import Statement
public import Solutions.Support.StepLaunch
public import Solutions.Support.Chords

/-! # Linear derivatives and paired spatial roots
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

/-- (9.3) and (9.5) for an arbitrary continuous strictly increasing growth.
The derivatives include the one-sided tests at the ends of the window. -/
theorem linear_derivatives :
  ∀ (S : ℝ) (a : Scalar), 0 < S → ContinuousOn a (Icc 0 S) →
    StrictMonoOn a (Icc 0 S) → (∀ s ∈ Icc 0 S, 0 ≤ a s) →
    ∀ s ∈ Ioc 0 S, ∀ r ∈ Ico 0 s,
      let k := chordRoot a r s
      Chord a r s 0 k ∧ Real.sqrt (a r) < k ∧ k < Real.sqrt (a s) ∧
      (∀ u ∈ Ico 0 r, linear a u r + linear a r s < linear a u s) ∧
      HasDerivWithinAt (linear a r) (arrival a s k) (Ioc r S) s ∧
      HasDerivWithinAt (fun v => linear a v s) (-(arrival a r k)) (Ico 0 s) r := by
  intro S a _ ha hm h0 s hs r hr k
  have hr0 := h0 r ⟨hr.1,hr.2.le.trans hs.2⟩
  obtain ⟨h₁,h₂⟩ := average_strict_bounds ha hm hr.1 hr.2 hs.2
  have hp := hr0.trans_lt h₁
  exact ⟨chord_of_monotone ha hm.monotoneOn hr.1 hr.2 hs.2 hr0,
    Real.sqrt_lt_sqrt hr0 h₁, Real.sqrt_lt_sqrt hp.le h₂,
    fun u hu => linear_strict_merge ha hm hu.1 hu.2 hr.2 hs.2
      (h0 u ⟨hu.1, (hu.2.trans hr.2).le.trans hs.2⟩),
    linear_deriv_right ha hr.1 hr.2 hs.2 hp,
    linear_deriv_left ha hr.1 hr.2 hs.2 hp⟩

/-- Proposition 9.2. Only the last conclusion needs a specified continuation. -/
theorem proposition_9_2 :
  ∀ (S : ℝ) (g : Medium), Admissible S g → StrictMonoOn (growth g) (Icc 0 S) →
    let a := growth g
    let X := stepPath g
    (∀ s ∈ Ioc 0 S, ∀ r ∈ Ioo 0 s, StepLaunch g r s →
      HasDerivAt X (leastSpeed g r) r ∧ 2 * Real.sqrt (a r) < leastSpeed g r ∧
      chordRoot a r s = betaStar g r ∧
      (s < S → DifferentiableAt ℝ X s → chordRoot a r s = nuMinus a s (deriv X s))) ∧
    ∀ b : Scalar, Branch S g b →
      ∀ p q : ℝ, 0 ≤ p → q ≤ S → EqOn X (continued a b) (Ioo p q) →
      (∀ s ∈ Ioo p q, (b s)^2 < a s) → ∀ s ∈ Ioo p q,
        (StepLaunch g 0 s ∧ b s = chordRoot a 0 s) ∨
        ∃ r ∈ Ioo 0 s, StepLaunch g r s ∧ b s = b r ∧ b r = chordRoot a r s := by
  intro S g hg hm a X
  constructor
  · intro s hs r hr ac
    exact ⟨ac.at_launch hg hm hs.2 hr.1,ac.pushed hg hm hs.2 hr.1,
      ac.launch_root hg hm hs.2 hr.1,ac.arrival_root hg hm⟩
  intro b hb p q hp hq he hlt s hs
  exact branch_launch hg hm hb hp hq he hs (hlt s hs)

end FrontSelection
