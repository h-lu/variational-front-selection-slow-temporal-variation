/- SPDX-License-Identifier: Apache-2.0
Mathematics adapted from Haibo Lu, A variational law for front selection under
slow temporal variation, 27 December 2026, 37-page edition (CC BY 4.0). -/
module

public import Statement
public import Solutions.Support.SmoothShooting
public import Solutions.Support.CriticalTail
public import Solutions.Support.Cubic

/-! # Cubic and perturbed frozen branches
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

/-- The unperturbed calculation before Proposition A.1 has no upper ratio bound. -/
theorem cubic_branch :
  ∀ a ≥ (0 : ℝ), ∀ b > (0 : ℝ),
    let g := perturbed a b (fun _ => 0)
    BranchAt g 0 b ∧ Wave g 0 (b + a/b) (fun x => logistic (b*x)) ∧
    frozenSlope g 0 (b + a/b) = fun _ => b := by
  intro a ha b hb g
  exact (cubic_frozen ha hb).cubic hb (a := a) (fun u _ => by simp [perturbed])

/-- Proposition A.1, p. 33, including uniqueness in the stated neighborhood,
parameter dependence, the least speed and both normalized spatial tail laws. -/
theorem proposition_A_1 :
  ∀ (a b : ℝ) (h : Scalar), Perturbation a b h →
    (∃! pair, RapidPair a b h pair) ∧ SmoothPair a b h ∧
    ∀ pair, RapidPair a b h pair →
      let g := perturbed a pair.1 h
      let c := b + a/b
      let W := profile g 0 c
      let Wmin := profile g 0 (leastSpeed g 0)
      BranchAt g 0 b ∧ Wave g 0 c W ∧ frozenSlope g 0 c = pair.2 ∧
      (∃ K > (0 : ℝ), Tendsto (fun x => W x / (K * Real.exp (-b*x))) atTop (𝓝 1)) ∧
      (b^2 < a → Wave g 0 (leastSpeed g 0) Wmin ∧
        ∃ K > (0 : ℝ), Tendsto (fun x => Wmin x / (K*x*Real.exp (-Real.sqrt a*x))) atTop (𝓝 1)) := by
  intro a b h H
  refine ⟨Shooting.rapid H,Shooting.smooth H,?_⟩
  intro p hp g c W Wmin
  have hg := hp.frozen H
  obtain ⟨hc,he⟩ := hg.slope_of_ode hp.2.1
  have hw := hg.profile_wave (hg.least.2 hc)
  exact ⟨hp.branch H,hw,he,hp.normalized_tail H hw,hp.least_tail H⟩

end FrontSelection
