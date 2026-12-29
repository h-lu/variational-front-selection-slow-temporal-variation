/- SPDX-License-Identifier: Apache-2.0
Mathematics adapted from Haibo Lu, A variational law for front selection under
slow temporal variation, 27 December 2026, 37-page edition (CC BY 4.0). -/
module

public import Statement
public import Solutions.Support.SwitchedPath
public import Solutions.Support.SelectionLaw
public import Solutions.Support.NagumoWave

/-! # Nagumo translation and the switched variational law -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

/-- The frozen branch and exact solution (10.1)–(10.2). -/
theorem exact_nagumo :
  GlobalMedium nagumo ∧
  (∀ s ≥ (0 : ℝ), BranchAt nagumo s qN ∧ Wave nagumo s (qN + s/qN) nagumoWave ∧
    HasDerivAt nagumoC (qN + s/qN) s) ∧
  (∀ S > (1/2 : ℝ), FrozenCrossing S (growth nagumo) (fun _ => qN) (1/2)) ∧
  ∀ S > (0 : ℝ), ∀ T > (0 : ℝ), Solves S T nagumo nagumoWave (translating T) := by
  exact ⟨Nagumo.medium,fun s hs => ⟨(Nagumo.cubic hs).1,(Nagumo.cubic hs).2,Nagumo.derivC s⟩,
    fun _ hS => Nagumo.crossing hS,fun _ hS _ hT => Nagumo.translates hS hT⟩

/-- Theorem 10.1, p. 31, including the exceptional switch without departure.
Both matching formulas are required at each common endpoint. -/
theorem theorem_10_1 :
  let W := stepPath nagumo
  (∀ S > (0 : ℝ), StepExperiment S nagumo) ∧
  EqOn W nagumoC (Icc 0 1) ∧
  (∀ s ≥ (1 : ℝ), W s = 2*s*nagumoRoot s) ∧
  departure (Ici 0) W nagumoC = 1 ∧
  ∀ B ≥ (0 : ℝ), ∀ k > (0 : ℝ),
    let Y := position nagumo (affineCost B k)
    Regular (affineCost B k) ∧ (∃! d, Switch B k d) ∧ ∀ d, Switch B k d →
      EqOn Y W (Icc 0 d) ∧ EqOn Y (affineEnd B k) (Ici d) ∧
      (k = qN → B = 0 →
        d = 1 ∧ EqOn Y nagumoC (Ici 0) ∧ departure (Ici 0) Y nagumoC = ⊤) := by
  intro W
  refine ⟨fun S hS => (Nagumo.medium _ hS).step_experiment,Nagumo.step_early,
    fun _ hs => Nagumo.step_late hs,Nagumo.step_departure,?_⟩
  intro B hB k hk Y
  have hu := Nagumo.unique_switch hB hk
  refine ⟨Nagumo.regular hB hk,hu,fun d hd => ?_⟩
  obtain ⟨hw,he⟩ := Nagumo.positions hB hk hd
  refine ⟨hw,he,?_⟩
  rintro rfl rfl
  exact ⟨hu.unique hd Nagumo.critical_switch,Nagumo.critical_path,no_departure Nagumo.critical_path⟩

end FrontSelection
