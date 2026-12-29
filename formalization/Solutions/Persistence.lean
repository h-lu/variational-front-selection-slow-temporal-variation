/- SPDX-License-Identifier: Apache-2.0
Mathematics adapted from Haibo Lu, A variational law for front selection under
slow temporal variation, 27 December 2026, 37-page edition (CC BY 4.0). -/
module

public import Statement
public import Solutions.Support.NagumoFamily

/-! # Necessary and sufficient conditions for Nagumo persistence -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

/-- Corollary 10.2, p. 32. The fixed-data clause assumes no rate or tail
regularity. The family clause assumes no common limiting cost. -/
theorem corollary_10_2 :
  (∀ v : Scalar, Seeded v →
    OnAxis nagumo (fixed v) (fun u =>
      (OneHeight u (Ioi 0) ↔ ∃ k : EReal, TailRate v k) ∧
      ∀ k : EReal, TailRate v k →
        AllHeights u (Ioi 0) (ratePath nagumo k) ∧
        SelectsWave nagumo u (ratePath nagumo k) (Ioi 0) ∧ DepartureTable k)) ∧
  (∀ v : Traces, SeedFamily v → RegularTails v →
    OnAxis nagumo v (fun u =>
      (Persists u ↔ CriticalCost v) ∧
      (CriticalCost v →
        AllHeights u (Ioi 0) nagumoC ∧
        ∀ s > (0 : ℝ), Wave nagumo s (qN+s/qN) nagumoWave ∧
          Instant u s (qN+s/qN) nagumoWave))) := by
  constructor
  · intro v hv
    apply Nagumo.medium.on_axis hv.family.trace
    intro u hu
    refine ⟨⟨Nagumo.limit_rate hv hu,?_⟩,fun _ h => Nagumo.fixed_limit hv hu h⟩
    rintro ⟨k,h⟩
    exact (Nagumo.fixed_limit hv hu h).1.one
  intro v hv hr
  apply Nagumo.medium.on_axis hv.trace
  intro u hu
  refine ⟨⟨Nagumo.critical_necessary hv hr hu,?_⟩,Nagumo.critical_motion hv hu⟩
  intro h
  have hh := Nagumo.critical_motion hv hu h
  have hm : (1/2 : ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  exact ⟨1/2,hm,fun _ hs => hh.1 _ hm _ hs⟩

end FrontSelection
