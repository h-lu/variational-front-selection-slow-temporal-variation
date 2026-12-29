module

public import Solutions.Support.NagumoDeparture
public import Solutions.Support.NagumoRate
public import Solutions.Support.TailMass
public import Solutions.Support.FixedMotion

/-! # Fixed measurable traces on the full positive axis -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

namespace Nagumo

variable {v : Scalar} {u : Fields} {k : EReal}

lemma criterion (h : TailRate v k) : RateCriterion nagumo v ∧ lowerRate v = k := by
  obtain ⟨h₁,h₂⟩ := (Tail.equivalence v h.1).mp h
  exact ⟨⟨h₁.symm ▸ h.1,.inl (h₁.trans h₂.symm)⟩,h₁⟩

lemma limit_rate (hv : Seeded v) (hu : ∀ S > (0:ℝ), Evolves S nagumo (fixed v) u)
    (h : OneHeight u (Ioi 0)) : ∃ k, TailRate v k := by
  have ha : ∃ s ≥ (0:ℝ), growth nagumo s ≠ 0 :=
    ⟨1,zero_le_one,by rw [growth_eq]; exact one_ne_zero⟩
  have hr := medium.rate_necessary ha hv hu h
  refine ⟨lowerRate v,(Tail.equivalence v hr.1).mpr ⟨rfl,?_⟩⟩
  rcases hr.2 with he|he
  · exact he.symm
  rw [critical] at he
  exact le_antisymm (le_top.trans he) (fixed_costs v hv.1).2.1

lemma fixed_limit (hv : Seeded v) (hu : ∀ S > (0:ℝ), Evolves S nagumo (fixed v) u)
    (h : TailRate v k) :
    AllHeights u (Ioi 0) (ratePath nagumo k) ∧
    SelectsWave nagumo u (ratePath nagumo k) (Ioi 0) ∧ DepartureTable k := by
  obtain ⟨hr,he⟩ := criterion h
  refine ⟨he ▸ medium.fixed_heights hv hu hr,?_,table h.1⟩
  rw [← he,← hv.1.upper_eq]
  intro s hs hd
  have hp : 0 < s := hs
  exact (medium.fixed_flow hv hu hr (show 0 < s+1 by linarith)).selects s
    ⟨hp,lt_add_one _⟩ hd

end Nagumo

end FrontSelection
