module

public import Solutions.Support.PhaseLimit
public import Solutions.Support.Reconstruction
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Phase equation in the increasing amplitude coordinate -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {g : Medium} {S s t u c : ℝ}

lemma unit_flip (ht : t ∈ unitI) : 1 - t ∈ unitI :=
  ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩

lemma open_flip (ht : t ∈ Ioo (0:ℝ) 1) : 1 - t ∈ Ioo (0:ℝ) 1 :=
  ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩

def Frozen (g : Medium) (s : ℝ) := ∃ S, Admissible S g ∧ s ∈ Icc 0 S

lemma Admissible.frozen (hg : Admissible S g) (hs : s ∈ Icc 0 S) : Frozen g s := ⟨S,hg,hs⟩

def phaseForce (g : Medium) (s t : ℝ) := 2 * reaction g s (1-t)

/-- Squared magnitude of the spatial derivative launched from amplitude one. -/
def phase (g : Medium) (s c : ℝ) := Classical.epsilon (PhaseEq (phaseForce g s) c 0)

def flux (g : Medium) (s c t : ℝ) := Real.sqrt (phase g s c t)

def movingSlope (g : Medium) (s c y : ℝ) := flux g s c (1-logistic y) / jac y

namespace Frozen

variable (h : Frozen g s)
include h

lemma pos (hu : u ∈ Ioc (0:ℝ) 1) : 0 < g s u := by
  obtain ⟨S,hg,hs⟩ := h
  exact (hg.2.1 _ hs).2.1 _ hu

lemma nonneg (hu : u ∈ unitI) : 0 ≤ g s u := by
  obtain ⟨S,hg,hs⟩ := h
  exact hg.nonneg hs hu

lemma growth_nonneg : 0 ≤ growth g s := h.nonneg (left_mem_Icc.mpr zero_le_one)

lemma cont : ContinuousOn (g s) unitI := by
  obtain ⟨S,hg,hs⟩ := h
  exact (hg.2.1 _ hs).1.continuousOn

lemma bound : ∃ M > (0:ℝ), ∀ t ∈ unitI, g s t ≤ M := by
  obtain ⟨v,_,hv⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) h.cont
  exact ⟨g s v,(h.pos (right_mem_Ioc.mpr zero_lt_one)).trans_le
    (hv (right_mem_Icc.mpr zero_le_one)),fun _ ht => hv ht⟩

lemma force_cont : ContinuousOn (phaseForce g s) unitI := by
  obtain ⟨S,hg,hs⟩ := h
  exact continuousOn_const.mul ((hg.reaction_cont hs).comp'
    (continuousOn_const.sub continuousOn_id) fun _ ht => unit_flip ht)

lemma force_pos (ht : t ∈ Ioo (0:ℝ) 1) : 0 < phaseForce g s t := by
  obtain ⟨S,hg,hs⟩ := h
  exact mul_pos zero_lt_two (hg.reaction_pos hs (open_flip ht))

variable (hc : 0 ≤ c)
include hc

lemma sol : PhaseEq (phaseForce g s) c 0 (phase g s c) :=
  Classical.epsilon_spec (phase_exists h.force_cont hc)

lemma phase_zero : phase g s c 0 = 0 := (h.sol hc).zero

lemma flux_zero : flux g s c 0 = 0 := by rw [flux,h.phase_zero hc,Real.sqrt_zero]

lemma flux_cont : ContinuousOn (flux g s c) unitI := (h.sol hc).cont.sqrt

lemma phase_deriv (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (phase g s c) (phaseForce g s t - 2*c*flux g s c t) t := by
  simpa [flux] using (h.sol hc).ode t ht

lemma phase_nonneg (ht : t ∈ unitI) : 0 ≤ phase g s c t := by
  apply scalar_compare (continuousOn_const (c := (0:ℝ))) (h.sol hc).cont
    (h.phase_zero hc).ge _ ht
  intro x hx hx'
  refine ⟨_,_,hasDerivAt_const x (0:ℝ),h.phase_deriv hc hx,?_⟩
  rw [flux,Real.sqrt_eq_zero_of_nonpos hx'.le,mul_zero,sub_zero]
  exact (h.force_pos hx).le

lemma phase_pos (ht : t ∈ Ioo (0:ℝ) 1) : 0 < phase g s c t := by
  apply (h.phase_nonneg hc (Ioo_subset_Icc_self ht)).lt_of_ne
  intro he
  have hm : IsLocalMin (phase g s c) t := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with v hv using he.symm.trans_le (h.phase_nonneg hc hv)
  have hz := hm.hasDerivAt_eq_zero (h.phase_deriv hc ht)
  rw [flux,← he,Real.sqrt_zero,mul_zero,sub_zero] at hz
  exact (h.force_pos ht).ne' hz

lemma flux_pos (ht : t ∈ Ioo (0:ℝ) 1) : 0 < flux g s c t := Real.sqrt_pos.mpr (h.phase_pos hc ht)

lemma flux_sq (ht : t ∈ unitI) : (flux g s c t)^2 = phase g s c t :=
  Real.sq_sqrt (h.phase_nonneg hc ht)

lemma flux_deriv (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (flux g s c) (reaction g s (1-t)/flux g s c t - c) t := by
  convert! (h.phase_deriv hc ht).sqrt (h.phase_pos hc ht).ne' using 1
  have hp := h.flux_pos hc ht
  unfold flux phaseForce at *
  field_simp

end Frozen

end FrontSelection
