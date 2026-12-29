module

public import Solutions.Support.FinitePhase

/-! # Late autonomous comparison, uniformly over all initial traces -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {S s H R ε : ℝ} {g : Medium} {v : Scalar} {u : Field}

def StaticEstimate (g : Medium) (s m : ℝ) :=
  ∀ R > (0:ℝ), ∀ ε > (0:ℝ), ∃ H > (2:ℝ), ∀ y ∈ Icc (-R) R,
    m ≤ leastSlope g s y + ε ∧
    ∀ (v : Scalar) (u : Field), Parabolic H 1 (freeze g s) v u →
      ∀ x, u H x = logistic y → slopeAt u H x y ≤ leastSlope g s y + ε

lemma Admissible.static_estimate (hg : Admissible S g) :
    ∃ m > (0:ℝ), ∀ s ∈ Icc 0 S, StaticEstimate g s m := by
  obtain ⟨L,hF⟩ := hg.extension
  have hK : 0 < (Real.exp L)^2*Real.sqrt (4*Real.pi) := by positivity
  obtain ⟨F,m,q⟩ := hg.step_trial hK
  refine ⟨m,q.pos,?_⟩
  intro s hs R hR ε hε
  obtain ⟨N,hN,δ,hδ,he⟩ := (hg.frozen hs).select_cutoff hR hε (4*gradientConstant L)
  have hb := q.pos
  let A := 2*N/m/δ + 1
  have hA : 1 < A := lt_add_of_pos_left _ (by positivity)
  let H := A+1
  have hH : 2 < H := by unfold H; linarith
  have hH' : 0 < H := by linarith
  have ha := hg.freeze hs hH'
  obtain ⟨w,hw,_⟩ := ha.well_posed zero_lt_one step_trace
  have p := hw.regular ha zero_lt_one step_trace
  have hl (r : ℝ) (hr : r ∈ Ioc 0 (H*1)) (y : ℝ) : m ≤ rightSlope w r y :=
    (q.freeze hs H).at_height p (hF.freeze hs H) rfl hr (p.step_level hr y)
  obtain ⟨t,ht,ht',ht''⟩ := Autonomous.nearly_flat p hN q.pos hl hA (lt_add_one A)
    (δ := δ) (by rw [← div_le_iff₀' hδ]; simp [A])
  have hle (y : ℝ) : rightSlope w t y ≤ 4*gradientConstant L*Real.sqrt (1+|y|) :=
    (le_abs_self _).trans ((p.gradient_estimate (hF.freeze hs H) ⟨ht',ht.2.le⟩ _).2 y
      (p.step_level (Ioo_subset_Ioc_self ht) y))
  have hend : H ∈ Ioc 0 (H*1) := by simpa
  refine ⟨H,hH,fun y hy => ?_⟩
  have h₁ := he _ _ (Autonomous.phase_slice p ht) (Autonomous.speed_mono p ht) hle ht'' y hy
  have h₂ := (Autonomous.slope_anti p y (Ioo_subset_Ioc_self ht) hend
    (by simpa using ht.2.le)).trans h₁
  refine ⟨(hl H hend y).trans h₂,fun v u hu x hx => ?_⟩
  exact (div_le_div_of_nonneg_right (p.step_steepest hu hend
    (hx.trans (p.step_level hend y).symm)) (jac_pos y).le).trans h₂

lemma Admissible.star_lower (hg : Admissible S g) :
    ∃ m > (0:ℝ), ∀ s ∈ Icc 0 S, ∀ y, m ≤ leastSlope g s y := by
  obtain ⟨m,hm,he⟩ := hg.static_estimate
  refine ⟨m,hm,fun s hs y => le_of_forall_pos_le_add fun ε hε => ?_⟩
  obtain ⟨H,_,h⟩ := he s hs (|y|+1) (by positivity) ε hε
  exact (h y (abs_le.mp (le_add_of_nonneg_right one_pos.le))).1

end FrontSelection
