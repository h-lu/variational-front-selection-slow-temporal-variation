module

public import Solutions.Support.CriticalLaunch
public import Solutions.Support.NagumoTrace

/-! # Family persistence and physical selection in the critical case -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

namespace Nagumo

variable {v : Traces} {u : Fields}

lemma both_paths (hv : SeedFamily v) (hr : RegularTails v)
    (hu : ∀ S > (0:ℝ), Evolves S nagumo v u) (h : Persists u) :
    EqOn (upperPath nagumo v) nagumoC (Ioi 0) ∧ EqOn (lowerPath nagumo v) nagumoC (Ioi 0) := by
  obtain ⟨θ,hθ,h⟩ := h
  have ha (s) (hs : 0 < s) : Agreement s nagumo v :=
    ((medium _ hs).criterion hv hr (hu s hs)).mp
      ⟨θ,hθ,fun t ht => ⟨nagumoC t,h t ht.1⟩⟩
  have hx : EqOn (upperPath nagumo v) nagumoC (Ioi 0) := by
    intro s hs
    have hc : CommonPath s nagumo v u := ⟨medium _ hs,hv,hr,hu _ hs,ha s hs⟩
    exact EReal.coe_eq_coe_iff.mp (tendsto_nhds_unique
      (hc.all_heights θ hθ s (right_mem_Ioc.mpr hs)) (h s hs))
  exact ⟨hx,fun s hs => (ha s hs (right_mem_Icc.mpr (le_of_lt hs))).trans (hx hs)⟩

lemma critical_necessary (hv : SeedFamily v) (hr : RegularTails v)
    (hu : ∀ S > (0:ℝ), Evolves S nagumo v u) (h : Persists u) : CriticalCost v := by
  obtain ⟨hX,hZ⟩ := both_paths hv hr hu h
  intro l hl
  have h₁ := forced_cost hr.1 hX hl
  have h₂ := forced_cost hr.2 hZ hl
  rw [lowerCost,ite_eq_left hl] at h₁
  rw [upperCost,ite_eq_left hl] at h₂
  exact tendsto_of_le_liminf_of_limsup_le h₁.ge h₂.le

lemma critical_motion (hv : SeedFamily v)
    (hu : ∀ S > (0:ℝ), Evolves S nagumo v u) (h : CriticalCost v) :
    AllHeights u (Ioi 0) nagumoC ∧
    ∀ s > (0:ℝ), Wave nagumo s (qN+s/qN) nagumoWave ∧
      Instant u s (qN+s/qN) nagumoWave := by
  have hc : HasCost v (affineCost 0 qN) := by
    intro l hl
    rw [affineCost,ite_eq_left hl,zero_add]
    exact h _ hl
  have hh (S : ℝ) (hS : 0 < S) :=
    (hc.limits (medium _ hS) hv (regular le_rfl pos)).2.2 u (hu S hS)
  constructor
  · intro θ hθ s hs
    rw [← critical_path (le_of_lt hs)]
    exact (hh _ hs).1 θ hθ _ (right_mem_Ioc.mpr hs)
  intro s hs
  have hd : HasDerivAt (position nagumo (affineCost 0 qN)) (qN + s/qN) s :=
    (derivC s).congr_of_eventuallyEq
      (eventually_of_mem (Ici_mem_nhds hs) (fun _ ht => critical_path ht))
  have hw := (hh (s+1) (by linarith)).2.2 s ⟨hs,lt_add_one _⟩ hd.differentiableAt
  dsimp only at hw
  rw [hd.deriv] at hw
  have hf := (cubic hs.le).2
  exact ⟨hf,(hw.2.2.1.unique hw.2.1 hf) ▸ hw.2.2.2⟩

end Nagumo

end FrontSelection
