module

public import Solutions.Support.NagumoSwitch

/-! # Comparing the exponential and step proposals at and around the switch -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

namespace Nagumo

variable {B k d s : ℝ}

lemma early_gap (hk : 0 < k) (B s : ℝ) :
    k*(affineEnd B k s-nagumoC s) = early k s-B := by
  have := pos
  unfold affineEnd nagumoC early
  field_simp
  ring

lemma late_gap (hk : 0 < k) (B : ℝ) (hs : 0 ≤ s) :
    k*(affineEnd B k s-2*s*nagumoRoot s) = late k s-B := by
  unfold affineEnd late
  field_simp
  nlinarith only [congrArg (s * ·) (root_sq hs)]

lemma early_lower (h : k < qN) (hs : 0 ≤ s) (hle : s ≤ 2*qN*k) :
    early k s ≤ 0 := by
  have := pos
  have := sub_pos.mpr h
  rw [early_eq]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hle)

lemma switch_bound (hk : 0 < k) (hd : Switch B k d) : 2*qN*k ≤ d ∧ 2*k^2 ≤ d := by
  unfold Switch at hd
  split at hd
  · rename_i h
    exact ⟨hd.1.1,le_trans (by nlinarith [h.1]) hd.1.1⟩
  have hh := max_le_iff.mp hd.1
  exact ⟨by nlinarith [hh.1,hh.2,square,sq_nonneg (k-qN)],hh.2⟩

lemma switch_pos (hk : 0 < k) (hd : Switch B k d) : 0 < d :=
  lt_of_lt_of_le (by positivity) (switch_bound hk hd).2

lemma before (hB : 0 ≤ B) (hk : 0 < k) (hd : Switch B k d)
    (hs : 2*k^2 ≤ s) (hle : s ≤ d) : affineEnd B k s ≤ stepPath nagumo s := by
  have hp : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hq := pos
  apply sub_nonpos.mp
  apply nonpos_of_mul_nonpos_right _ hk
  rcases lt_or_ge s 1 with he|he
  · have hl : k < qN := by nlinarith [square]
    rw [step_early ⟨hp.le,he.le⟩,early_gap hk,sub_nonpos]
    rcases le_total s (2*qN*k) with hs'|hs'
    · exact (early_lower hl hp.le hs').trans hB
    by_cases ht : B ≤ (qN-k)^2
    · rw [Switch,ite_eq_left (And.intro hl ht)] at hd
      exact ((early_mono hk hl).monotoneOn hs' hd.1.1 hle).trans_eq hd.2
    have h₁ := (early_mono hk hl).monotoneOn hs' (hs'.trans he.le) he.le
    rw [early_one] at h₁
    exact h₁.trans (le_of_not_ge ht)
  rw [step_late he,late_gap hk B hp.le,sub_nonpos]
  unfold Switch at hd
  split at hd
  · have h₁ := le_antisymm (hle.trans hd.1.2) he
    have h₂ := le_antisymm hd.1.2 (he.trans hle)
    have hx : early k d = B := hd.2
    rw [h₂,early_one] at hx
    rw [h₁,late_one,hx]
  exact ((late_mono hk).monotoneOn hs ((le_max_right _ _).trans hd.1) hle).trans_eq hd.2

lemma after (hk : 0 < k) (hd : Switch B k d) (hs : d ≤ s) :
    stepPath nagumo s ≤ affineEnd B k s := by
  have hp := (switch_pos hk hd).trans_le hs
  have hq := pos
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ hk
  unfold Switch at hd
  split at hd
  · rename_i h
    have he : early k d = B := hd.2
    rcases le_total s 1 with h₁|h₁
    · rw [step_early ⟨hp.le,h₁⟩,early_gap hk,sub_nonneg]
      exact he.ge.trans ((early_mono hk h.1).monotoneOn hd.1.1 (hd.1.1.trans hs) hs)
    rw [step_late h₁,late_gap hk B hp.le,sub_nonneg]
    have hu : 2*k^2 ≤ 1 := by nlinarith [h.1,square]
    exact h.2.trans ((late_one _).ge.trans ((late_mono hk).monotoneOn hu (hu.trans h₁) h₁))
  have hu := (le_max_right _ _).trans hd.1
  rw [step_late ((le_max_left _ _).trans (hd.1.trans hs)),late_gap hk B hp.le,sub_nonneg]
  exact (show late k d = B from hd.2).ge.trans ((late_mono hk).monotoneOn hu (hu.trans hs) hs)

lemma matching (hB : 0 ≤ B) (hk : 0 < k) (hd : Switch B k d) :
    stepPath nagumo d = affineEnd B k d :=
  le_antisymm (after hk hd le_rfl) (before hB hk hd (switch_bound hk hd).2 le_rfl)

end Nagumo

end FrontSelection
