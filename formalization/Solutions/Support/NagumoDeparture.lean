module

public import Solutions.Support.SwitchedPath
public import Solutions.Support.RateCriterion

/-! # Departure table for fixed rates, including the infinite rate -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

namespace Nagumo

variable {k : ℝ}

lemma rate_affine (k : ℝ) : ratePath nagumo k = position nagumo (affineCost 0 k) := by
  have he : rateCost k = affineCost 0 k := by
    ext l
    simp [rateCost,affineCost]
  rw [ratePath,he]

lemma low_switch (hk : 0 < k) (hl : k < qN) : Switch 0 k (2*qN*k) := by
  have := pos
  rw [Switch,ite_eq_left (And.intro hl (sq_nonneg _))]
  exact ⟨⟨le_rfl,by nlinarith [square]⟩,by change early _ _ = 0; simp [early_eq]⟩

lemma high_switch (hk : qN < k) : Switch 0 k (2*k^2) := by
  rw [Switch,ite_eq_right (fun h => hk.asymm h.1),root_start (pos.trans hk)]
  exact ⟨max_le (by nlinarith [pos,square]) le_rfl,by ring⟩

lemma low_departure (hk : 0 < k) (hl : k < qN) :
    departure (Ici 0) (ratePath nagumo k) nagumoC = ↑(2*qN*k) := by
  rw [rate_affine]
  have := pos
  obtain ⟨h₁,h₂⟩ := positions le_rfl hk (low_switch hk hl)
  have hd : 2*qN*k ≤ 1 := by nlinarith [square]
  refine departure_axis (by positivity) (fun s hs =>
    (h₁ hs).trans (step_early (Icc_subset_Icc_right hd hs))) ?_
  filter_upwards [eventually_mem_nhdsWithin] with s hs
  have hs' : 2*qN*k < s := hs
  rw [h₂ hs'.le]
  have he : early k (2*qN*k) < early k s := early_mono hk hl le_rfl hs'.le hs'
  rw [early_eq k (2*qN*k),sub_self,mul_zero] at he
  apply ne_of_gt
  exact sub_pos.mp (pos_of_mul_pos_right (by rw [early_gap hk,sub_zero]; exact he) hk.le)

lemma high_departure (hk : qN < k) :
    departure (Ici 0) (ratePath nagumo k) nagumoC = 1 := by
  rw [rate_affine,← EReal.coe_one]
  have he := (positions le_rfl (pos.trans hk) (high_switch hk)).1
  have hd : 1 < 2*k^2 := by nlinarith [square,pos]
  refine departure_axis zero_le_one (fun s hs =>
    (he (Icc_subset_Icc_right hd.le hs)).trans (step_early hs)) ?_
  filter_upwards [Ioc_mem_nhdsGT hd] with s hs
  rw [he ⟨zero_le_one.trans hs.1.le,hs.2⟩]
  exact step_ne hs.1

lemma table {k : EReal} (hk : 0 < k) : DepartureTable k := by
  cases k with
  | bot => exact (not_lt_of_ge bot_le hk).elim
  | top => simp [DepartureTable,step_departure]
  | coe k =>
    simp only [DepartureTable,EReal.coe_lt_coe_iff,EReal.toReal_coe,EReal.coe_eq_coe_iff]
    refine ⟨low_departure (EReal.coe_pos.mp hk),?_,high_departure⟩
    rintro rfl
    rw [rate_affine]
    exact no_departure critical_path

end Nagumo

end FrontSelection
