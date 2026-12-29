module

public import Solutions.Support.StrictRecord

/-! # Splitting a paid majorant at a contact -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {a c : Scalar} {S r s b l h : ℝ} {H K : Cost}

lemma contact_split (hg : Geometry S a c) (hH : PriceFloor H) (hK : PriceFloor K)
    (hs : s ≤ S) (hb : b ∈ Ioo 0 s) (hl : Launch H 0 l h)
    (hh : h ∈ Icc 0 (primitive a s - primitive a 0))
    (he : hull 0 s (paidGrowth a 0 h) b = paidGrowth a 0 h b) :
    l + effective a 0 s h ≤ path a c K s + (path a c H b - path a c K b) := by
  let X := path a c H
  let Z := path a c K
  let Y (t : ℝ) := if t ≤ b then X t else Z t + (X b - Z b)
  have h₁ {t : ℝ} (ht : t ≤ b) : Y t = X t := ite_eq_left ht
  have h₂ {t : ℝ} (ht : b ≤ t) : Y t = Z t + (X b - Z b) := by
    rcases ht.eq_or_lt with e|e
    · rw [← e,h₁ le_rfl]
      ring
    exact ite_eq_right e.not_ge
  obtain ⟨hl',_,hz⟩ := launch_floor hl hH
  have hw (u : ℝ) (hu : u ∈ Icc 0 s) (v : ℝ) (hv : v ∈ Icc u s) :
      Y u + (∫ x in u..v, c x) ≤ Y v := by
    rcases le_total v b with e|e
    · rw [h₁ (hv.1.trans e),h₁ e]
      exact path_wave hg hH ⟨hu.1,hv.1⟩ (hv.2.trans hs)
    rw [h₂ e]
    rcases le_total b u with f|f
    · rw [h₂ f,add_right_comm]
      exact add_le_add (path_wave hg hK ⟨hu.1,hv.1⟩ (hv.2.trans hs)) le_rfl
    have hb' : b ∈ Icc 0 S := ⟨hb.1.le,hb.2.le.trans hs⟩
    rw [h₁ f,← intervalIntegral.integral_add_adjacent_intervals
      (window_integrable hg.2.2.1 ⟨hu.1,hu.2.trans hs⟩ hb')
      (window_integrable hg.2.2.1 hb' ⟨hb.1.le.trans e,hv.2.trans hs⟩)]
    unfold X Z
    linarith only [path_wave hg hH (show u ∈ Icc 0 b from ⟨hu.1,f⟩) hb'.2,
      path_wave hg hK (show b ∈ Icc 0 v from ⟨hb.1.le,e⟩) (hv.2.trans hs)]
  have hle : Y 0 + l + effective a 0 s h ≤ Y s := by
    apply effective_lower hg le_rfl (hb.1.trans hb.2).le hs hh hl' hz hw
    intro i
    have hC := i.chord hg.window le_rfl hs hh
    rcases le_or_gt i.right b with e|e
    · have hli : Launch H i.left (if i.left = 0 then l else 0) i.price := by
        unfold Gap.price
        split
        next h => rwa [h]
        exact .inl ⟨rfl,rfl⟩
      rw [h₁ (i.lt.le.trans e),h₁ e,← launch_add hli (path_zero _ _ _)]
      exact path_chord hg hH i.lo (i.hi.trans hs) hli hC
    have hlo : b ≤ i.left := by
      by_contra! hlt
      exact (i.gap b ⟨hlt,e⟩).ne' he
    have hn := (hb.1.trans_le hlo).ne'
    rw [Gap.price,ite_eq_right hn] at hC
    rw [h₂ hlo,h₂ e.le,ite_eq_right hn,add_zero,add_right_comm]
    have hp := path_chord hg hK i.lo (i.hi.trans hs) (l := 0) (.inl ⟨rfl,rfl⟩) hC
    rw [launchPoint,ite_eq_left rfl] at hp
    exact add_le_add hp le_rfl
  rw [h₁ hb.1.le,h₂ hb.2.le,show X 0 = 0 from path_zero _ _ _,zero_add] at hle
  exact hle

end FrontSelection
