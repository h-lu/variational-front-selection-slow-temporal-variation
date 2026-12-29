module

public import Solutions.Support.StartValue

/-! # Regular costs, positive traces of the cost graph, and a possible jump at zero -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {d l k h b x y : ℝ} {H : Cost}

lemma cost_real (hH : IsCost H) (hx : 0 ≤ x) (h : H x < ⊤) : H x = ↑(H x).toReal :=
  (EReal.coe_toReal h.ne ((EReal.bot_lt_coe 0).trans_le (by simpa using hH.nonneg hx)).ne').symm

lemma general_of_regular (hH : RegularWith H d) : GeneralCost H := by
  have hd := hH.2.1
  refine ⟨hH.1,?_,?_,d,hd,fun _ => regular_lower hH⟩
  · intro x hx y _ hxy
    change 0 ≤ x at hx
    rcases hxy.eq_or_lt with rfl|h
    · exact le_rfl
    rcases hH.2.2 with hi|hf
    · rw [hi _ (hx.trans_lt h)]
      exact le_top
    have hz := EReal.coe_nonneg.mpr (mul_nonneg hd.le (sub_nonneg.mpr h.le))
    exact le_trans (by simpa using add_le_add (le_refl (H x)) hz) (hf.2.2 _ _ hx h)
  intro x hx
  change 0 ≤ x at hx
  apply lowerSemicontinuousWithinAt_iff.mpr
  intro y hy
  rcases hx.eq_or_lt with rfl|hx
  · rw [hH.1.1] at hy
    filter_upwards [self_mem_nhdsWithin] with z hz using hy.trans_le (hH.1.nonneg hz)
  rcases hH.2.2 with hi|hf
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hx)] with z hz
    rwa [hi _ hz,← hi _ hx]
  have hc := (hf.2.1 x hx).continuousAt (Ioi_mem_nhds hx)
  have ht : Tendsto (fun z => (↑(H z).toReal : EReal)) (𝓝 x) (𝓝 (H x)) := by
    conv_rhs => rw [cost_real hH.1 hx.le (hf.1 x hx)]
    exact EReal.tendsto_coe.mpr hc
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hx),
    eventually_nhdsWithin_of_eventually_nhds (tendsto_const_nhds.eventually_lt ht hy)]
    with z hz hz'
  rwa [cost_real hH.1 (le_of_lt hz) (hf.1 z hz)]

lemma Regular.general (hH : Regular H) : GeneralCost H :=
  general_of_regular hH.choose_spec

lemma RegularWith.step_bound (hH : RegularWith H d)
    (hx : 0 ≤ x) (hxy : x < y) (he : H y = ↑h) :
    H x + ↑(d*(y-x)) ≤ (↑h : EReal) := by
  rcases hH.2.2 with hi|hf
  · rw [hi _ (hx.trans_lt hxy)] at he
    exact False.elim ((EReal.coe_ne_top h) he.symm)
  exact (hf.2.2 x y hx hxy).trans_eq he

/-- Lower a positive price to a specified budget. If the budget falls
below the jump, the loss of the entire launch length is still controlled. -/
lemma RegularWith.reduce_price (hH : RegularWith H d)
    (hl : 0 < l) (he : H l = ↑h) (hbh : b < h) :
    ∃ y ≥ (0:ℝ), d*(l-y) ≤ h-b ∧ (y = 0 ∨ (0 < y ∧ H y = ↑b)) := by
  by_cases hgap : d*l ≤ h-b
  · exact ⟨0,le_rfl,by simpa,.inl rfl⟩
  have hd := hH.2.1
  obtain ⟨x,hx,hxl,hx'⟩ : ∃ x > (0:ℝ), x < l ∧ h-b < d*(l-x) := by
    have hlt : 0 < l-(h-b)/d :=
      sub_pos.mpr ((div_lt_iff₀ hd).mpr (by linarith))
    obtain ⟨x,hx,hx'⟩ := exists_between hlt
    exact ⟨x,hx,by linarith [div_pos (sub_pos.mpr hbh) hd],
      (div_lt_iff₀ hd).mp (show (h-b)/d < l-x by linarith) |>.trans_eq (mul_comm _ _)⟩
  rcases hH.2.2 with hi|hf
  · rw [hi _ hl] at he
    exact False.elim ((EReal.coe_ne_top h) he.symm)
  have hfin (z : ℝ) (hz : 0 < z) := cost_real hH.1 hz.le (hf.1 z hz)
  have hr (z : ℝ) (hz : 0 < z) (hzl : z < l) : (H z).toReal + d*(l-z) ≤ h := by
    have hlt := hH.step_bound hz.le hzl he
    rw [hfin z hz,← EReal.coe_add] at hlt
    exact EReal.coe_le_coe_iff.mp hlt
  have hc := hf.2.1.mono (show Icc x l ⊆ Ioi 0 from fun _ h => hx.trans_le h.1)
  have hl' : (H l).toReal = h := by rw [he,EReal.toReal_coe]
  obtain ⟨y,hy,hy'⟩ := intermediate_value_Icc hxl.le hc
    (show b ∈ Icc (H x).toReal (H l).toReal from ⟨by linarith [hr x hx hxl],by linarith⟩)
  have hy0 := hx.trans_le hy.1
  have hyl := hy.2.lt_of_ne (by rintro rfl; exact hbh.ne (hy'.symm.trans hl'))
  refine ⟨y,hy0.le,?_,.inr ⟨hy0,(hfin y hy0).trans (congrArg (fun t : ℝ => (t:EReal)) hy')⟩⟩
  change (H y).toReal = b at hy'
  linarith only [hy',hr y hy0 hyl]

end FrontSelection
