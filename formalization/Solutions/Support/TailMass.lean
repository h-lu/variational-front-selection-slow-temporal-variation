module

public import Solutions.Support.Length
public import Solutions.Support.SmoothedPrice
public import Solutions.Support.RelativeHeat

/-! # Comparison of the full right tail with unit-window suprema -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

namespace Tail

variable {x a b c D : ℝ} {v : Scalar} {k : EReal}

lemma mass_bound (v : Scalar) (x : ℝ) : unitMass v x ≤ mass v (Ici x) := by
  refine iSup_le fun w => iSup_le fun hw => ?_
  exact lintegral_mono_set fun _ hz => hw.trans hz.1

lemma cost_bound (v : Scalar) (hx : 0 < x) :
    negLog x (mass v (Ici x)) ≤ negLog x (unitMass v x) :=
  negLog_antitone hx (mass_bound v x)

lemma cover (v : Scalar) (x : ℝ) : mass v (Ici x) ≤ ∑' n : ℕ, unitMass v (x+n) := by
  let I := fun n : ℕ => Icc (x+n) (x+n+1)
  have hu : Ici x ⊆ ⋃ n, I n := by
    intro y hy
    have hf := Nat.floor_le (sub_nonneg.mpr (show x ≤ y from hy))
    have hf' := Nat.lt_floor_add_one (y-x)
    exact mem_iUnion.mpr ⟨⌊y-x⌋₊,by unfold I; constructor <;> linarith⟩
  refine (lintegral_mono_set hu).trans ((lintegral_iUnion_le I _).trans ?_)
  exact tsum_le_tsum fun n => mass_le_windowMass v 1 (le_refl (x+n))

lemma from_units (ha : 0 < a)
    (hm : ∀ᶠ x : ℝ in atTop, (a : EReal) < negLog x (unitMass v x)) :
    ∀ᶠ x : ℝ in atTop, mass v (Ici x) ≤
      ENNReal.ofReal ((1-Real.exp (-a))⁻¹ * Real.exp (-x*a)) := by
  obtain ⟨R,hR⟩ := eventually_atTop.1 hm
  have hn := (Real.exp_pos (-a)).le
  have ht : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop R] with x hx hr
  apply (cover v x).trans
  rw [← tsum_geometric_of_lt_one hn ht,← tsum_mul_right,
    ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
      ((summable_geometric_of_lt_one hn ht).mul_right _)]
  refine tsum_le_tsum fun n => (exp_le_of_negLog (by positivity)
    (hR (x+n) (by have := Nat.cast_nonneg (α := ℝ) n; linarith))).trans_eq ?_
  rw [← Real.exp_nat_mul,← Real.exp_add]
  congr 2
  ring

lemma tail_of_unit_limit (hk : 0 < k)
    (h : Tendsto (fun x => negLog x (unitMass v x)) atTop (𝓝 k)) : TailRate v k := by
  refine ⟨hk,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro z hz
    obtain ⟨a,ha,ha'⟩ := EReal.lt_iff_exists_real_btwn.mp (max_lt hk hz)
    obtain ⟨b,hb,hb'⟩ := EReal.lt_iff_exists_real_btwn.mp ha'
    have hh := from_units (v := v) (EReal.coe_pos.mp ((le_max_left _ _).trans_lt
      (ha.trans hb))) (h.eventually (lt_mem_nhds hb'))
    filter_upwards [hh,absorb_exp (EReal.coe_lt_coe_iff.mp hb) ((1-Real.exp (-b))⁻¹),
      eventually_gt_atTop 0] with x hx he hp
    exact ((le_max_right _ _).trans_lt ha).trans_le ((negLog_exp hp a).symm.trans_le
      (negLog_antitone hp (hx.trans (ENNReal.ofReal_le_ofReal he))))
  intro z hz
  filter_upwards [h.eventually (gt_mem_nhds hz),eventually_gt_atTop 0] with x hx hp
  exact (cost_bound v hp).trans_lt hx

lemma split_cover (v : Scalar) (hx : 1 ≤ x) (hD : 0 < D) :
    mass v (Ici x) ≤ ENNReal.ofReal (D*x+1) * unitMass v x + mass v (Ici (D*x)) := by
  let n := ⌈D*x⌉₊
  have hx' : 0 ≤ x := zero_le_one.trans hx
  have hu : Ici x ⊆ Icc x (x+n*1) ∪ Ici (D*x) := by
    intro z hz
    rcases le_total (D*x) z with he|he
    · exact Or.inr he
    exact Or.inl ⟨hz,by unfold n; linarith [Nat.le_ceil (D*x)]⟩
  refine (lintegral_mono_set hu).trans ((lintegral_union_le _ _ _).trans
    (add_le_add ((mass_cover v one_pos le_rfl n).trans ?_) le_rfl))
  apply mul_le_mul_left
  rw [← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (Nat.ceil_lt_add_one (mul_nonneg hD.le hx')).le


lemma combine (hx : 1 ≤ x) (hD : 0 < D)
    (hu : unitMass v x ≤ ENNReal.ofReal (Real.exp (-x*b)))
    (hm : mass v (Ici (D*x)) ≤ ENNReal.ofReal (Real.exp (-x*b)))
    (he : (D+2)*x ≤ Real.exp ((b-a)*x)) :
    mass v (Ici x) ≤ ENNReal.ofReal (Real.exp (-x*a)) := by
  have hp : 0 < x := by linarith
  refine (split_cover v hx hD).trans ((add_le_add (mul_le_mul_right hu _) hm).trans ?_)
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = (D*x+2)*Real.exp (-x*b) := by ring
    _ ≤ Real.exp ((b-a)*x)*Real.exp (-x*b) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

lemma units_of_tail (h : TailRate v k) :
    Tendsto (fun x => negLog x (unitMass v x)) atTop (𝓝 k) := by
  refine tendsto_order.mpr ⟨fun z hz => ?_,fun z hz => ?_⟩
  · filter_upwards [h.2.eventually (lt_mem_nhds hz),eventually_gt_atTop 0] with x hx hp
    exact lt_of_lt_of_le hx (cost_bound v hp)
  obtain ⟨c,hc,hc'⟩ := EReal.lt_iff_exists_real_btwn.mp h.1
  obtain ⟨b,hb,hb'⟩ := EReal.lt_iff_exists_real_btwn.mp hz
  obtain ⟨a,ha,ha'⟩ := EReal.lt_iff_exists_real_btwn.mp hb
  have hcp := EReal.coe_pos.mp hc
  have hbp := EReal.coe_pos.mp (h.1.trans hb)
  have hab := EReal.coe_lt_coe_iff.mp ha'
  let D := b/c
  have hD : 0 < D := div_pos hbp hcp
  have ht := h.2.comp (tendsto_id.const_mul_atTop hD)
  filter_upwards [eventually_ge_atTop 1,ht.eventually (lt_mem_nhds hc'),
    h.2.eventually (gt_mem_nhds ha),linear_le_exp (sub_pos.mpr hab) (D+2)]
    with x hx hl hu he
  have hp : 0 < x := by linarith
  by_contra! hn
  have hm := exp_le_of_negLog (mul_pos hD hp)
    (show (c : EReal) < negLog (D*x) (mass v (Ici (D*x))) from hl)
  rw [show -(D*x)*c = -x*b by unfold D; field_simp] at hm
  have hw := exp_le_of_negLog hp (lt_of_lt_of_le hb' hn)
  exact (not_le_of_gt hu) ((negLog_exp hp a).symm.trans_le
    (negLog_antitone hp (combine hx hD hw hm he)))

lemma equivalence (v : Scalar) (hk : 0 < k) :
    TailRate v k ↔ lowerRate v = k ∧ upperRate v = k := by
  constructor
  · intro h
    exact ⟨(units_of_tail h).liminf_eq,(units_of_tail h).limsup_eq⟩
  rintro ⟨h₁,h₂⟩
  exact tail_of_unit_limit hk (tendsto_of_le_liminf_of_limsup_le h₁.ge h₂.le)

end Tail

end FrontSelection
