module

public import Solutions.Support.Gain
public import Solutions.Support.LowerBounds
public import Solutions.Support.Length

/-! # Unbounded extended limsup for vanishing lower rate -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {S s r : ℝ} {v : Scalar} {u : Fields} {g : Medium}

lemma Seeded.family (hv : Seeded v) : SeedFamily (fixed v) := by
  obtain ⟨B,hB,h⟩ := hv.2
  exact ⟨B,hB,_,h,fun _ _ => ⟨hv.1,le_rfl⟩⟩

lemma Feasible.starting_point {a c : Scalar} {H : Cost} {l : ℝ}
    (hf : Feasible a H s r l) (hg : Geometry S a c) (hH : GeneralCost H) (hs : s ≤ S) :
    l ≤ path a c H s := by
  refine le_trans (b := startValue a c H s r l) ?_ (hf.start_le hg hH hs)
  have hi : 0 ≤ effective a 0 r (H l).toReal :=
    mul_nonneg zero_le_two (intervalIntegral.integral_nonneg hf.1.1 (fun _ _ => Real.sqrt_nonneg _))
  exact (le_add_of_nonneg_right hi).trans
    (le_add_of_nonneg_right (ordinary_nonneg hg hf.1.1 hf.1.2 hs))

lemma Seeded.zero_rate (hv : Seeded v) (hg : Admissible S g) (hu : Evolves S g (fixed v) u)
    (h : lowerRate v = 0) (hs : s ∈ Ioc 0 S) (hr : r ∈ Ioo 0 s)
    (ha : 0 < primitive (growth g) r) {θ : ℝ} (hθ : θ ∈ Ioo (0:ℝ) 1) :
    limsup (observed u θ s) atTop = ⊤ := by
  by_contra hn
  obtain ⟨x,hx,_⟩ := EReal.lt_iff_exists_real_btwn.mp (lt_top_iff_ne_top.mpr hn)
  let l := |x|+1
  have hl : 0 < l := by unfold l; positivity
  have hx' : x ≤ l := (le_abs_self _).trans (lt_add_one _).le
  let k := primitive (growth g) r/l
  have hk : 0 < k := div_pos ha hl
  have hh : Regular (rateCost k) := ⟨k,rate_regular hk⟩
  have hf : Feasible (growth g) (rateCost k) s r l :=
    ⟨Ioo_subset_Icc_self hr,hl.le,by rw [rate_cost _ hl.le,show k*l = _ from div_mul_cancel₀ _ hl.ne']⟩
  have hy : x ≤ position g (rateCost k) s := hx'.trans (hf.starting_point hg.geometry hh.general hs.2)
  refine hx.not_ge ((EReal.coe_le_coe_iff.mpr hy).trans
    (lower_frequent hg hv.family hu hh hs hθ (tendsto_id (x := atTop)) ?_))
  intro b hb
  have he := (fixed_cost_scaling v hb).1
  rw [h,zero_mul,lowerCost,ite_eq_left hb] at he
  exact he.trans_le (hh.general.1.2 _ hb)

end FrontSelection
