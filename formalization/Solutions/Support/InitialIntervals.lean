module

public import Solutions.Support.PricedHeat

/-! # Spatial decomposition of the smoothed trace -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {ι : Type*} {f : Filter ι} {T : ι → ℝ} {V : ι → Scalar}
    {S d η σ r s l p : ℝ} {a c F v : Scalar} {H : Cost}

lemma Trace.indicator {I : Set ℝ} (hv : Trace v) (hi : MeasurableSet I) :
    Trace (I.indicator v) := by
  refine ⟨hv.1.indicator hi,fun y => ?_⟩
  by_cases hy : y ∈ I
  · rw [indicator_of_mem hy]; exact hv.2 y
  rw [indicator_of_notMem hy]
  exact ⟨le_rfl,zero_le_one⟩

lemma consecutive {X : Type*} [AddZeroClass X] (v : ℝ → X)
    {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    (Ioc a b).indicator v + (Ioc b c).indicator v = (Ioc a c).indicator v := by
  funext x
  rw [Pi.add_apply]
  rcases le_or_gt x b with h|h
  · simp [indicator,h,h.trans hbc,not_lt.mpr h]
  simp [indicator,h,hab.trans_lt h,not_le.mpr h]

lemma interval_steps {P : ℝ → ℝ → Prop} (hS : 0 ≤ S) {δ : ℝ} (hδ : 0 < δ)
    (h₀ : P 0 0) (htrans : ∀ r ∈ Icc 0 S, ∀ s ∈ Ioc r S, P 0 r → P r s → P 0 s)
    (hloc : ∀ r ∈ Icc 0 S, ∀ s ∈ Ioc r S, s-r ≤ δ → P r s) : P 0 S := by
  refine interval_chain hS h₀ htrans ?_
  intro t _
  refine ⟨Ioo (t-δ/2) (t+δ/2),Ioo_mem_nhds (by linarith) (by linarith),?_⟩
  intro r hr s hs hs'
  exact hloc _ hr _ hs (by
    linarith [(hs' (left_mem_Icc.mpr hs.1.le)).1,(hs' (right_mem_Icc.mpr hs.1.le)).2])

def spaceBin (T : ι → ℝ) (V : ι → Scalar) (r s : ℝ) : ι → Scalar :=
  fun i => (Ioc (T i*r) (T i*s)).indicator (V i)

namespace MovingWall

variable (h : MovingWall S a c H d η σ F) (hV : PricedTrace f T η H V)
include h hV

lemma space_bin (hr : 0 ≤ r) (hs : s-r ≤ η/2) :
    HeatVanishes f T S F a σ (spaceBin T V r s) 0 := by
  have hη := h.margin
  have hd := h.cost.2.1
  have hf : 0 < r+η := by positivity
  have he : 0 < r+η/2 := by positivity
  obtain ⟨p,hp,hp',hz⟩ : ∃ p ≥ (0:ℝ), (↑(p+d*η/4) : EReal) < H (r+η) ∧
      (p = primitive a S ∨ H (r+η/2) = ↑p) := by
    rcases h.cost.2.2 with h₁|h₂
    · refine ⟨_,h.geo.window.prim_nonneg (right_mem_Icc.mpr h.geo.1.le),?_,.inl rfl⟩
      rw [h₁ _ hf]
      exact EReal.coe_lt_top _
    let p := (H (r+η/2)).toReal
    have hx : H (r+η/2) = ↑p := cost_real h.cost.1 he.le (h₂.1 _ he)
    have hn := h.cost.1.2 _ he
    rw [hx] at hn
    refine ⟨p,EReal.coe_nonneg.mp hn,?_,.inr hx⟩
    have hb := h₂.2.2 _ (r+η) he.le (by linarith)
    rw [hx,← EReal.coe_add] at hb
    refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr ?_) hb
    nlinarith
  refine h.paid_vanish (l := r+η/2) hV.scales hp
    (hV.trace.mono fun i hi => hi.indicator measurableSet_Ioc) ?_ ?_
  · filter_upwards [hV.price _ hr _ hp'] with i hi y _
    unfold spaceBin
    by_cases hy : y ∈ Ioc (T i*r) (T i*s)
    · rw [indicator_of_mem hy]
      exact hi y hy.1.le
    rw [indicator_of_notMem hy]; positivity
  refine hz.imp_right fun h₁ => ⟨he,h₁,?_⟩
  filter_upwards [hV.scales.eventually (eventually_gt_atTop 0)] with i hi y hy
  exact indicator_of_notMem (show y ∉ Ioc (T i*r) (T i*s) from fun h' =>
    hy.not_ge (h'.2.trans (mul_le_mul_of_nonneg_left (by linarith) hi.le))) _

lemma space_bins (hl : 0 ≤ l) :
    HeatVanishes f T S F a σ (spaceBin T V 0 l) 0 := by
  refine interval_steps (P := fun r s => HeatVanishes f T S F a σ (spaceBin T V r s) 0)
    hl (half_pos h.margin) ?_ ?_ (fun _ hr _ _ hs => h.space_bin hV hr.1 hs)
  · have he : spaceBin T V 0 0 = 0 := by funext i y; simp [spaceBin]
    rw [he]
    exact heat_zero hV.scales h.geo.1 h.geo.2.1 h.lip σ
  intro r hr s hs h₁ h₂
  apply (h₁.add h₂).congr
  filter_upwards [hV.scales.eventually (eventually_gt_atTop 0)] with i hi
  exact ⟨fun y _ => congrFun (consecutive (V i)
    (mul_le_mul_of_nonneg_left hr.1 hi.le) (mul_le_mul_of_nonneg_left hs.1.le hi.le)) y,
      fun _ _ => zero_add _⟩

lemma initial_vanish : HeatVanishes f T S F a σ V 0 := by
  have hd := h.cost.2.1
  have he := h.margin
  have hp := h.geo.window.prim_nonneg (right_mem_Icc.mpr h.geo.1.le)
  let l := (primitive a S+1)/d
  have hl : 0 < l := by unfold l; positivity
  have hi : (↑(primitive a S+d*η/4) : EReal) < H (l+η) := by
    refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr ?_) (regular_lower h.cost (by positivity))
    have hx : d*l = primitive a S+1 := mul_div_cancel₀ _ hd.ne'
    nlinarith
  let W : ι → Scalar := fun i => (Ioi (T i*l)).indicator (V i)
  have hw : HeatVanishes f T S F a σ W 0 := by
    refine h.paid_vanish (l := 0) hV.scales hp
      (hV.trace.mono fun _ h' => h'.indicator measurableSet_Ioi) ?_ (.inl rfl)
    filter_upwards [hV.price _ hl.le _ hi] with i hi' y _
    dsimp only [W]
    by_cases hy : y ∈ Ioi (T i*l)
    · rw [indicator_of_mem hy]
      exact hi' _ (le_of_lt hy)
    rw [indicator_of_notMem hy]; positivity
  apply ((h.space_bins hV hl.le).add hw).congr
  refine Eventually.of_forall fun i => ⟨fun y hy => ?_,fun _ _ => zero_add _⟩
  change 0 < y at hy
  rcases le_or_gt y (T i*l) with hy'|hy'
  · simp [spaceBin,W,hy,hy',not_lt.mpr hy']
  simp [spaceBin,W,hy,hy',not_le.mpr hy']

end MovingWall

end FrontSelection
