module

public import Solutions.Support.ObservedStrip

/-! # The two growth alternatives for the drift and the edge order -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {S s γ D m C K ε d c Y ρ : ℝ} {g : Medium} {v : Traces} {u : Fields}
    {T t : ℕ → ℝ} {Q : Scalar} {one plus : Bool}
local notation "X" => upperPath g v
local notation "c₀" => deriv X s
local notation "P₀" => frozenSlope g s c₀
local notation "p₀" => fun i => rightSlope (u (T i))
local notation "n₀" => nuMinus (growth g) s c₀

namespace ObservedStrip
variable (h : ObservedStrip S g v u T t s γ D m C)
include h

lemma flat_order (ha : growth g s = 0) (plus : Bool) :
    TailOrder g u T s m false plus (leastSlope g s) := by
  have h₀ := h.path.1.test_ratio h.slow h.floor h.frozen.beta_pos h.frozen.star_top
  rw [ha,zero_div,zero_sub] at h₀
  obtain ⟨U,hU,V,hV,he⟩ := mem_prod_iff.mp
    (h₀.eventually (gt_mem_nhds (by norm_num : (-1:ℝ) < -(1/2))))
  obtain ⟨Y,hY⟩ := mem_atTop_sets.mp hV
  refine ⟨1/2,by norm_num,Y,?_⟩
  filter_upwards [small_window hU,small_window (Icc_mem_nhds h.slow.1 h.slow.2)] with σ hσ hs
  exact Eventually.of_forall fun δ => Eventually.of_forall fun i τ ht => by
    have ht' : τ/T i ∈ Icc (s-σ) (s+σ) := by
      rw [abs_le] at ht
      constructor <;> linarith
    refine ⟨?_,by simp⟩
    intro y hy hp
    have hq := h.frozen.star.pos y
    have h₁ : g (τ/T i) (logistic y)/(m*leastSlope g s y)-skew y < -(1/2) :=
      he (show (τ/T i,y) ∈ U ×ˢ V from ⟨hσ ht',hY _ hy.1⟩)
    have hg := h.path.1.logistic_pos (hs ht') y
    dsimp only
    rw [ite_eq_right (by decide),ratioDrift_eq (h.floor.trans_le hp) hq]
    exact (sub_le_sub (div_le_div_of_nonneg_left hg.le (mul_pos h.floor hq)
      (mul_le_mul_of_nonneg_right hp hq.le)) le_rfl).trans h₁.le

lemma edge_order (ha : 0 < growth g s) (hd : leastSpeed g s < d)
    (he : if plus then c₀ < d else d < c₀) :
    ∀ᶠ σ in 𝓝[>] (0:ℝ), ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ i in atTop,
      ∀ τ : ℝ, |τ/T i-s| ≤ σ →
        signedGap plus (p₀ i) (frozenSlope g s d) τ (δ*T i) < 0 := by
  let n' := nuMinus (growth g) s d
  have hn : if plus then n' < n₀ else n₀ < n' := by
    cases plus
    · exact h.frozen.root_decreases ha hd.le he
    exact h.frozen.root_decreases ha h.speed he
  obtain ⟨E⟩ := ExteriorWindow.exists_window h.path h.rat h.window
  have hi {η : ℝ} (hη : 0 < η) := E.at_height h.slow ⟨half_lt_self h.slow.1,h.slow.2⟩ h.diff hη
  have hq := h.frozen.faster_top hd
  cases plus
  · simp only [Bool.false_eq_true,ite_false] at he hn
    have hη := half_pos (sub_pos.mpr hn)
    filter_upwards [hi hη] with σ hσ
    filter_upwards [hσ,eventually_mem_nhdsWithin] with δ hδ hδ'
    have h₁ : n₀ + (n'-n₀)/2 < n' := by linarith
    filter_upwards [hδ,(h.obs.1.const_mul_atTop (show 0 < δ from hδ')).eventually
      (hq.eventually (lt_mem_nhds h₁))] with i hi hj τ ht
    have h₂ := (hi τ ht).2.2 (hd.trans he)
    simp only [signedGap,partSign,Bool.false_eq_true,ite_false,neg_one_mul,neg_lt_zero,sub_pos]
    exact h₂.trans hj
  simp only [ite_true] at he hn
  have hη := half_pos (sub_pos.mpr hn)
  filter_upwards [hi hη] with σ hσ
  filter_upwards [hσ,eventually_mem_nhdsWithin] with δ hδ hδ'
  have h₁ : n' < n₀ - (n₀-n')/2 := by linarith
  filter_upwards [hδ,(h.obs.1.const_mul_atTop (show 0 < δ from hδ')).eventually
    (hq.eventually (gt_mem_nhds h₁))] with i hi hj τ ht
  simp only [signedGap,partSign,ite_true,one_mul,sub_neg]
  exact hj.trans (hi τ ht).2.1


lemma growing_order (ha : 0 < growth g s) (hd : leastSpeed g s < d)
    (he : if plus then c₀ < d else d < c₀) :
    TailOrder g u T s m true plus (frozenSlope g s d) := by
  let n := nuMinus (growth g) s d
  let Q := frozenSlope g s d
  have hf := h.frozen
  have hn : 0 < n := nuMinus_pos ha (hf.least_lower.trans hd.le)
  obtain ⟨P,hP,hP'⟩ := exists_between ((lt_div_iff₀ hn).mpr (hf.root_gap ha hd))
  have hp := hf.beta_pos.trans hP
  have hs := sub_pos.mpr ((one_lt_div (mul_pos hp hn)).mpr ((lt_div_iff₀ hn).mp hP'))
  obtain ⟨ρ,hρ,hr⟩ := exists_between hs
  have ht := h.path.1.test_ratio h.slow hp hn (hf.faster_top hd)
  obtain ⟨U,hU,V,hV,h₁⟩ := mem_prod_iff.mp (ht.eventually (lt_mem_nhds hr))
  obtain ⟨Y,hY⟩ := mem_atTop_sets.mp hV
  obtain ⟨Z,h₂⟩ := h.path.right_strip h.rat h.slow (sub_pos.mpr hP)
  simp only [add_sub_cancel] at h₂
  refine ⟨ρ,hρ,max Y Z,?_⟩
  filter_upwards [h₂,h.edge_order ha hd he,small_window hU,
    small_window (Icc_mem_nhds h.slow.1 h.slow.2)] with σ hσ hσ' h₃ h₄
  filter_upwards [hσ,hσ'] with δ hδ hδ'
  filter_upwards [hδ,hδ'] with i hi hi' τ hτ
  have ht' : τ/T i ∈ Icc (s-σ) (s+σ) := by
    rw [abs_le] at hτ
    constructor <;> linarith
  refine ⟨?_,fun _ => hi' _ hτ⟩
  intro y hy hpy
  obtain ⟨hy₁,hy₂⟩ := max_le_iff.mp hy.1
  have hQ := (hf.slope hd.le).pos y
  have h₅ := (hi _ hτ y ⟨hy₂,hy.2⟩).2
  have h₆ := h.path.1.logistic_pos (h₄ ht') y
  have h₇ : ρ < g (τ/T i) (logistic y)/(P*Q y)-skew y :=
    h₁ (show (τ/T i,y) ∈ U ×ˢ V from ⟨h₃ ht',hY _ hy₁⟩)
  dsimp only
  rw [ite_eq_left rfl,ratioDrift_eq (h.floor.trans_le hpy) hQ]
  exact h₇.le.trans (sub_le_sub (div_le_div_of_nonneg_left h₆.le
    (mul_pos (h.floor.trans_le hpy) hQ) (mul_le_mul_of_nonneg_right h₅ hQ.le)) le_rfl)

end ObservedStrip

end FrontSelection
