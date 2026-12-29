module

public import Solutions.Support.TestingEnds

/-! # Comparison on the actual rightmost strip at the observation times -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

structure ObservedStrip (S : ℝ) (g : Medium) (v : Traces) (u : Fields) (T t : ℕ → ℝ)
    (s γ D m C : ℝ) : Prop where
  path : CommonPath S g v u
  rat : RationalLimits v T
  obs : Observes T t s
  slow : s ∈ Ioo 0 S
  diff : DifferentiableAt ℝ (upperPath g v) s
  wide : 0 < D
  floor : 0 < m
  cap : 0 < C
  strips : ∀ᶠ i in atTop, FrontStrip (u (T i)) (upperPath g v) (T i) (s/2) S γ D m C

def TailOrder (g : Medium) (u : Fields) (T : ℕ → ℝ) (s m : ℝ) (one plus : Bool) (Q : Scalar) :=
  ∃ ρ > (0:ℝ), ∃ Y : ℝ, ∀ᶠ σ in 𝓝[>] (0:ℝ), ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ i in atTop,
    ∀ τ : ℝ, |τ/T i-s| ≤ σ →
      let p := rightSlope (u (T i))
      (∀ y ∈ Icc Y (δ*T i), m ≤ p τ y →
        let r := ratioDrift g (T i) p Q τ y
        if one then ρ ≤ r else r ≤ -ρ) ∧
      (one = true → signedGap plus p Q τ (δ*T i) < 0)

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

lemma window : SlowWindow S (s/2) S :=
  ⟨half_pos h.slow.1,(half_lt_self h.slow.1).le.trans h.slow.2.le,le_rfl⟩

lemma frozen : Frozen g s := h.path.1.frozen (Ioo_subset_Icc_self h.slow)

lemma speed : leastSpeed g s ≤ c₀ := h.path.speed_lower h.slow h.diff

lemma late : Tendsto t atTop atTop := h.obs.late h.slow.1

lemma time : ∀ᶠ i in atTop, t i ∈ Ioo (s/2*T i) (S*T i) := by
  filter_upwards [h.obs.1.eventually (eventually_gt_atTop 0),
    h.obs.2.eventually (Ioo_mem_nhds (half_lt_self h.slow.1) h.slow.2)] with i hT ht
  exact ⟨(lt_div_iff₀ hT).mp ht.1,(div_lt_iff₀ hT).mp ht.2⟩

lemma rect (K : ℝ) : ∀ᶠ i in atTop,
    let w := u (T i)
    let U := Ioo (s/2*T i) (S*T i) ×ˢ Ioo (-(D*T i)) (D*T i)
    OpenBranch S (T i) g (v (T i)) w (rightInverse w) U ∧
    ∀ y ∈ Icc (-K) K, (t i,y) ∈ U ∧ InvertibleAt w (t i) y ∧
      rightSlope w (t i) y ∈ Icc m (C*Real.sqrt (1+|y|)) := by
  filter_upwards [h.strips,h.time,h.obs.1.eventually (eventually_gt_atTop 0),
    (h.obs.1.const_mul_atTop h.wide).eventually (eventually_gt_atTop K)]
      with i hi ht hT hi'
  refine ⟨(hi.closed (h.path.pde hT) h.window).interior,fun y hy => ?_⟩
  have hy' : y ∈ Ioo (-(D*T i)) (D*T i) :=
    ⟨(neg_lt_neg hi').trans_le hy.1,hy.2.trans_lt hi'⟩
  have he := hi.level _ (Ioo_subset_Icc_self ht) _ (Ioo_subset_Icc_self hy')
  exact ⟨⟨ht,hy'⟩,he.1,he.2.2⟩


lemma compare (hq : TestingWave g s one Q) (he : TailOrder g u T s m one plus Q)
    (hK : 0 < K) (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ y ∈ Icc (-K) K, signedGap plus (p₀ i) Q (t i) y < ε := by
  obtain ⟨ρ,hρ,Y,hy⟩ := he
  obtain ⟨b,hb⟩ := (skew_bot.eventually (gt_mem_nhds (by norm_num : (-1:ℝ) < -(1/2)))).exists_forall_of_atBot
  let R := max 1 (max Y (-b))
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  have hY : Y ≤ R := le_max_of_le_right (le_max_left _ _)
  have hb' : -b ≤ R := le_max_of_le_right (le_max_right _ _)
  let r := min ρ (1/2)
  have hr : 0 < r := lt_min hρ (by norm_num)
  obtain ⟨m',hm',h₁⟩ := hq.floor
  obtain ⟨M,hM,h₂⟩ := hq.ceiling
  have hm := lt_min h.floor hm'
  have hB := h.cap.trans_le (le_max_left C M)
  have hf := h.path.1.test_wave h.slow hq hm hB hr hR hK hε
  obtain ⟨σ,⟨⟨hh,h₃⟩,h₄⟩,hσ⟩ := (((hf.and hy).and
    (small_window (Icc_mem_nhds (half_lt_self h.slow.1) h.slow.2))).and
      (eventually_mem_nhdsWithin (s := Ioi (0:ℝ)))).exists
  have hσ' : 0 < σ := hσ
  have hs' : s-σ ≤ s+σ := by linarith
  have ha := (h₄ (left_mem_Icc.mpr hs')).1
  have hc := (h₄ (right_mem_Icc.mpr hs')).2
  obtain ⟨δ,⟨h₅,h₆⟩,hδ⟩ := ((hh.and h₃).and (Ioo_mem_nhdsGT h.wide)).exists
  filter_upwards [h.strips,h₆,h.obs.1.eventually h₅,h.obs.1.eventually (eventually_gt_atTop 0),
    h.late.eventually (eventually_ge_atTop 2),
    (h.obs.1.const_mul_atTop hδ.1).eventually (eventually_gt_atTop 1),
    h.obs.2.eventually (Metric.ball_mem_nhds s (half_pos hσ'))]
      with i hi hj h₇ hT ht hN h₈
  rw [Real.dist_eq] at h₈
  have hp := h.path.pde hT
  have hu := hi.sub hp h.window ha hc hδ.2.le
  have ho := hq.smooth h.frozen
  refine @h₇ (t i) (v (T i)) (u (T i)) (rightInverse (u (T i))) plus ?_ ht h₈.le
  refine ⟨hu,⟨ho,fun y _ => ⟨(min_le_right _ _).trans (h₁ _),le_max_of_le_right (h₂ _)⟩,?_,?_⟩,hN,hm⟩
  · intro τ hτ y hy
    have hv := (hi.control hT ha hc hδ.2.le hτ hy).2
    have hy' := h.floor.trans_le hv.1
    have h₉ := h.path.1.logistic_pos
      (div_mem_window hT (Ioc_subset_Icc_self (hu.time hτ))) y
    refine ⟨⟨(min_le_left _ _).trans hv.1,hv.2.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))⟩,?_,?_⟩
    · intro hl
      have hb'' := hb y (by linarith only [hb',hl])
      change r ≤ ratioDrift _ _ (p₀ i) _ _ _
      rw [ratioDrift_eq hy' (hq.pos _)]
      have h₁₀ := div_pos h₉ (mul_pos hy' (hq.pos y))
      exact (min_le_right _ _).trans (by linarith only [h₁₀,hb''])
    intro hl
    have h₁₀ := (hj τ ((scaled_band hT).mpr hτ)).1 y ⟨hY.trans hl.le,hy.2⟩ hv.1
    dsimp only at h₁₀ ⊢
    split <;> rename_i e <;> simp only [e,ite_true] at h₁₀
    · exact (min_le_left _ _).trans h₁₀
    exact h₁₀.trans (neg_le_neg (min_le_left _ _))
  intro ho'
  exact hu.edge_blank (zero_lt_one.trans hN) ho hq.pos (fun τ hτ =>
    (hj τ ((scaled_band hT).mpr hτ)).2 ho')

end ObservedStrip

end FrontSelection
