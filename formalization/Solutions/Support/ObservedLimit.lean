module

public import Solutions.Support.GrowthOrder

/-! # Compact convergence of observed slopes to the wave selected by the path -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

lemma CommonPath.flat_speed {S s : ℝ} {g : Medium} {v : Traces} {u : Fields}
    (hc : CommonPath S g v u) (hs : s ∈ Ioo 0 S)
    (hd : DifferentiableAt ℝ (upperPath g v) s) (ha : growth g s = 0) :
    deriv (upperPath g v) s = leastSpeed g s ∧
      exponents (growth g) (leastSpeed g) (lowerCost v) s = ∅ := by
  have he : exponents (growth g) (leastSpeed g) (lowerCost v) s = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro k ⟨r,l,h,ac⟩
    have hk := ac.positive hc.1.geometry hc.lower.choose_spec hs.2.le
    exact (sq_pos_of_pos hk).not_ge ((ac.endpoint hc.1.geometry hc.lower.floor hs.2.le).trans_eq ha)
  refine ⟨?_,he⟩
  rw [derivative_right_eq hd (velocity_sides hc.1.geometry hc.lower.choose_spec hs).rightDeriv]
  have hm := (velocity_max hc.1.geometry hc.lower.choose_spec (Ioo_subset_Ioc_self hs)).1
  simpa only [velocities,he,image_empty,insert_empty_eq,mem_singleton_iff] using hm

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

lemma perturb (K : ℝ) (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ d, |d-c₀| < δ → leastSpeed g s ≤ d →
      ∀ y ∈ Icc (-K) K, |frozenSlope g s d y-P₀ y| < ε := by
  let U := Ici (leastSpeed g s)
  have ht : ∀ᶠ d in 𝓝[U] c₀, ∀ y ∈ Icc (-K) K, |frozenSlope g s d y-P₀ y| < ε := by
    refine compact_uniform isCompact_Icc (h.frozen.slope h.speed).cont.continuousOn ?_ hε
    intro y hy
    have h₁ : Tendsto Prod.fst (𝓝[U] c₀ ×ˢ 𝓝[Icc (-K) K] y) (𝓝[U] c₀) := tendsto_fst
    have h₂ : Tendsto Prod.snd (𝓝[U] c₀ ×ˢ 𝓝[Icc (-K) K] y) (𝓝 y) :=
      tendsto_snd.mono_right nhdsWithin_le_nhds
    have hs := Ioo_subset_Icc_self h.slow
    simpa using h.path.1.slope_tendsto hs h.speed tendsto_const_nhds
      (h₁.mono_right nhdsWithin_le_nhds)
      ((h₁.eventually self_mem_nhdsWithin).mono fun _ hi => ⟨hs,hi⟩) h₂ 0 (by decide)
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhdsWithin_iff.mp ht
  exact ⟨δ,hδ,fun _ hd he => hb ⟨by rwa [Metric.mem_ball,Real.dist_eq],he⟩⟩

lemma least_ceiling (hK : 0 < K) (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ y ∈ Icc (-K) K, p₀ i (t i) y < leastSlope g s y+ε := by
  have ht : ∀ᶠ i in atTop, t i ∈ Ioc 0 (S*T i) := by
    filter_upwards [h.time,h.obs.1.eventually (eventually_gt_atTop 0)] with i hi hT
    exact ⟨(mul_pos h.window.1 hT).trans hi.1,hi.2.le⟩
  filter_upwards [h.rect K,h.path.1.late_slope s (Ioo_subset_Ioc_self h.slow) T t h.obs ht
    K hK _ (half_pos hε)] with i hi hj y hy
  have p := hi.1.pde
  exact (hj _ _ p.initial p.solves y hy _ (hi.1.value (hi.2 _ hy).1)).trans_lt
    (by linarith only [hε])


lemma growing_limit (ha : 0 < growth g s) (hK : 0 < K) (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ y ∈ Icc (-K) K, |p₀ i (t i) y - P₀ y| < ε := by
  obtain ⟨δ,hδ,hp⟩ := h.perturb K (half_pos hε)
  obtain ⟨d,hd,hd'⟩ := exists_between (lt_add_of_pos_right c₀ hδ)
  have h₁ := h.speed.trans_lt hd
  have h₂ := hp d (abs_lt.mpr ⟨by linarith,by linarith⟩) h₁.le
  have hl := h.compare (h.frozen.faster_test ha h₁) (h.growing_order (plus := true) ha h₁ hd)
    hK (half_pos hε)
  have hu : ∀ᶠ i in atTop, ∀ y ∈ Icc (-K) K, p₀ i (t i) y < P₀ y+ε := by
    rcases h.speed.eq_or_lt with he|he
    · rw [← he]
      exact h.least_ceiling hK hε
    obtain ⟨b,hb,hb'⟩ := exists_between (max_lt he (sub_lt_self c₀ hδ))
    obtain ⟨h₃,h₄⟩ := max_lt_iff.mp hb
    have h₅ := hp b (abs_lt.mpr ⟨by linarith,by linarith⟩) h₃.le
    filter_upwards [h.compare (h.frozen.faster_test ha h₃)
      (h.growing_order (plus := false) ha h₃ hb') hK (half_pos hε)] with i hi y hy
    have hj := hi _ hy
    simp only [signedGap,partSign,Bool.false_eq_true,ite_false,neg_one_mul] at hj
    linarith only [hj,(abs_lt.mp (h₅ y hy)).2]
  filter_upwards [hl,hu] with i hi hj y hy
  have hh := hi y hy
  simp only [signedGap,partSign,ite_true,one_mul] at hh
  rw [abs_lt]
  constructor <;> linarith only [hh,(abs_lt.mp (h₂ y hy)).1,hj y hy]

lemma limit (hK : 0 < K) (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ y ∈ Icc (-K) K, |p₀ i (t i) y - P₀ y| < ε := by
  rcases h.frozen.growth_nonneg.eq_or_lt with ha|ha
  · rw [(h.path.flat_speed h.slow h.diff ha.symm).1]
    filter_upwards [h.compare h.frozen.star_test (h.flat_order ha.symm true) hK hε,
      h.compare h.frozen.star_test (h.flat_order ha.symm false) hK hε] with i hi hj y hy
    have h₁ := hi _ hy
    have h₂ := hj _ hy
    simp only [signedGap,partSign,Bool.false_eq_true,ite_true,ite_false,
      one_mul,neg_one_mul,leastSlope] at h₁ h₂
    rw [abs_lt]
    constructor <;> linarith only [h₁,h₂]
  exact h.growing_limit ha hK hε

end ObservedStrip

end FrontSelection
