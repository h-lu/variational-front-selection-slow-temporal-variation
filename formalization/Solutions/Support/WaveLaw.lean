module

public import Solutions.Support.SelectedRoot

/-! # Continuous least speed and the frozen wave law -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {g : Medium} {S s c d : ℝ} {P : Scalar}

lemma positive_infimum {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : Continuous P)
    (hp : ∀ y, 0 < P y) (hl : Tendsto P atBot (𝓝 a)) (hr : Tendsto P atTop (𝓝 b)) :
    ∃ m > (0:ℝ), ∀ y, m ≤ P y := by
  obtain ⟨u,hu⟩ := (hl.eventually_const_lt (half_lt_self ha)).exists_forall_of_atBot
  obtain ⟨v,hv⟩ := (hr.eventually_const_lt (half_lt_self hb)).exists_forall_of_atTop
  obtain ⟨x,_,hx⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (min_le_left v u)) hc.continuousOn
  refine ⟨min (P x) (min (a/2) (b/2)),lt_min (hp x) (lt_min (half_pos ha) (half_pos hb)),?_⟩
  intro y
  rcases le_total y u with h|h
  · exact min_le_of_right_le (min_le_of_left_le (hu _ h).le)
  rcases le_total v y with h'|h'
  · exact min_le_of_right_le (min_le_of_right_le (hv _ h').le)
  exact min_le_of_left_le (hx ⟨(min_le_right _ _).trans h,h'⟩)

lemma Frozen.left_pos (h : Frozen g s) (c : ℝ) : 0 < leftRoot g s c := by
  have hp := h.pos (right_mem_Ioc.mpr zero_lt_one)
  unfold leftRoot
  exact half_pos (sub_pos.mpr (Real.lt_sqrt_of_sq_lt (by linarith only [hp])))

lemma Frozen.star_floor (h : Frozen g s) : ∃ m > (0:ℝ), ∀ y, m ≤ leastSlope g s y :=
  positive_infimum (h.left_pos _) h.beta_pos h.star.cont h.star.pos
    (h.star.left_limit h) h.star_top

lemma Frozen.speed_perturb {k : Medium} {r m : ℝ} (h : Frozen g s) (h' : Frozen k r)
    (hf : ∀ y, m ≤ leastSlope g s y) (hd : leastSpeed g s ≤ d)
    (he : ∀ u ∈ unitI, |k r u - g s u| ≤ (d - leastSpeed g s)*m) : leastSpeed k r ≤ d := by
  apply h'.least.2
  refine h'.upper_test (fun y => (h.star.2 y).differentiableAt) h.star.1 ?_
  intro y
  rw [(h.star.2 y).deriv]
  have h₁ := (abs_le.mp (he _ (logistic_unit y))).2.trans
    (mul_le_mul_of_nonneg_left (hf y) (sub_nonneg.mpr hd))
  have h₂ := (div_le_iff₀ (h.star.pos y)).mpr h₁
  rw [sub_div] at h₂
  linarith only [h₂]

lemma Admissible.speed_cont (hg : Admissible S g) : ContinuousOn (leastSpeed g) (Icc 0 S) := by
  intro s hs
  have h := hg.frozen hs
  obtain ⟨E,he,hb⟩ := hg.g_error hs (tendsto_id (x := 𝓝[Icc 0 S] s))
  have hf : ∀ᶠ r in 𝓝[Icc 0 S] s, Frozen g r :=
    eventually_mem_nhdsWithin.mono fun _ hr => hg.frozen hr
  apply tendsto_order.mpr
  constructor
  · intro c hc
    rcases lt_or_ge c 0 with hneg|hn
    · exact hf.mono fun _ hr => hneg.trans hr.least_pos
    have hpos : 0 < flux g s c 1 := by
      refine (Real.sqrt_nonneg _).lt_of_ne ?_
      exact fun e => hc.not_ge (h.least.2 (h.speed_of_flux hn e.symm))
    have hu : Tendsto (fun _ : ℝ => (1:ℝ)) (𝓝[Icc 0 S] s) (𝓝[unitI] 1) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds,
        Eventually.of_forall fun _ => right_mem_Icc.mpr zero_le_one⟩
    have ht := tendsto_flux (G := fun _ => g) (R := id) h hn (right_mem_Icc.mpr zero_le_one)
      hf tendsto_const_nhds (Eventually.of_forall fun _ => hn) hu he hb
    filter_upwards [ht.eventually_const_lt hpos,hf] with r hr hr'
    exact lt_of_not_ge fun hc' => hr.ne' (hr'.speed_iff.mp (hr'.speed_mem.mpr hc')).2
  intro c hc
  obtain ⟨d,hd,hd'⟩ := exists_between hc
  obtain ⟨m,hm,hm'⟩ := h.star_floor
  filter_upwards [hf,hb,he.eventually (gt_mem_nhds (mul_pos (sub_pos.mpr hd) hm))]
    with r hr hr' he'
  exact (h.speed_perturb hr hm' hd.le (fun u hu => (hr' _ hu).trans he'.le)).trans_lt hd'

lemma Admissible.geometry (hg : Admissible S g) :
    Geometry S (growth g) (leastSpeed g) :=
  ⟨hg.1,hg.growth_continuous,hg.speed_cont,fun s hs =>
    ⟨hg.growth_nonneg s hs,(hg.frozen hs).least_lower,(hg.frozen hs).least_pos⟩⟩

lemma Admissible.wave_law (hg : Admissible S g) : WaveLaw S g := by
  refine ⟨hg.speed_cont,fun s hs => ?_⟩
  have h := hg.frozen hs
  refine ⟨h.least_pos,h.least_lower,h.least,fun c => ⟨h.speed_mem,?_,?_⟩⟩
  · intro W hm hw
    exact ⟨hw.strict hm h,hw.neg hm h⟩
  intro hc
  have hw := h.profile_wave hc
  exact ⟨⟨_,hw,fun _ hv => hv.unique h hw⟩,hw,hw.neg h⟩

end FrontSelection
