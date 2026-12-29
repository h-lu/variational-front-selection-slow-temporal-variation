module

public import Solutions.Support.EdgeLong
public import Solutions.Support.FrontStrip

/-! # Transferring minimizing slopes to logarithmic derivatives -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

lemma small_window {s : ℝ} {U : Set ℝ} (hu : U ∈ 𝓝 s) :
    ∀ᶠ σ in 𝓝[>] (0:ℝ), Icc (s-σ) (s+σ) ⊆ U := by
  obtain ⟨a,ha,h⟩ := Metric.mem_nhds_iff.mp hu
  filter_upwards [Ioo_mem_nhdsGT ha] with σ hσ t ht
  apply h
  rw [Metric.mem_ball,Real.dist_eq,abs_lt]
  constructor <;> linarith only [hσ.2,ht.1,ht.2]

lemma small_offsets {s : ℝ} {p : ℝ → ℝ → Prop}
    (hp : ∀ᶠ z in 𝓝 s ×ˢ 𝓝[>] (0:ℝ), p z.1 z.2) :
    ∀ᶠ σ in 𝓝[>] (0:ℝ), ∃ e > (0:ℝ), ∀ t ∈ Icc (s-σ) (s+σ),
      ∀ y ∈ Ioc 0 e, p t y := by
  obtain ⟨U,hU,V,hV,h⟩ := mem_prod_iff.mp hp
  obtain ⟨a,ha,ha'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hV
  filter_upwards [small_window hU] with σ hσ
  exact ⟨_,half_pos ha,fun t ht y hy => h (show (t,y) ∈ U ×ˢ V from
    ⟨hσ ht,ha' ⟨hy.1,hy.2.trans_lt (half_lt_self ha)⟩⟩)⟩

variable {S s r l h ξ k L R : ℝ} {g : Medium} {v : Traces} {u : Fields} {T : ℕ → ℝ}
local notation "X" => upperPath g v
local notation "A" => growth g
local notation "H₀" => subCost v T
local notation "I" => exteriorRate A X H₀
local notation "K" => halfSlopes A X H₀

namespace ExteriorWindow

variable (E : ExteriorWindow S g v u T L R)


variable {d e a b n η : ℝ} {P : Prop}

include E in
lemma edge_minimizers (hs : s ∈ Ioo 0 S) (hw : s ∈ Ioo L R)
    (hd : DifferentiableAt ℝ X s) (he : 0 < η) :
    let n := nuMinus A s (deriv X s)
    ∀ᶠ σ in 𝓝[>] (0:ℝ), ∃ e > (0:ℝ), ∀ t ∈ Icc (s-σ) (s+σ), ∀ y ∈ Ioc 0 e,
      ∀ q ∈ K t (X t+y), n-η < q ∧ (leastSpeed g s < deriv X s → q < n+η) := by
  intro n
  apply small_offsets
  let F := 𝓝 s ×ˢ 𝓝[>] (0:ℝ)
  have hb : Tendsto Prod.fst F (𝓝 s) := tendsto_fst
  have hy : Tendsto Prod.snd F (𝓝[>] 0) := tendsto_snd
  have hi : ∀ᶠ z in F, E.inside z.1 (X z.1+z.2) := by
    filter_upwards [hb.eventually (Icc_mem_nhds hw.1 hw.2),
      hy.eventually (Ioc_mem_nhdsGT E.width)] with z hz hz'
    exact ⟨hz,by rw [add_sub_cancel_left]; exact hz'⟩
  have h₁ : n-η < deriv X s/2 := by
    unfold n nuMinus
    linarith only [Real.sqrt_nonneg ((deriv X s)^2-4*A s),he]
  have h₂ := E.near_slopes hs hd hb hy hi (Ioi_mem_nhds (sub_lt_self n he))
    (.inr ⟨_,h₁,Subset.rfl⟩)
  by_cases hf : leastSpeed g s < deriv X s
  · filter_upwards [h₂,E.near_slopes hs hd hb hy hi (Iio_mem_nhds (lt_add_of_pos_right n he))
      (.inl hf)] with z hz hz' q hq
    exact ⟨hz hq,fun _ => hz' hq⟩
  filter_upwards [h₂] with z hz q hq
  exact ⟨hz hq,fun h => (hf h).elim⟩

lemma log_band (hw : Icc a b ⊆ Icc L R) (hd : 0 < d) (he : e < E.z)
    (hm : ∀ t ∈ Icc a b, ∀ y ∈ Ioc 0 e, ∀ q ∈ K t (X t+y), n-η < q ∧ (P → q < n+η)) :
    ∀ᶠ i in atTop, ∀ t ∈ Icc a b, ∀ y ∈ Icc d e,
      let z := logSlope (u (T i)) (t*T i) ((X t+y)*T i)
      n-η < z ∧ (P → z < n+η) := by
  apply compact_eventually isCompact_Icc
  intro t ht
  apply compact_eventually isCompact_Icc
  intro z hz
  let F := ((atTop : Filter ℕ) ×ˢ 𝓝[Icc a b] t) ×ˢ 𝓝[Icc d e] z
  have h₁ : Tendsto (fun p : (ℕ × ℝ) × ℝ => p.1.1) F atTop := tendsto_fst.comp tendsto_fst
  have h₂ : Tendsto (fun p : (ℕ × ℝ) × ℝ => p.1.2) F (𝓝[Icc a b] t) := tendsto_snd.comp tendsto_fst
  have h₃ : Tendsto Prod.snd F (𝓝 z) := tendsto_snd.mono_right nhdsWithin_le_nhds
  have hs : E.inside t (X t+z) :=
    ⟨hw ht,by rw [add_sub_cancel_left]; exact ⟨hd.trans_le hz.1,hz.2.trans he.le⟩⟩
  have hx : X t+z-X t < E.z := by rw [add_sub_cancel_left]; exact hz.2.trans_lt he
  have h₄ := h₂.mono_right nhdsWithin_le_nhds
  have h₅ := (h₂.eventually eventually_mem_nhdsWithin).mono fun _ h =>
    Ioc_subset_Icc_self (E.window (hw h))
  have h₆ := (upper_limit E.hc h₄ h₅ (Ioc_subset_Icc_self (E.window (hw ht)))).add h₃
  have hj := hm t ht z ⟨hd.trans_le hz.1,hz.2⟩
  have h₇ := E.slope_near hs hx h₁ h₄ h₆ h₅ _ (hj _ (E.slope_min hs)).1
  by_cases hP : P
  · have h₈ := (hj _ ((E.slopes_compact hs).sSup_mem (E.slopes_nonempty hs))).2 hP
    exact (h₇ _ h₈).mono fun _ h => ⟨h.1,fun _ => h.2⟩
  exact (h₇ _ (lt_add_one _)).mono fun _ h => ⟨h.1,fun hp => (hP hp).elim⟩


lemma edge_position (he : 0 < e) (he' : e < E.z) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∃ d > (0:ℝ), ∀ᶠ i in atTop, ∀ t ∈ Icc L R,
      InvertibleAt (u (T i)) (t*T i) (δ*T i) ∧
      rightInverse (u (T i)) (t*T i) (δ*T i)/T i-X t ∈ Icc d e := by
  obtain ⟨γ,_,D,hD,m,_,C,_,hh⟩ := E.hc.strip E.ht E.win
  obtain ⟨c,hc,h₀⟩ := E.far_small he he'
  filter_upwards [Ioo_mem_nhdsGT (lt_min hc hD)] with δ hδ
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hδ.2
  obtain ⟨d,hd,hd'⟩ := exists_between (lt_min he (div_pos hδ.1 E.pos))
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp hd'
  refine ⟨d,hd,?_⟩
  filter_upwards [hh,h₀,E.edge_large hd (h₃.trans he') ((lt_div_iff₀' E.pos).mp h₄),
    E.ht.1.eventually (eventually_gt_atTop 0),E.ht.1.eventually (logistic_floor hδ.1 h₁)]
    with i hi hj hk hT h₅ t ht
  have h₆ : t*T i ∈ Icc (L*T i) (R*T i) :=
    ⟨mul_le_mul_of_nonneg_right ht.1 hT.le,mul_le_mul_of_nonneg_right ht.2 hT.le⟩
  have h₇ : δ*T i ∈ Icc (-(D*T i)) (D*T i) :=
    ⟨(neg_nonpos.mpr (mul_nonneg hD.le hT.le)).trans (mul_pos hδ.1 hT).le,
      mul_le_mul_of_nonneg_right h₂.le hT.le⟩
  have hx := (hi.level _ h₆ _ h₇).1
  refine ⟨hx,?_,?_⟩
  · have hl := logi_bound (δ*T i)
    rw [show -(δ*T i) = -T i*δ by ring] at hl
    rw [le_sub_iff_add_le,add_comm,le_div_iff₀ hT]
    exact hx.1.le_level (hl.trans (hk _ ht))
  by_contra! hn
  have h₈ := hj _ ht _ (show X t+e ≤ rightInverse (u (T i)) (t*T i) (δ*T i)/T i by
    linarith only [hn])
  exact (h₈.trans_lt h₅).ne hx.1.2

end ExteriorWindow


lemma edge_conversion {w : Field} {t y n η : ℝ} {P : Prop}
    (hi : InvertibleAt w t y)
    (hl : (n-η)*(1-logistic y) < n-η/2) (hu : n+η/2 < (n+η)*(1-logistic y))
    (hq : let z := logSlope w t (rightInverse w t y)
          n-η/2 < z ∧ (P → z < n+η/2)) :
    n-η < rightSlope w t y ∧ (P → rightSlope w t y < n+η) := by
  have hp := sub_pos.mpr (logistic_lt y)
  have he : logSlope w t (rightInverse w t y) = rightSlope w t y*(1-logistic y) := by
    have hx : w t (rightInverse w t y) = logistic y := hi.1.2
    rw [logSlope,hx,rightSlope,branchSlope,slopeAt,jac,← div_div,div_mul_cancel₀ _ hp.ne']
  dsimp only at hq
  rw [he] at hq
  exact ⟨lt_of_mul_lt_mul_right (hl.trans hq.1) hp.le,
    fun h => lt_of_mul_lt_mul_right ((hq.2 h).trans hu) hp.le⟩

lemma ExteriorWindow.at_height {S s L R η : ℝ} {g : Medium} {v : Traces} {u : Fields}
    {T : ℕ → ℝ} (E : ExteriorWindow S g v u T L R)
    (hs : s ∈ Ioo 0 S) (hw : s ∈ Ioo L R)
    (hd : DifferentiableAt ℝ (upperPath g v) s) (he : 0 < η) :
    let n := nuMinus (growth g) s (deriv (upperPath g v) s)
    ∀ᶠ σ in 𝓝[>] (0:ℝ), ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ i in atTop, ∀ t : ℝ,
      |t/T i - s| ≤ σ →
        let y := δ*T i
        let p := rightSlope (u (T i)) t y
        InvertibleAt (u (T i)) t y ∧ n-η < p ∧
          (leastSpeed g s < deriv (upperPath g v) s → p < n+η) := by
  intro n
  filter_upwards [E.edge_minimizers hs hw hd (half_pos he),
    small_window (Icc_mem_nhds hw.1 hw.2)] with σ hσ hw'
  obtain ⟨e,he₁,he₂⟩ := hσ
  let b := min e (E.z/2)
  have hb : 0 < b := lt_min he₁ (half_pos E.width)
  have hb' : b < E.z := (min_le_right _ _).trans_lt (half_lt_self E.width)
  filter_upwards [E.edge_position hb hb',eventually_mem_nhdsWithin] with δ hδ hd'
  obtain ⟨d,h₀,h₁⟩ := hδ
  have h₂ := E.log_band hw' h₀ hb' (fun t ht y hy =>
    he₂ t ht y ⟨hy.1,hy.2.trans (min_le_left _ _)⟩)
  have h₃ := logistic_top.comp (E.ht.1.const_mul_atTop (show 0 < δ from hd'))
  have h₄ := (h₃.const_sub 1).const_mul (n-η)
  have h₅ := (h₃.const_sub 1).const_mul (n+η)
  rw [sub_zero,mul_one] at h₄ h₅
  filter_upwards [h₁,h₂,E.ht.1.eventually (eventually_gt_atTop 0),
    h₄.eventually (gt_mem_nhds (show n-η < n-η/2 by linarith)),
    h₅.eventually (lt_mem_nhds (show n+η/2 < n+η by linarith))]
    with i hi hj hT hl hu t ht
  have ht' : t/T i ∈ Icc (s-σ) (s+σ) := by
    rw [abs_le] at ht
    constructor <;> linarith
  have h₆ := hi _ (hw' ht')
  have h₇ := hj _ ht' _ h₆.2
  rw [div_mul_cancel₀ _ hT.ne'] at h₆
  simp only [div_mul_cancel₀ _ hT.ne',add_sub_cancel] at h₇
  exact ⟨h₆.1,edge_conversion h₆.1 hl hu h₇⟩

end FrontSelection
