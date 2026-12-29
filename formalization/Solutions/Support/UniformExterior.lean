module

public import Solutions.Support.ExteriorTangents

/-! # Uniform bounds for observed slopes on closed exterior subbands -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {ι : Type*} {f : Filter ι} {b y : ι → ℝ} {j : ι → ℕ}
variable {S s r l h ξ k L R : ℝ} {g : Medium} {v : Traces} {u : Fields} {T : ℕ → ℝ}
local notation "X" => upperPath g v
local notation "A" => growth g
local notation "H₀" => subCost v T
local notation "I" => exteriorRate A X H₀
local notation "K" => halfSlopes A X H₀

namespace ExteriorWindow

variable (E : ExteriorWindow S g v u T L R)

lemma slope_near (hs : E.inside s ξ) (hz : ξ-X s < E.z) (ht : Tendsto j f atTop)
    (hb : Tendsto b f (𝓝 s)) (hy : Tendsto y f (𝓝 ξ)) (hm : ∀ᶠ i in f, b i ∈ Icc 0 S) :
    ∀ c < sInf (K s ξ), ∀ d > sSup (K s ξ),
      ∀ᶠ i in f, logSlope (u (T (j i))) (b i*T (j i)) (y i*T (j i)) ∈ Ioo c d := by
  intro c hc d hd
  obtain ⟨h,_,he⟩ := E.moving_tangents hs hz ht hb hy hm
  obtain ⟨μ,h₁,h₂⟩ := E.minorant hs hz
  have hk := E.slopes_nonempty hs
  have hK := E.slopes_compact hs
  have hl (z : ℝ) : sInf (K s ξ)-μ z ≤ Metric.infDist (μ z) (K s ξ) :=
    (Metric.le_infDist hk).mpr fun y hy => by
      rw [Real.dist_eq,abs_sub_comm]
      exact (sub_le_sub_right (csInf_le hK.bddBelow hy) _).trans (le_abs_self _)
  have hu (z : ℝ) : μ z-sSup (K s ξ) ≤ Metric.infDist (μ z) (K s ξ) :=
    (Metric.le_infDist hk).mpr fun y hy => by
      rw [Real.dist_eq]
      exact (sub_le_sub_left (le_csSup hK.bddAbove hy) _).trans (le_abs_self _)
  have h₃ : Tendsto (fun z : ℝ => z/(4*h)) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0:ℝ))).div_const (4*h)
  have h₄ := (h₂.add h₃).const_add c
  have h₅ := (h₂.sub h₃).const_add (sSup (K s ξ))
  rw [add_zero,add_zero] at h₄
  rw [sub_zero,add_zero] at h₅
  obtain ⟨z,hz',⟨⟨a,ha,ha'⟩,hz₁⟩,hz₂⟩ := ((eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)).and
    (((he.and h₁).and (h₄.eventually (gt_mem_nhds hc))).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨w,hw',⟨⟨p,hp,hp'⟩,hw₁⟩,hw₂⟩ := ((eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Iio 0)).and
    (((he.and h₁).and (h₅.eventually (gt_mem_nhds hd))).filter_mono nhdsWithin_le_nhds)).exists
  have h₆ : z*c < I s (ξ+z)-I s ξ-z^2/(4*h) := by
    have hq : c+z/(4*h) < μ z := by linarith only [hl z,hz₂]
    linarith only [hz₁,mul_lt_mul_of_pos_left hq hz',show z*(z/(4*h)) = z^2/(4*h) by ring]
  have h₇ : w*d < I s (ξ+w)-I s ξ-w^2/(4*h) := by
    have hw : μ w < d+w/(4*h) := by linarith only [hu w,hw₂]
    linarith only [hw₁,mul_lt_mul_of_neg_left hw hw',show w*(w/(4*h)) = w^2/(4*h) by ring]
  filter_upwards [ha',hp',ha.eventually (lt_mem_nhds h₆),hp.eventually (lt_mem_nhds h₇)]
    with i hi hj ha hp
  exact ⟨lt_of_mul_lt_mul_left (ha.trans_le hi) (show 0 ≤ z from le_of_lt hz'),
    lt_of_mul_lt_mul_left (a := -w) (by rw [neg_mul,neg_mul,neg_lt_neg_iff]; exact hp.trans_le hj)
      (neg_nonneg.mpr (le_of_lt hw'))⟩


lemma edge_control {d e : ℝ} (hd : 0 < d) (he : e < E.z) :
    ∀ᶠ i in atTop, ∀ t ∈ Icc L R, ∀ y ∈ Icc d e,
      let x := (X t+y)*T i
      0 < u (T i) (t*T i) x ∧ E.m/2 < logSlope (u (T i)) (t*T i) x := by
  apply compact_eventually isCompact_Icc
  intro t ht
  apply compact_eventually isCompact_Icc
  intro z hz
  let F := ((atTop : Filter ℕ) ×ˢ 𝓝[Icc L R] t) ×ˢ 𝓝[Icc d e] z
  have h₁ : Tendsto (fun p : (ℕ × ℝ) × ℝ => p.1.1) F atTop := tendsto_fst.comp tendsto_fst
  have h₂ : Tendsto (fun p : (ℕ × ℝ) × ℝ => p.1.2) F (𝓝[Icc L R] t) := tendsto_snd.comp tendsto_fst
  have h₃ : Tendsto Prod.snd F (𝓝 z) := tendsto_snd.mono_right nhdsWithin_le_nhds
  have hs : E.inside t (X t+z) := ⟨ht,by rw [add_sub_cancel_left]; exact ⟨hd.trans_le hz.1,hz.2.trans he.le⟩⟩
  have hx : X t+z-X t < E.z := by rw [add_sub_cancel_left]; exact hz.2.trans_lt he
  have h₄ := h₂.mono_right nhdsWithin_le_nhds
  have hm := (h₂.eventually eventually_mem_nhdsWithin).mono fun _ h => Ioc_subset_Icc_self (E.window h)
  have h₅ := (upper_limit E.hc h₄ hm (Ioc_subset_Icc_self (E.window ht))).add h₃
  have h₆ := E.slope_near hs hx h₁ h₄ h₅ hm (E.m/2)
    ((half_lt_self E.m_pos).trans_le (E.slope_lower hs (E.slope_min hs))) _ (lt_add_one _)
  filter_upwards [h₆,E.lower_point hs h₁ h₄ h₅ hm (lt_add_one _)] with i hi hj
  exact ⟨(Real.exp_pos _).trans_le hj,hi.1⟩

lemma edge_small {d : ℝ} (hd : 0 < d) (he : d < E.z) :
    ∃ c > (0:ℝ), ∀ᶠ i in atTop, ∀ t ∈ Icc L R,
      farValue (u (T i)) (t*T i) ((X t+d)*T i) ≤ Real.exp (-T i*c) := by
  have hi (t) (ht : t ∈ Icc L R) : E.inside t (X t+d) :=
    ⟨ht,by rw [add_sub_cancel_left]; exact ⟨hd,he.le⟩⟩
  have hX := E.hc.cont.mono (Icc_subset_Icc E.win.1.le E.win.2.2)
  have hc : ContinuousOn (fun t => I t (X t+d)) (Icc L R) :=
    E.cost_cont.comp (continuousOn_id.prodMk (hX.add continuousOn_const)) hi
  obtain ⟨r,hr,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr E.win.2.1) hc
  have hp := E.cost_pos (hi _ hr)
  refine ⟨_,half_pos hp,?_⟩
  apply compact_eventually isCompact_Icc
  intro t ht
  have hh : Tendsto Prod.snd ((atTop : Filter ℕ) ×ˢ 𝓝[Icc L R] t) (𝓝[Icc L R] t) := tendsto_snd
  exact E.upper_point (hi _ ht) tendsto_fst (hh.mono_right nhdsWithin_le_nhds)
    (((hX _ ht).tendsto.comp hh).add_const d) ((hh.eventually eventually_mem_nhdsWithin).mono
      fun _ h => Ioc_subset_Icc_self (E.window h)) ((half_lt_self hp).trans_le (hmin ht))

lemma edge_large {d c : ℝ} (hd : 0 < d) (he : d < E.z) (hc : E.C*d < c) :
    ∀ᶠ i in atTop, ∀ t ∈ Icc L R, Real.exp (-T i*c) ≤ u (T i) (t*T i) ((X t+d)*T i) := by
  apply compact_eventually isCompact_Icc
  intro t ht
  have hs : E.inside t (X t+d) := ⟨ht,by rw [add_sub_cancel_left]; exact ⟨hd,he.le⟩⟩
  have hX := E.hc.cont.mono (Icc_subset_Icc E.win.1.le E.win.2.2)
  have hh : Tendsto Prod.snd ((atTop : Filter ℕ) ×ˢ 𝓝[Icc L R] t) (𝓝[Icc L R] t) := tendsto_snd
  exact E.lower_point hs tendsto_fst (hh.mono_right nhdsWithin_le_nhds)
    (((hX _ ht).tendsto.comp hh).add_const d) ((hh.eventually eventually_mem_nhdsWithin).mono
      fun _ h => Ioc_subset_Icc_self (E.window h)) ((E.cost_upper hs).trans_lt (by
        rwa [add_sub_cancel_left]))

end ExteriorWindow

end FrontSelection
