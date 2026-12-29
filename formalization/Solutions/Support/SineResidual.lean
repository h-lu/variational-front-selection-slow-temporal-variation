module

public import Solutions.Support.LinearAmplitude

/-! # Interior residual and weak endpoint conventions for the sine trial -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {S T r b h₀ p v R δ C x t x₀ : ℝ} {g : Medium} {a A X : Scalar}

lemma travel_range {f : Scalar} (ha : A t ∈ Ioc 0 δ) (hf : ∀ z, f z ∈ unitI)
    (X : Scalar) (x : ℝ) : travel A f X t x ∈ Icc 0 δ :=
  ⟨mul_nonneg ha.1.le (hf _).1,(mul_le_of_le_one_right ha.1.le (hf _).2).trans ha.2⟩

lemma sine_residual (h : LinearRemainder S g C) (hC : 0 < C) (ht : t/T ∈ Icc 0 S)
    (hδ : δ ≤ 1) (ha : A t ∈ Ioc 0 δ) {d : ℝ} (hd : HasDerivAt A d t)
    (hp : d ≤ (growth g (t/T) - p^2)*A t) (hv : 0 < v) (hx : HasDerivAt X v t)
    (hz : x-X t ∈ Ioo 0 R) :
    let w := travel A (sineProfile v R) X
    ContDiffAt ℝ 2 (w t) x ∧ ∃ d, HasDerivAt (fun r => w r x) d t ∧
      d - dxx w t x - reaction g (t/T) (w t x) ≤
        (v^2/4+Real.pi^2/R^2+C*δ-p^2)*w t x := by
  obtain ⟨hc,he⟩ := sine_jets v hz
  have hh := travel_range ha (sine_unit hv.le R) X x
  have hr := h.lower hC ht hh hδ
  refine ⟨travel_smooth _ _ hc,_,travel_time hd hx hc,?_⟩
  rw [travel_second _ _ hc]
  unfold travel at *
  linarith only [hr,congrArg (A t * ·) he,mul_le_mul_of_nonneg_right hp (sine_pos v hz).le]

lemma sine_parameters (hv : v ∈ Ioo 0 (2*p)) (C : ℝ) :
    ∀ᶠ R : ℝ in atTop, 0 < R ∧ ∀ᶠ δ in 𝓝[>] (0:ℝ),
      δ ∈ Ioc 0 1 ∧ v^2/4 + Real.pi^2/R^2 + C*δ - p^2 ≤ 0 := by
  have hgap : v^2/4 < p^2 := by nlinarith only [hv.1,hv.2]
  have ht := (tendsto_pow_atTop (α := ℝ) (by decide : (2:ℕ) ≠ 0)).const_div_atTop (Real.pi^2)
  filter_upwards [eventually_gt_atTop (0:ℝ),ht.eventually (gt_mem_nhds (sub_pos.mpr hgap))]
    with R hR he
  have hc : Tendsto (fun δ => C*δ) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    by simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)) (a := 0))).const_mul C)
  refine ⟨hR,?_⟩
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num),hc.eventually
    (gt_mem_nhds (show 0 < p^2 - v^2/4 - Real.pi^2/R^2 by linarith))] with δ hδ he'
  exact ⟨Ioo_subset_Ioc_self hδ,by linarith only [he']⟩

lemma sine_estimate_proof : SineEstimate := by
  intro S g hg
  obtain ⟨C,hC,h⟩ := hg.linear_error
  refine ⟨C,hC,fun r hr b hb h₀ hh p hp v hv => ?_⟩
  filter_upwards [sine_parameters hv C] with R hR
  filter_upwards [hR.2] with δ hδ
  refine ⟨hδ.2,fun T hT x₀ => ?_⟩
  rw [sine_travel]
  have ha := fun t (ht : t ∈ Icc (r*T) (b*T)) => hp.amp_range hT hh hδ.1.1 ht
  refine ⟨fun t ht x => travel_range (ha t ht) (sine_unit hv.1.le R) _ x,?_⟩
  intro t ht
  have hm := ha t (Ioo_subset_Icc_self ht)
  have hs := Ioo_subset_Ioo hr.1 hb.2 (physical_open hT ht)
  have he := sine_edges v (originAt v x₀ (r*T) t) hR.1 hm.1
  refine ⟨he.1,he.2,fun x hx => ?_⟩
  refine sine_residual h hC (Ioo_subset_Icc_self hs) hδ.1.2 hm
    (amp_deriv hg.growth_continuous hT hs _ _ _ _) le_rfl hv.1 (origin_deriv _ _ _ _) ?_
  exact ⟨sub_pos.mpr hx.1,sub_lt_iff_lt_add'.mpr hx.2⟩

lemma sine_lower (hg : Admissible S g) (h : LinearRemainder S g C) (hC : 0 < C)
    (hT : 0 < T) (hr : 0 ≤ r) (hb : b ≤ S) (hh : 0 ≤ h₀)
    (hp : Chord (growth g) r b h₀ p) (hv : 0 < v) (hR : 0 < R)
    (hδ : δ ∈ Ioc 0 1) (he : v^2/4 + Real.pi^2/R^2 + C*δ - p^2 ≤ 0) (x₀ : ℝ) :
    LowerSolution g T (r*T) (b*T) (sineTrial (growth g) T r h₀ p v R δ x₀) := by
  rw [sine_travel]
  have ha := fun t (ht : t ∈ Icc (r*T) (b*T)) => hp.amp_range hT hh hδ.1 ht
  refine ⟨travel_joint (amp_cont hg.growth_continuous hr hb hT _ _ _) (sine_cont _ hR)
    (origin_cont _ _ _),fun t ht x => (travel_range (ha t ht) (sine_unit hv.le R)
      _ x).2.trans hδ.2,?_⟩
  intro t ht x hx
  have hm := ha t (Ioo_subset_Icc_self ht)
  have hs := Ioo_subset_Ioo hr hb (physical_open hT ht)
  obtain ⟨hc,d,hd,hd'⟩ := sine_residual h hC (Ioo_subset_Icc_self hs) hδ.2 hm
    (amp_deriv hg.growth_continuous hT hs _ _ _ _) le_rfl hv
    (origin_deriv v x₀ (r*T) t) (sine_mem (pos_of_mul_pos_right hx hm.1.le))
  exact ⟨hc,d,hd,by linarith only [hd'.trans (mul_nonpos_of_nonpos_of_nonneg he hx.le)]⟩

end FrontSelection
