module

public import Solutions.Support.EmissionBounds

/-! # Finite slow-time partition and the ordered limits in scale and cutoff -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {ι : Type*} {f : Filter ι} {T : ι → ℝ} {V : ι → Scalar}
    {S d η σ κ ρ r s B C L : ℝ} {a c F : Scalar} {H : Cost}

def pulses (T : ι → ℝ) (c : Scalar) (κ B C r s : ℝ) (z : ℝ × ι) :=
  pulse c κ (T z.2) z.1 B C r s

def cutFamily (T : ι → ℝ) (c : Scalar) (κ B C : ℝ) (z : ℝ × ι) :=
  cutoffSource (localWeight c κ) κ (T z.2) z.1 B C

lemma inner_scales (hT : Tendsto T f atTop) :
    Tendsto (fun z : ℝ × ι => T z.2) (atTop.curry f) atTop :=
  hT.comp (tendsto_snd.mono_left curry_le_prod)

namespace ShortWall

variable (h : ShortWall S a c H d η σ κ ρ F) (hT : Tendsto T f atTop) (hC : 0 < C)
include h hT hC

lemma pulse_limit (B : ℝ)
    (hL : ∀ T > (0:ℝ), DriftBounds 0 (S*T) L (graphDrift F T) (graphRate a T σ))
    {K : ℝ≥0} (hK : LipschitzOnWith K F (Icc 0 S))
    (hr : r ∈ Icc 0 S) (hs : s ∈ Ioc r (min S (r+ρ/2)))
    (hlen : pulseRate L K * (s-r) ≤ σ*ρ/4) :
    HeatVanishes (atTop.curry f) (fun z : ℝ × ι => T z.2) S F a σ 0 (pulses T c κ B C r s) := by
  intro ε he
  have hk := h.weight.1
  have hσ := h.positive
  have hρ := h.radius
  have hshort : Tendsto (fun R => C*Real.exp (localWeight c κ r*(1+B)-R*(κ/4))/σ)
      atTop (𝓝 0) := by
    simpa using ((exp_loss (by positivity : 0 < κ/4) (localWeight c κ r*(1+B))).const_mul C).div_const σ
  rw [eventually_curry_iff]
  filter_upwards [eventually_ge_atTop (0:ℝ),hshort.eventually (gt_mem_nhds he)] with R hR hsmall
  have hlong : Tendsto (fun i => C*Real.exp (K*(R+1+B))*Real.exp (-(T i*(σ*ρ/4)))) f (𝓝 0) := by
    simpa only [Function.comp_apply,zero_sub,mul_zero] using
      (((exp_loss (by positivity : 0 < σ*ρ/4) 0).comp hT).const_mul (C*Real.exp (K*(R+1+B))))
  filter_upwards [hT.eventually (eventually_gt_atTop (0:ℝ)),
    (hT.const_mul_atTop (hr.1.trans_lt hs.1)).eventually (eventually_gt_atTop 1),
    hlong.eventually (gt_mem_nhds he)] with i hi hs' hlarge
  have h₁ := hs.2.trans (min_le_left _ _)
  have h₂ := hs'.trans_le (mul_le_mul_of_nonneg_right h₁ hi.le)
  have hb := (hL _ hi).restrict zero_le_one le_rfl h₂
  refine small_of_bound hi hb half_zero ((h.measured hi hR B hC).timeBin _ _ _) ?_
  intro u hu t ht x hx
  rcases le_or_gt t ((r+ρ)*T i) with h₃|h₃
  · exact (h.recent hi hR hC hr hs hb hu ht h₃ x hx).trans_lt hsmall
  exact (h.older hi hR hC hr hs hb hu hK hs' ⟨h₃,ht.2⟩ hlen x hx).trans_lt hlarge

lemma emission_limit (B : ℝ) :
    HeatVanishes (atTop.curry f) (fun z : ℝ × ι => T z.2) S F a σ 0 (cutFamily T c κ B C) := by
  obtain ⟨K,hK⟩ := h.lip
  obtain ⟨L,hL,hL'⟩ := uniform_drift h.geo.1 h.geo.2.1 h.lip σ
  have hs := h.positive
  have hr := h.radius
  obtain ⟨δ,hδ,hp⟩ := positive_scale (pulseRate_pos hL K.coe_nonneg).le
    (by positivity : 0 < σ*ρ/4)
  have h₁ : HeatVanishes (atTop.curry f) (fun z : ℝ × ι => T z.2) S F a σ 0
      (pulses T c κ B C 0 S) := by
    refine interval_steps (P := fun r s => HeatVanishes (atTop.curry f)
      (fun z : ℝ × ι => T z.2) S F a σ 0 (pulses T c κ B C r s)) h.geo.1.le
      (by positivity : 0 < min δ (ρ/2)) ?_ ?_ ?_
    · have hz : pulses T c κ B C 0 0 = 0 := by funext z t; simp [pulses,pulse,timeBin]
      rw [hz]
      exact heat_zero (inner_scales hT) h.geo.1 h.geo.2.1 h.lip _
    · intro r hr s hs h₁ h₂
      apply (h₁.add h₂).congr
      filter_upwards [(inner_scales hT).eventually (eventually_gt_atTop 0)] with z hz
      exact ⟨fun _ _ => zero_add _,fun t _ => congrFun (consecutive
        (cutFamily T c κ B C z) (mul_le_mul_of_nonneg_right hr.1 hz.le)
          (mul_le_mul_of_nonneg_right hs.1.le hz.le)) t⟩
    intro r hr s hs hlen
    have he := le_min_iff.mp hlen
    exact h.pulse_limit hT hC B hL' hK hr ⟨hs.1,le_min hs.2 (by linarith [he.2])⟩
      ((mul_le_mul_of_nonneg_left he.1 (pulseRate_pos hL K.coe_nonneg).le).trans hp)
  apply h₁.congr
  refine Eventually.of_forall fun z => ⟨fun _ _ => rfl,fun t ht => ?_⟩
  exact indicator_of_mem (show t ∈ Ioc (0*T z.2) (S*T z.2) from
    ⟨by rw [zero_mul]; exact zero_lt_one.trans ht.1,ht.2⟩) _

omit hT in
lemma vanish (hv : PricedTrace f T η H V) (B : ℝ) :
    ∀ ε > (0:ℝ), ∀ᶠ R in atTop, ∀ᶠ i in f,
      SmallHeat S F a σ (T i) (V i) (cutoffSource (localWeight c κ) κ (T i) R B C) ε := by
  have hi := (h.initial_vanish hv).pullback
    (tendsto_snd (f := (atTop : Filter ℝ)) (g := f) |>.mono_left curry_le_prod)
  have hw := h.emission_limit hv.scales hC B
  intro ε he
  have hj := (hi.add hw) _ he
  rw [eventually_curry_iff] at hj
  filter_upwards [hj] with R hR
  filter_upwards [hR] with i hi'
  simpa only [Pi.add_apply,Function.comp_apply,Pi.zero_apply,zero_add,add_zero,cutFamily] using hi'

end ShortWall

end FrontSelection
