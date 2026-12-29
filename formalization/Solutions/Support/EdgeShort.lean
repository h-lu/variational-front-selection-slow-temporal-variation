module

public import Solutions.Support.EdgeActive

/-! # Short-time secants and long competitors at a speed above the minimum -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {r s ξ l h k S z L R μ : ℝ} {g : Medium} {v : Traces} {u : Fields} {T : ℕ → ℝ}
variable {ι : Type*} {f : Filter ι} {b y p : ι → ℝ}
local notation "X" => upperPath g v
local notation "Z" => lowerPath g v
local notation "A" => growth g
local notation "C" => leastSpeed g
local notation "H₀" => subCost v T
local notation "I" => exteriorRate A X H₀

namespace CommonPath
variable (hc : CommonPath S g v u)
include hc

lemma speed_lower (hs : s ∈ Ioo 0 S) (hd : DifferentiableAt ℝ X s) :
    C s ≤ deriv X s :=
  (velocity_wave hc.1.geometry hc.lower.choose_spec (Ioo_subset_Ioc_self hs)).trans_eq
    (derivative_right_eq hd (velocity_sides hc.1.geometry hc.lower.choose_spec hs).rightDeriv).symm

lemma secant_limit (hs : s ∈ Ioo 0 S) (hd : DifferentiableAt ℝ X s)
    (hb : Tendsto b f (𝓝 s)) (hp : Tendsto p f (𝓝 s)) (he : ∀ᶠ i in f, p i < b i) :
    Tendsto (fun i => (X (b i)-X (p i))/(b i-p i)) f (𝓝 (deriv X s)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := path_strict_deriv hc.1.geometry hc.lower.choose_spec hs hd ε hε
  filter_upwards [he,hp.eventually (Metric.ball_mem_nhds _ hδ),
    hb.eventually (Metric.ball_mem_nhds _ hδ)] with i hi hi' hi''
  simpa [Real.dist_eq] using! h _ _ hi (by rwa [← Real.dist_eq]) (by rwa [← Real.dist_eq])

lemma fast_arrivals (hs : s ∈ Ioo 0 S) (hd : DifferentiableAt ℝ X s) (hf : C s < deriv X s) :
    ∀ᶠ b in 𝓝 s, ∃ r l h k, Active A C (upperCost v) b r l h k := by
  have he : Z =ᶠ[𝓝 s] X := hc.equal.eventuallyEq_of_mem (Icc_mem_nhds hs.1 hs.2)
  have hd' := hd.congr_of_eventuallyEq he
  have h₁ := velocity_sides hc.1.geometry hc.upper.choose_spec hs
  have h₂ := (hc.1.geometry.2.2.1 s (Ioo_subset_Icc_self hs)).continuousAt (Icc_mem_nhds hs.1 hs.2)
  rw [← he.deriv_eq,derivative_right_eq hd' h₁.rightDeriv] at hf
  filter_upwards [Ioc_mem_nhds hs.1 hs.2,h₂.tendsto.eventually_lt (h₁.cont hd').tendsto hf]
    with b hb hb'
  rcases (velocity_max hc.1.geometry hc.upper.choose_spec hb).1 with h|⟨k,⟨r,l,h,ha⟩,_⟩
  · exact False.elim (hb'.ne h.symm)
  exact ⟨r,l,h,k,ha⟩

lemma long_arrivals (hs : s ∈ Ioo 0 S) (hd : DifferentiableAt ℝ X s)
    (hμ : Real.sqrt (A s) < μ) (hμ' : 2*μ < deriv X s) :
    ∃ δ > (0:ℝ), ∀ᶠ b in 𝓝 s, ∀ r l h k, Active A C (upperCost v) b r l h k → δ ≤ b-r := by
  obtain ⟨δ,hδ,h⟩ := path_strict_deriv hc.1.geometry hc.lower.choose_spec hs hd _
    (sub_pos.mpr hμ')
  let D := min s δ/2
  have hD := half_pos (lt_min hs.1 hδ)
  have ha := (hc.1.geometry.2.1 s (Ioo_subset_Icc_self hs)).continuousAt (Icc_mem_nhds hs.1 hs.2)
  refine ⟨D,hD,?_⟩
  filter_upwards [Ioo_mem_nhds hs.1 hs.2,near_abs s hD,
    ha.tendsto.sqrt.eventually (gt_mem_nhds hμ)] with b hb hb' h₁
  intro r l h₀ k ac
  have h₂ : k ≤ Real.sqrt (A b) := le_of_sq_le_sq
    ((ac.endpoint hc.1.geometry hc.upper.floor hb.2.le).trans_eq
      (Real.sq_sqrt (hc.1.geometry.window.nonneg _ (Ioo_subset_Icc_self hb))).symm)
    (Real.sqrt_nonneg _)
  have h₃ := ac.2.2.1.1
  have h₄ := ac.2.2.2
  rw [launch_add ac.2.1 (path_zero _ _ _)] at h₄
  change Z b = Z r+l+2*k*(b-r) at h₄
  rw [hc.equal (Ioo_subset_Icc_self hb),hc.equal ⟨ac.1,h₃.le.trans hb.2.le⟩] at h₄
  have h₅ : D ≤ s/2 ∧ D ≤ δ/2 :=
    ⟨div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two,
      div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two⟩
  change |b-s| < D at hb'
  rcases ac.2.1 with ⟨hl,_⟩|⟨hr,_,_⟩
  · by_contra! hn
    have h₆ := h r b h₃ (abs_lt.mpr ⟨by linarith [(abs_lt.mp hb').1],
      by linarith [(abs_lt.mp hb').2]⟩) (by linarith)
    change |(X b-X r)/(b-r)-deriv X s| < deriv X s-2*μ at h₆
    have h₇ : 2*μ < (X b-X r)/(b-r) := by linarith [(abs_lt.mp h₆).1]
    linarith only [h₄,hl,(lt_div_iff₀ (sub_pos.mpr h₃)).mp h₇,
      mul_le_mul_of_nonneg_right (h₂.trans h₁.le) (sub_nonneg.mpr h₃.le)]
  linarith [(abs_lt.mp hb').1]

end CommonPath

namespace ExteriorWindow
variable (E : ExteriorWindow S g v u T L R)

lemma fast_cost (hs : s ∈ Ioo 0 S) (hd : DifferentiableAt ℝ X s) (hf : C s < deriv X s)
    (hμ : Real.sqrt (A s) < μ) (hμ' : 2*μ < deriv X s)
    (hb : Tendsto b f (𝓝 s)) (hy : Tendsto y f (𝓝[>] 0))
    (he : ∀ᶠ i in f, E.inside (b i) (X (b i)+y i)) :
    ∀ᶠ i in f, I (b i) (X (b i)+y i) < μ*y i := by
  obtain ⟨ν,hν,hν'⟩ := exists_between hμ
  obtain ⟨δ,hδ,h⟩ := E.hc.long_arrivals hs hd hμ hμ'
  have ha := (E.hc.1.geometry.2.1 s (Ioo_subset_Icc_self hs)).continuousAt (Icc_mem_nhds hs.1 hs.2)
  have h₁ := (ha.tendsto.comp hb).sqrt
  have h₂ := hy.eventually (Ioo_mem_nhdsGT (show 0 < (μ-ν)*(4*δ) by
    have := sub_pos.mpr hν'; positivity))
  filter_upwards [he,hb.eventually (E.hc.fast_arrivals hs hd hf),hb.eventually h,
    h₁.eventually (gt_mem_nhds hν),h₂] with i hi hj hD h₃ h₄
  obtain ⟨r,l,h,k,hk⟩ := hj
  have hs' := E.window hi.1
  have h₅ := hD r l h k hk
  have h₆ := le_of_sq_le_sq
    ((hk.endpoint E.hc.1.geometry E.hc.upper.floor hs'.2).trans_eq
      (Real.sq_sqrt (E.hc.1.geometry.window.nonneg _ (Ioc_subset_Icc_self hs'))).symm)
    (Real.sqrt_nonneg _)
  obtain ⟨hv,hv',hk'⟩ := E.hc.upper_active E.ht hs'.2 hk
  refine (E.le_action hi (hv.raise h₄.1.le)).trans_lt ?_
  rw [action_raise _ hv.1.2.1,hv',hk']
  have h₇ : (y i)^2/(4*(b i-r)) < (μ-ν)*y i := by
    rw [div_lt_iff₀ (by linarith)]
    have h₈ := h₄.2.trans_le
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₅ (by norm_num : (0:ℝ) ≤ 4))
        (sub_nonneg.mpr hν'.le))
    linarith only [mul_lt_mul_of_pos_left h₈ h₄.1]
  linarith only [h₇,mul_lt_mul_of_pos_right (h₆.trans_lt h₃) h₄.1]

lemma exclude_short [f.NeBot] (hs : s ∈ Ioo 0 S) (hd : DifferentiableAt ℝ X s)
    (hf : C s < deriv X s) (hb : Tendsto b f (𝓝 s)) (hp : Tendsto p f (𝓝 s))
    (hy : Tendsto y f (𝓝[>] 0))
    (he : ∀ᶠ i in f, E.inside (b i) (X (b i)+y i) ∧ p i < b i ∧
      action A (b i) (X (b i)+y i) (p i) (X (p i)) 0 = I (b i) (X (b i)+y i)) :
    False := by
  have h₁ := (E.hc.1.geometry.2.2.2 s (Ioo_subset_Icc_self hs)).2.1.trans_lt hf
  obtain ⟨μ,hμ,hμ'⟩ := exists_between (show Real.sqrt (A s) < deriv X s/2 by linarith)
  have h₂ := E.fast_cost hs hd hf hμ (by linarith) hb hy (he.mono fun _ h => h.1)
  have h₃ := E.hc.secant_limit hs hd hb hp (he.mono fun _ h => h.2.1)
  have h₄ : Tendsto (fun i => Real.sqrt (average A (p i) (b i))) f (𝓝 (Real.sqrt (A s))) := by
    have hi : Tendsto (fun i => (p i,b i)) f (𝓝[timeTriangle S] (s,s)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hp.prodMk_nhds hb,?_⟩
      filter_upwards [he,hp.eventually (lt_mem_nhds hs.1),hb.eventually (gt_mem_nhds hs.2)]
        with i hi hi' hi'' using ⟨hi'.le,hi.2.1.le,hi''.le⟩
    simpa only [Function.comp_def,average_diag] using
      (((average_continuous E.hc.1.geometry.2.1) _ ⟨hs.1.le,le_rfl,hs.2.le⟩).tendsto.comp hi).sqrt
  obtain ⟨i,⟨hi,hp',he'⟩,hj,hk,hl,hy'⟩ := (he.and (h₂.and
    ((h₃.eventually (lt_mem_nhds (show 2*μ < deriv X s by linarith))).and
    ((h₄.eventually (gt_mem_nhds hμ)).and (hy.eventually self_mem_nhdsWithin))))).exists
  have hy₁ : 0 < y i := hy'
  have h₅ : μ < lineRate (b i) (X (b i)) (p i) (X (p i)) := by
    rw [lineRate,mul_comm (2:ℝ),← div_div]
    linarith only [hk]
  have h₆ : average A (p i) (b i) ≤ Real.sqrt (average A (p i) (b i)) ^ 2 := by
    rcases le_total 0 (average A (p i) (b i)) with hp|hp
    · exact (Real.sq_sqrt hp).ge
    exact hp.trans (sq_nonneg _)
  have h₇ := h₆.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) (hl.trans h₅).le 2)
  rw [average,ite_eq_right hp'.ne,div_le_iff₀ (sub_pos.mpr hp')] at h₇
  rw [← he',action_raise _ hp',action_eq hp'] at hj
  have h₈ := div_nonneg (sq_nonneg (y i))
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (sub_nonneg.mpr hp'.le))
  linarith only [hj,h₇,h₈,mul_lt_mul_of_pos_right h₅ hy₁]

end ExteriorWindow

end FrontSelection
