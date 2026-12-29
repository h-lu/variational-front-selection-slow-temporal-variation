module

public import Solutions.Support.GateResidual
public import Solutions.Support.EmissionLimit

/-! # Nonlinear comparison using a reflected correction at the moving boundary -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {S T B R η κ σ ρ d α C K L M ε t x : ℝ} {F v : Scalar}
    {g : Medium} {H : Cost} {u W D : Field}

namespace ShortWall

variable (h : ShortWall S (growth g) (leastSpeed g) H d η σ κ ρ F)
include h

lemma contact_test (p : Parabolic S T g v u)
    (hB : 0 ≤ B) (hR : 0 ≤ R) (hC : 0 < C)
    (hl : ReactionLip S g L) (hm : ReactionMargin S g σ α ε)
    (hb : DriftBounds 1 (S*T) K (graphDrift F T) (graphRate (growth g) T σ))
    (hW : ∀ t x, W t x ∈ unitI)
    (hc : CutTest S g η α K (localWeight (leastSpeed g) κ) κ T R B C W)
    (hd : Reflected 1 (S*T) (graphDrift F T) (graphRate (growth g) T σ) (alongGraph T F u 1)
      (cutoffSource (localWeight (leastSpeed g) κ) κ T R B C) D)
    (hs : ∀ t ∈ Ioc 1 (S*T), ∀ y > 0, D t y ∈ Icc 0 ε)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ReflectedTest 1 (S*T) (graphDrift F T)
      (graphRate (growth g) T σ) (cutoffSource (localWeight (leastSpeed g) κ) κ T R B C)
      D (W-alongGraph T F u) (-1) L r δ := by
  filter_upwards [self_mem_nhdsWithin,
    (heatLoss_limit (by norm_num : (0:ℝ) < 1/4)).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))]
    with r hr hr'
  intro t ht x hx he
  let U := alongGraph T F u
  let k := localWeight (leastSpeed g) κ
  have hu : U t x ∈ unitI := p.range _ ⟨zero_le_one.trans ht.1.le,ht.2⟩ _
  have h₁ := hd.smooth_small hr ht hx.le (hs t ht)
  change W t x - U t x < _ at he
  have h₂ : W t x + smoothHeat r D t x < U t x := by linarith only [he]
  obtain ⟨hw,a,ha,ha'⟩ := hc t ht x hx (by linarith only [h₂,hu.2,h₁.1])
  have hd' : ContDiffAt ℝ 2 (U t) x := (p.along_smooth F ht).contDiffAt
  refine ⟨hw.sub hd',fun q => ?_⟩
  have h₃ : leastSpeed g (t/T) + η ≤ q.β := by
    refine TimeProbe.graph_lower p.scale zero_le_one le_rfl h.geo.1 h.geo.2.2.1 h.lip ?_ q
    rw [h.graph]
    exact (shifted_deriv h.geo h.regular η).mono fun _ hi => hi.2
  have h₄ : q.q = growth g (t/T) + σ := by
    apply q.rate_eq
    exact (h.geo.2.1.comp ((continuousOn_id (s := Ioc 1 (S*T))).div_const T)
      (fun _ hi => div_mem_window p.scale ⟨zero_le_one.trans hi.1.le,hi.2⟩)).add continuousOn_const
  have h₅ := (q.deriv ha.hasDerivWithinAt).sub (p.along_slope h.lip q x)
  have h₆ := gateCharge_cap (localWeight_cont h.geo κ) p.scale hC hB hR
    (h.measured p.scale hR B hC) q hx hr hr'
  refine ⟨_,_,h₅,h₆,?_⟩
  have h₇ := hm.contact hl (div_mem_window p.scale
    ⟨zero_le_one.trans ht.1.le,ht.2⟩) hu (hW t x) h₁ h₂
  have e₁ : dx (W-U) t x = dx W t x - dx U t x := ((has_first hw).sub (has_first hd')).deriv
  have e₂ : dxx (W-U) t x = dxx W t x - dxx U t x := second_sub hw hd'
  rw [e₁,e₂,h₄]
  simp only [Pi.sub_apply]
  linarith only [ha' q.β h₃ (q.beta_bound hb),h₇,hδ]

lemma compare (p : Parabolic S T g v u)
    (hB : 0 ≤ B) (hR : 0 ≤ R) (hC : 0 < C)
    (hm : ReactionMargin S g σ α ε)
    (hK : DriftBounds 0 (S*T) K (graphDrift F T) (graphRate (growth g) T σ))
    (hW : ∀ t x, W t x ∈ unitI) (hw : JointOn 1 (S*T) W)
    (hw' : ∀ t ∈ Ioc 1 (S*T), ∀ x ≤ 1, W t x = 1)
    (hc : CutTest S g η α K (localWeight (leastSpeed g) κ) κ T R B C W)
    (hs : SmallHeat S F (growth g) σ T (alongGraph T F u 1)
      (cutoffSource (localWeight (leastSpeed g) κ) κ T R B C) ε)
    (ht : t ∈ Icc 1 (S*T)) (hx : 0 < x) : alongGraph T F u t x < W t x + ε := by
  let U := alongGraph T F u
  let k := localWeight (leastSpeed g) κ
  obtain ⟨D,hD,hD'⟩ := hs.small
  obtain ⟨N,hn⟩ := hs.initial
  obtain ⟨A,ha⟩ := hs.coeff
  have hj : U 1 x < ε := by
    have h₁ := hD' 1 (left_mem_Icc.mpr ha.lt.le) x hx
    rwa [hD.start,oddPart_pos _ hx] at h₁
  rcases ht.1.eq_or_lt with h₁|h₁
  · subst t; exact hj.trans_le (le_add_of_nonneg_left (hW _ _).1)
  have ht' : t ∈ Ioc 1 (S*T) := ⟨h₁,ht.2⟩
  have hb := hK.restrict zero_le_one le_rfl ha.lt
  have hu : ∀ t ∈ Icc 1 (S*T), ∀ x, U t x ∈ unitI :=
    fun _ hr _ => p.range _ ⟨zero_le_one.trans hr.1,hr.2⟩ _
  have hF := h.lip.choose_spec.continuousOn
  have h₁ := h.measured p.scale hR B hC
  have h₂ := cutoff_positive (S := S) k κ T R B hC
  have h₃ : ∀ t ∈ Ioc 1 (S*T), ∀ y ≥ 0, 0 ≤ D t y :=
    fun _ hr _ hy => hD.nonneg hb hn h₁
      (fun _ _ => (hu _ (left_mem_Icc.mpr hb.lt.le) _).1) h₂ hr hy
  obtain ⟨L,hL,hl⟩ := p.adm.lipschitz_reaction
  have h₄ := h.contact_test p hB hR hC hl hm hb hW hc hD
    (fun r hr y hy => ⟨h₃ _ hr _ hy.le,(hD' _ (Ioc_subset_Icc_self hr) _ hy).le⟩)
  have h₅ := p.initial_order hF hb h₁ hD h₃ (fun _ _ _ _ => (hW _ _).1) hw'
  have h₆ : JointOn 1 (S*T) (W-U) := ContinuousOn.sub hw (p.along_joint hF)
  have h₇ : ∀ r ∈ Ioc 1 (S*T), ∀ y ≥ 0, -(1:ℝ) ≤ (W-U) r y :=
    fun r hr y _ => (by
      simp only [Pi.sub_apply]
      linarith only [(hW r y).1,(hu _ (Ioc_subset_Icc_self hr) y).2])
  have h₈ : ∀ r ∈ Ioc 1 (S*T), 0 ≤ (W-U) r 0 := by
    intro r hr
    simp only [Pi.sub_apply,hw' r hr _ zero_le_one]
    exact sub_nonneg.mpr (hu _ (Ioc_subset_Icc_self hr) 0).2
  have h₉ := hD.compare hb hn h₁ h₆ h₇ h₈ h₅ hL.le h₄ ht' hx
  change -1*D t x ≤ W t x - alongGraph T F u t x at h₉
  linarith only [h₉,hD' _ ht _ hx]

end ShortWall

end FrontSelection
