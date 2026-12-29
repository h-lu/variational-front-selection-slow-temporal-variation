module

public import Solutions.Support.ShortWall

/-! # Physical-time consequences of the short-interval inequality -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {S T d η σ κ ρ r s t L p q D : ℝ} {a c F f g : Scalar} {H : Cost}

lemma scaled_mean_le (hT : 0 < T) (hp : r*T ≤ p) (hq : q ≤ s*T) (hpq : p < q)
    (hf : IntervalIntegrable f volume r s) (hg : IntervalIntegrable g volume r s)
    (he : f ≤ᵐ[volume.restrict (Icc r s)] g) :
    meanOn p q (fun y => f (y/T)) ≤ meanOn p q (fun y => g (y/T)) := by
  have h₁ := (le_div_iff₀ hT).mpr hp
  have h₂ := (div_le_iff₀ hT).mpr hq
  have h₃ := div_le_div_of_nonneg_right hpq.le hT.le
  have h₄ : uIcc (p/T) (q/T) ⊆ uIcc r s :=
    uIcc_subset_uIcc (mem_uIcc_of_le h₁ (h₃.trans h₂)) (mem_uIcc_of_le (h₁.trans h₃) h₂)
  rw [meanOn,meanOn,intervalIntegral.integral_comp_div _ hT.ne',
    intervalIntegral.integral_comp_div _ hT.ne',smul_eq_mul,smul_eq_mul]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono_ae_restrict h₃ (hf.mono_set h₄) (hg.mono_set h₄)
      (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc h₁ h₂) he)) hT.le) (sub_nonneg.mpr hpq.le)

lemma mean_const (hpq : p < q) (D : ℝ) : meanOn p q (fun _ => D) = D := by
  rw [meanOn,intervalIntegral.integral_const,smul_eq_mul]
  have := sub_pos.mpr hpq
  field_simp

lemma TimeProbe.graph_lower {B : Scalar} (hT : 0 < T) (hp : 0 ≤ p) (hq : q ≤ S*T)
    (hS : 0 < S) (hc : ContinuousOn c (Icc 0 S))
    (hF : ∃ C, LipschitzOnWith C F (Icc 0 S))
    (h : ∀ᵐ z ∂volume.restrict (Icc 0 S), c z + η ≤ _root_.deriv F z)
    (P : TimeProbe p q (graphDrift F T) B t) : c (t/T)+η ≤ P.β := by
  obtain ⟨L,hL⟩ := hF
  have hj : ContinuousOn (fun r => c (r/T)+η) (Ioc p t) := by
    apply ContinuousOn.add _ continuousOn_const
    exact hc.comp (continuousOn_id.div_const T) (fun _ hr =>
      div_mem_window hT ⟨hp.trans hr.1.le,hr.2.trans (P.time.2.trans hq)⟩)
  refine le_of_tendsto_of_tendsto (P.mean_cont hj) P.drift (Eventually.of_forall fun n => ?_)
  have hi : IntervalIntegrable c volume 0 S := (hc.mono (by rw [uIcc_of_le hS.le])).intervalIntegrable
  exact scaled_mean_le hT (by rw [zero_mul]; exact hp.trans (P.mem n).1.le)
    (P.time.2.trans hq) (P.inside n).2 (hi.add intervalIntegrable_const)
    (ac_lip hL hS.le).intervalIntegrable_deriv h

namespace ShortWall
variable (h : ShortWall S a c H d η σ κ ρ F)
include h

lemma probe_gap (hT : 0 < T) (hr : r ∈ Icc 0 S)
    (hp : r*T ≤ p) (hq : q ≤ min S (r+ρ)*T)
    (hb : DriftBounds p q L (graphDrift F T) (graphRate a T σ))
    (P : TimeProbe p q (graphDrift F T) (graphRate a T σ) t) :
    let k := localWeight c κ r
    k^2-k*P.β+P.q ≤ -σ := by
  intro k
  let s := min S (r+ρ)
  have hrs : r < s := lt_of_mul_lt_mul_right ((hp.trans_lt hb.lt).trans_le hq) hT.le
  have hs : s ≤ S := min_le_left _ _
  have hi := (constant_weight r s (h.pos _ hr).le).slow_int hrs
    (h.growth hr.1 hs) (h.lip_on hr.1 hs) σ
  have hj := hb.primitive_slope P k
  refine le_of_tendsto hj (Eventually.of_forall fun n => ?_)
  have hc := scaled_mean_le hT (hp.trans (P.mem n).1.le) (P.time.2.trans hq)
    (P.inside n).2 hi (intervalIntegrable_const (c := -σ)) (h.gap r hr)
  rw [mean_const (P.inside n).2] at hc
  dsimp only
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hb.rate_int k le_rfl (Ioc_subset_Icc_self (P.mem n)))
    (hb.rate_int k (P.mem n).1.le ⟨(P.inside n).2.le,P.time.2⟩),add_sub_cancel_left]
  simpa only [tiltRate,graphDrift,graphRate,slowRate,meanOn,add_assoc,k] using hc

lemma barrier (hT : 0 < T) (hr : r ∈ Icc 0 S) (hp : r*T ≤ p) (hq : q ≤ min S (r+ρ)*T)
    (hb : DriftBounds p q L (graphDrift F T) (graphRate a T σ)) (hD : 0 ≤ D) :
    ExpEnvelope p q (graphDrift F T) (graphRate a T σ) (fun _ => D/σ)
      (localWeight c κ r) D := by
  have hs := h.positive
  refine ⟨continuousOn_const,fun _ _ => div_nonneg hD hs.le,fun {t} P =>
    ⟨0,P.deriv (hasDerivWithinAt_const _ _ _),?_⟩⟩
  have he := mul_le_mul_of_nonneg_right (h.probe_gap hT hr hp hq hb P) (div_nonneg hD hs.le)
  rw [neg_mul,mul_div_cancel₀ _ hs.ne'] at he
  linarith only [he]

end ShortWall

end FrontSelection
