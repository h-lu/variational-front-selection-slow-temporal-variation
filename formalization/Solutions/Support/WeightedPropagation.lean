module

public import Solutions.Support.WeightSteps

/-! # Propagation under bounded nonincreasing exponential weights -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {a b L N r s C δ T : ℝ} {B Q v k F : Scalar} {u : Field}

namespace Reflected

variable (hu : Reflected a b B Q v (fun _ _ => 0) u)
    (hb : DriftBounds a b L B Q) (hv : HalfData N v) (hp : ∀ y > 0, 0 ≤ v y)
include hu hb hv hp

lemma step_approx (hk : Weight a b k) (hc : 0 ≤ C)
    (hi : ∀ᵐ y ∂volume.restrict (Ioi 0), v y ≤ C*Real.exp (-k a*y)) (hδ : 0 < δ)
    (x : ℝ) (hx : 0 < x) :
    u b x ≤ C * Real.exp ((∫ r in a..b, weightedRate B Q k r) +
      δ * (2*k a+L)*(k a-k b)) * Real.exp (-k b*x) := by
  let E := fun t => C * Real.exp ((∫ r in a..t, weightedRate B Q k r) +
    δ * (2*k a+L)*(k a-k t))
  let P := fun r s => r = s ∨ ∀ y > 0, u s y ≤ E s * Real.exp (-k s*y)
  have hj : ∀ r ∈ Icc a b, ∀ s ∈ Ioc r b, s-r ≤ δ → P a r → P a s := by
    intro r hr s hs hd h
    have hn : 0 ≤ E r := by unfold E; positivity
    have hr' : ∀ᵐ y ∂volume.restrict (Ioi 0), u r y ≤ E r*Real.exp (-k r*y) := by
      filter_upwards [hi,ae_restrict_mem measurableSet_Ioi] with y hj hy
      rcases h with h|h
      · rw [← h,hu.start,oddPart_pos _ hy]
        simpa [E] using hj
      exact h _ hy
    have hs' : s ∈ Icc a b := ⟨hr.1.trans hs.1.le,hs.2⟩
    have hint := hk.weighted_int hb
    have hint' := intervalIntegral.integral_add_adjacent_intervals
      (hint.mono_set (uIcc_subset_uIcc (left_mem_uIcc) (mem_uIcc_of_le hr.1 hr.2)))
      (hint.mono_set (uIcc_subset_uIcc (mem_uIcc_of_le hr.1 hr.2)
        (mem_uIcc_of_le hs'.1 hs'.2)))
    right
    intro y hy
    refine (hu.one_weight hb hv hp hr hs (hk.2 _ hr) hn hr' y hy).trans ?_
    refine mul_le_mul ?_ (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (hk.1 hr hs' hs.1.le)) hy.le)) (Real.exp_pos _).le
        (by unfold E; positivity)
    unfold E
    rw [mul_assoc,← Real.exp_add,← hint']
    apply mul_le_mul_of_nonneg_left _ hc
    rw [Real.exp_le_exp]
    linarith only [hk.step_error hb hr hs hd]
  let R := fun r s => P a r → P a s
  have hR : R a b := by
    refine interval_chain hb.lt.le (fun h => h) (fun _ _ _ _ h₁ h₂ h => h₂ (h₁ h)) ?_
    intro t _
    refine ⟨Ioo (t-δ/2) (t+δ/2),Ioo_mem_nhds (by linarith) (by linarith),?_⟩
    intro r hr s hs hs'
    exact hj _ hr _ hs (by
      linarith [(hs' (left_mem_Icc.mpr hs.1.le)).1,(hs' (right_mem_Icc.mpr hs.1.le)).2])
  exact (hR (.inl rfl)).resolve_left hb.lt.ne x hx

lemma weighted (hk : Weight a b k) (hc : 0 ≤ C)
    (hi : ∀ᵐ y ∂volume.restrict (Ioi 0), v y ≤ C*Real.exp (-(initialWeight k a)*y))
    (x : ℝ) (hx : 0 < x) :
    u b x ≤ C * Real.exp (∫ r in a..b, weightedRate B Q k r) * Real.exp (-(finalWeight k b)*x) := by
  obtain ⟨j,hj,h₁,h₂,he⟩ := hk.trimmed hb.lt
  have he' : (∫ r in a..b, weightedRate B Q k r) = ∫ r in a..b, weightedRate B Q j r :=
    integral_congr_inside hb.lt.le (fun r hr => by
      simp only [weightedRate,he hr])
  rw [he',← h₂]
  rw [← h₁] at hi
  let V := fun δ => C*Real.exp ((∫ r in a..b, weightedRate B Q j r) +
    δ*(2*j a+L)*(j a-j b))*Real.exp (-j b*x)
  have hh : Continuous V := by unfold V; fun_prop
  simpa [V] using (ge_of_tendsto (hh.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
    (eventually_mem_nhdsWithin.mono fun δ hδ => hu.step_approx hb hv hp hj hc hi hδ x hx))

end Reflected

variable {σ : ℝ}

def slowRate (F a k : Scalar) (σ t : ℝ) :=
  (k t)^2 - k t * deriv F t + a t + σ

lemma Weight.slow_int {a : Scalar} (hk : Weight r s k) (hrs : r < s)
    (ha : ContinuousOn a (Icc r s)) (hF : ∃ L, LipschitzOnWith L F (Icc r s)) (σ : ℝ) :
    IntervalIntegrable (slowRate F a k σ) volume r s := by
  obtain ⟨L,hL⟩ := hF
  exact (((hk.sq_int hrs).sub (hk.mul_int hrs (ac_lip hL hrs.le).intervalIntegrable_deriv)).add
    (ha.mono (by rw [uIcc_of_le hrs.le])).intervalIntegrable).add intervalIntegrable_const

lemma Weight.scaled_weight (hk : Weight r s k) (hrs : r < s) (hT : 0 < T) :
    let j := fun t => k (t/T)
    Weight (r*T) (s*T) j ∧ initialWeight j (r*T) = initialWeight k r ∧
    finalWeight j (s*T) = finalWeight k s := by
  intro j
  have hj : Weight (r*T) (s*T) j :=
    ⟨fun _ hx _ hy hxy => hk.1 (scale_Icc hT hx) (scale_Icc hT hy)
      (div_le_div_of_nonneg_right hxy hT.le),fun _ hx => hk.2 _ (scale_Icc hT hx)⟩
  have he : j '' Ioo (r*T) (s*T) = k '' Ioo r s := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x/T,⟨(lt_div_iff₀ hT).mpr hx.1,(div_lt_iff₀ hT).mpr hx.2⟩,rfl⟩
    rintro ⟨x,hx,rfl⟩
    exact ⟨x*T,⟨mul_lt_mul_of_pos_right hx.1 hT,mul_lt_mul_of_pos_right hx.2 hT⟩,
      by unfold j; rw [mul_div_cancel_right₀ _ hT.ne']⟩
  have ht := mul_lt_mul_of_pos_right hrs hT
  exact ⟨hj,(hj.initial ht).1.unique (he.symm ▸ (hk.initial hrs).1),
    (hj.final ht).1.unique (he.symm ▸ (hk.final hrs).1)⟩

lemma weighted_scale (F a k : Scalar) (σ r s : ℝ) (hT : 0 < T) :
    (∫ t in r*T..s*T, weightedRate (graphDrift F T) (graphRate a T σ) (fun z => k (z/T)) t) =
      T*(∫ z in r..s, slowRate F a k σ z) := by
  have h := intervalIntegral.integral_comp_div (a := r*T) (b := s*T)
    (slowRate F a k σ) hT.ne'
  rw [mul_div_cancel_right₀ _ hT.ne',mul_div_cancel_right₀ _ hT.ne',smul_eq_mul] at h
  simpa only [weightedRate,tiltRate,graphDrift,graphRate,slowRate,add_assoc] using h

lemma HalfHeat.weighted {a : Scalar}
    (hu : HalfHeat F a T σ r s v (fun _ _ => 0) u)
    (hT : 0 < T) (hrs : r < s) (ha : ContinuousOn a (Icc r s))
    (hF : ∃ L, LipschitzOnWith L F (Icc r s)) (hv : HalfData N v) (hp : ∀ y > 0, 0 ≤ v y)
    (hk : Weight r s k) (hc : 0 ≤ C)
    (hi : ∀ᵐ y ∂volume.restrict (Ioi 0), v y ≤ C*Real.exp (-(initialWeight k r)*y))
    (x : ℝ) (hx : 0 < x) :
    u (s*T) x ≤ C * Real.exp (T*(∫ z in r..s, slowRate F a k σ z)) *
      Real.exp (-(finalWeight k s)*x) := by
  obtain ⟨L,hb⟩ := drift_bounds hT hrs ha hF σ
  obtain ⟨hj,h₁,h₂⟩ := hk.scaled_weight hrs hT
  have hh := (hu.reflected hb hv (source_zero _ _)).weighted hb hv hp hj hc
    (by rwa [h₁]) x hx
  simpa only [oddPart_pos _ hx,weighted_scale F a k σ r s hT,h₂] using hh

lemma weighted_norm_bound {p : ℝ} (h : weightedNorm p v ≠ ⊤) :
    ∀ᵐ y ∂volume.restrict (Ioi 0),
      v y ≤ (weightedNorm p v).toReal*Real.exp (-p*y) := by
  have hi : ∀ᵐ y ∂volume.restrict (Ioi 0),
      ENNReal.ofReal (Real.exp (p*y)*|v y|) ≤ weightedNorm p v := ae_le_essSup
  filter_upwards [hi] with y hy
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,le_div_iff₀' (Real.exp_pos _)]
  exact le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_pos _).le)
    ((ENNReal.ofReal_le_iff_le_toReal h).mp hy)

lemma HalfHeat.weighted_norm {a : Scalar} (hu : HalfHeat F a T σ r s v (fun _ _ => 0) u)
    (hT : 0 < T) (hrs : r < s) (ha : ContinuousOn a (Icc r s))
    (hF : ∃ L, LipschitzOnWith L F (Icc r s)) (hv : HalfData N v) (hp : ∀ y > 0, 0 ≤ v y)
    (hk : Weight r s k) :
    weightedNorm (finalWeight k s) (u (s*T)) ≤ weightedNorm (initialWeight k r) v *
      ENNReal.ofReal (Real.exp (T*(∫ z in r..s, slowRate F a k σ z))) := by
  by_cases h : weightedNorm (initialWeight k r) v = ⊤
  · rw [h,ENNReal.top_mul (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne']
    exact le_top
  have hh := hu.weighted hT hrs ha hF hv hp hk ENNReal.toReal_nonneg (weighted_norm_bound h)
  obtain ⟨M,hm⟩ := hu.2.2.1
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have h₁ := hh x hx
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,le_div_iff₀' (Real.exp_pos _)] at h₁
  have h₂ := (hm _ (right_mem_Ioc.mpr (mul_lt_mul_of_pos_right hrs hT)) x (le_of_lt hx)).1
  rw [abs_of_nonneg h₂]
  exact (ENNReal.ofReal_le_ofReal h₁).trans_eq (by
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal h])

end FrontSelection
