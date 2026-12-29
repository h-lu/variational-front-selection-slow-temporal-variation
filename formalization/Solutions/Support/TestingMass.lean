module

public import Solutions.Support.TestingSource

/-! # Decay of the initial weighted mass on growing inverse strips -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

lemma linear_exp_small {k ε : ℝ} (hk : 0 < k) (he : 0 < ε) (C : ℝ) :
    ∀ᶠ t : ℝ in atTop, C*t*Real.exp (-k*t) < ε := by
  have ht := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_id.const_mul_atTop hk)
  have hi := ht.const_mul (C/k)
  rw [mul_zero] at hi
  filter_upwards [hi.eventually (gt_mem_nhds he)] with t h
  simp only [Function.comp_apply,id_eq,pow_one] at h
  rwa [← mul_assoc,show C/k*(k*t) = C*t by field_simp,← neg_mul] at h

variable {S T a b t y l r N m B ρ Y H κ A γ L C ε D s σ δ K : ℝ}
    {g : Medium} {v Q χ φ : Scalar} {u X : Field} {one plus : Bool}
local notation "p₁" => branchSlope u X
local notation "Z₁" => signedGap plus p₁ Q
local notation "W₁" => positivePart plus (reciprocal p₁ Q)
local notation "F₁" => testWeight χ φ one N
local notation "M₁" => weightedMass χ φ one N W₁
local notation "R₁" => ratioDrift g T p₁ Q

namespace KatoRun

variable (h : KatoRun S T g v u X Q a b N m B ρ Y one plus)
include h

lemma mass_initial (w : KatoLaw S g χ one m B ρ Y γ κ C A φ) (hab : a ≤ b) :
    M₁ a ≤ 2*A*m⁻¹*N*Real.exp (γ*N) := by
  have ht := left_mem_Icc.mpr hab
  have hc := ((w.cutoff.test_smooth w.smooth one N).continuous.continuousOn).fun_mul
    (slice_cont h.part_cont ht)
  have hm := h.lower
  have ha := w.factor
  have hg := w.rate
  have hl (y : ℝ) (hy : y ∈ Icc (-N) N) : W₁ a y ≤ m⁻¹ := by
    have hp := (h.drift.2.2.1 _ ht y hy).1.1
    have hq := (h.drift.2.1 y hy).1
    have h₁ := inv_anti₀ hm hp
    have h₂ := inv_anti₀ hm hq
    have h₃ := inv_pos.mpr (hm.trans_le hp)
    have h₄ := inv_pos.mpr (hm.trans_le hq)
    refine max_le ?_ (by positivity)
    unfold reciprocal
    split <;> linarith only [h₁,h₂,h₃,h₄]
  refine (intervalIntegral.integral_mono_on h.order (hc.intervalIntegrable_of_Icc h.order)
    (intervalIntegrable_const (c := A*Real.exp (γ*N)*m⁻¹)) ?_).trans_eq ?_
  · intro y hy
    have hw : referenceWeight one γ y ≤ Real.exp (γ*N) := by
      unfold referenceWeight
      split
      · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy.2 hg.le)
      rw [neg_mul]
      exact Real.exp_le_exp.mpr ((neg_nonpos.mpr (mul_nonneg hg.le (abs_nonneg y))).trans
        (mul_nonneg hg.le (zero_le_one.trans h.large.le)))
    have hφ := (w.weights y).1
    exact mul_le_mul (((mul_le_of_le_one_left hφ.le
      (w.cutoff.strip_unit one N y).2).trans (w.weights y).2.2).trans
        (mul_le_mul_of_nonneg_left hw ha.le)) (hl y hy) (le_max_right _ _) (by positivity)
  rw [intervalIntegral.integral_const,smul_eq_mul]
  ring

end KatoRun


lemma middle_window (hT : 0 < T) (hσ : 0 < σ) (ht : |t/T-s| ≤ σ/2) :
    t ∈ Ioo ((s-σ)*T) ((s+σ)*T) ∧ σ/2*T ≤ t-(s-σ)*T := by
  rw [abs_le] at ht
  have h₁ : (s-σ/2)*T ≤ t := (le_div_iff₀ hT).mp (by linarith only [ht.1])
  exact ⟨⟨(lt_div_iff₀ hT).mp (by linarith only [hσ,ht.1]),
    (div_lt_iff₀ hT).mp (by linarith only [hσ,ht.2])⟩,by linarith only [h₁]⟩

lemma far_cut_error (hg : 0 < γ) (hC : 0 < C) (he : 0 < ε) :
    ∀ᶠ N in atTop, C*Real.sqrt (1+N)*Real.exp (-γ*N) ≤ ε := by
  filter_upwards [linear_exp_small hg he (2*C),eventually_ge_atTop 1] with N hn hN
  have h₀ := zero_lt_one.trans_le hN
  have h₁ : Real.sqrt (1+N) ≤ 2*N := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by nlinarith only [hN,sq_nonneg (N-1)]⟩
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ hC.le)
    (Real.exp_pos _).le) (le_trans (le_of_eq ?_) hn.le)
  ring

lemma KatoLaw.mass_small (w : KatoLaw S g χ one m B ρ Y γ κ C A φ)
    (hg : Admissible S g) (hs : s ∈ Ioo 0 S) (hq : TestingWave g s one Q)
    (hD : 0 < D) (hd : ∀ y,
      referenceWeight one γ y*(jac y+|deriv Q y|) ≤ D*Real.exp (-γ*|y|)) (he : 0 < ε) :
    ∀ᶠ σ in 𝓝[>] (0:ℝ), ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ T : ℝ in atTop,
      ∀ {t : ℝ} {v : Scalar} {u X : Field} {plus : Bool},
      KatoRun S T g v u X Q ((s-σ)*T) ((s+σ)*T) (δ*T) m B ρ Y one plus →
      |t/T-s| ≤ σ/2 → weightedMass χ φ one (δ*T)
        (positivePart plus (reciprocal (branchSlope u X) Q)) t < ε := by
  have hκ := w.decay
  have hγ := w.rate
  have hA := w.factor
  let E := κ*ε/4
  have hE : 0 < E := by unfold E; positivity
  filter_upwards [hq.source_integral hg hs w hD hd hE,eventually_mem_nhdsWithin] with σ hσ hσ'
  have h₀ : 0 < σ := hσ'
  have h₁ : 0 < κ*(σ/2) := by positivity
  filter_upwards [Ioo_mem_nhdsGT (div_pos h₁ hγ)] with δ hδ
  have hk := sub_pos.mpr (show γ*δ < κ*(σ/2) by rw [mul_comm]; exact (lt_div_iff₀ hγ).mp hδ.2)
  filter_upwards [eventually_gt_atTop (0:ℝ),(tendsto_id.const_mul_atTop hδ.1).eventually
    (far_cut_error hγ w.error hE),linear_exp_small hk (half_pos he) (2*A*m⁻¹*δ)]
      with T hT hr hT' t v u X plus h ht
  have hm := h.lower
  have hδ' := hδ.1
  obtain ⟨ht₁,ht₂⟩ := middle_window hT h₀ ht
  let H := positivePart plus (reciprocal (branchSlope u X) Q)
  let M := weightedMass χ φ one (δ*T) H
  have hh (z) (hz : z ∈ Ioo ((s-σ)*T) ((s+σ)*T)) :
      ∃ d, LowerTouch M z d ∧ d ≤ -κ*M z+(E+E) := by
    have hz' := Ioo_subset_Icc_self hz
    obtain ⟨d,hl,hd⟩ := w.bound h z hz
    refine ⟨d,hl,hd.trans ?_⟩
    rw [add_assoc]
    exact add_le_add le_rfl (add_le_add
      (hσ hT (h.branch.time hz') (physical_closed hT hz') (mul_pos hδ' hT).le) hr)
  have h₂ := LowerTouch.decay (h.mass_cont w.cutoff w.smooth) hh hκ (by positivity)
    (Ioo_subset_Icc_self ht₁)
  apply h₂.trans_lt
  rw [show (E+E)/κ = ε/2 by unfold E; field_simp; ring,← lt_sub_iff_add_lt]
  have h₃ := h.mass_initial w (ht₁.1.trans ht₁.2).le
  have h₄ := mul_le_mul_of_nonneg_left h₃ (Real.exp_pos (-κ*(t-(s-σ)*T))).le
  rw [show ε-ε/2 = ε/2 by ring]
  apply h₄.trans_lt
  rw [mul_left_comm,← Real.exp_add,← mul_assoc (2*A*m⁻¹) δ]
  apply lt_of_le_of_lt _ hT'
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
    linarith only [mul_le_mul_of_nonneg_left ht₂ hκ.le])) (by positivity)

end FrontSelection
