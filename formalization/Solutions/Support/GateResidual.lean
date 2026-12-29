module

public import Solutions.Support.CoreCutoff
public import Solutions.Support.GraphInitial

/-! # Uniform upper residual including the transition to the cutoff -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {S γ R B T t x s c α L M K C β κ η : ℝ} {P : Field} {g : Medium} {k : Scalar}

def CutTest (S : ℝ) (g : Medium) (η α K : ℝ) (k : Scalar) (κ T R B C : ℝ) (W : Field) :=
  ∀ t ∈ Ioc 1 (S*T), ∀ x > 0, W t x < 1 → ContDiffAt ℝ 2 (W t) x ∧
    ∃ d, HasDerivAt (fun r => W r x) d t ∧ ∀ β ≥ leastSpeed g (t/T) + η, |β| ≤ K →
      reaction g (t/T) (W t x) + α*W t x + dxx W t x + β*dx W t x ≤
        d + gateCharge x R B (C*Real.exp (-(k (t/T)+κ/2)*R)/2)

lemma gateCharge_cap {F Q : Scalar} {h : ℝ} (hk : ContinuousOn k (Icc 0 S))
    (hT : 0 < T) (hC : 0 < C) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hw : MeasStrip 1 (S*T) K (cutoffSource k κ T R B C))
    (p : TimeProbe 1 (S*T) F Q t) (hx : 0 < x)
    (hh : 0 < h) (he : heatLoss (1/4) h < 1/4) :
    SourceCap p (-1) h x (cutoffSource k κ T R B C)
      (-gateCharge x R B (C*Real.exp (-(k (t/T)+κ/2)*R)/2)) := by
  unfold gateCharge
  split
  next hb => exact cutoff_cap hk hT hC hB hR hw p hb hh he
  rw [neg_zero]
  exact (cutoff_positive k κ T R B hC).cap hw p hh hx.le

lemma SlopeFamily.gate_bound (hp : SlopeFamily P) (hγ : γ ∈ Ioo (0:ℝ) 1)
    (hT : 0 < T) (hR : 0 ≤ R) (hk : 0 ≤ κ) (hk' : 0 ≤ k (t/T))
    (h : cutCore (blendProfile P) γ R B T t x < 1)
    (hC : 0 < C) (hc : ∀ z ≥ 0, blendProfile P (t/T) z + |dx (blendProfile P) (t/T) z| +
      |dxx (blendProfile P) (t/T) z| ≤ C*Real.exp (-(k (t/T)+κ/2)*z))
    (hx : x-B ∈ Icc (R+1/3) (R+2/3)) :
    let Ψ := coreProfile (blendProfile P) γ
    Ψ (t/T) (x-B) + |dx Ψ (t/T) (x-B)| ≤ (1+γ)*C*Real.exp (-(k (t/T)+κ/2)*R) := by
  intro Ψ
  obtain ⟨he,_,hd,_,_⟩ := strict_core hp (cutCore_strict hp hγ hR h) hT
  have h₁ := hc (x-B) (by linarith [hx.1])
  have h₂ := (le_add_of_nonneg_right (abs_nonneg _)).trans h₁
  have h₃ : 0 < 1+γ := by linarith [hγ.1]
  unfold Ψ
  rw [he,hd,abs_mul,abs_of_pos h₃,← mul_add,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h₂.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by linarith [hx.1])
      (neg_nonpos.mpr (by positivity)))) hC.le)) h₃.le

lemma SlopeFamily.cut_test (hp : SlopeFamily P) (hg : Admissible S g)
    (hi : Interpolated S g η κ P (blendProfile P))
    (hγ : γ ∈ Ioo (0:ℝ) 1) (hc : 0 < c) (hK : 0 ≤ K)
    (hk : 0 < κ) (hk' : ∀ s ∈ Icc 0 S, 0 < localWeight (leastSpeed g) κ s) :
    ∃ C > (0:ℝ), ∀ B R T, 0 < T → 0 ≤ R → CoreTest S g η γ c (blendProfile P) B (R+1) T →
      CutTest S g η (coreMargin c γ) K (localWeight (leastSpeed g) κ) κ T R B C
        (cutCore (blendProfile P) γ R B T) := by
  obtain ⟨L,hL,hl⟩ := hg.lipschitz_reaction
  obtain ⟨M,hM,hm⟩ := gate_bounded
  obtain ⟨m,_,A,hA,Y,hY⟩ := hi
  have hγ' := hγ.1
  let C := 2 * (gateConstant L M K * ((1+γ)*A))
  refine ⟨C,by unfold C gateConstant; positivity,?_⟩
  intro B R T hT hR h t ht x hx hh
  let φ := blendProfile P
  let Ψ := coreProfile φ γ
  let W := cutCore φ γ R B T
  let k := localWeight (leastSpeed g) κ
  let s := t/T
  let z := x-B
  let y := z-R
  have hs := div_mem_window hT (show t ∈ Icc 0 (S*T) from ⟨zero_le_one.trans ht.1.le,ht.2⟩)
  by_cases hz : x-B ≤ R+1
  · have h₁ := cutCore_strict hp hγ hR hh
    obtain ⟨hd,d,hd',hr⟩ := h _ hs _ ⟨by linarith,hz⟩ h₁
    rw [div_mul_cancel₀ _ hT.ne'] at hd'
    obtain ⟨h₂,he₁,he₂⟩ := cutCore_jet hd R
    obtain ⟨hv,_,_,_,_⟩ := strict_core hp h₁ hT
    have hv' : Ψ s z ∈ unitI :=
      ⟨le_min zero_le_one (mul_nonneg (by positivity) (logistic_pos _).le),h₁.le⟩
    have h₃ : coreMargin c γ * Ψ s z ≤ c*φ s z*(1-φ s z) :=
      (congrArg (coreMargin c γ * ·) hv).trans_le
        (core_margin hc hγ' (logistic_pos _).le (hv.symm.trans_le h₁.le))
    have h₄ := hp.gate_bound (k := k) hγ hT hR hk.le (hk' _ hs).le hh hA
      (fun z hz => ((hY _ hs).2.2.2 z).2.2 hz)
    refine ⟨h₂,_,hd'.mul_const (gate y),?_⟩
    intro β hβ hβ'
    have h₅ := gate_error hg hl hs hL hM hK hm hβ' hv' h₄
    have h₆ := mul_le_mul_of_nonneg_right (h₃.trans (hr _ hβ)) (gate_range y).1
    have he : C * Real.exp (-(k s + κ/2)*R) / 2 =
        gateConstant L M K * ((1+γ)*A * Real.exp (-(k s + κ/2)*R)) := by unfold C; ring
    rw [he₁,he₂,he]
    change reaction g s (Ψ s z * gate y) + coreMargin c γ * (Ψ s z * gate y) +
      (dxx Ψ s z * gate y + 2*dx Ψ s z * deriv gate y + Ψ s z*deriv (deriv gate) y) +
      β * (dx Ψ s z * gate y + Ψ s z*deriv gate y) ≤ _
    linarith only [h₅,h₆]
  have h₁ : W t =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [lt_mem_nhds (show R+1+B < x by linarith)] with a ha
    exact cutCore_right (by linarith) φ γ T t
  have h₂ : (fun r => W r x) = (fun _ => 0) :=
    funext fun _ => cutCore_right (by linarith) φ γ T _
  refine ⟨contDiffAt_const.congr_of_eventuallyEq h₁,0,?_,fun β hβ hβ' => ?_⟩
  · change HasDerivAt (fun r => W r x) 0 t
    rw [h₂]; exact hasDerivAt_const _ _
  change reaction g s (W t x) + coreMargin c γ * W t x + deriv (deriv (W t)) x +
    β*deriv (W t) x ≤ _
  rw [h₁.eq_of_nhds,h₁.deriv_eq,h₁.deriv.deriv_eq,gateCharge,ite_eq_right
    (show x-B ∉ Icc (R+1/3) (R+2/3) from fun h => by linarith [h.2])]
  simp

end FrontSelection
