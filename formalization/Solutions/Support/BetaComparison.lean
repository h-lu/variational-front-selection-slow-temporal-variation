module

public import Solutions.Support.BetaEstimate

/-! # Order comparison for centered weights and the sharp Lipschitz bound -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {γ L : ℝ} {F G : Scalar} {p q : ℝ × Scalar}

lemma BoundedCorrection.cont (hp : BoundedCorrection γ F p) : Continuous p.2 :=
  continuous_iff_continuousAt.mpr fun y => (hp.2 y).continuousAt

lemma BoundedCorrection.diff (hp : BoundedCorrection γ F p) (hq : BoundedCorrection γ G q) :
    BoundedCorrection γ (fun y => F y-G y) (p.1-q.1, fun y => p.2 y-q.2 y) := by
  obtain ⟨A,hA⟩ := hp.1
  obtain ⟨B,hB⟩ := hq.1
  refine ⟨⟨A+B,fun y => (abs_sub _ _).trans (add_le_add (hA y) (hB y))⟩,fun y => ?_⟩
  convert! (hp.2 y).sub (hq.2 y) using 1
  ring

lemma BoundedCorrection.scale (hp : BoundedCorrection γ F p) (c : ℝ) :
    BoundedCorrection γ (fun y => c*F y) (c*p.1, fun y => c*p.2 y) := by
  obtain ⟨A,hA⟩ := hp.1
  refine ⟨⟨|c| * A,fun y => ?_⟩,fun y => ?_⟩
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hA _) (abs_nonneg _)
  convert! (hp.2 y).const_mul c using 1
  ring

namespace Beta

lemma exact_logistic (γ : ℝ) :
    BoundedCorrection γ logistic (-(γ/5),fun _ => 1/5) := by
  refine ⟨⟨1,fun _ => by norm_num⟩,fun y => ?_⟩
  convert! hasDerivAt_const y (1/5 : ℝ) using 1
  ring

variable (hγ : γ ∈ Ioc (0:ℝ) 2) (h : Data F)
include hγ h

lemma ordered (hm : Antitone F) (hp : BoundedCorrection γ F p) (y : ℝ) : 0 ≤ p.2 y := by
  rw [unique hγ h hp,betaInverse]
  apply div_nonneg _ (pos _ _).le
  change 0 ≤ ∫ x in Iic y, weighted γ F x
  rcases le_total (betaMean γ F) (F y) with hv|hv
  · exact setIntegral_nonneg measurableSet_Iic fun x hx =>
      mul_nonneg (pos _ _).le (sub_nonneg.mpr (hv.trans (hm hx)))
  rw [from_right hγ h,neg_nonneg]
  exact setIntegral_nonpos measurableSet_Ioi fun x hx =>
    mul_nonpos_of_nonneg_of_nonpos (pos _ _).le
      (sub_nonpos.mpr ((hm (le_of_lt hx)).trans hv))

lemma lipschitz (he : ∀ v z, |F v-F z| ≤ L*|logistic v-logistic z|) (y : ℝ) :
    |(betaInverse γ F).2 y| ≤ L/5 := by
  have hc := solves hγ h
  have hm (c : ℝ) := (exact_logistic γ).scale c
  have hh (c : ℝ) := logistic_data.scale c
  have h₁ (v z : ℝ) (hvz : v ≤ z) := he v z
  have h₂ : Antitone (fun v => L*logistic v - F v) := by
    intro v z hvz
    have hi := h₁ v z hvz
    rw [abs_of_nonneg (sub_nonneg.mpr (logistic_anti.antitone hvz))] at hi
    linarith only [(abs_le.mp hi).2]
  have h₃ : Antitone (fun v => F v - -L*logistic v) := by
    intro v z hvz
    have hi := h₁ v z hvz
    rw [abs_of_nonneg (sub_nonneg.mpr (logistic_anti.antitone hvz))] at hi
    linarith only [(abs_le.mp hi).1]
  have h₄ := ordered hγ ((hh L).sub h) h₂ ((hm L).diff hc) y
  have h₅ := ordered hγ (h.sub (hh (-L))) h₃ (hc.diff (hm (-L))) y
  dsimp only at h₄ h₅
  rw [abs_le]
  constructor <;> linarith only [h₄,h₅]

end Beta

end FrontSelection
