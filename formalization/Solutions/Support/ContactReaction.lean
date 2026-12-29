module

public import Solutions.Support.CoreResidual

/-! # The reaction at a possible first contact with a small linear correction -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {S s u v D σ α L ε γ c : ℝ} {g : Medium}

lemma Admissible.increment_bound (hg : Admissible S g) (hs : s ∈ Icc 0 S)
    (hv : v ∈ unitI) (hD : 0 ≤ D) (hu : v+D ≤ 1)
    (hl : ∀ y ∈ unitI, ∀ z ∈ unitI, |g s y-g s z| ≤ L*|y-z|) (hL : 0 < L) :
    reaction g s (v+D) ≤ reaction g s v + (growth g s + L*D)*D + 2*L*D*v := by
  have hw : v+D ∈ unitI := ⟨add_nonneg hv.1 hD,hu⟩
  have h₁ := (le_abs_self _).trans (hl _ hw _ hv)
  have h₂ := (le_abs_self _).trans (hl _ hw _ (left_mem_Icc.mpr zero_le_one))
  rw [add_sub_cancel_left,abs_of_nonneg hD] at h₁
  rw [sub_zero,abs_of_nonneg hw.1] at h₂
  have h₃ := mul_le_mul_of_nonneg_left h₁ (mul_nonneg hv.1 (sub_nonneg.mpr hv.2))
  have h₄ : (v+D)*(1-(v+D)) ≤ v*(1-v) + D := by nlinarith [hv.1]
  unfold reaction growth
  linarith only [h₃,mul_le_mul_of_nonneg_right h₄ (hg.nonneg hs hw),
    mul_le_mul_of_nonneg_right h₂ hD,mul_nonneg (mul_nonneg hL.le hD) (sq_nonneg v)]

def ReactionMargin (S : ℝ) (g : Medium) (σ α ε : ℝ) :=
  ∀ s ∈ Icc 0 S, ∀ v ∈ unitI, ∀ D ∈ Icc 0 ε, v+D ≤ 1 →
    reaction g s (v+D) ≤ reaction g s v + (growth g s+σ)*D + α*v

lemma Admissible.reaction_margin (hg : Admissible S g) (hσ : 0 < σ) (hα : 0 < α) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ReactionMargin S g σ α ε := by
  obtain ⟨L,hL,hl⟩ := hg.amp_lip
  filter_upwards [Ioo_mem_nhdsGT (lt_min (show 0 < σ/L by positivity)
    (show 0 < α/(2*L) by positivity))] with ε he
  intro s hs v hv D hD h
  have h₁ := (le_div_iff₀ hL).mp (hD.2.trans (le_min_iff.mp he.2.le).1)
  have h₂ := (le_div_iff₀ (by positivity : 0 < 2*L)).mp (hD.2.trans (le_min_iff.mp he.2.le).2)
  refine (hg.increment_bound hs hv hD.1 h (hl s hs) hL).trans ?_
  linarith only [mul_le_mul_of_nonneg_right h₁ hD.1,mul_le_mul_of_nonneg_right h₂ hv.1]

def ReactionLip (S : ℝ) (g : Medium) (L : ℝ) :=
  ∀ s ∈ Icc 0 S, ∀ y ∈ unitI, ∀ z ∈ unitI, |reaction g s y-reaction g s z| ≤ L*|y-z|

lemma ReactionLip.upper (h : ReactionLip S g L) (hs : s ∈ Icc 0 S) (hu : u ∈ unitI) :
    reaction g s u ≤ L*u := by
  have h₁ := h s hs u hu 0 (left_mem_Icc.mpr zero_le_one)
  rw [reaction_zero,sub_zero,sub_zero,abs_of_nonneg hu.1] at h₁
  exact (le_abs_self _).trans h₁

lemma ReactionMargin.contact (h : ReactionMargin S g σ α ε) (hl : ReactionLip S g L)
    (hs : s ∈ Icc 0 S) (hu : u ∈ unitI) (hv : v ∈ unitI) (hD : D ∈ Icc 0 ε) (he : v+D < u) :
    reaction g s u ≤ reaction g s v + α*v + (growth g s+σ)*D + L*(u-(v+D)) := by
  have hj := he.le.trans hu.2
  have h₁ := (le_abs_self _).trans (hl s hs u hu _ ⟨add_nonneg hv.1 hD.1,hj⟩)
  rw [abs_of_pos (sub_pos.mpr he)] at h₁
  linarith only [h₁,h s hs v hv D hD hj]

def coreMargin (c γ : ℝ) := c*γ/(1+γ)^2

lemma core_margin (hc : 0 < c) (hγ : 0 < γ) (hu : 0 ≤ u) (h : (1+γ)*u ≤ 1) :
    coreMargin c γ * ((1+γ)*u) ≤ c*u*(1-u) := by
  unfold coreMargin
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left h hu]

end FrontSelection
