module

public import Solutions.Support.WaveLaw

/-! # Spatial exponents from normalized slopes -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {g : Medium} {s c b : ℝ} {W P : Scalar}

lemma Wave.height_top (hw : Wave g s c W) : Tendsto (height ∘ W) atTop atTop := by
  apply tendsto_atTop.mpr
  intro y
  filter_upwards [hw.2.2.2.2.1.eventually (gt_mem_nhds (logistic_pos y))] with x hx
  rw [Function.comp_apply,← logistic_anti.le_iff_ge,logistic_height (hw.range x)]
  exact hx.le

lemma Wave.spatial_exponent (hw : Wave g s c W) (h : Frozen g s)
    (ht : Tendsto (movingSlope g s c) atTop (𝓝 b)) : RightExponent W b := by
  have ht' := (ht.comp hw.height_top).mul (hw.2.2.2.2.1.const_sub 1)
  rw [sub_zero,mul_one] at ht'
  refine ht'.congr' (Eventually.of_forall fun x => ?_)
  rw [Function.comp_apply,Function.comp_apply,movingSlope,jac,logistic_height (hw.range x),
    ← hw.flux_eq h]
  have hp := (hw.range x).1
  have hp' := sub_pos.mpr (hw.range x).2
  field_simp

lemma Frozen.slope_of_ode (h : Frozen g s) (hp : SlopeODE g s c P) :
    c ∈ speeds g s ∧ frozenSlope g s c = P := by
  obtain ⟨S,hg,hs⟩ := h
  have hc := hp.speed hg hs
  have h := hg.frozen hs
  exact ⟨hc,(h.frozen_eq (h.least.2 hc)).trans (h.slope_unique hp).symm⟩

lemma Frozen.rapid_least (h : Frozen g s) (hc : c ∈ speeds g s)
    (hb : c ≤ 2*b) (ht : Tendsto (frozenSlope g s c) atTop (𝓝 b)) :
    leastSpeed g s = c := by
  refine (h.least.2 hc).eq_of_not_lt (fun hlt => ?_)
  have h₁ := tendsto_nhds_unique ht (h.faster_top hlt)
  have h₂ : 4 * growth g s < c^2 := by
    have h' := h.least_lower.trans_lt hlt
    have hp := Real.sqrt_nonneg (growth g s)
    nlinarith only [Real.sq_sqrt h.growth_nonneg,
      pow_lt_pow_left₀ h' (by positivity) (show 2 ≠ (0:ℕ) by decide)]
  rw [nuMinus] at h₁
  linarith only [hb,h₁,Real.sqrt_pos.mpr (sub_pos.mpr h₂)]

lemma Frozen.rapid_branch (h : Frozen g s) (hp : SlopeODE g s (b+growth g s/b) P)
    (hb : 0 < b) (ht : Tendsto P atTop (𝓝 b))
    (hlin : b^2 < growth g s → 2*Real.sqrt (growth g s) ∈ speeds g s) :
    BranchAt g s b := by
  obtain ⟨hc,he⟩ := h.slope_of_ode hp
  have hw := h.profile_wave (h.least.2 hc)
  refine ⟨hb,⟨_,hw,hw.spatial_exponent h (by rwa [← h.slope_unique hp])⟩,?_⟩
  split
  next hle =>
    apply h.rapid_least hc _ (he.symm ▸ ht)
    have h' := (div_le_iff₀ hb).mpr (show growth g s ≤ b*b by simpa [sq] using hle)
    linarith only [h']
  next hgt => exact le_antisymm (h.least.2 (hlin (not_le.mp hgt))) h.least_lower

end FrontSelection
