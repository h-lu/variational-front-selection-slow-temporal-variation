module

public import Solutions.Support.SpatialDerivatives

/-! # Differentiation at a continuously selected moving point -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {t b x y A B : ℝ} {u : Field} {X : Scalar}

/-- The divided difference with its continuous diagonal value. -/
def spaceQuot (u : Field) (s x y : ℝ) :=
  if x = y then dx u s x else (u s y - u s x)/(y-x)

lemma spaceQuot_mul (u : Field) (s x y : ℝ) :
    spaceQuot u s x y * (y-x) = u s y - u s x := by
  by_cases h : x = y
  · simp [h]
  rw [spaceQuot,ite_eq_right h,div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm h))]

lemma spaceQuot_mvt (hd : Differentiable ℝ (u t)) (x y : ℝ) :
    ∃ z ∈ uIcc x y, spaceQuot u t x y = dx u t z := by
  rcases lt_trichotomy x y with h|rfl|h
  · obtain ⟨z,hz,he⟩ := exists_deriv_eq_slope (u t) h hd.continuous.continuousOn hd.differentiableOn
    exact ⟨z,by rw [uIcc_of_le h.le]; exact Ioo_subset_Icc_self hz,
      by rw [spaceQuot,ite_eq_right h.ne]; exact he.symm⟩
  · exact ⟨_,left_mem_uIcc,by simp [spaceQuot]⟩
  obtain ⟨z,hz,he⟩ := exists_deriv_eq_slope (u t) h hd.continuous.continuousOn hd.differentiableOn
  refine ⟨z,by rw [uIcc_of_ge h.le]; exact Ioo_subset_Icc_self hz,?_⟩
  rw [spaceQuot,ite_eq_right h.ne',dx,he,← neg_div_neg_eq,neg_sub,neg_sub]

lemma spaceQuot_limit (hd : ∀ s ∈ Ioc 0 b, Differentiable ℝ (u s))
    (hc : JointOn 0 b (dx u)) (ht : t ∈ Ioo 0 b) (hX : ContinuousAt X t) :
    Tendsto (fun s => spaceQuot u s (X t) (X s)) (𝓝 t) (𝓝 (dx u t (X t))) := by
  have he : ∀ᶠ s in 𝓝 t, s ∈ Ioc 0 b := Ioc_mem_nhds ht.1 ht.2
  have hz (s : ℝ) : ∃ z ∈ uIcc (X t) (X s), s ∈ Ioc 0 b →
      spaceQuot u s (X t) (X s) = dx u s z := by
    by_cases hs : s ∈ Ioc 0 b
    · obtain ⟨z,hz,h⟩ := spaceQuot_mvt (hd s hs) (X t) (X s)
      exact ⟨z,hz,fun _ => h⟩
    exact ⟨X t,left_mem_uIcc,fun h => (hs h).elim⟩
  choose z hz heq using hz
  have hl : Tendsto z (𝓝 t) (𝓝 (X t)) := by
    have h₁ := tendsto_const_nhds.min hX.tendsto (a₁ := X t)
    have h₂ := tendsto_const_nhds.max hX.tendsto (a₁ := X t)
    simp only [min_self,max_self] at h₁ h₂
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h₁ h₂ (fun s => (hz s).1) (fun s => (hz s).2)
  exact (hc.tendsto (Ioo_subset_Ioc_self ht) tendsto_id hl he).congr'
    (he.mono fun s hs => (heq s hs).symm)

lemma moving_value (hd : ∀ s ∈ Ioc 0 b, Differentiable ℝ (u s))
    (hc : JointOn 0 b (dx u)) (ht : t ∈ Ioo 0 b) (hX : HasDerivAt X B t)
    (hu : HasDerivAt (fun s => u s (X t)) A t) :
    HasDerivAt (fun s => u s (X s)) (A + dx u t (X t)*B) t := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply ((hasDerivAt_iff_tendsto_slope.mp hu).add
    (((spaceQuot_limit hd hc ht hX.continuousAt).mono_left nhdsWithin_le_nhds).mul
      (hasDerivAt_iff_tendsto_slope.mp hX))).congr'
  apply Eventually.of_forall
  intro s
  simp only [slope_def_field,← mul_div_assoc,spaceQuot_mul,← add_div]
  ring

lemma moving_level (hd : ∀ s ∈ Ioc 0 b, Differentiable ℝ (u s))
    (hc : JointOn 0 b (dx u)) (ht : t ∈ Ioo 0 b) (hX : ContinuousAt X t)
    (hu : HasDerivAt (fun s => u s (X t)) A t) (hn : dx u t (X t) ≠ 0)
    (he : ∀ᶠ s in 𝓝 t, u s (X s) = u t (X t)) :
    HasDerivAt X (A / (-dx u t (X t))) t := by
  have hl := spaceQuot_limit hd hc ht hX
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply ((hasDerivAt_iff_tendsto_slope.mp hu).div
    (hl.neg.mono_left nhdsWithin_le_nhds) (neg_ne_zero.mpr hn)).congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds he,
    mem_nhdsWithin_of_mem_nhds (hl.eventually_ne hn)] with s hs hs'
  simp only [Pi.div_apply,slope_def_field]
  rw [div_right_comm]
  congr 1
  rw [div_eq_iff (neg_ne_zero.mpr hs'),mul_neg,mul_comm,spaceQuot_mul,hs,neg_sub]

end FrontSelection
