module

public import Solutions.Support.KatoLimit

/-! # Differentiation of supporting integrals over compact height intervals -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {φ Z : Scalar} {a b x l r t : ℝ} {W V : Field} {J : Set ℝ}

lemma slice_cont (h : ContinuousOn (Function.uncurry W) (J ×ˢ Icc l r)) (ht : t ∈ J) :
    ContinuousOn (W t) (Icc l r) :=
  h.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hx => ⟨ht,hx⟩)

lemma rect_cont (h : ContinuousOn (Function.uncurry W) (Icc a b ×ˢ Icc l r)) (hl : l ≤ r) :
    ContinuousOn (fun t => ∫ y in l..r, W t y) (Icc a b) := by
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn h
  intro t ht
  have hm : ∀ᶠ s in 𝓝[Icc a b] t, s ∈ Icc a b := eventually_mem_nhdsWithin
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (F := W)
    (fun _ => M) ?_ ?_ intervalIntegrable_const ?_
  · rw [uIoc_of_le hl]
    exact hm.mono fun s hs =>
      ((slice_cont h hs).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · rw [uIoc_of_le hl]
    exact hm.mono fun s hs => Eventually.of_forall fun y hy => hM (s,y) ⟨hs,Ioc_subset_Icc_self hy⟩
  rw [uIoc_of_le hl]
  refine Eventually.of_forall fun y hy => ?_
  exact (h.comp (continuousOn_id.prodMk continuousOn_const)
    (fun _ hs => ⟨hs,Ioc_subset_Icc_self hy⟩) t ht).tendsto

lemma gated_deriv (ht : t ∈ Ioo a b) (hl : l ≤ r) (hz : ContinuousOn Z (Icc l r))
    (hw : ContinuousOn (Function.uncurry W) (Ioo a b ×ˢ Icc l r))
    (hv : ContinuousOn (Function.uncurry V) (Ioo a b ×ˢ Icc l r))
    (hd : ∀ s ∈ Ioo a b, ∀ y ∈ Icc l r, HasDerivAt (fun s => W s y) (V s y) s) :
    HasDerivAt (fun s => ∫ y in l..r, posGate (Z y)*W s y)
      (∫ y in l..r, posGate (Z y)*V t y) t := by
  obtain ⟨a',ha',ha⟩ := exists_between ht.1
  obtain ⟨b',hb,hb'⟩ := exists_between ht.2
  have hsub : Icc a' b' ⊆ Ioo a b := Icc_subset_Ioo ha' hb'
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hv.mono (prod_mono hsub Subset.rfl))
  have hi {P : Scalar} (hp : ContinuousOn P (Icc l r)) :
      Integrable (fun y => posGate (Z y)*P y) (volume.restrict (Ioc l r)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hl).mp (gate_integrable hl hz hp)
  simp only [intervalIntegral.integral_of_le hl]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s y => posGate (Z y)*W s y) (F' := fun s y => posGate (Z y)*V s y)
    (bound := fun _ => M) (Icc_mem_nhds ha hb)
    (Eventually.mono (Ioo_mem_nhds ht.1 ht.2)
      (fun s hs => (hi (slice_cont hw hs)).aestronglyMeasurable))
    (hi (slice_cont hw ht)) (hi (slice_cont hv ht)).aestronglyMeasurable
    ?_ (integrableOn_const (measure_Ioc_lt_top.ne)) ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy s hs
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (posGate_unit _).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (posGate_unit _).2).trans
      (hM (s,y) ⟨hs,Ioc_subset_Icc_self hy⟩)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy s hs
  exact (hd s (hsub hs) y (Ioc_subset_Icc_self hy)).const_mul _


lemma gate_touch {M : Scalar} (ht : t ∈ Ioo a b) (hl : l ≤ r)
    (hz : ContinuousOn Z (Icc l r)) (hφ : ContinuousOn φ (Icc l r))
    (hp : ∀ y ∈ Icc l r, 0 ≤ φ y)
    (hw : ContinuousOn (Function.uncurry W) (Ioo a b ×ˢ Icc l r))
    (hv : ContinuousOn (Function.uncurry V) (Ioo a b ×ˢ Icc l r))
    (hd : ∀ s ∈ Ioo a b, ∀ y ∈ Icc l r, HasDerivAt (fun s => W s y) (V s y) s)
    (he : ∀ y ∈ Icc l r, 0 < Z y ↔ 0 < W t y)
    (hm : ∀ s ∈ Ioo a b, M s = ∫ y in l..r, φ y*max (W s y) 0) :
    LowerTouch M t (∫ y in l..r, posGate (Z y)*(φ y*V t y)) := by
  have hc : ContinuousOn (fun z : ℝ × ℝ => φ z.2) (Ioo a b ×ˢ Icc l r) :=
    hφ.comp continuous_snd.continuousOn (fun _ hz => hz.2)
  have hf := gated_deriv (W := fun s y => φ y*W s y) (V := fun s y => φ y*V s y)
    ht hl hz (hc.mul hw) (hc.mul hv) (fun s hs y hy => (hd s hs y hy).const_mul _)
  refine ⟨_,hf,?_,?_⟩
  · rw [hm t ht]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hl]
    intro y hy
    have hg : posGate (Z y) = posGate (W t y) := by simp only [posGate,he _ hy]
    dsimp only
    rw [hg,mul_left_comm,posGate_mul]
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  rw [hm s hs]
  have h₁ := slice_cont hw hs
  refine intervalIntegral.integral_mono_on hl (gate_integrable hl hz (hφ.fun_mul h₁))
    ((hφ.mul (h₁.sup continuousOn_const)).intervalIntegrable_of_Icc hl) ?_
  intro y hy
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (posGate_le _ _) (hp _ hy)

end FrontSelection
