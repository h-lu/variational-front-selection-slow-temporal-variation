module

public import Solutions.Support.BoxComparison
public import Solutions.Support.StepTrial

/-! # Nonpositive derivative from reflection on a finite physical interval -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {S T a b x z : ℝ} {g : Medium} {u : Field} {v : Scalar}

lemma second_reflection (hf : ContDiff ℝ 2 v) (x z : ℝ) :
    deriv (deriv (fun y => v (x+y) - v (x-y))) z =
      deriv (deriv v) (x+z) - deriv (deriv v) (x-z) := by
  have h₁ : ContDiffAt ℝ 2 (fun y => x+y) z := by fun_prop
  have h₂ : ContDiffAt ℝ 2 (fun y => x-y) z := by fun_prop
  rw [second_sub (f := fun y => v (x+y)) (g := fun y => v (x-y))
    (hf.contDiffAt.comp z h₁) (hf.contDiffAt.comp z h₂),
    second_comp hf h₁,second_comp hf h₂]
  simp

lemma reflection_deriv (hv : DifferentiableAt ℝ v x) (hx : 0 < x)
    (h : ∀ z ∈ Icc 0 x, v (x+z) ≤ v (x-z)) : deriv v x ≤ 0 := by
  have hd : HasDerivAt (fun z => v (x+z)-v (x-z)) (2*deriv v x) 0 := by
    have h₁ : HasDerivAt v (deriv v x) (x+0) := by simpa using hv.hasDerivAt
    have h₂ : HasDerivAt v (deriv v x) (x-0) := by simpa using hv.hasDerivAt
    convert! (h₁.comp (0:ℝ) ((hasDerivAt_id' _).const_add x)).fun_sub
      (h₂.comp (0:ℝ) ((hasDerivAt_id' _).const_sub x)) using 1
    ring
  have hh := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl (0:ℝ))).mp
    (hd.hasDerivWithinAt (s := Ioi 0))
  suffices 2*deriv v x ≤ 0 by linarith
  apply le_of_tendsto hh
  filter_upwards [Ioc_mem_nhdsGT hx] with z hz
  rw [slope_def_field]
  simp only [add_zero,sub_zero,sub_self]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h _ (Ioc_subset_Icc_self hz))) hz.1.le

lemma Parabolic.local_reflection (p : Parabolic S T g v u)
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ S*T) (hx : 0 < x)
    (h₀ : ∀ z ∈ Icc 0 x, u a (x+z) ≤ u a (x-z))
    (hr : ∀ t ∈ Icc a b, u t (2*x) ≤ u t 0) : dx u b x ≤ 0 := by
  obtain ⟨L,_,hL⟩ := p.adm.lipschitz_reaction
  let w := fun t y => u t (x+y)-u t (x-y)
  have hi : Icc a b ⊆ Ioc 0 (S*T) := fun _ ht => ⟨ha.trans_le ht.1,ht.2.trans hb⟩
  have hc : ContinuousOn (Function.uncurry w) (Icc a b ×ˢ Icc 0 x) :=
    (ContinuousOn.comp (s := Icc a b ×ˢ Icc 0 x) p.joint (continuous_fst.continuousOn.prodMk
      (continuousOn_const.add continuous_snd.continuousOn)) (fun _ h => ⟨hi h.1,mem_univ _⟩)).sub
      (ContinuousOn.comp (s := Icc a b ×ˢ Icc 0 x) p.joint (continuous_fst.continuousOn.prodMk
        (continuousOn_const.sub continuous_snd.continuousOn)) (fun _ h => ⟨hi h.1,mem_univ _⟩))
  have hd : SubHeat a b L w := by
    intro t ht y hy
    have ht' := Ioo_subset_Ioo ha.le hb ht
    have hc' := p.path.c2 p.first (Ioo_subset_Ioc_self ht')
    have hs := Ioo_subset_Icc_self ht'
    have he := (le_abs_self _).trans (hL _ (div_mem_window p.scale hs)
      _ (p.range _ hs (x+y)) _ (p.range _ hs (x-y)))
    rw [abs_of_pos hy] at he
    have h₀ : ContDiffAt ℝ 2 (w t) y :=
      (hc'.contDiffAt.comp y (contDiffAt_const.add contDiffAt_id)).sub
        (hc'.contDiffAt.comp y (contDiffAt_const.sub contDiffAt_id))
    refine ⟨h₀,_,(p.time ht' (x+y)).fun_sub (p.time ht' (x-y)),?_⟩
    have h₂ : dxx w t y = dxx u t (x+y) - dxx u t (x-y) := second_reflection hc' x y
    rw [h₂]
    linarith only [he]
  apply reflection_deriv (p.path.diff (hi (right_mem_Icc.mpr hab)) x) hx
  exact fun _ hy => sub_nonpos.mp ((BoxTest.of_subheat hd).compare hc
    (fun _ h => sub_nonpos.mpr (h₀ _ h)) (fun t _ => by simp [w])
    (fun t h => by simpa [w,← two_mul] using sub_nonpos.mpr (hr t h)) (right_mem_Icc.mpr hab) hy)

end FrontSelection
