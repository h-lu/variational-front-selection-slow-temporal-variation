module

public import Solutions.Support.Primitive
public import Mathlib.Analysis.Calculus.MeanValue

/-! # Comparison for scalar differential inequalities on closed intervals -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {a b t x L : ℝ} {u v f : Scalar}

lemma nonpositive_of_slope (hc : ContinuousOn f (Icc a b)) (h₀ : f a ≤ 0)
    (hd : ∀ x ∈ Ioo a b, 0 < f x → ∃ m ≤ (0:ℝ), HasDerivAt f m x)
    (ht : t ∈ Icc a b) : f t ≤ 0 := by
  by_contra! h
  have hs := Icc_subset_Icc (le_refl a) ht.2
  obtain ⟨x,hx⟩ := (isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_le (hc.mono hs) (continuousOn_const (c := (0:ℝ))))
      (fun _ hx => hx.1)).exists_isGreatest
    ⟨a,left_mem_Icc.mpr ht.1,h₀⟩
  have hxt : x < t := hx.1.1.2.lt_of_ne (by rintro rfl; exact h.not_ge hx.1.2)
  obtain ⟨y,hy,he⟩ := exists_deriv_eq_slope f hxt
    (hc.mono (Icc_subset_Icc hx.1.1.1 ht.2)) (by
      intro y hy
      have hp : 0 < f y := lt_of_not_ge fun h' =>
        hy.1.not_ge (hx.2 ⟨⟨hx.1.1.1.trans hy.1.le,hy.2.le⟩,h'⟩)
      obtain ⟨m,_,hm⟩ := hd y (Ioo_subset_Ioo hx.1.1.1 ht.2 hy) hp
      exact hm.differentiableAt.differentiableWithinAt)
  have hp : 0 < f y := lt_of_not_ge fun h' =>
    hy.1.not_ge (hx.2 ⟨⟨hx.1.1.1.trans hy.1.le,hy.2.le⟩,h'⟩)
  obtain ⟨m,hm,hd'⟩ := hd y (Ioo_subset_Ioo hx.1.1.1 ht.2 hy) hp
  have hs' := (he.symm.trans hd'.deriv).trans_le hm
  rw [div_le_iff₀ (sub_pos.mpr hxt),zero_mul] at hs'
  exact h.not_ge ((sub_nonpos.mp hs').trans hx.1.2)

lemma scalar_compare (hu : ContinuousOn u (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (h₀ : u a ≤ v a)
    (hd : ∀ x ∈ Ioo a b, v x < u x → ∃ p q : ℝ,
      HasDerivAt u p x ∧ HasDerivAt v q x ∧ p ≤ q)
    (ht : t ∈ Icc a b) : u t ≤ v t := by
  apply sub_nonpos.mp
  change (u - v) t ≤ 0
  refine nonpositive_of_slope (hu.sub hv) (sub_nonpos.mpr h₀) ?_ ht
  intro x hx hp
  obtain ⟨p,q,hu',hv',hle⟩ := hd x hx (sub_pos.mp hp)
  exact ⟨p-q,sub_nonpos.mpr hle,hu'.sub hv'⟩

lemma scalar_error (hu : ContinuousOn u (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (h₀ : u a ≤ v a) (hL : 0 ≤ L)
    (hd : ∀ x ∈ Ioo a b, v x < u x → ∃ p q : ℝ,
      HasDerivAt u p x ∧ HasDerivAt v q x ∧ p ≤ q + L)
    (ht : t ∈ Icc a b) : u t ≤ v t + L*(t-a) := by
  apply scalar_compare hu (hv.add (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
    (by simpa using h₀) _ ht
  intro x hx hp
  obtain ⟨p,q,hu',hv',hle⟩ := hd x hx
    (lt_of_le_of_lt (le_add_of_nonneg_right (mul_nonneg hL (sub_nonneg.mpr hx.1.le))) hp)
  refine ⟨p,q+L,hu',?_,hle⟩
  simpa using! hv'.add (((hasDerivAt_id' x).sub_const a).const_mul L)

end FrontSelection
