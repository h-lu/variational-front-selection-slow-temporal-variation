module

public import Solutions.Support.PathLaw

/-! # First attainment of a positive path difference away from all corners -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {X Z a c : Scalar} {r s S x y : ℝ} {H K : Cost}

lemma cost_order (v : Traces) (l : ℝ) (_hl : 0 ≤ l) :
    lowerCost v l ≤ upperCost v l := by
  unfold lowerCost upperCost
  split
  · exact liminf_le_limsup
  exact le_rfl

lemma first_record (hc : ContinuousOn X (Icc 0 S))
    (h₀ : X 0 = 0) (hx : x ∈ Icc 0 S) (hp : 0 < X x)
    {A : Set ℝ} (hA : A.Countable) :
    ∃ s ∈ Ioo 0 S, s ∉ A ∧ ∀ r ∈ Ico 0 s, X r < X s := by
  have hn : ¬ Ioo 0 (X x) ⊆ X '' A := by
    intro h
    have hz := ((hA.image X).mono h).measure_zero volume
    rw [Real.volume_Ioo,sub_zero] at hz
    exact (ENNReal.ofReal_pos.mpr hp).ne' hz
  obtain ⟨y,hy,hny⟩ := not_subset.mp hn
  have hc' := hc.mono (Icc_subset_Icc_right hx.2)
  obtain ⟨v,hv,he⟩ := intermediate_value_Icc hx.1 hc' (show y ∈ Icc (X 0) (X x) by
    rw [h₀]; exact Ioo_subset_Icc_self hy)
  have hK : IsCompact {z | z ∈ Icc 0 x ∧ X z = y} :=
    isCompact_Icc.of_isClosed_subset (isClosed_Icc.isClosed_eq hc' continuousOn_const)
      (fun _ h => h.1)
  obtain ⟨s,hs⟩ := hK.exists_isLeast ⟨v,hv,he⟩
  have he' := hs.1.2
  have hs' : 0 < s := hs.1.1.1.lt_of_ne (by intro e; exact hy.1.ne (h₀.symm.trans (e ▸ he')))
  have hs'' : s < x := hs.1.1.2.lt_of_ne (by intro e; exact hy.2.ne (he'.symm.trans (congrArg X e)))
  refine ⟨s,⟨hs',hs''.trans_le hx.2⟩,fun hsA => hny ⟨s,hsA,he'⟩,fun r hr => ?_⟩
  rw [he']
  by_contra! hge
  obtain ⟨z,hz,hz'⟩ := intermediate_value_Icc hr.1
    (hc'.mono (Icc_subset_Icc_right (hr.2.trans hs'').le))
    (show y ∈ Icc (X 0) (X r) from ⟨h₀.trans_le hy.1.le,hge⟩)
  exact hr.2.not_ge ((hs.2 ⟨⟨hz.1,hz.2.trans (hr.2.trans hs'').le⟩,hz'⟩).trans hz.2)

def StrictRecord (X Z : Scalar) (s : ℝ) : Prop :=
  ∀ r ∈ Ico 0 s, X r - Z r < X s - Z s

lemma path_record (hg : Geometry S a c) (hH : Regular H) (hK : Regular K)
    (hle : ∀ l ≥ (0:ℝ), H l ≤ K l)
    (hne : ¬ EqOn (path a c K) (path a c H) (Icc 0 S)) :
    ∃ s ∈ Ioo 0 S, DifferentiableAt ℝ (path a c H) s ∧
      StrictRecord (path a c H) (path a c K) s := by
  unfold EqOn at hne
  push Not at hne
  obtain ⟨x,hx,hne⟩ := hne
  have hlt := (path_cost_anti hg hK.general hH.general hle hx).lt_of_ne hne
  have hc := (path_continuous hg hH).sub (path_continuous hg hK)
  have hA := (path_law hg hH).2.2.2.2.2.1
  obtain ⟨s,hs,hs',hrec⟩ := first_record hc (by simp) hx (sub_pos.mpr hlt) hA
  exact ⟨s,hs,by_contra fun hn => hs' ⟨hs,hn⟩,hrec⟩

end FrontSelection
