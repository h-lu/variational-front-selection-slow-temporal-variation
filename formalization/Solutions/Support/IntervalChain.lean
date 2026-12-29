module

public import Solutions.Support.Primitive
public import Mathlib.Topology.UnitInterval

/-! # Gluing transitive estimates over a finite subdivision of a closed interval -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {a b : ℝ} {P : ℝ → ℝ → Prop}

lemma interval_chain (hab : a ≤ b) (h₀ : P a a)
    (htrans : ∀ x ∈ Icc a b, ∀ y ∈ Ioc x b, P a x → P x y → P a y)
    (hlocal : ∀ z ∈ Icc a b, ∃ U ∈ 𝓝 z, ∀ x ∈ Icc a b, ∀ y ∈ Ioc x b,
      Icc x y ⊆ U → P x y) :
    P a b := by
  let I := Icc a b
  have h (z : I) : ∃ U ∈ 𝓝 (z:ℝ), ∀ x ∈ I, ∀ y ∈ Ioc x b,
      Icc x y ⊆ U → P x y := hlocal _ z.2
  choose U hU hu using h
  let c := fun z : I => (Subtype.val : I → ℝ) ⁻¹' interior (U z)
  have hc : ∀ z, IsOpen (c z) := fun _ => isOpen_interior.preimage continuous_subtype_val
  have hh : univ ⊆ ⋃ z, c z := fun z _ => mem_iUnion.mpr ⟨z,mem_interior_iff_mem_nhds.mpr (hU z)⟩
  obtain ⟨t,ht₀,hm,⟨n,hn⟩,ht⟩ := exists_monotone_Icc_subset_open_cover_Icc hab hc hh
  have hstep (k : ℕ) : P a (t k) := by
    induction k with
    | zero => rwa [ht₀]
    | succ k ih =>
      have hl : (t k:ℝ) ≤ t (k+1) := hm (Nat.le_succ _)
      rcases hl.eq_or_lt with e|e
      · rwa [← e]
      obtain ⟨z,hz⟩ := ht k
      have hy : (t (k+1):ℝ) ∈ Ioc (t k:ℝ) b := ⟨e,(t (k+1)).2.2⟩
      refine htrans _ (t k).2 _ hy ih (hu z _ (t k).2 _ hy ?_)
      intro y hy
      have hy' := Icc_subset_Icc (t k).2.1 (t (k+1)).2.2 hy
      exact interior_subset (hz (show (⟨y,hy'⟩ : I) ∈ Icc (t k) (t (k+1)) from ⟨hy.1,hy.2⟩))
  exact hn n le_rfl ▸ hstep n

end FrontSelection
