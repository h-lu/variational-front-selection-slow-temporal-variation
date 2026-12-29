module

public import Solutions.Support.Primitive
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.MeanValue

/-! # Continuous jets and uniform reaction estimates -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

namespace Admissible
variable {S : ℝ} {g : Medium}

lemma growth_nonneg (hg : Admissible S g) (s : ℝ) (hs : s ∈ Icc 0 S) :
    0 ≤ growth g s := (hg.2.1 _ hs).2.2.1

lemma nonneg (hg : Admissible S g) {s u : ℝ} (hs : s ∈ Icc 0 S) (hu : u ∈ unitI) :
    0 ≤ g s u := by
  rcases hu.1.eq_or_lt with rfl|h
  · exact hg.growth_nonneg s hs
  exact ((hg.2.1 _ hs).2.1 _ ⟨h,hu.2⟩).le

lemma jet_continuous (hg : Admissible S g) {j : ℕ} (hj : j ≤ 2) :
    ContinuousOn (fun p : ℝ × ℝ => jet j (g p.1) p.2) (Icc 0 S ×ˢ unitI) := by
  obtain ⟨ζ,hζ,C,_,hh⟩ := hg.2.2
  rintro ⟨s,u⟩ ⟨hs,hu⟩
  have h₁ : Tendsto Prod.fst (𝓝[Icc 0 S ×ˢ unitI] (s,u)) (𝓝 s) :=
    continuous_fst.continuousWithinAt
  have h₂ : Tendsto Prod.snd (𝓝[Icc 0 S ×ˢ unitI] (s,u)) (𝓝[unitI] u) :=
    continuous_snd.continuousWithinAt.tendsto_nhdsWithin (fun _ h => h.2)
  have h₃ : ContinuousOn (jet j (g s)) unitI :=
    (hg.2.1 _ hs).1.continuousOn_iteratedDerivWithin (by exact_mod_cast hj)
      (uniqueDiffOn_Icc zero_lt_one)
  have h₄ : Tendsto (fun p : ℝ × ℝ => jet j (g s) p.2) (𝓝[Icc 0 S ×ˢ unitI] (s,u))
      (𝓝 (jet j (g s) u)) := (h₃ u hu).tendsto.comp h₂
  have he : Tendsto (fun p : ℝ × ℝ => C * |p.1 - s| ^ ζ) (𝓝[Icc 0 S ×ˢ unitI] (s,u))
      (𝓝 0) := by
    simpa [Real.zero_rpow hζ.1.ne'] using
      (((h₁.sub_const s).abs.rpow_const (Or.inr hζ.1.le)).const_mul C)
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
  · filter_upwards [self_mem_nhdsWithin] with p hp
    apply (dist_triangle _ (jet j (g s) p.2) _).trans
    exact add_le_add (show dist (jet j (g p.1) p.2) (jet j (g s) p.2) ≤ C * |p.1-s|^ζ by
      rw [Real.dist_eq]; exact hh _ hp.1 _ hs j hj _ hp.2)
      (le_refl (dist (jet j (g s) p.2) (jet j (g s) u)))
  · simpa using he.add (tendsto_iff_dist_tendsto_zero.mp h₄)

lemma continuous (hg : Admissible S g) :
    ContinuousOn (Function.uncurry g) (Icc 0 S ×ˢ unitI) := by
  simpa [jet] using! hg.jet_continuous (j := 0) (by decide)

lemma growth_continuous (hg : Admissible S g) :
    ContinuousOn (growth g) (Icc 0 S) :=
  hg.continuous.comp (continuousOn_id.prodMk continuousOn_const)
    (fun _ h => ⟨h,left_mem_Icc.mpr zero_le_one⟩)

lemma deriv_continuous (hg : Admissible S g) :
    ContinuousOn (fun p : ℝ × ℝ => derivWithin (g p.1) unitI p.2) (Icc 0 S ×ˢ unitI) := by
  simpa [jet] using hg.jet_continuous (j := 1) (by decide)

end Admissible

end FrontSelection
