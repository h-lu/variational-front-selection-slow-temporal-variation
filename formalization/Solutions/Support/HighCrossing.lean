module

public import Solutions.Support.FastFlight

/-! # A fast secant forces a nearly optimal crossing chord -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {a c : Scalar} {H : Cost} {S s d u v ε δ η W : ℝ}

/-- A finite partition passing above an affine bound must cross the cut
with a linear segment, provided waves and later chords are too slow. -/
lemma high_crossing (hg : Geometry S a c) (hH : RegularWith H d)
    (hu : u ∈ Icc 0 v) (hv : v ≤ S) (hw : ∀ x ∈ Icc u v, c x ≤ W)
    {Z : ℝ} (hz : path a c H u ≤ Z) (hv' : Z + W*(v-u) < path a c H v) :
    ∃ r ∈ Icc 0 u, ∃ b ∈ Ioc u v, ∃ l h k, Launch H r l h ∧ Chord a r b h k ∧
      (if l = 0 then floorSpeed S c/2 else d) ≤ k ∧
      Z + W*(b-u) < path a c H r + l + 2*k*(b-r) := by
  have hf := (general_of_regular hH).floor
  have htrim (x : ℝ) (hx : x ∈ Icc 0 v) :
      IsLUB (sums a c H (floorSpeed S c/2) d 0 x) (path a c H x) :=
    trim_eq hg hH le_rfl hx.1 (hx.2.trans hv)
  have hw' (x y : ℝ) (hx : u ≤ x) (hxy : x < y) (hy : y ≤ v) :=
    integral_bound hg.2.2.1 (hu.1.trans hx) hxy.le (hy.trans hv)
      (fun _ h => hw _ (Icc_subset_Icc hx hy h))
  by_contra! hn
  apply hv'.not_ge
  apply (htrim v (right_mem_Icc.mpr (hu.1.trans hu.2))).2
  intro y hy
  have huv := hu.2.lt_of_ne (by rintro rfl; simp at hv'; exact hv'.not_ge hz)
  suffices u < v → y ≤ Z+W*(v-u) from this huv
  refine sums_induction (P := fun t z => u < t → z ≤ Z+W*(t-u)) hy
    (fun h => (h.not_ge hu.1).elim) ?_
  intro r b z w i hr hb hseg hz' ih hub
  have hle := (htrim _ ⟨hr,hseg.1.le.trans hb⟩).1 hz'
  rcases hseg.2 with rfl|⟨l,h,k,hl,_,C,hk,rfl⟩
  · rcases lt_or_ge r u with hru|hur
    · have hbound := crossing_wave hg hu hv
        (fun _ hx => path_wave hg hf hx (hu.2.trans hv)) hw' le_rfl hr hru hub hb
      linarith only [hbound,hz,hle]
    have h₁ : z ≤ Z+W*(r-u) := by
      rcases hur.eq_or_lt with rfl|h
      · simpa using hle.trans hz
      exact ih h
    linarith only [h₁,hw' r b hur hseg.1 hb]
  rcases le_or_gt r u with hr'|hr'
  · linarith only [hn r ⟨hr,hr'⟩ b ⟨hub,hb⟩ l h k hl C hk,hle]
  obtain ⟨rfl,rfl⟩ := hl.resolve_right fun h => (hu.1.trans_lt hr').ne' h.1
  have hk' : 2*k ≤ W :=
    le_trans (mul_le_mul_of_nonneg_left
      (Real.le_sqrt_of_sq_le (C.endpoint hg.window hr (hb.trans hv) le_rfl)) (by norm_num))
      ((hg.2.2.2 b ⟨hr.trans C.1.le,hb.trans hv⟩).2.1.trans (hw _ ⟨hub.le,hb⟩))
  linarith only [ih hr',mul_le_mul_of_nonneg_right hk' (sub_pos.mpr C.1).le]

/-- If an extended chord beats all later rates by ε, proximity to the
supremum controls both its endpoint and its deficit. -/
lemma crossing_precision (hW : 0 ≤ W) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ η > (0:ℝ), ∀ z y t : ℝ, 0 ≤ t → z + (W+ε)*t ≤ y → y-η < z + W*t →
      t < δ ∧ y-z ≤ δ := by
  obtain ⟨α,hα,h⟩ := positive_scale (add_nonneg hW hε.le) hδ
  let β := min α δ
  have hβ : 0 < β := lt_min hα hδ
  refine ⟨ε*β,mul_pos hε hβ,?_⟩
  intro z y t _ hle hgt
  have ht : t < β := lt_of_mul_lt_mul_left (by linarith only [hle,hgt] : ε*t < ε*β) hε.le
  have h₁ := mul_le_mul_of_nonneg_left ht.le hW
  have h₂ := mul_le_mul_of_nonneg_left (show β ≤ α from min_le_left _ _)
    (add_nonneg hW hε.le)
  exact ⟨ht.trans_le (min_le_right _ _),by linarith only [hgt,h₁,h₂,h]⟩

end FrontSelection
