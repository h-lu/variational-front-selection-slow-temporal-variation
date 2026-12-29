module

public import Statement
public import Mathlib.Analysis.Convex.Deriv

/-! # Secants, tangent bounds, and affine majorants on closed intervals -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {r s u v x y p q : ℝ} {G B : Scalar}

def lineAt (x z k : ℝ) (y : ℝ) := z + k*(y-x)

lemma line_concave (r s x z k : ℝ) : ConcaveOn ℝ (Icc r s) (lineAt x z k) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro u _ v _ a b _ _ hab
  simp only [smul_eq_mul,lineAt]
  rw [show b = 1-a by linarith]
  exact (by ring_nf : _ = _).le

lemma line_deriv (x z k y : ℝ) : HasDerivAt (lineAt x z k) k y := by
  unfold lineAt
  simpa only [mul_one] using (((hasDerivAt_id' y).sub_const x).const_mul k).const_add z

lemma slope_eq_iff (h : u < v) : slope G u v = p ↔ G v - G u = p*(v-u) := by
  rw [slope_def_field,div_eq_iff (sub_ne_zero.mpr h.ne')]

lemma slope_le_iff (h : u < v) : slope G u v ≤ p ↔ G v - G u ≤ p*(v-u) := by
  rw [slope_def_field,div_le_iff₀ (sub_pos.mpr h)]

lemma le_slope_iff (h : u < v) : p ≤ slope G u v ↔ p*(v-u) ≤ G v - G u := by
  rw [slope_def_field,le_div_iff₀ (sub_pos.mpr h)]

lemma slopes_right (hg : ConcaveOn ℝ (Icc r s) G) (hu : u ∈ Icc r s)
    (huv : u < v) (hvx : v ≤ x) (hx : x ≤ s) : slope G u x ≤ slope G u v :=
  hg.slope_anti hu ⟨⟨hu.1.trans huv.le,hvx.trans hx⟩,huv.ne'⟩
    ⟨⟨hu.1.trans (huv.le.trans hvx),hx⟩,(huv.trans_le hvx).ne'⟩ hvx

lemma slopes_left (hg : ConcaveOn ℝ (Icc r s) G) (hx : x ∈ Icc r s)
    (hu : r ≤ u) (huv : u ≤ v) (hvx : v < x) : slope G v x ≤ slope G u x := by
  rw [slope_comm _ v,slope_comm _ u]
  exact hg.slope_anti hx ⟨⟨hu,huv.trans (hvx.le.trans hx.2)⟩,(huv.trans_lt hvx).ne⟩
    ⟨⟨hu.trans huv,hvx.le.trans hx.2⟩,hvx.ne⟩ huv

lemma chord_below (hg : ConcaveOn ℝ (Icc r s) G) (hu : r ≤ u) (hv : v ≤ s)
    (hx : x ∈ Icc u v) : lineAt u (G u) (slope G u v) x ≤ G x := by
  rcases hx.1.eq_or_lt with e|e
  · simp [lineAt,e]
  have h := (le_slope_iff e).mp (slopes_right hg ⟨hu,e.le.trans (hx.2.trans hv)⟩ e hx.2 hv)
  unfold lineAt
  linarith

lemma chord_above_outside (hg : ConcaveOn ℝ (Icc r s) G) (hu : r ≤ u) (huv : u < v)
    (hv : v ≤ s) (hx : x ∈ Icc r s) (ho : x ≤ u ∨ v ≤ x) :
    G x ≤ lineAt u (G u) (slope G u v) x := by
  unfold lineAt
  rcases ho with h|h
  · rcases h.eq_or_lt with e|h
    · simp [e]
    have hp : slope G u v ≤ slope G x u := by
      rw [slope_def_field,slope_def_field]
      exact hg.slope_anti_adjacent hx ⟨hu.trans huv.le,hv⟩ h huv
    linarith only [(le_slope_iff h).mp hp]
  linarith only [(slope_le_iff (huv.trans_le h)).mp
    (slopes_right hg ⟨hu,huv.le.trans hv⟩ huv h hx.2)]

lemma concave_lip (hg : ConcaveOn ℝ (Icc r s) G)
    (hl : ∀ x ∈ Ioc r s, slope G r x ≤ p) (hr : ∀ x ∈ Ico r s, q ≤ slope G x s) :
    ∃ L, LipschitzOnWith L G (Icc r s) := by
  let L : ℝ≥0 := ⟨max |p| |q|,(abs_nonneg p).trans (le_max_left _ _)⟩
  have bound (x : ℝ) (hx : x ∈ Icc r s) (y : ℝ) (hy : y ∈ Icc r s) (hlt : x < y) :
      dist (G x) (G y) ≤ L * dist x y := by
    rw [dist_comm,dist_comm x,Real.dist_eq,Real.dist_eq,abs_of_pos (sub_pos.mpr hlt)]
    have h₁ := (slope_le_iff hlt).mp (le_trans
      (slopes_left hg hy (le_refl r) hx.1 hlt) (hl y ⟨hx.1.trans_lt hlt,hy.2⟩))
    have h₂ := (le_slope_iff hlt).mp (le_trans (hr x ⟨hx.1,hlt.trans_le hy.2⟩)
      (slopes_right hg hx hlt hy.2 le_rfl))
    have h₃ := abs_le_max_abs_abs h₂ h₁
    rw [abs_mul,abs_mul,abs_of_pos (sub_pos.mpr hlt),max_comm,← max_mul_of_nonneg _ _
      (sub_pos.mpr hlt).le] at h₃
    exact h₃
  refine ⟨L,lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy => ?_⟩
  rcases lt_trichotomy x y with h|rfl|h
  · exact bound _ hx _ hy h
  · simp
  · rw [dist_comm,dist_comm x]
    exact bound _ hy _ hx h

lemma least_hull_of_exists (h : ∃ L, Majorizes r s B L) : LeastHull r s B := by
  have hlub (x : ℝ) (hx : x ∈ Icc r s) : IsGLB {z | ∃ L, Majorizes r s B L ∧ z = L x}
      (hull r s B x) := by
    obtain ⟨L,hL⟩ := h
    refine isGLB_csInf ⟨L x,L,hL,rfl⟩ ⟨B x,?_⟩
    rintro _ ⟨M,hM,rfl⟩
    exact hM.2 x hx
  refine ⟨⟨⟨convex_Icc _ _,?_⟩,?_⟩,fun L hL x hx => (hlub x hx).1 ⟨L,hL,rfl⟩⟩
  · intro x hx y hy a b ha hb hab
    apply (hlub _ (convex_Icc _ _ hx hy ha hb hab)).2
    rintro _ ⟨L,hL,rfl⟩
    exact (add_le_add (smul_le_smul_of_nonneg_left ((hlub x hx).1 ⟨L,hL,rfl⟩) ha)
      (smul_le_smul_of_nonneg_left ((hlub y hy).1 ⟨L,hL,rfl⟩) hb)).trans
      (hL.1.2 hx hy ha hb hab)
  · intro x hx
    apply (hlub x hx).2
    rintro _ ⟨L,hL,rfl⟩
    exact hL.2 x hx

end FrontSelection
