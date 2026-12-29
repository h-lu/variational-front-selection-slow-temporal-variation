module

public import Solutions.Support.HullEnds
public import Mathlib.Analysis.Calculus.Rademacher

/-! # Contacts and maximal affine intervals of the least concave majorant -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {r s x y u v : ℝ} {G B : Scalar}

lemma RaisedEndpoints.interior_lip (h : RaisedEndpoints r s B) :
    ∃ L, LipschitzOnWith L B (Ioo r s) := by
  obtain ⟨f,L,hf,he,_⟩ := h
  refine ⟨L,lipschitzOnWith_iff_dist_le_mul.mpr ?_⟩
  intro x hx y hy
  rw [he hx,he hy]
  exact hf.dist_le_mul _ (Ioo_subset_Icc_self hx) _ (Ioo_subset_Icc_self hy)

lemma ae_diff_open {L : ℝ≥0} (h : LipschitzOnWith L G (Ioo r s)) :
    ∀ᵐ v ∂volume.restrict (Ioo r s), DifferentiableAt ℝ G v := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo,h.ae_differentiableWithinAt measurableSet_Ioo]
    with v hv hd using hd.differentiableAt (Ioo_mem_nhds hv.1 hv.2)

lemma derivative_contact (h : ∀ v ∈ Icc r s, B v ≤ G v) (hx : x ∈ Ioo r s)
    (hb : DifferentiableAt ℝ B x) (hg : DifferentiableAt ℝ G x) (he : G x = B x) :
    deriv G x = deriv B x := by
  have hmin : IsLocalMin (G - B) x := by
    filter_upwards [Icc_mem_nhds hx.1 hx.2] with v hv
    simp only [Pi.sub_apply,he,sub_self]
    exact sub_nonneg.mpr (h _ hv)
  exact sub_eq_zero.mp ((deriv_sub hg hb).symm.trans hmin.deriv_eq_zero)

namespace HullData

variable (D : HullData r s B)
include D

lemma ae_contact (h : RaisedEndpoints r s B) :
    ∀ᵐ v ∂volume.restrict (Ioo r s), DifferentiableAt ℝ B v ∧
      DifferentiableAt ℝ (hull r s B) v ∧
      (hull r s B v = B v → deriv (hull r s B) v = deriv B v) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_diff_open h.interior_lip.choose_spec,
    ae_diff_open (D.lip.choose_spec.mono Ioo_subset_Icc_self)] with v hv hb hg
  exact ⟨hb,hg,derivative_contact D.least.1.2 hv hb hg⟩

lemma closed_contacts (h : RaisedEndpoints r s B) :
    IsClosed {x | x ∈ Icc r s ∧ hull r s B x = B x} := by
  obtain ⟨f,L,hf,he,hr,hs⟩ := h
  have eq : {x | x ∈ Icc r s ∧ hull r s B x = B x} =
      insert r (insert s {x | x ∈ Icc r s ∧ hull r s B x = f x}) := by
    ext x
    rcases eq_or_ne x r with rfl|hxr
    · simp [D.left,D.lt.le]
    rcases eq_or_ne x s with rfl|hxs
    · simp [D.right,D.lt.le]
    simp only [mem_ofPred_eq,mem_insert_iff,hxr,hxs,false_or]
    exact and_congr_right fun hx => by
      rw [he ⟨hx.1.lt_of_ne hxr.symm,hx.2.lt_of_ne hxs⟩]
  rw [eq]
  rw [insert_eq,insert_eq]
  exact isClosed_singleton.union (isClosed_singleton.union (isClosed_Icc.isClosed_eq D.cont hf.continuousOn))

lemma gap (h : RaisedEndpoints r s B) (hx : x ∈ Ioo r s)
    (hlt : B x < hull r s B x) :
    ∃ u ∈ Ico r x, ∃ v ∈ Ioc x s, hull r s B u = B u ∧ hull r s B v = B v ∧
      ∀ y ∈ Ioo u v, B y < hull r s B y := by
  obtain ⟨u,hu⟩ := (isCompact_Icc.inter_right (D.closed_contacts h)).exists_isGreatest
    (show (Icc r x ∩ _).Nonempty from ⟨r,left_mem_Icc.mpr hx.1.le,left_mem_Icc.mpr D.lt.le,
      D.left⟩)
  obtain ⟨v,hv⟩ := (isCompact_Icc.inter_right (D.closed_contacts h)).exists_isLeast
    (show (Icc x s ∩ _).Nonempty from ⟨s,right_mem_Icc.mpr hx.2.le,right_mem_Icc.mpr D.lt.le,
      D.right⟩)
  have hux : u < x := hu.1.1.2.lt_of_ne (by rintro rfl; exact hlt.ne' hu.1.2.2)
  have hxv : x < v := hv.1.1.1.lt_of_ne (by rintro rfl; exact hlt.ne' hv.1.2.2)
  refine ⟨u,⟨hu.1.1.1,hux⟩,v,⟨hxv,hv.1.1.2⟩,hu.1.2.2,hv.1.2.2,?_⟩
  intro y hy
  have hy' := Icc_subset_Icc hu.1.1.1 hv.1.1.2 (Ioo_subset_Icc_self hy)
  apply (D.above hy').lt_of_ne
  intro e
  rcases le_total y x with h|h
  · exact hy.1.not_ge (hu.2 ⟨⟨hy'.1,h⟩,hy',e.symm⟩)
  exact hy.2.not_ge (hv.2 ⟨⟨h,hy'.2⟩,hy',e.symm⟩)

/-- Lift the chord just enough to majorize B. A positive lift would create
an interior contact point, which is impossible inside a gap. -/
lemma affine_of_gap (h : RaisedEndpoints r s B) (hu : r ≤ u) (huv : u < v) (hv : v ≤ s)
    (hgap : ∀ y ∈ Ioo u v, B y < hull r s B y) :
    EqOn (hull r s B) (lineAt u (hull r s B u) (slope (hull r s B) u v)) (Icc u v) := by
  obtain ⟨f,L,hf,he,hr,hs⟩ := h
  let G := hull r s B
  let k := slope G u v
  let l := lineAt u (G u) k
  have hi : Icc u v ⊆ Icc r s := Icc_subset_Icc hu hv
  have hfb (z : ℝ) (hz : z ∈ Icc u v) : f z ≤ B z := by
    rcases (hi hz).1.eq_or_lt with h|h
    · rwa [← h]
    rcases (hi hz).2.eq_or_lt with h'|h'
    · rwa [h']
    exact (he ⟨h,h'⟩).ge
  have hout (z : ℝ) (hz : z ∈ Icc r s) (ho : z ≤ u ∨ v ≤ z) : B z ≤ l z :=
    (D.above hz).trans (chord_above_outside D.concave hu huv hv hz ho)
  have hcl : Continuous l := continuous_iff_continuousAt.mpr
    fun z => (line_deriv u (G u) k z).continuousAt
  obtain ⟨z,hz,hzmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr huv.le)
    ((hf.continuousOn.mono hi).sub hcl.continuousOn)
  let E := max (f z - l z) 0
  have hE : 0 ≤ E := le_max_right _ _
  have hmaj : Majorizes r s B (lineAt u (G u + E) k) := by
    refine ⟨line_concave _ _ _ _ _,?_⟩
    intro w hw
    have h₁ : B w ≤ l w + E := by
      by_cases hw' : w ∈ Ioo u v
      · have hm : f w - l w ≤ f z - l z := hzmax (Ioo_subset_Icc_self hw')
        rw [he (Ioo_subset_Ioo hu hv hw')]
        exact sub_le_iff_le_add'.mp (hm.trans (le_max_left _ _))
      have ho : w ≤ u ∨ v ≤ w := by simpa only [mem_Ioo,not_and_or,not_lt] using hw'
      exact (hout w hw ho).trans (le_add_of_nonneg_right hE)
    unfold l lineAt at *
    linarith only [h₁]
  have hzle : f z - l z ≤ 0 := by
    by_contra! hp
    have hz' : z ∈ Ioo u v := by
      by_contra h
      have ho : z ≤ u ∨ v ≤ z := by simpa only [mem_Ioo,not_and_or,not_lt] using h
      exact (sub_pos.mp hp).not_ge ((hfb z hz).trans (hout z (hi hz) ho))
    have hw := D.least.2 _ hmaj z (hi hz)
    have heq : E = f z - l z := max_eq_left hp.le
    have hw' : G z < G z := by
      have hg : f z < G z := (hfb z hz).trans_lt (hgap z hz')
      change G z ≤ lineAt u (G u + E) k z at hw
      unfold l lineAt at heq
      unfold lineAt at hw
      linarith only [heq,hw,hg]
    exact lt_irrefl _ hw'
  have hz0 : E = 0 := max_eq_right hzle
  rw [hz0,add_zero] at hmaj
  exact fun y hy => le_antisymm (D.least.2 _ hmaj y (hi hy))
    (chord_below D.concave hu hv hy)

lemma chords (h : RaisedEndpoints r s B) (hx : x ∈ Ioo r s)
    (hlt : B x < hull r s B x) :
    ∃ u ∈ Ico r x, ∃ v ∈ Ioc x s, hull r s B u = B u ∧ hull r s B v = B v ∧
      ∀ y ∈ Ioo u v, B y < hull r s B y ∧
        hull r s B y = B u + (B v-B u)*(y-u)/(v-u) := by
  obtain ⟨u,hu,v,hv,he₁,he₂,hg⟩ := D.gap h hx hlt
  have ha := D.affine_of_gap h hu.1 (hu.2.trans hv.1) hv.2 hg
  refine ⟨u,hu,v,hv,he₁,he₂,fun y hy => ⟨hg _ hy,?_⟩⟩
  rw [ha (Ioo_subset_Icc_self hy),lineAt,slope_def_field,he₁,he₂,div_mul_eq_mul_div]

end HullData

end FrontSelection
