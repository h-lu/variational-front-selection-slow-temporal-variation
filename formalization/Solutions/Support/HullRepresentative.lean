module

public import Solutions.Support.Gaps

/-! # The monotone representative of the hull derivative, including endpoint limits -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {r s x y t : ℝ} {B : Scalar}

/-- The supremum of the forward secants. At the right endpoint use the last slope. -/
def hullD (r s : ℝ) (B : Scalar) (x : ℝ) :=
  if x < s then sSup (slope (hull r s B) x '' Ioc x s) else sInf (finalSlopes r s B)

namespace HullData

variable (H : HullData r s B)
include H

lemma hullD_lub (hx : x ∈ Ico r s) :
    IsLUB (slope (hull r s B) x '' Ioc x s) (hullD r s B x) := by
  rw [hullD,ite_eq_left hx.2]
  refine isLUB_csSup ⟨_,s,⟨hx.2,le_rfl⟩,rfl⟩ ⟨sSup (initialSlopes r s B),?_⟩
  rintro _ ⟨v,hv,rfl⟩
  exact (slopes_left H.concave ⟨hx.1.trans hv.1.le,hv.2⟩ le_rfl hx.1 hv.1).trans
    (H.upper v ⟨hx.1.trans_lt hv.1,hv.2⟩)

lemma hullD_right : hullD r s B s = sInf (finalSlopes r s B) := by
  have := H.lt
  simp [hullD]

lemma slope_upper (hx : r ≤ x) (hxy : x < y) (hy : y ≤ s) :
    slope (hull r s B) x y ≤ hullD r s B x :=
  (H.hullD_lub ⟨hx,hxy.trans_le hy⟩).1 ⟨y,⟨hxy,hy⟩,rfl⟩

lemma slope_lower (hx : r ≤ x) (hxy : x < y) (hy : y ≤ s) :
    hullD r s B y ≤ slope (hull r s B) x y := by
  rcases hy.eq_or_lt with rfl|h
  · rw [H.hullD_right]
    exact H.lower x ⟨hx,hxy⟩
  apply (H.hullD_lub ⟨hx.trans hxy.le,h⟩).2
  rintro _ ⟨v,hv,rfl⟩
  rw [slope_def_field,slope_def_field]
  exact H.concave.slope_anti_adjacent ⟨hx,hxy.le.trans hy⟩
    ⟨hx.trans (hxy.trans hv.1).le,hv.2⟩ hxy hv.1

lemma hullD_anti : AntitoneOn (hullD r s B) (Icc r s) := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl|h
  · exact le_rfl
  exact (H.slope_lower hx.1 h hy.2).trans (H.slope_upper hx.1 h hy.2)

lemma hullD_eq (hx : x ∈ Ioo r s) (hd : DifferentiableAt ℝ (hull r s B) x) :
    hullD r s B x = deriv (hull r s B) x := by
  have hl := H.hullD_lub (show x ∈ Ico r s from ⟨hx.1.le,hx.2⟩)
  apply le_antisymm
  · apply hl.2
    rintro _ ⟨v,hv,rfl⟩
    exact H.concave.slope_le_deriv (Ioo_subset_Icc_self hx) ⟨(hx.1.trans hv.1).le,hv.2⟩ hv.1 hd
  apply le_of_tendsto (hd.hasDerivAt.tendsto_slope.mono_left (nhdsGT_le_nhdsNE x))
  filter_upwards [Ioc_mem_nhdsGT hx.2] with v hv using hl.1 ⟨v,hv,rfl⟩

lemma hullD_ae : hullD r s B =ᵐ[volume.restrict (Icc r s)] deriv (hull r s B) := by
  filter_upwards [ae_Icc_open r s,H.ae_diff] with x hx hd using H.hullD_eq hx hd

lemma hullD_max (hx : x ∈ Icc r s) : hullD r s B x ≤ sSup (initialSlopes r s B) := by
  apply (H.hullD_anti (left_mem_Icc.mpr H.lt.le) hx hx.1).trans
  apply (H.hullD_lub (left_mem_Ico.mpr H.lt)).2
  rintro _ ⟨v,hv,rfl⟩
  exact H.upper v hv

lemma hullD_min (hx : x ∈ Icc r s) : sInf (finalSlopes r s B) ≤ hullD r s B x :=
  H.hullD_right.symm.trans_le (H.hullD_anti hx (right_mem_Icc.mpr H.lt.le) hx.2)

lemma hullD_lim_left :
    Tendsto (hullD r s B) (𝓝[>] r) (𝓝 (sSup (initialSlopes r s B))) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨_,⟨v,hv,rfl⟩,hav,_⟩ := H.lub.exists_between ha
    have hv' : a < slope (hull r s B) r v := by
      rw [slope_def_field,H.left]
      exact lt_of_lt_of_le hav (div_le_div_of_nonneg_right
        (sub_le_sub (H.above (Ioc_subset_Icc_self hv)) le_rfl) (sub_pos.mpr hv.1).le)
    have ht : Tendsto (fun t => slope (hull r s B) t v) (𝓝[Icc r s] r)
        (𝓝 (slope (hull r s B) r v)) := by
      simp only [slope_def_field]
      exact (tendsto_const_nhds.sub (H.cont r (left_mem_Icc.mpr H.lt.le))).div
        (tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)) (sub_ne_zero.mpr hv.1.ne')
    have h' := tendsto_const_nhds.eventually_lt
      (ht.mono_left (nhdsWithin_le_of_mem (mem_of_superset (Ioc_mem_nhdsGT H.lt)
        Ioc_subset_Icc_self))) hv'
    filter_upwards [Ioo_mem_nhdsGT hv.1,h'] with t ht ht'
      using ht'.trans_le (H.slope_upper ht.1.le ht.2 hv.2)
  intro a ha
  filter_upwards [Ioc_mem_nhdsGT H.lt] with t ht
    using (H.hullD_max (Ioc_subset_Icc_self ht)).trans_lt ha

lemma hullD_lim_right :
    Tendsto (hullD r s B) (𝓝[<] s) (𝓝 (sInf (finalSlopes r s B))) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [Ico_mem_nhdsLT H.lt] with t ht
      using ha.trans_le (H.hullD_min (Ico_subset_Icc_self ht))
  intro a ha
  obtain ⟨_,⟨v,hv,rfl⟩,_,hav⟩ := H.glb.exists_between ha
  have hv' : slope (hull r s B) v s < a := by
    rw [slope_def_field,H.right]
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right
      (sub_le_sub le_rfl (H.above (Ico_subset_Icc_self hv))) (sub_pos.mpr hv.2).le) hav
  have ht : Tendsto (fun t => slope (hull r s B) v t) (𝓝[Icc r s] s)
      (𝓝 (slope (hull r s B) v s)) := by
    simp only [slope_def_field]
    exact ((H.cont s (right_mem_Icc.mpr H.lt.le)).tendsto.sub tendsto_const_nhds).div
      ((tendsto_id.mono_left nhdsWithin_le_nhds).sub tendsto_const_nhds)
        (sub_ne_zero.mpr hv.2.ne')
  have h' := (ht.mono_left (nhdsWithin_le_of_mem (mem_of_superset (Ico_mem_nhdsLT H.lt)
    Ico_subset_Icc_self))).eventually_lt tendsto_const_nhds hv'
  filter_upwards [Ioo_mem_nhdsLT hv.2,h'] with t ht ht'
    using (H.slope_lower hv.1 ht.1 ht.2.le).trans_lt ht'

end HullData

end FrontSelection
