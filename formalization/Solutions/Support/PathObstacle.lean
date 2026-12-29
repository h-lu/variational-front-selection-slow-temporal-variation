module

public import Solutions.Support.PathLaw
public import Solutions.Support.HullDual

/-! # Shifted paths and their contact slopes -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {S s r η d x l h : ℝ} {H : Cost} {a c B : Scalar}

lemma path_lip (hg : Geometry S a c) (hH : Regular H) :
    ∃ L, LipschitzOnWith L (path a c H) (Icc 0 S) :=
  (path_law hg hH).2.2.1

lemma shifted_lip (hg : Geometry S a c) (hH : Regular H) (η : ℝ) :
    ∃ L, LipschitzOnWith L (shifted (path a c H) η) (Icc 0 S) := by
  obtain ⟨L,hL⟩ := path_lip hg hH
  have hc : ContDiffOn ℝ 1 (fun t : ℝ => η*(1+t)) (Icc 0 S) := by fun_prop
  obtain ⟨M,hM⟩ := hc.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  exact ⟨L+M,hL.add hM⟩

lemma path_deriv_lower (hg : Geometry S a c) (hH : Regular H) (hx : x ∈ Ioo 0 S)
    (hd : DifferentiableAt ℝ (path a c H) x) :
    2 * Real.sqrt (a x) ≤ deriv (path a c H) x := by
  obtain ⟨d,h⟩ := hH
  rw [derivative_right_eq hd (velocity_sides hg h hx).rightDeriv]
  exact (hg.2.2.2 _ (Ioo_subset_Icc_self hx)).2.1.trans (velocity_wave hg h (Ioo_subset_Ioc_self hx))

/-- At the left endpoint the launch can have paid for an initial displacement.
The remaining obstacle coincides with the shifted path. -/
structure PathObstacle (S : ℝ) (a c : Scalar) (H : Cost) (r s η l h : ℝ) (B : Scalar) : Prop where
  geo : Geometry S a c
  reg : Regular H
  hr : 0 ≤ r
  lt : r < s
  hs : s ≤ S
  shift : 0 ≤ η
  launch : Launch H r l h
  left : B r = shifted (path a c H) η r + l
  rest : EqOn B (shifted (path a c H) η) (Ioc r s)
  limit : path a c H r + l ≤ path a c H s

namespace PathObstacle

variable (P : PathObstacle S a c H r s η l h B)
include P

lemma floor : PriceFloor H := P.reg.floor

lemma raised : RaisedEndpoints r s B := by
  obtain ⟨L,hL⟩ := shifted_lip P.geo P.reg η
  refine ⟨_,L,hL.mono (Icc_subset_Icc P.hr P.hs),P.rest.mono Ioo_subset_Ioc_self,?_,
    (P.rest (right_mem_Ioc.mpr P.lt)).ge⟩
  rw [P.left]
  exact le_add_of_nonneg_right (launch_floor P.launch P.floor).1

lemma data : HullData r s B := P.raised.data P.lt

lemma last : η ≤ sInf (finalSlopes r s B) := by
  apply P.data.glb.2
  rintro _ ⟨v,hv,rfl⟩
  apply (le_div_iff₀ (sub_pos.mpr hv.2)).mpr
  rw [P.rest (right_mem_Ioc.mpr P.lt)]
  rcases hv.1.eq_or_lt with e|e
  · rw [← e,P.left]
    unfold shifted
    linarith only [P.limit]
  rw [P.rest ⟨e,hv.2.le⟩]
  have hlt := path_mono P.geo P.floor (show v ∈ Icc 0 S from ⟨P.hr.trans e.le,hv.2.le.trans P.hs⟩)
    ⟨P.hr.trans P.lt.le,P.hs⟩ hv.2
  unfold shifted
  linarith only [hlt]

lemma weight : Weight r s (halfSlope r s B) := P.data.half_weight (P.shift.trans P.last)

lemma contact : ∀ᵐ x ∂volume.restrict (Icc r s), hull r s B x = B x →
    2 * Real.sqrt (a x) + η ≤ deriv (hull r s B) x := by
  have hD := P.data.ae_contact P.raised
  rw [restrict_Ioo_eq_restrict_Icc] at hD
  obtain ⟨L,hL⟩ := path_lip P.geo P.reg
  have hac := ac_lip (hL.mono (Icc_subset_Icc P.hr P.hs)) P.lt.le
  filter_upwards [ae_Icc_open r s,hD,ae_diff_ac hac P.lt.le] with t ht hd hd'
  intro he
  have hd'' : HasDerivAt B (deriv (path a c H) t + η) t := by
    have hη := ((hasDerivAt_id' t).const_add (1:ℝ)).const_mul η
    rw [mul_one] at hη
    apply (hd'.hasDerivAt.add hη).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with _ hv using P.rest (Ioo_subset_Ioc_self hv)
  rw [hd.2.2 he,hd''.deriv]
  exact add_le_add (path_deriv_lower P.geo P.reg (Ioo_subset_Ioo P.hr P.hs ht) hd') le_rfl

end PathObstacle

end FrontSelection
