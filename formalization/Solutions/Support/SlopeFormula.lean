module

public import Solutions.Support.PaidSlope

/-! # Clipping of the derivative at the initial slope -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {a : Scalar} {S r s x h k : ℝ}

lemma slopes_agree {B G : Scalar} {c : ℝ}
    (h : ∀ t ∈ Icc r s, G t ≤ B t + c) (hx : x ∈ Ioo r s)
    (hB : DifferentiableAt ℝ B x) (hG : DifferentiableAt ℝ G x) (he : G x = B x + c) :
    deriv B x = deriv G x := by
  have hd := hB.hasDerivAt.add_const c
  exact hd.deriv.symm.trans (derivative_contact h hx hG hd.differentiableAt he.symm)

lemma line_tangent {F : Scalar} {u v : ℝ} (hg : ConcaveOn ℝ (Icc r s) F)
    (hu : r ≤ u) (hv : v ≤ s) (hx : x ∈ Ioo u v)
    (hd : DifferentiableAt ℝ F x)
    (he : F x = lineAt u (F u) (slope F u v) x) :
    deriv F x = slope F u v := by
  have hu' : u ∈ Icc r s := ⟨hu,(hx.1.trans hx.2).le.trans hv⟩
  have hv' : v ∈ Icc r s := ⟨hu.trans (hx.1.trans hx.2).le,hv⟩
  have hx' := Icc_subset_Icc hu hv (Ioo_subset_Icc_self hx)
  unfold lineAt at he
  apply le_antisymm
  · apply (hg.deriv_le_slope hu' hx' hx.1 hd).trans
    rw [slope_le_iff hx.1]
    linarith only [he]
  · refine le_trans ?_ (hg.slope_le_deriv hx' hv' hx.2 hd)
    have h : F v - F u = slope F u v * (v-u) := (slope_eq_iff (hx.1.trans hx.2)).mp rfl
    rw [le_slope_iff hx.2]
    linarith only [h,he]

namespace GrowthWindow

variable (A : GrowthWindow S a)
include A

lemma paid_offset (hr : 0 ≤ r) (hrs : r < s) (hs : s ≤ S) (hh : 0 ≤ h)
    (t : ℝ) (ht : t ∈ Icc r s) :
    hull r s (primitive a) t ≤ hull r s (paidGrowth a r h) t + (primitive a r + h) := by
  have D := A.paid_data hr hrs hs hh
  refine (A.ordinary_data hr hrs hs).least.2 _ ⟨D.concave.add_const _,?_⟩ _ ht
  intro v hv
  change primitive a v ≤ hull r s (paidGrowth a r h) v + (primitive a r + h)
  linarith only [paid_upper a h hh r v,D.above hv]

lemma cap_deriv (hr : 0 ≤ r) (hrs : r < s) (hs : s ≤ S) (hh : 0 ≤ h)
    (hx : x ∈ Ioo r s)
    (hG : DifferentiableAt ℝ (hull r s (primitive a)) x)
    (hP : DifferentiableAt ℝ (hull r s (paidGrowth a r h)) x) :
    paidSlope a r s h x = min (hullSlope a r s x) (cap a r s h) := by
  let G := hull r s (primitive a)
  let P := hull r s (paidGrowth a r h)
  let c := primitive a r + h
  have D := A.paid_data hr hrs hs hh
  have O := A.ordinary_data hr hrs hs
  have hoff : ∀ t ∈ Icc r s, G t ≤ P t + c := A.paid_offset hr hrs hs hh
  have hcon (t : ℝ) (ht : t ∈ Ioc r s) (he : P t = paidGrowth a r h t) :
      G t = P t + c := by
    apply le_antisymm (hoff t (Ioc_subset_Icc_self ht))
    rw [he,paid_value a h ht.1]
    unfold c
    exact le_trans (by ring_nf; exact le_rfl) (O.above (Ioc_subset_Icc_self ht))
  have hsolve (he : G x = P x + c) :
      deriv P x = min (deriv G x) (cap a r s h) := by
    rw [← slopes_agree hoff hx hP hG he]
    exact (min_eq_left ((D.fst_bound hx hP).trans_eq (cap_eq _ _ _ _))).symm
  rcases (D.above (Ioo_subset_Icc_self hx)).eq_or_lt with he|he
  · exact hsolve (hcon x ⟨hx.1,hx.2.le⟩ he.symm)
  obtain ⟨u,hu,v,hv,h₁,h₂,hgap⟩ := D.gap (A.paid_raised hr hrs.le hs hh) hx he
  have hl : P x = lineAt u (P u) (slope P u v) x :=
    D.affine_of_gap (A.paid_raised hr hrs.le hs hh) hu.1 (hu.2.trans hv.1) hv.2 hgap
      ⟨hu.2.le,hv.1.le⟩
  have hev := hcon v ⟨hx.1.trans hv.1,hv.2⟩ h₂
  rcases hu.1.eq_or_lt with e|hru
  · subst u
    have hlin : deriv P x = slope P r v :=
      line_tangent D.concave le_rfl hv.2 ⟨hu.2,hv.1⟩ hP hl
    have ht : deriv P x = cap a r s h := by
      have hline := D.affine_of_gap (A.paid_raised hr hrs.le hs hh) le_rfl
        (hu.2.trans hv.1) hv.2 hgap
      have hd : HasDerivWithinAt P (slope P r v) (Ioi r) r := by
        refine (line_deriv r (P r) (slope P r v) r).hasDerivWithinAt.congr_of_eventuallyEq
          ?_ (hline (left_mem_Icc.mpr (hu.2.trans hv.1).le))
        filter_upwards [Ioc_mem_nhdsGT (hu.2.trans hv.1)] with z hz
          using hline (Ioc_subset_Icc_self hz)
      exact hlin.trans (((hd.derivWithin (uniqueDiffWithinAt_Ioi r)).symm.trans
        (D.right_deriv.derivWithin (uniqueDiffWithinAt_Ioi r))).trans (cap_eq _ _ _ _))
    have hle : deriv P x ≤ deriv G x := by
      refine le_trans ?_ (O.concave.slope_le_deriv (Ioo_subset_Icc_self hx)
        ⟨(hx.1.trans hv.1).le,hv.2⟩ hv.1 hG)
      change deriv P x ≤ slope G x v
      have hh' : P v - P r = slope P r v*(v-r) := (slope_eq_iff (hx.1.trans hv.1)).mp rfl
      rw [hlin,le_slope_iff hv.1]
      unfold lineAt at hl
      linarith only [hoff x (Ioo_subset_Icc_self hx),hev,hh',hl]
    exact ht.trans (min_eq_right (ht ▸ hle : cap a r s h ≤ deriv G x)).symm
  have heu := hcon u ⟨hru,hu.2.le.trans hx.2.le⟩ h₁
  apply hsolve
  apply le_antisymm (hoff x (Ioo_subset_Icc_self hx))
  have hl' : lineAt u (G u) (slope G u v) x ≤ G x :=
    chord_below O.concave hu.1 hv.2 ⟨hu.2.le,hv.1.le⟩
  rw [lineAt,slope_def_field,heu,hev,add_sub_add_right_eq_sub] at hl'
  rw [hl,lineAt,slope_def_field]
  linarith only [hl']

lemma ae_cap (hr : 0 ≤ r) (hrs : r < s) (hs : s ≤ S) (hh : 0 ≤ h) :
    ∀ᵐ x ∂volume.restrict (Icc r s), paidSlope a r s h x =
      min (hullSlope a r s x) (cap a r s h) := by
  filter_upwards [ae_Icc_open r s,(A.ordinary_data hr hrs hs).ae_diff,
    (A.paid_data hr hrs hs hh).ae_diff] with x hx hG hP using A.cap_deriv hr hrs hs hh hx hG hP

end GrowthWindow

lemma integral_congr_closed {f g : Scalar} (hrs : r ≤ s)
    (he : f =ᵐ[volume.restrict (Icc r s)] g) :
    (∫ v in r..s, f v) = ∫ v in r..s, g v := by
  apply intervalIntegral.integral_congr_ae_restrict
  rwa [uIoc_of_le hrs,restrict_Ioc_eq_restrict_Icc]

lemma integral_strict_of_ne {f g : Scalar} (hrs : r ≤ s)
    (hf : IntervalIntegrable f volume r s) (hg : IntervalIntegrable g volume r s)
    (hle : f ≤ᵐ[volume.restrict (Icc r s)] g)
    (hne : ¬f =ᵐ[volume.restrict (Icc r s)] g) :
    (∫ v in r..s, f v) < ∫ v in r..s, g v := by
  apply intervalIntegral.integral_lt_integral_of_ae_le_of_measure_setOfPred_lt_ne_zero hrs hf hg
  · rwa [restrict_Ioc_eq_restrict_Icc]
  rw [restrict_Ioc_eq_restrict_Icc]
  intro hz
  have h : ∀ᵐ x ∂volume.restrict (Icc r s), g x ≤ f x := ae_iff.mpr (by simpa using hz)
  exact hne (hle.antisymm h)

namespace GrowthWindow

variable (A : GrowthWindow S a)
include A

lemma paid_anti (hr : 0 ≤ r) (hrs : r < s) (hs : s ≤ S)
    (hh : 0 ≤ h) (hk : h ≤ k) :
    paidSlope a r s k ≤ᵐ[volume.restrict (Icc r s)] paidSlope a r s h := by
  filter_upwards [A.ae_cap hr hrs hs hh,A.ae_cap hr hrs hs (hh.trans hk)] with x hh' hk'
  rw [hk',hh']
  exact min_le_min le_rfl (A.cap_anti hr hrs hs hh hk)

lemma effective_strict (hr : 0 ≤ r) (hrs : r < s) (hs : s ≤ S) :
    StrictAntiOn (effective a r s) (Icc 0 (primitive a s - primitive a r)) := by
  intro h hh k hk hhk
  unfold effective
  apply mul_lt_mul_of_pos_left _ (by norm_num)
  apply integral_strict_of_ne hrs.le (A.sqrt_int hr hrs hs hk) (A.sqrt_int hr hrs hs hh)
  · filter_upwards [A.paid_anti hr hrs hs hh.1 hhk.le] with v hv using Real.sqrt_le_sqrt hv
  intro he
  have heq : paidSlope a r s k =ᵐ[volume.restrict (Icc r s)] paidSlope a r s h := by
    filter_upwards [he,A.paid_bounds hr hrs hs hh,A.paid_bounds hr hrs hs hk] with v he' hh' hk'
    exact (Real.sqrt_inj hk'.1 hh'.1).mp he'
  have hi := integral_congr_closed hrs.le heq
  rw [A.paid_mass hr hrs hs hh.1,A.paid_mass hr hrs hs hk.1] at hi
  linarith

lemma cap_facts (hr : 0 ≤ r) (hrs : r < s) (hs : s ≤ S)
    (hh : h ∈ Icc 0 (primitive a s - primitive a r)) :
    let B := paidGrowth a r h
    let w := hullSlope a r s
    let p := paidSlope a r s h
    LeastHull r s B ∧
    IsLUB ((fun v => (primitive a v - primitive a r - h) / (v-r)) '' Ioc r s) (cap a r s h) ∧
    IntervalIntegrable w volume r s ∧ IntervalIntegrable p volume r s ∧
    IntervalIntegrable (fun v => Real.sqrt (p v)) volume r s ∧
    (∀ᵐ v ∂volume.restrict (Icc r s),
      DifferentiableAt ℝ (hull r s (primitive a)) v ∧
      DifferentiableAt ℝ (hull r s B) v ∧ p v = min (w v) (cap a r s h) ∧
      0 ≤ p v ∧ p v ≤ sSup (a '' Icc r s)) ∧
    (∫ v in r..s, w v - p v) = h := by
  have O := A.ordinary_data hr hrs hs
  have D := A.paid_data hr hrs hs hh.1
  refine ⟨D.least,A.cap_lub hr hrs hs hh.1,O.ac.intervalIntegrable_deriv,
    A.paid_int hr hrs hs hh.1,A.sqrt_int hr hrs hs hh,?_,A.mass_difference hr hrs hs hh.1⟩
  filter_upwards [O.ae_diff,D.ae_diff,A.ae_cap hr hrs hs hh.1,A.paid_bounds hr hrs hs hh]
    with v ho hd he hb
  exact ⟨ho,hd,he,hb.1,hb.2.trans (A.cap_bound hr hrs hs hh.1
    (fun x hx => (A.max hr hrs.le hs).2 ⟨x,hx,rfl⟩))⟩

end GrowthWindow

end FrontSelection
