module

public import Solutions.Support.EffectiveLower
public import Solutions.Support.HullRepresentative

/-! # Straight segments and the zero-price majorant -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {a : Scalar} {r s x S k h : ℝ}

lemma Chord.affine (C : Chord a r s h k) (A : GrowthWindow S a)
    (hr : 0 ≤ r) (hs : s ≤ S) (hh : 0 ≤ h) :
    EqOn (hull r s (paidGrowth a r h)) (lineAt r 0 (k^2)) (Icc r s) := by
  have D := A.paid_data hr C.1 hs hh
  have hm : Majorizes r s (paidGrowth a r h) (lineAt r 0 (k^2)) := by
    refine ⟨line_concave _ _ _ _ _,?_⟩
    intro t ht
    rcases ht.1.eq_or_lt with e|e
    · simp [← e,lineAt]
    rw [paid_value a h e,lineAt,zero_add]
    exact C.prefix_bound hh ht
  intro x hx
  apply le_antisymm (D.least.2 _ hm x hx)
  have he : slope (hull r s (paidGrowth a r h)) r s = k^2 := by
    rw [slope_eq_iff C.1,D.left,D.right,paid_zero,paid_value a h C.1,sub_zero,C.budget]
  have hl := chord_below D.concave le_rfl le_rfl hx
  rwa [he,D.left,paid_zero] at hl

lemma Chord.slope_eq (C : Chord a r s h k) (A : GrowthWindow S a)
    (hr : 0 ≤ r) (hs : s ≤ S) (hh : 0 ≤ h) :
    ∀ᵐ t ∂volume.restrict (Icc r s), paidSlope a r s h t = k^2 := by
  filter_upwards [ae_Icc_open r s] with t ht
  apply HasDerivAt.deriv
  apply (line_deriv r 0 (k^2) t).congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with x hx using C.affine A hr hs hh hx

lemma Chord.effective_eq (C : Chord a r s h k) (A : GrowthWindow S a)
    (hr : 0 ≤ r) (hs : s ≤ S) (hh : 0 ≤ h) :
    effective a r s h = 2*k*(s-r) := by
  have he : (fun x => Real.sqrt (paidSlope a r s h x)) =ᵐ[volume.restrict (Icc r s)]
      fun _ => k := by
    filter_upwards [C.slope_eq A hr hs hh] with v hv
    rw [hv,Real.sqrt_sq C.2.1]
  rw [effective,integral_congr_closed C.1.le he,intervalIntegral.integral_const,smul_eq_mul]
  ring

namespace GrowthWindow

variable (A : GrowthWindow S a)
include A

lemma slope_free (hr : 0 ≤ r) (hrs : r < s) (hs : s ≤ S) :
    paidSlope a r s 0 =ᵐ[volume.restrict (Icc r s)] hullSlope a r s := by
  have ho := A.ordinary_data hr hrs hs
  filter_upwards [A.ae_cap hr hrs hs le_rfl,ae_Icc_open r s,ho.ae_diff] with x hx hxi hxd
  rw [hx]
  apply min_eq_left
  have h : cap a r s 0 = sSup (initialSlopes r s (primitive a)) := by
    simp [cap,initialSlopes]
  rw [h]
  exact ho.fst_bound hxi hxd

lemma effective_free (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s ≤ S) :
    effective a r s 0 = 2 * ∫ x in r..s, Real.sqrt (hullSlope a r s x) := by
  rcases hrs.eq_or_lt with rfl|h
  · simp
  unfold effective
  congr 1
  apply integral_congr_closed hrs
  filter_upwards [A.slope_free hr h hs] with x hx using congrArg Real.sqrt hx

lemma free_last (hr : 0 ≤ r) (hrs : r < s) (hs : s ≤ S) {d : ℝ}
    (hd : ∀ v ∈ Ico r s, d*(s-v) ≤ primitive a s - primitive a v) :
    d ≤ sInf (finalSlopes r s (primitive a)) := by
  apply (A.ordinary_data hr hrs hs).glb.2
  rintro _ ⟨v,hv,rfl⟩
  exact (le_div_iff₀ (sub_pos.mpr hv.2)).mpr (hd v hv)

lemma free_lower (hr : 0 ≤ r) (hrs : r < s) (hs : s ≤ S) {k : ℝ}
    (hd : ∀ v ∈ Ico r s, k^2*(s-v) ≤ primitive a s - primitive a v) :
    2*k*(s-r) ≤ effective a r s 0 := by
  have hh := A.mono ⟨hr,hrs.le.trans hs⟩ ⟨hr.trans hrs.le,hs⟩ hrs.le
  have hle : (fun _ => k) ≤ᵐ[volume.restrict (Icc r s)]
      (fun v => Real.sqrt (paidSlope a r s 0 v)) := by
    have D := A.ordinary_data hr hrs hs
    filter_upwards [A.slope_free hr hrs hs,D.hullD_ae,ae_restrict_mem measurableSet_Icc]
      with x he he' hx
    rw [he,hullSlope,← he']
    exact Real.le_sqrt_of_sq_le ((A.free_last hr hrs hs hd).trans (D.hullD_min hx))
  have hi := intervalIntegral.integral_mono_ae_restrict hrs.le intervalIntegrable_const
    (A.sqrt_int hr hrs hs ⟨le_rfl,sub_nonneg.mpr hh⟩) hle
  rw [intervalIntegral.integral_const,smul_eq_mul] at hi
  unfold effective
  linarith only [hi]

end GrowthWindow

end FrontSelection
