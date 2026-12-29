module

public import Solutions.Support.Gaps
public import Solutions.Support.CutBudget
public import Solutions.Support.FinitePath

/-! # Affine gap displacement and the first payment -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {r s u v S x h l k : ℝ} {a c : Scalar} {H : Cost}

lemma ii_subinterval {f : Scalar} (hf : IntervalIntegrable f volume r s) (hrs : r ≤ s)
    (hu : u ∈ Icc r s) (hv : v ∈ Icc r s) : IntervalIntegrable f volume u v := by
  exact hf.mono_set (by rw [uIcc_of_le hrs]; exact uIcc_subset_Icc hu hv)

lemma integral_congr_inside {f g : Scalar} (hrs : r ≤ s) (he : EqOn f g (Ioo r s)) :
    (∫ x in r..s, f x) = ∫ x in r..s, g x :=
  integral_congr_closed hrs ((ae_Icc_open r s).mono fun _ hx => he hx)

lemma GrowthWindow.paid_contact (A : GrowthWindow S a) (hr : 0 ≤ r) (hrs : r < s)
    (hs : s ≤ S) (hh : 0 ≤ h) :
    ∀ᵐ x ∂volume.restrict (Icc r s), hull r s (paidGrowth a r h) x = paidGrowth a r h x →
      paidSlope a r s h x = a x := by
  have hd := (A.paid_data hr hrs hs hh).ae_contact (A.paid_raised hr hrs.le hs hh)
  rw [restrict_Ioo_eq_restrict_Icc] at hd
  filter_upwards [hd,ae_Icc_open r s] with x hd' hx
  intro he
  apply (hd'.2.2 he).trans
  refine HasDerivAt.deriv ?_
  apply (((primitive_deriv_interior A.cont (Ioo_subset_Ioo hr hs hx)).sub_const
    (primitive a r)).sub_const h).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx.1] with y hy using paid_value a h hy

lemma GrowthWindow.first_gap (A : GrowthWindow S a) (hr : 0 ≤ r) (hrs : r < s) (hs : s ≤ S)
    (hh : 0 < h) :
    ∃ i : Gap r s (paidGrowth a r h), i.left = r := by
  let B := paidGrowth a r h
  have D := A.paid_data hr hrs hs hh.le
  have hc : ContinuousWithinAt (fun t => primitive a t - primitive a r - h)
      (Icc r s) r := ((((primitive_continuous A.cont).mono
      (Icc_subset_Icc hr hs)) r (left_mem_Icc.mpr hrs.le)).sub
        continuousWithinAt_const).sub continuousWithinAt_const
  have hev := hc.tendsto.eventually_lt (D.cont r (left_mem_Icc.mpr hrs.le)).tendsto
    (by rw [D.left,paid_zero]; simpa)
  have he : ∀ᶠ t in 𝓝[>] r,
      primitive a t - primitive a r - h < hull r s B t := by
    exact hev.filter_mono (nhdsWithin_le_of_mem (mem_of_superset (Ioc_mem_nhdsGT hrs)
      Ioc_subset_Icc_self))
  obtain ⟨δ,hδ,hsub⟩ := (nhdsGT_basis_of_exists_gt ⟨s,hrs⟩).mem_iff.mp he
  obtain ⟨t,ht,ht'⟩ := exists_between (lt_min hrs hδ)
  have ht'' := lt_min_iff.mp ht'
  have htB : B t < hull r s B t := by
    rw [show B t = _ from paid_value a h ht]
    exact hsub ⟨ht,ht''.2⟩
  obtain ⟨i,hi⟩ := D.gap_at (A.paid_raised hr hrs.le hs hh.le) ⟨ht,ht''.1⟩ htB
  refine ⟨i,i.lo.eq_of_not_lt ?_ |>.symm⟩
  intro hri
  have e := hsub (show i.left ∈ Ioo r δ from ⟨hri,hi.1.trans ht''.2⟩)
  exact (show primitive a i.left - primitive a r - h < hull r s B i.left from e).ne
    ((paid_value a h hri).symm.trans i.first.symm)

namespace Gap

variable (i : Gap r s (paidGrowth a r h))

def price := if i.left = r then h else 0

def exponent := Real.sqrt (slope (hull r s (paidGrowth a r h)) i.left i.right)

lemma height_sub :
    paidGrowth a r h i.right - paidGrowth a r h i.left =
      primitive a i.right - primitive a i.left - i.price := by
  rw [paid_value a h (i.lo.trans_lt i.lt)]
  unfold price
  rcases i.lo.eq_or_lt with e|e
  · rw [← e,paid_zero,ite_eq_left rfl,sub_zero]
  rw [paid_value a h e,ite_eq_right e.ne']
  ring

lemma chord (A : GrowthWindow S a) (hr : 0 ≤ r) (hs : s ≤ S)
    (hh : h ∈ Icc 0 (primitive a s - primitive a r)) :
    Chord a i.left i.right i.price i.exponent := by
  have hrs := i.lo.trans_lt (i.lt.trans_le i.hi)
  have D := A.paid_data hr hrs hs hh.1
  let G := hull r s (paidGrowth a r h)
  have hnon : 0 ≤ slope G i.left i.right := by
    have hl := A.paid_last hr hrs hs hh
    exact (hl.trans (D.lower i.left ⟨i.lo,i.lt.trans_le i.hi⟩)).trans
      (slopes_right D.concave i.left_mem i.lt i.hi le_rfl)
  have he : i.exponent^2 = slope G i.left i.right := Real.sq_sqrt hnon
  have heq : i.exponent^2*(i.right-i.left) =
      primitive a i.right - primitive a i.left - i.price := by
    rw [he,← (slope_eq_iff i.lt).mp (rfl : slope G i.left i.right = _)]
    unfold G
    rw [i.first,i.last,i.height_sub]
  refine ⟨i.lt,Real.sqrt_nonneg _,heq ▸ mul_nonneg (sq_nonneg _) (sub_pos.mpr i.lt).le,heq,?_⟩
  intro t ht
  have hu : primitive a t - primitive a i.left - i.price =
      paidGrowth a r h t - paidGrowth a r h i.left := by
    rw [paid_value a h (i.lo.trans_lt ht.1)]
    unfold price
    rcases i.lo.eq_or_lt with e|e
    · rw [← e,paid_zero,ite_eq_left rfl,sub_zero]
    rw [paid_value a h e,ite_eq_right e.ne']
    ring
  rw [hu,he]
  have hg := i.gap t ht
  rw [i.affine D (A.paid_raised hr hrs.le hs hh.1) (Ioo_subset_Icc_self ht),lineAt] at hg
  unfold G
  linarith only [hg,i.first]

lemma integral (A : GrowthWindow S a) (hr : 0 ≤ r) (hs : s ≤ S) (hh : 0 ≤ h) :
    (∫ v in i.left..i.right, 2 * Real.sqrt (paidSlope a r s h v)) =
      2*i.exponent*(i.right-i.left) := by
  have hrs := i.lo.trans_lt (i.lt.trans_le i.hi)
  have hg (v : ℝ) (hv : v ∈ Ioo i.left i.right) :
      2 * Real.sqrt (paidSlope a r s h v) = 2*i.exponent := by
    rw [paidSlope,i.deriv_eq (A.paid_data hr hrs hs hh)
      (A.paid_raised hr hrs.le hs hh) hv]
    rfl
  rw [integral_congr_inside (g := fun _ => 2*i.exponent) i.lt.le (fun v => hg v),
    intervalIntegral.integral_const,smul_eq_mul,mul_comm]

lemma exponent_at_left (A : GrowthWindow S a) (hr : 0 ≤ r) (hs : s ≤ S)
    (hh : 0 ≤ h) (he : i.left = r) :
    i.exponent = Real.sqrt (cap a r s h) := by
  have hrs := i.lo.trans_lt (i.lt.trans_le i.hi)
  have D := A.paid_data hr hrs hs hh
  let G := hull r s (paidGrowth a r h)
  let q := slope G i.left i.right
  have heq := i.affine D (A.paid_raised hr hrs.le hs hh)
  have hd : HasDerivWithinAt G q (Ioi i.left) i.left := by
    apply (line_deriv i.left (G i.left) q i.left).hasDerivWithinAt.congr_of_eventuallyEq
      _ (heq (left_mem_Icc.mpr i.lt.le))
    filter_upwards [Ioc_mem_nhdsGT i.lt] with v hv using heq (Ioc_subset_Icc_self hv)
  have hd' : HasDerivWithinAt G q (Ioi r) r := by rwa [he] at hd
  have hq : q = cap a r s h := (hd'.derivWithin (uniqueDiffWithinAt_Ioi r)).symm.trans
    ((D.right_deriv.derivWithin (uniqueDiffWithinAt_Ioi r)).trans (cap_eq _ _ _ _))
  exact congrArg Real.sqrt hq

end Gap

end FrontSelection
