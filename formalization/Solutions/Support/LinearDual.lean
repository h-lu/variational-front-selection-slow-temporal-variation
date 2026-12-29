module

public import Solutions.Support.AffineCostHull
public import Solutions.Support.Branch
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue

/-! # Monotone weights for the linear case -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {a c q : Scalar} {r s u v x k S : ℝ}

def linearDensity (a q : Scalar) (x : ℝ) := q x + (1 / q x)*a x

lemma anti_int (h : AntitoneOn q (Icc r s)) (hrs : r ≤ s) : IntervalIntegrable q volume r s :=
  AntitoneOn.intervalIntegrable (by rwa [uIcc_of_le hrs])

lemma mono_int (h : MonotoneOn q (Icc r s)) (hrs : r ≤ s) : IntervalIntegrable q volume r s :=
  MonotoneOn.intervalIntegrable (by rwa [uIcc_of_le hrs])

lemma anti_inverse (h : AntitoneOn q (Icc r s)) (hp : ∀ x ∈ Icc r s, 0 < q x) :
    MonotoneOn (fun x => 1 / q x) (Icc r s) :=
  fun _ hx y hy hxy => one_div_le_one_div_of_le (hp y hy) (h hx hy hxy)

lemma linearDensity_int (h : AntitoneOn q (Icc r s)) (hp : ∀ x ∈ Icc r s, 0 < q x)
    (hrs : r ≤ s) (ha : ContinuousOn a (Icc r s)) :
    IntervalIntegrable (linearDensity a q) volume r s :=
  (anti_int h hrs).add ((mono_int (anti_inverse h hp) hrs).mul_continuousOn
    (by rwa [uIcc_of_le hrs]))

lemma Chord.dual (C : Chord a r s 0 k) (A : GrowthWindow S a) (hr : 0 ≤ r) (hs : s ≤ S)
    (h : AntitoneOn q (Icc r s)) (hp : ∀ x ∈ Icc r s, 0 < q x) :
    2*k*(s-r) ≤ ∫ x in r..s, linearDensity a q x := by
  have hi := window_integrable A.cont (show r ∈ Icc 0 S from ⟨hr,C.1.le.trans hs⟩)
    (show s ∈ Icc 0 S from ⟨hr.trans C.1.le,hs⟩)
  have hm := anti_inverse h hp
  have hx (t : ℝ) (ht : t ∈ Icc r s) : 0 < 1 / q t := one_div_pos.mpr (hp t ht)
  have hp' := hx r (left_mem_Icc.mpr C.1.le)
  obtain ⟨v,hv,he⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg_of_monotoneOn
    C.1.le hp'.le hm (hi.sub (intervalIntegrable_const (c := k^2)))
  have hnn : 0 ≤ ∫ t in v..s, a t - k^2 := by
    rw [intervalIntegral.integral_sub
      (ii_subinterval hi C.1.le hv (right_mem_Icc.mpr C.1.le)) intervalIntegrable_const,
      intervalIntegral.integral_const,smul_eq_mul,mul_comm,
      ← primitive_sub A.cont (Icc_subset_Icc hr hs hv) ⟨hr.trans C.1.le,hs⟩]
    exact sub_nonneg.mpr (C.suffix le_rfl hv)
  have hc : ContinuousOn a (Icc r s) := A.cont.mono (Icc_subset_Icc hr hs)
  have hwt := (mono_int hm C.1.le).mul_continuousOn
    (show ContinuousOn (fun x => a x - k^2) (uIcc r s) by
      rw [uIcc_of_le C.1.le]; exact hc.sub continuousOn_const)
  have hi' := intervalIntegral.integral_mono_on C.1.le
    ((intervalIntegrable_const (c := 2*k)).add hwt) (linearDensity_int h hp C.1.le hc)
    (fun t ht => by
      have hq := hp t ht
      unfold linearDensity
      field_simp
      nlinarith only [sq_nonneg (q t-k)])
  rw [intervalIntegral.integral_add intervalIntegrable_const hwt,
    intervalIntegral.integral_const,smul_eq_mul,he] at hi'
  linarith only [hi',mul_nonneg (hx s (right_mem_Icc.mpr C.1.le)).le hnn]

lemma ordinary_dual (hg : Geometry S a c) (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s ≤ S)
    (hc : ∀ x ∈ Icc r s, c x = 2 * Real.sqrt (a x)) (h : AntitoneOn q (Icc r s))
    (hp : ∀ x ∈ Icc r s, 0 < q x) :
    ordinary a c r s ≤ ∫ x in r..s, linearDensity a q x := by
  have hi := linearDensity_int h hp hrs (hg.2.1.mono (Icc_subset_Icc hr hs))
  apply (ordinary_lub hg ⟨hr,hrs⟩ hs).2
  intro z hz
  refine sums_induction (P := fun u y => y ≤ ∫ x in r..u, linearDensity a q x) hz (by simp) ?_
  intro u v y w i hu hv hseg _ ih
  have hu' : u ∈ Icc r s := ⟨hu,hseg.1.le.trans hv⟩
  have hv' : v ∈ Icc r s := ⟨hu.trans hseg.1.le,hv⟩
  have hi' := ii_subinterval hi hrs hu' hv'
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (ii_subinterval hi hrs (left_mem_Icc.mpr hrs) hu') hi']
  apply add_le_add ih
  rcases hseg.2 with rfl|⟨l,p,k,hl,_,hk,_,rfl⟩
  · apply intervalIntegral.integral_mono_on hseg.1.le
      (window_integrable hg.2.2.1 (Icc_subset_Icc hr hs hu') (Icc_subset_Icc hr hs hv')) hi'
    intro x hx
    have hx' := Icc_subset_Icc hu hv hx
    rw [hc x hx',linearDensity,one_div,inv_mul_eq_div]
    exact speed_above (hg.window.nonneg x (Icc_subset_Icc hr hs hx')) (hp x hx')
  obtain ⟨rfl,rfl⟩ := launch_step hl
  rw [zero_add]
  exact hk.dual hg.window (hr.trans hu) (hv.trans hs) (h.mono (Icc_subset_Icc hu hv))
    (fun _ hx => hp _ (Icc_subset_Icc hu hv hx))

lemma slope_positive (A : GrowthWindow S a) (hr : 0 ≤ r) (hrs : r < s) (hs : s ≤ S)
    (hp : ∀ t ∈ Icc r s, 0 < a t) :
    ∀ x ∈ Icc r s, 0 < hullD r s (primitive a) x := by
  obtain ⟨z,hz,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hrs.le)
    (A.cont.mono (Icc_subset_Icc hr hs))
  have h := A.free_last hr hrs hs (d := a z) (by
    intro v hv
    obtain ⟨w,hw,he⟩ := average_witness A.cont (hr.trans hv.1) hv.2 hs
    rw [← average_mul,← he]
    exact mul_le_mul_of_nonneg_right (hmin ⟨hv.1.trans hw.1.le,hw.2.le⟩) (sub_pos.mpr hv.2).le)
  exact fun _ hx => (hp z hz).trans_le (h.trans ((A.ordinary_data hr hrs hs).hullD_min hx))

lemma linear_contact_integral (A : GrowthWindow S a) (hr : 0 ≤ r) (hrs : r < s) (hs : s ≤ S)
    (hp : ∀ x ∈ Icc r s, 0 < hullD r s (primitive a) x) :
    let q := fun t => Real.sqrt (hullD r s (primitive a) t)
    (∫ t in r..s, linearDensity a q t) = 2 * ∫ t in r..s, Real.sqrt (hullSlope a r s t) := by
  intro q
  have D := A.ordinary_data hr hrs hs
  have he := A.ordinary_raised hr hrs.le hs
  have hm : AntitoneOn q (Icc r s) := fun _ hx _ hy hxy =>
    Real.sqrt_le_sqrt (D.hullD_anti hx hy hxy)
  have hq (x : ℝ) (hx : x ∈ Icc r s) : 0 < q x := Real.sqrt_pos.mpr (hp x hx)
  have hq2 (x : ℝ) (hx : x ∈ Icc r s) : (q x)^2 = hullD r s (primitive a) x :=
    Real.sq_sqrt (hp x hx).le
  have hi := linearDensity_int hm hq hrs.le (A.cont.mono (Icc_subset_Icc hr hs))
  have hzero : (∫ t in r..s, linearDensity a q t - 2*q t) = 0 := by
    refine D.integral_gap_zero he (hi.sub ((anti_int hm hrs.le).const_mul _)) ?_ ?_
    · have hd := D.ae_contact he
      rw [restrict_Ioo_eq_restrict_Icc] at hd
      filter_upwards [hd,D.hullD_ae,ae_Icc_open r s] with x hd' he' hx
      intro e
      have h := hq x (Ioo_subset_Icc_self hx)
      have h' := hq2 x (Ioo_subset_Icc_self hx)
      rw [he',hd'.2.2 e,(primitive_deriv_interior A.cont (Ioo_subset_Ioo hr hs hx)).deriv] at h'
      rw [linearDensity,← h']
      field_simp
      ring
    intro i
    let m := slope (hull r s (primitive a)) i.left i.right
    have hm' (x : ℝ) (hx : x ∈ i.region) : hullD r s (primitive a) x = m := by
      have hd : HasDerivAt (hull r s (primitive a)) m x := by
        apply (line_deriv i.left (hull r s (primitive a) i.left) m x).congr_of_eventuallyEq
        filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy using i.affine D he hy
      exact (D.hullD_eq (Ioo_subset_Ioo i.lo i.hi hx) hd.differentiableAt).trans hd.deriv
    obtain ⟨z,hz⟩ := nonempty_Ioo.mpr i.lt
    have hm0 : 0 < m := (hp _ (Ioo_subset_Icc_self (Ioo_subset_Ioo i.lo i.hi hz))).trans_eq
      (hm' z hz)
    have hsq := Real.sqrt_pos.mpr hm0
    have hcon : EqOn (fun t => linearDensity a q t - 2*q t)
        (fun t => (1 / Real.sqrt m)*(a t-m)) (Ioo i.left i.right) := by
      intro t ht
      have he' : q t = Real.sqrt m := congrArg Real.sqrt (hm' _ ht)
      dsimp only
      rw [linearDensity,he']
      field_simp
      nlinarith only [Real.sq_sqrt hm0.le]
    have hem : primitive a i.right - primitive a i.left = m*(i.right-i.left) := by
      have h := (slope_eq_iff i.lt).mp (rfl :
        slope (hull r s (primitive a)) i.left i.right = m)
      rwa [i.first,i.last] at h
    have hl := Icc_subset_Icc hr hs i.left_mem
    have ht := Icc_subset_Icc hr hs i.right_mem
    rw [integral_congr_inside i.lt.le hcon,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (window_integrable A.cont hl ht) intervalIntegrable_const,
      intervalIntegral.integral_const,smul_eq_mul,← primitive_sub A.cont hl ht,hem]
    ring
  rw [intervalIntegral.integral_sub hi ((anti_int hm hrs.le).const_mul _),
    intervalIntegral.integral_const_mul,sub_eq_zero] at hzero
  rw [hzero]
  congr 1
  apply integral_congr_closed hrs.le
  filter_upwards [D.hullD_ae] with x hx using congrArg Real.sqrt hx

lemma linear_ordinary_eq (hg : Geometry S a c) (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s ≤ S)
    (hc : ∀ x ∈ Icc r s, c x = 2 * Real.sqrt (a x)) :
    ordinary a c r s = 2 * ∫ x in r..s, Real.sqrt (hullSlope a r s x) := by
  rcases hrs.eq_or_lt with rfl|h
  · simp
  have hp : ∀ x ∈ Icc r s, 0 < a x := by
    intro x hx
    have h' := (hg.2.2.2 x (Icc_subset_Icc hr hs hx)).2.2
    rw [hc x hx] at h'
    exact Real.sqrt_pos.mp (pos_of_mul_pos_right h' (by norm_num))
  have hq := slope_positive hg.window hr h hs hp
  apply le_antisymm
  · rw [← linear_contact_integral hg.window hr h hs hq]
    exact ordinary_dual hg hr hrs hs hc
      (fun _ hx _ hy hxy => Real.sqrt_le_sqrt
        ((hg.window.ordinary_data hr h hs).hullD_anti hx hy hxy))
      (fun _ hx => Real.sqrt_pos.mpr (hq _ hx))
  rw [← hg.window.effective_free hr hrs hs]
  exact ordinary_effective hg hr hrs hs

end FrontSelection
