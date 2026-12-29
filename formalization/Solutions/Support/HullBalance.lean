module

public import Solutions.Support.Weights

/-! # An exact integration by parts identity on the contact complement -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {r s x : ℝ} {B F : Scalar}

def halfSlope (r s : ℝ) (B : Scalar) (x : ℝ) := hullD r s B x / 2

lemma ae_diff_ac (h : AbsolutelyContinuousOnInterval F r s) (hrs : r ≤ s) :
    ∀ᵐ t ∂volume.restrict (Icc r s), DifferentiableAt ℝ F t := by
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae h.ae_differentiableAt] with t ht hd
  apply hd
  rwa [uIcc_of_le hrs]

namespace HullData

variable (D : HullData r s B)
include D

lemma half_weight (h : 0 ≤ sInf (finalSlopes r s B)) : Weight r s (halfSlope r s B) :=
  ⟨fun _ hx _ hy hxy => div_le_div_of_nonneg_right (D.hullD_anti hx hy hxy) (by norm_num),
    fun _ hx => div_nonneg (h.trans (D.hullD_min hx)) (by norm_num)⟩

lemma half_ae : ∀ᵐ v ∂volume.restrict (Icc r s),
    HasDerivAt (hull r s B) (2*halfSlope r s B v) v := by
  filter_upwards [D.hullD_ae,D.ae_diff] with x hx hd
  unfold halfSlope
  rw [hx,mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  exact hd.hasDerivAt

lemma half_last : finalWeight (halfSlope r s B) s = sInf (finalSlopes r s B)/2 :=
  (D.hullD_lim_right.div_const _).limUnder_eq

lemma gap_half (h : RaisedEndpoints r s B) (i : Gap r s B) (hx : x ∈ i.region) :
    halfSlope r s B x = slope (hull r s B) i.left i.right / 2 := by
  have hd : HasDerivAt (hull r s B) (slope (hull r s B) i.left i.right) x := by
    apply (line_deriv i.left (hull r s B i.left) _ x).congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds hx.1 hx.2] with _ hy using i.affine D h hy
  unfold halfSlope
  rw [D.hullD_eq (Ioo_subset_Ioo i.lo i.hi hx) hd.differentiableAt,hd.deriv]

/-- The correction uses an affine interpolant of the two limiting weights.
It gives the exact endpoint payment on each gap, including a gap spanning
the entire interval. -/
lemma balance (h : RaisedEndpoints r s B) (hw : Weight r s (halfSlope r s B))
    (hf : AbsolutelyContinuousOnInterval F r s) (hp : ∀ x ∈ Icc r s, 0 ≤ F x)
    (hc : ∀ x ∈ Ioo r s, hull r s B x = B x → F x = 0) :
    let k := halfSlope r s B
    (∫ t in r..s, k t * deriv F t) = finalWeight k s * F s - initialWeight k r * F r := by
  intro k
  let a := initialWeight k r
  let b := finalWeight k s
  let m := (b-a)/(s-r)
  let w := lineAt r a m
  have wr : w r = a := by simp [w,lineAt]
  have ws : w s = b := by
    unfold w lineAt m
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr D.lt.ne')]
    ring
  have ha : AbsolutelyContinuousOnInterval w r s := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    unfold w lineAt
    fun_prop
  have hj := ha.mul hf
  have hi := hw.mul_int D.lt hf.intervalIntegrable_deriv
  have hzero : (∫ t in r..s, k t * deriv F t - deriv (w*F) t) = 0 := by
    refine D.integral_gap_zero h (hi.sub hj.intervalIntegrable_deriv) ?_ ?_
    · filter_upwards [ae_Icc_open r s,ae_diff_ac hf D.lt.le] with t ht hd
      intro he
      have hmin : IsLocalMin F t := by
        filter_upwards [Icc_mem_nhds ht.1 ht.2] with y hy
        exact (hc _ ht he).trans_le (hp y hy)
      rw [deriv_mul (line_deriv r a m t).differentiableAt hd,hmin.deriv_eq_zero,hc _ ht he]
      ring
    intro i
    let p := slope (hull r s B) i.left i.right / 2
    have he : EqOn (fun t => k t * deriv F t) (fun t => p * deriv F t) (Ioo i.left i.right) :=
      fun _ ht => congrArg (· * _) (D.gap_half h i ht)
    have hl : w i.left * F i.left = p * F i.left := by
      rcases i.lo.eq_or_lt with e|e
      · have hw' : a = p := by
          apply Tendsto.limUnder_eq
          apply tendsto_const_nhds.congr'
          filter_upwards [Ioo_mem_nhdsGT (e.trans_lt i.lt)] with z hz
          exact (D.gap_half h i ⟨e ▸ hz.1,hz.2⟩).symm
        rw [← e,wr,hw']
      rw [hc _ ⟨e,i.lt.trans_le i.hi⟩ i.first,mul_zero,mul_zero]
    have hr : w i.right * F i.right = p * F i.right := by
      rcases i.hi.eq_or_lt with e|e
      · have hw' : b = p := by
          apply Tendsto.limUnder_eq
          apply tendsto_const_nhds.congr'
          filter_upwards [Ioo_mem_nhdsLT (i.lt.trans_eq e)] with z hz
          exact (D.gap_half h i ⟨hz.1,e.symm ▸ hz.2⟩).symm
        rw [e,ws,hw']
      rw [hc _ ⟨i.lo.trans_lt i.lt,e⟩ i.last,mul_zero,mul_zero]
    rw [intervalIntegral.integral_sub (ii_subinterval hi D.lt.le i.left_mem i.right_mem)
      (ii_subinterval hj.intervalIntegrable_deriv D.lt.le i.left_mem i.right_mem),
      integral_congr_inside i.lt.le he,intervalIntegral.integral_const_mul,
      (ac_subinterval hf i.left_mem i.right_mem).integral_deriv_eq_sub,
      (ac_subinterval hj i.left_mem i.right_mem).integral_deriv_eq_sub,
      Pi.mul_apply,Pi.mul_apply,hl,hr,mul_sub,sub_self]
  rw [intervalIntegral.integral_sub hi hj.intervalIntegrable_deriv,
    hj.integral_deriv_eq_sub,Pi.mul_apply,Pi.mul_apply,wr,ws,sub_eq_zero] at hzero
  exact hzero

end HullData

end FrontSelection
