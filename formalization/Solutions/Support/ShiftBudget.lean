module

public import Solutions.Support.PathObstacle

/-! # Budget for each affine gap and for the full shifted obstacle -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {S s r η x l h : ℝ} {H : Cost} {a c B : Scalar}

namespace PathObstacle

variable (P : PathObstacle S a c H r s η l h B)
include P

lemma gap_budget (i : Gap r s B) :
    let m := slope (hull r s B) i.left i.right
    primitive a i.right - primitive a i.left - (if i.left = r then h else 0) ≤
      ((m-η)/2)^2*(i.right-i.left) := by
  intro m
  have hm : η ≤ m := P.last.trans ((P.data.hullD_min i.right_mem).trans
    (P.data.slope_lower i.lo i.lt i.hi))
  let l' := if i.left = r then l else 0
  have hl : Launch H i.left l' (if i.left = r then h else 0) := by
    unfold l'
    by_cases e : i.left = r
    · rw [ite_eq_left e,ite_eq_left e,e]
      exact P.launch
    rw [ite_eq_right e,ite_eq_right e]
    exact .inl ⟨rfl,rfl⟩
  have hi : B i.left = shifted (path a c H) η i.left + l' := by
    unfold l'
    rcases i.lo.eq_or_lt with e|e
    · rw [ite_eq_left e.symm,← e,P.left]
    rw [ite_eq_right e.ne',add_zero,P.rest ⟨e,i.left_mem.2⟩]
  apply path_line P.geo P.floor ⟨P.hr.trans i.lo,i.lt.le⟩ (i.hi.trans P.hs) hl
    (div_nonneg (sub_nonneg.mpr hm) (by norm_num)) _ (right_mem_Icc.mpr i.lt.le)
  intro t ht
  rw [launch_add hl (path_zero _ _ _)]
  have h₁ : shifted (path a c H) η t ≤ B t := by
    rcases (i.lo.trans ht.1).eq_or_lt with e|e
    · rw [← e,P.left]
      exact le_add_of_nonneg_right (launch_floor P.launch P.floor).1
    exact (P.rest ⟨e,ht.2.trans i.hi⟩).ge
  have h₂ := (h₁.trans (P.data.above (Icc_subset_Icc i.lo i.hi ht))).trans_eq
    (i.affine P.data P.raised ht)
  rw [lineAt,i.first,hi] at h₂
  unfold shifted at h₂
  unfold m
  linarith only [h₂]

lemma gap_energy (i : Gap r s B) :
    (∫ t in i.left..i.right, η^2/4 - ((deriv (hull r s B) t)^2/4 - a t)) ≤
      if i.left = r then h else 0 := by
  let m := slope (hull r s B) i.left i.right
  have hm : η ≤ m := P.last.trans ((P.data.hullD_min i.right_mem).trans
    (P.data.slope_lower i.lo i.lt i.hi))
  have he : EqOn (fun t => η^2/4 - ((deriv (hull r s B) t)^2/4 - a t))
      (fun t => η^2/4 - m^2/4 + a t) (Ioo i.left i.right) := by
    intro t ht
    dsimp only
    rw [i.deriv_eq P.data P.raised ht]
    unfold m
    ring
  have hl := Icc_subset_Icc P.hr P.hs i.left_mem
  have hr := Icc_subset_Icc P.hr P.hs i.right_mem
  rw [integral_congr_inside i.lt.le he,
    intervalIntegral.integral_add intervalIntegrable_const (window_integrable P.geo.2.1 hl hr),
    intervalIntegral.integral_const,smul_eq_mul,← primitive_sub P.geo.2.1 hl hr]
  have hm' : 0 ≤ η*(m-η)*(i.right-i.left) :=
    mul_nonneg (mul_nonneg P.shift (sub_nonneg.mpr hm)) (sub_nonneg.mpr i.lt.le)
  have hb := P.gap_budget i
  dsimp only at hb
  unfold m at *
  linarith only [hb,hm']

lemma energy :
    η^2/4*(s-r) ≤ h + (∫ t in r..s, (deriv (hull r s B) t)^2/4 - a t) := by
  have hh := (launch_floor P.launch P.floor).2.1
  let D (t : ℝ) := if t = r then 0 else h
  have hm : MonotoneOn D (Icc r s) := by
    intro x hx y _ hxy
    unfold D
    by_cases e : y = r
    · rw [ite_eq_left e,ite_eq_left ((hxy.trans_eq e).antisymm hx.1)]
    rw [ite_eq_right e]
    split
    · exact hh
    exact le_rfl
  have hi := P.data.energy_int (P.geo.2.1.mono (Icc_subset_Icc P.hr P.hs)) P.weight
  have hb : 0 + (∫ t in r..s, η^2/4 - ((deriv (hull r s B) t)^2/4 - a t)) ≤ D s - D r := by
    apply P.data.integral_le_increment P.raised (intervalIntegrable_const.sub hi) _
      hm le_rfl (.inl rfl)
    · intro i
      simp only [D,ite_self,zero_add,ite_eq_right (i.lo.trans_lt i.lt).ne']
      refine (P.gap_energy i).trans ?_
      split
      · simp
      · simp
    filter_upwards [P.contact,ae_restrict_mem measurableSet_Icc] with t ht ht'
    intro he
    have hs := Real.sqrt_nonneg (a t)
    have hge := add_nonneg (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) hs) P.shift
    nlinarith only [sq_le_sq₀ hge (hge.trans (ht he)) |>.mpr (ht he),
      Real.sq_sqrt (P.geo.window.nonneg _ (Icc_subset_Icc P.hr P.hs ht')),mul_nonneg hs P.shift]
  rw [intervalIntegral.integral_sub intervalIntegrable_const hi,intervalIntegral.integral_const,
    smul_eq_mul] at hb
  simp only [D,ite_eq_left rfl,ite_eq_right P.lt.ne'] at hb
  linarith only [hb]

lemma tilt :
    let F := shifted (path a c H) η
    let k := halfSlope r s B
    (∫ t in r..s, (k t)^2 - k t * deriv F t + a t) + initialWeight k r * l ≤
      h - η^2*(s-r)/4 := by
  intro F k
  obtain ⟨L,hL⟩ := shifted_lip P.geo P.reg η
  have hac := ac_lip (hL.mono (Icc_subset_Icc P.hr P.hs)) P.lt.le
  have hF : ∀ t ∈ Icc r s, F t ≤ hull r s B t := by
    intro t ht
    apply le_trans _ (P.data.above ht)
    rcases ht.1.eq_or_lt with e|e
    · rw [← e,P.left]
      exact le_add_of_nonneg_right (launch_floor P.launch P.floor).1
    exact (P.rest ⟨e,ht.2⟩).ge
  have hpay := P.data.pay_eq P.raised (P.geo.2.1.mono (Icc_subset_Icc P.hr P.hs)) hac
    hF (P.rest.mono Ioo_subset_Ioc_self) P.weight
  have he : EqOn (fun t => (k t)^2 - k t * deriv F t + a t)
      (fun t => -(k t * deriv F t - (k t)^2 - a t)) (Ioo r s) := by
    intro _ _
    dsimp only
    ring
  rw [integral_congr_inside P.lt.le he,intervalIntegral.integral_neg]
  rw [dualPayoff,P.left,P.rest (right_mem_Ioc.mpr P.lt),sub_self,mul_zero,add_zero,
    add_sub_cancel_left] at hpay
  unfold F k
  linarith only [hpay,P.energy]

end PathObstacle

end FrontSelection
