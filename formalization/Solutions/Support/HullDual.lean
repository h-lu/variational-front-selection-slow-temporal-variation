module

public import Solutions.Support.HullBalance

/-! # The dual payoff and the square of the majorant slope -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {r s : ℝ} {a B X k : Scalar}

lemma Weight.pay_int (hw : Weight r s k) (hrs : r < s)
    (ha : ContinuousOn a (Icc r s)) (hx : AbsolutelyContinuousOnInterval X r s) :
    IntervalIntegrable (fun t => k t * deriv X t - (k t)^2 - a t) volume r s :=
  ((hw.mul_int hrs hx.intervalIntegrable_deriv).sub (hw.sq_int hrs)).sub
    (ha.intervalIntegrable_of_Icc hrs.le)

namespace HullData

variable (D : HullData r s B)
include D

lemma pay_merge (ha : ContinuousOn a (Icc r s)) (hx : AbsolutelyContinuousOnInterval X r s)
    (hk : Weight r s k) :
    (∫ t in r..s, k t * deriv X t - (k t)^2 - a t) +
    (∫ t in r..s, k t * deriv (hull r s B - X) t) =
    ∫ t in r..s, k t * deriv (hull r s B) t - (k t)^2 - a t := by
  rw [← intervalIntegral.integral_add (hk.pay_int D.lt ha hx)
    (hk.mul_int D.lt (D.ac.sub hx).intervalIntegrable_deriv)]
  apply integral_congr_closed D.lt.le
  filter_upwards [D.ae_diff,ae_diff_ac hx D.lt.le] with t hd hd'
  rw [deriv_sub hd hd']
  ring

lemma energy_int (ha : ContinuousOn a (Icc r s)) (hw : Weight r s (halfSlope r s B)) :
    IntervalIntegrable (fun t => (deriv (hull r s B) t)^2/4 - a t) volume r s := by
  refine ((hw.sq_int D.lt).sub (ha.intervalIntegrable_of_Icc D.lt.le)).congr_ae ?_
  rw [uIoc_of_le D.lt.le,restrict_Ioc_eq_restrict_Icc]
  filter_upwards [D.half_ae] with t ht
  rw [ht.deriv]
  ring

lemma pay_bound (ha : ContinuousOn a (Icc r s)) (hx : AbsolutelyContinuousOnInterval X r s)
    (hp : ∀ x ∈ Icc r s, X x ≤ hull r s B x)
    (hw : Weight r s (halfSlope r s B)) (hk : Weight r s k) :
    dualPayoff a X s (B s) r (B r) k ≤ ∫ t in r..s, (deriv (hull r s B) t)^2/4 - a t := by
  have h := hk.by_parts D.lt (D.ac.sub hx) (fun x ht => sub_nonneg.mpr (hp x ht))
  rw [Pi.sub_apply,Pi.sub_apply,D.left,D.right] at h
  unfold dualPayoff
  rw [add_sub_assoc]
  apply (add_le_add le_rfl h).trans
  rw [D.pay_merge ha hx hk]
  apply intervalIntegral.integral_mono_on D.lt.le (hk.pay_int D.lt ha D.ac) (D.energy_int ha hw)
  intro x _
  nlinarith only [sq_nonneg (2*k x - deriv (hull r s B) x)]

lemma pay_eq (h : RaisedEndpoints r s B) (ha : ContinuousOn a (Icc r s))
    (hx : AbsolutelyContinuousOnInterval X r s) (hp : ∀ x ∈ Icc r s, X x ≤ hull r s B x)
    (he : EqOn B X (Ioo r s)) (hw : Weight r s (halfSlope r s B)) :
    dualPayoff a X s (B s) r (B r) (halfSlope r s B) =
      ∫ t in r..s, (deriv (hull r s B) t)^2/4 - a t := by
  have hb := D.balance h hw (D.ac.sub hx) (fun x ht => sub_nonneg.mpr (hp x ht))
    (fun x ht h' => sub_eq_zero.mpr (h'.trans (he ht)))
  simp only [Pi.sub_apply,D.left,D.right] at hb
  unfold dualPayoff
  rw [add_sub_assoc,← hb,D.pay_merge ha hx hw]
  apply integral_congr_closed D.lt.le
  filter_upwards [D.half_ae] with t ht
  rw [ht.deriv]
  ring

end HullData

end FrontSelection
