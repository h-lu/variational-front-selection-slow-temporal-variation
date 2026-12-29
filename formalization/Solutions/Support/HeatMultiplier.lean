module

public import Solutions.Support.HeatExchange

/-! # Integrating factors for mild solutions on the full line -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {a b M N L t : ℝ} {u w z : Field} {v m m' : Scalar}

/-- Multiply the backward heat average by a differentiable integrating factor.
This uses the mild identity and allows discontinuity of the trace. -/
lemma HeatFlow.multiplier (hf : HeatFlow a b v w u)
    (hv : BoundedData M v) (hw : StripData a b N w)
    (hm : ∀ r, HasDerivAt m (m' r) r) (hz : StripData a b L z)
    (he : ∀ r ∈ Ioc a b, ∀ x, z r x = m' r*u r x + m r*w r x) :
    HeatFlow a b (fun y => m a*v y) z (fun r x => m r*u r x) := by
  intro t ht x
  let F := fun r => heat (t-r) (w r) x
  let P := fun r => heat (t-a) v x + ∫ s in a..r, F s
  have h₁ : IntervalIntegrable F volume a t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le).mpr
      (gaussian_bound.time_int constant_lag hw ht x)
  have h₂ : ContinuousOn F (Ioo a t) := gaussian_bound.time_cont hw ht x
  have hp : ContinuousOn P (Icc a t) := by
    have hc := intervalIntegral.continuousOn_primitive_interval' h₁ (left_mem_uIcc)
    rw [uIcc_of_le ht.1.le] at hc
    exact continuousOn_const.add hc
  have hd : ∀ r ∈ Ioo a t, HasDerivAt P (F r) r := by
    intro r hr
    apply HasDerivAt.const_add
    exact intervalIntegral.integral_hasDerivAt_right (h₁.mono_set (by
      rw [uIcc_of_le hr.1.le,uIcc_of_le ht.1.le]; exact Icc_subset_Icc_right hr.2.le))
      (h₂.stronglyMeasurableAtFilter isOpen_Ioo r hr)
      (h₂.continuousAt (Ioo_mem_nhds hr.1 hr.2))
  have hp' : ∀ r ∈ Ioo a t, HasDerivAt (fun r => m r*P r) (heat (t-r) (z r) x) r := by
    intro r hr
    have hr' := open_time ht hr
    have hu := hf.slice hv hw hr'
    have hk : heat (t-r) (u r) x = P r := hf.back hv hw hr' hr.2 x
    rw [show z r = _ from funext (he _ hr'),
      (hu.smul (m' r)).heat_add ((hw.data hr').smul (m r)) (sub_pos.mpr hr.2),
      heat_smul,heat_smul,hk]
    exact (hm r).mul (hd r hr)
  have hc : Continuous m := continuous_iff_continuousAt.mpr fun y => (hm y).continuousAt
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1.le
    (hc.continuousOn.mul hp) hp' ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le).mpr
      (gaussian_bound.time_int constant_lag hz ht x))
  have hp0 : P a = heat (t-a) v x := by simp [P]
  have hpt : P t = u t x := by rw [hf _ ht,potential,open_integral ht.1.le]; rfl
  change m t*u t x = _
  rw [heat_smul,potential,open_integral ht.1.le]
  change _ = _ + ∫ r in a..t, heat (t-r) (z r) x
  simp only [heq,Pi.mul_apply,hp0,hpt,add_sub_cancel]

end FrontSelection
