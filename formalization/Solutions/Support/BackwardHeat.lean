module

public import Solutions.Support.HeatTensor
public import Solutions.Support.LinearPotential

/-! # Backward heat averages along a linear evolution -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

def backward (v : Scalar) (f : Field) (t r x : ℝ) :=
  heat t v x + ∫ s in (0:ℝ)..r, heat (t-s) (f s) x

variable {b t r L A M N X Y x y : ℝ}
    {v z : Scalar} {u w k f : Field}

namespace HeatFlow
variable (hu : HeatFlow 0 b v f u)
include hu

lemma end_back (ht : t ∈ Ioc 0 b) :
    backward v f t t = u t := by
  funext x
  rw [hu t ht,sub_zero,potential,open_integral ht.1.le]
  rfl

lemma inside_back (hv : BoundedData M v) (hf : StripData 0 b N f)
    (ht : t ∈ Ioc 0 b) (hr : r ∈ Ioo 0 t) :
    backward v f t r = heat (t-r) (u r) := by
  funext x
  rw [hu.back hv hf (open_time ht hr) hr.2,sub_zero]
  rfl

end HeatFlow

lemma backward_cont (v : Scalar) (hf : StripData 0 b N f) (ht : t ∈ Ioc 0 b) (x : ℝ) :
    ContinuousOn (fun r => backward v f t r x) (Icc 0 t) := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le).mpr
    (gaussian_bound.time_int constant_lag hf ht x)
  have hc := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  rw [uIcc_of_le ht.1.le] at hc
  exact continuousOn_const.add hc

lemma backward_diff (v : Scalar) (hf : StripData 0 b N f) (ht : t ∈ Ioc 0 b)
    (hr : r ∈ Ioo 0 t) (x : ℝ) :
    HasDerivAt (fun r => backward v f t r x) (heat (t-r) (f r) x) r := by
  have hc := gaussian_bound.time_cont hf ht x
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le).mpr
    (gaussian_bound.time_int constant_lag hf ht x)
  exact (intervalIntegral.integral_hasDerivAt_right (hi.mono_set
    (by rw [uIcc_of_le hr.1.le,uIcc_of_le ht.1.le]; exact Icc_subset_Icc_right hr.2.le))
    (hc.stronglyMeasurableAtFilter isOpen_Ioo _ hr)
    (hc.continuousAt (Ioo_mem_nhds hr.1 hr.2))).const_add _

lemma det_source_bound {f₀ : Scalar} (hp : 0 < t) (hxy : x ≤ y) (hA : 0 ≤ A)
    (hk : BoundedData L f₀) (hk₀ : ∀ y, 0 ≤ f₀ y)
    (hv : BoundedData M v) (hz : BoundedData N z)
    (hd : ∀ x y, x ≤ y → -A ≤ detPair v z x y) :
    let a := fun x => f₀ x*v x
    let c := fun x => f₀ x*z x
    (-(2*L*A)) ≤ detPair (heat t a) (heat t z) x y + detPair (heat t v) (heat t c) x y := by
  have ha : BoundedData (L*M) (fun x => f₀ x*v x) :=
    ⟨hk.meas.mul hv.meas,fun x => by
      rw [abs_mul]; exact mul_le_mul (hk.bound _) (hv.bound _) (abs_nonneg _) hk.nonneg⟩
  have hc : BoundedData (L*N) (fun x => f₀ x*z x) :=
    ⟨hk.meas.mul hz.meas,fun x => by
      rw [abs_mul]; exact mul_le_mul (hk.bound _) (hz.bound _) (abs_nonneg _) hk.nonneg⟩
  have h := HeatTensor.add hp (HeatTensor.det hp ha hz) (HeatTensor.det hp hv hc)
  have hl := hk.nonneg
  refine h.order hp hxy (by positivity) ?_ ?_ ?_
  · intro r s; unfold detPair; ring
  · unfold detPair; ring
  intro r s hrs
  have hn := mul_le_mul_of_nonneg_left (hd r s hrs) (add_nonneg (hk₀ r) (hk₀ s))
  have he := add_le_add ((le_abs_self _).trans (hk.bound r)) ((le_abs_self _).trans (hk.bound s))
  unfold detPair at hn ⊢
  linarith only [hn,mul_le_mul_of_nonneg_right he hA]

end FrontSelection
