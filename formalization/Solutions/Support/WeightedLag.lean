module

public import Solutions.Support.Reflection

/-! # Exponential contraction estimates for singular Volterra kernels -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

def discounted (c : Scalar) (P : ℝ) : Scalar := fun r => c r * Real.exp (-P*r)

variable {a b t M N L D : ℝ} {c : Scalar} {u w k : Field}

lemma discounted_int (hc : integrableLag c) (P : ℝ) : integrableLag (discounted c P) :=
  fun d hd => (hc d hd).mul_continuousOn (by fun_prop)

lemma discounted_lim (hc : integrableLag c) (hn : ∀ r > 0, 0 ≤ c r)
    (hb : 0 ≤ b) :
    Tendsto (fun P => lagMass (discounted c P) b) atTop (𝓝 0) := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le hb).mp (hc b hb)
  simp only [lagMass,← open_integral hb]
  have h := tendsto_integral_filter_of_dominated_convergence
    (F := discounted c) (f := fun _ => 0) (l := atTop) c
    (Eventually.of_forall fun P => ((intervalIntegrable_iff_integrableOn_Ioo_of_le hb).mp
      (discounted_int hc P b hb)).aestronglyMeasurable) ?_ hi ?_
  · simpa only [integral_zero] using h
  · filter_upwards [eventually_ge_atTop 0] with P hP
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [Real.norm_eq_abs,discounted,abs_mul,abs_of_pos (Real.exp_pos _),abs_of_nonneg (hn _ hr.1)]
    exact mul_le_of_le_one_right (hn _ hr.1)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hP) hr.1.le))
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  simpa only [mul_zero,Function.comp_apply,discounted] using
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.atBot_mul_const hr.1)).const_mul (c r)

namespace GaussianBound

variable (hk : GaussianBound k c)
include hk

lemma conv_sub {v z : Scalar} (hv : BoundedData M v) (hz : BoundedData N z)
    (ht : 0 < t) (x : ℝ) :
    convolve k t (fun y => v y - z y) x = convolve k t v x - convolve k t z x := by
  simp only [convolve,mul_sub]
  exact integral_sub (hk.conv_int hv ht x) (hk.conv_int hz ht x)

lemma conv_add {v z : Scalar} (hv : BoundedData M v) (hz : BoundedData N z)
    (ht : 0 < t) (x : ℝ) :
    convolve k t (fun y => v y + z y) x = convolve k t v x + convolve k t z x := by
  simp only [convolve,mul_add]
  exact integral_add (hk.conv_int hv ht x) (hk.conv_int hz ht x)

lemma discounted_bound (hc : integrableLag c) (hw : MeasStrip a b M w)
    (hu : MeasStrip a b N u) (P : ℝ) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (he : ∀ r ∈ Ioc a b, ∀ y, |w r y - u r y| ≤ L*(D*Real.exp (P*(r-a))))
    (ht : t ∈ Ioc a b) (x : ℝ) :
    |potential k a w t x - potential k a u t x| ≤
      lagMass (discounted c P) (b-a) * L * (D*Real.exp (P*(t-a))) := by
  have hi := hk.measured_int hc hw ht x
  have hj := hk.measured_int hc hu ht x
  have hd := discounted_int hc P
  rw [potential,potential,← integral_sub hi hj,← Real.norm_eq_abs,mul_assoc]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (lagMass_mono hd (fun r hr => mul_nonneg (hk.nonneg _ hr) (Real.exp_pos _).le)
      (sub_nonneg.mpr ht.1.le) (sub_le_sub_right ht.2 _)) (by positivity))
  rw [← integral_lag_mul _ _ ht.1.le]
  refine setIntegral_mono_on (hi.sub hj).norm
    ((interval_lag_int hd ht.1.le).mul_const _) measurableSet_Ioo ?_
  intro r hr
  have hr' := open_time ht hr
  have hv : BoundedData (L*(D*Real.exp (P*(r-a)))) (fun y => w r y - u r y) :=
    ⟨((hw.data hr').sub (hu.data hr')).meas, he _ hr'⟩
  rw [Real.norm_eq_abs,← hk.conv_sub (hw.data hr') (hu.data hr') (sub_pos.mpr hr.2)]
  refine (hk.estimate hv (sub_pos.mpr hr.2) _).trans_eq ?_
  rw [discounted,show P*(r-a) = -P*(t-r)+P*(t-a) by ring,Real.exp_add]
  ring

end GaussianBound

end FrontSelection
