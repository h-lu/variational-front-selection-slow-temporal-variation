module

public import Solutions.Support.FinalMultiplier
public import Solutions.Support.HeatTrace

/-! # Gaussian tails and local quadratic error in the final Duhamel integral -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {a b t R D M C B x : ℝ} {k w : Field} {v c : Scalar}

lemma local_convolution (hk : GaussianBound k c) (hv : BoundedData M v)
    (ht : 0 < t) (hD : 0 ≤ D) (hR : 0 ≤ R) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hdom : ∀ z, |k t z| ≤ D*kernel (2*t) z)
    (h : ∀ y, |v y| ≤ C) (hl : ∀ y, |x-y| < R → |v y| ≤ C*B)
    (hc : Real.exp (-(R^2)/(8*(2*t))) ≤ B) :
    |convolve k t v x| ≤ D * (3*C*B) := by
  let f := fun y => kernel (2*t) (x-y)*(D*(C*B))
  let g := fun y => kernel (2*(2*t)) (x-y)*(D*(2*C*B))
  have hi : Integrable f := ((kernel_int (by positivity : 0 < 2*t)).comp_sub_left x).mul_const _
  have hj : Integrable g := ((kernel_int (by positivity : 0 < 2*(2*t))).comp_sub_left x).mul_const _
  rw [convolve,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono (hk.conv_int hv ht x).norm (hi.add hj) ?_).trans_eq ?_)
  · intro y
    dsimp only
    rw [Real.norm_eq_abs,abs_mul]
    have hn := kernel_nonneg (2*t) (x-y)
    have hn' := kernel_nonneg (2*(2*t)) (x-y)
    change _ ≤ f y + g y
    rcases lt_or_ge |x-y| R with he|he
    · refine le_add_of_le_of_nonneg ?_ (by unfold g; positivity)
      exact (mul_le_mul (hdom _) (hl y he) (abs_nonneg _) (by positivity)).trans_eq (by unfold f; ring)
    refine le_add_of_nonneg_of_le (by unfold f; positivity) ?_
    have h₁ := (kernel_tail (by positivity : 0 < 2*t) he hR).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc zero_le_two) hn')
    exact (mul_le_mul ((hdom _).trans (mul_le_mul_of_nonneg_left h₁ hD)) (h y)
      (abs_nonneg _) (by positivity)).trans_eq (by unfold g; ring)
  simp only [Pi.add_apply,integral_add hi hj]
  unfold f g
  rw [integral_mul_const,integral_mul_const,kernel_translate_mass (by positivity : 0 < 2*t),
    kernel_translate_mass (by positivity : 0 < 2*(2*t))]
  ring

lemma gradNorm_integral (ht : 0 ≤ t) :
    (∫ r in Ioo 0 t, gradNorm r) = 8*Real.sqrt t := by
  have h : EqOn gradNorm (fun r => 4*r^(-(1/2):ℝ)) (Ioo 0 t) := by
    intro r hr
    dsimp only
    rw [gradNorm,Real.rpow_neg hr.1.le,Real.sqrt_eq_rpow,div_eq_mul_inv]
  rw [setIntegral_congr_fun measurableSet_Ioo h,integral_const_mul,open_integral ht,
    integral_rpow (.inl (by norm_num)),show -(1/2:ℝ)+1 = 1/2 by norm_num,
    Real.zero_rpow (by norm_num),Real.sqrt_eq_rpow]
  ring

lemma local_potential (hk : GaussianBound k c) (hw : StripData a b M w)
    (hab : a < b) (hR : 0 ≤ R) (hC : 0 ≤ C) (hB : 0 ≤ B)
    {d : Scalar} (hd : integrableLag d) (hn : ∀ r > (0:ℝ), 0 ≤ d r)
    (hi : integrableLag c)
    (hdom : ∀ r > (0:ℝ), ∀ z, |k r z| ≤ d r*kernel (2*r) z)
    (h : ∀ t ∈ Ioc a b, ∀ y, |w t y| ≤ C)
    (hl : ∀ t ∈ Ioc a b, ∀ y, |x-y| < R → |w t y| ≤ C*B)
    (hc : ∀ r ∈ Ioo 0 (b-a), Real.exp (-(R^2)/(8*(2*r))) ≤ B) :
    |potential k a w b x| ≤ (∫ r in Ioo 0 (b-a), d r) * (3*C*B) := by
  have h₁ := (intervalIntegrable_iff_integrableOn_Ioo_of_le (sub_nonneg.mpr hab.le)).mp
    (hd _ (sub_nonneg.mpr hab.le))
  rw [potential_lag k w x hab.le,← Real.norm_eq_abs,← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans
    (setIntegral_mono_on (hk.lag_int hi hw (right_mem_Ioc.mpr hab) x).norm
      (h₁.mul_const _) measurableSet_Ioo ?_)
  intro r hr
  have hr' : b-r ∈ Ioc a b := ⟨by linarith [hr.2],sub_le_self _ hr.1.le⟩
  rw [Real.norm_eq_abs]
  exact local_convolution hk (hw.data hr') hr.1 (hn _ hr.1) hR hC hB (hdom _ hr.1)
    (h _ hr') (hl _ hr') (hc _ hr)

lemma local_heat_error (hw : StripData a b M w)
    (hab : 1 ≤ b-a) (hR : 0 ≤ R) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (h : ∀ t ∈ Ioc a b, ∀ y, |w t y| ≤ C)
    (hl : ∀ t ∈ Ioc a b, ∀ y, |x-y| < R → |w t y| ≤ C*B)
    (hc : ∀ r ∈ Ioo 0 (b-a), Real.exp (-(R^2)/(8*(2*r))) ≤ B) :
    |potential kernel a w b x| + |potential (dx kernel) a w b x| ≤
      30*(b-a)*C*B := by
  have ha := sub_pos.mp (zero_lt_one.trans_le hab)
  have hk (r : ℝ) (hr : 0 < r) (z : ℝ) : |kernel r z| ≤ 2*kernel (2*r) z := by
    rw [abs_of_nonneg (kernel_nonneg _ _)]
    exact (le_mul_of_one_le_right (kernel_nonneg _ _)
      (Real.one_le_exp_iff.mpr (by positivity))).trans (kernel_double hr z)
  have h₁ := local_potential gaussian_bound hw ha hR hC hB (d := fun _ => 2)
    (fun _ _ => intervalIntegrable_const) (fun _ _ => zero_le_two) constant_lag hk h hl hc
  have h₂ := local_potential dx_gaussian hw ha hR hC hB gradNorm_int
    dx_gaussian.nonneg gradNorm_int (fun _ hr => kernel_dx_bound hr) h hl hc
  rw [gradNorm_integral (sub_nonneg.mpr ha.le)] at h₂
  rw [open_integral (sub_nonneg.mpr ha.le),intervalIntegral.integral_const,smul_eq_mul,sub_zero] at h₁
  have h₃ : Real.sqrt (b-a) ≤ b-a := Real.sqrt_le_iff.mpr
    ⟨by linarith,by nlinarith only [hab]⟩
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right h₃ (mul_nonneg hC hB)]

end FrontSelection
