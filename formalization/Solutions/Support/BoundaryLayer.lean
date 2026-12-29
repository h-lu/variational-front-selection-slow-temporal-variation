module

public import Solutions.Support.SmoothField
public import Solutions.Support.HeatTrace

/-! # Dirichlet positivity and control away from the reflection point -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {h d x y M C k : ℝ} {v : Scalar}

lemma dirichlet_nonneg (hh : 0 < h) (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ dirichlet h x y := by
  have hs : (x-y)^2 ≤ (x+y)^2 := by nlinarith
  apply sub_nonneg.mpr
  unfold kernel
  exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (neg_le_neg hs) (by positivity))) (Real.sqrt_nonneg _)

lemma HalfData.nonneg (hv : HalfData M v) (hp : ∀ y > 0, 0 ≤ v y)
    (hh : 0 < h) (hx : 0 ≤ x) : 0 ≤ heat h (oddPart v) x := by
  rw [(heat_odd hv hh x).2]
  exact setIntegral_nonneg measurableSet_Ioi
    (fun _ hy => mul_nonneg (dirichlet_nonneg hh hx (le_of_lt hy)) (hp _ hy))

lemma kernel_tilt (hh : 0 < h) (k x y : ℝ) :
    kernel h (x-y) * Real.exp (-k*y) =
      Real.exp (k^2*h-k*x) * kernel h ((x-2*k*h)-y) := by
  unfold kernel
  rw [div_mul_eq_mul_div,mul_div_assoc',← Real.exp_add,← Real.exp_add]
  congr 2
  field_simp
  ring

lemma HalfData.tilt (hv : HalfData M v) (hp : ∀ y > 0, 0 ≤ v y)
    (hc : 0 ≤ C) (hb : ∀ᵐ y ∂volume.restrict (Ioi 0), v y ≤ C*Real.exp (-k*y))
    (hh : 0 < h) (x : ℝ) :
    heat h (oddPart v) x ≤ C*Real.exp (k^2*h-k*x) := by
  have h₁ : ∀ᵐ y, oddPart v y ≤ C*Real.exp (-k*y) := by
    filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp hb] with y hy
    rcases lt_trichotomy y 0 with h|h|h
    · rw [← neg_neg y,oddPart_neg,oddPart_pos _ (neg_pos.mpr h)]
      exact (neg_nonpos.mpr (hp _ (neg_pos.mpr h))).trans (by positivity)
    · rw [h,oddPart_zero]; positivity
    rw [oddPart_pos _ h]
    exact hy h
  have hi := ((kernel_int hh).comp_sub_left (x-2*k*h)).const_mul (C*Real.exp (k^2*h-k*x))
  refine (integral_mono_ae (hv.odd.heat_int hh x) hi ?_).trans_eq ?_
  · filter_upwards [h₁] with y hy
    refine (mul_le_mul_of_nonneg_left hy (kernel_nonneg h (x-y))).trans_eq ?_
    rw [mul_left_comm, kernel_tilt hh,← mul_assoc C]
  rw [integral_const_mul,kernel_translate_mass hh,mul_one]

lemma dx_kernel_far (hh : 0 < h) (hd : 0 < d) (hx : d ≤ |x|) :
    |dx kernel h x| ≤ 128*Real.sqrt h/d^2 * kernel (2*(2*h)) x := by
  have h₁ := kernel_tail (show 0 < 2*h by positivity) hx hd.le
  have h₂ : Real.exp (-(d^2)/(8*(2*h))) ≤ 8*(2*h)/d^2 := by
    rw [neg_div,Real.exp_neg,← inv_div (d^2) (8*(2*h))]
    exact inv_anti₀ (by positivity)
      (le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _))
  refine (kernel_dx_bound hh _).trans ((mul_le_mul_of_nonneg_left h₁
    (dx_gaussian.nonneg _ hh)).trans ?_)
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right (le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 2))
    (dx_gaussian.nonneg _ hh)) ?_) (kernel_nonneg _ _)
  unfold gradNorm
  have hs := Real.sqrt_pos.mpr hh
  field_simp
  nlinarith [Real.sq_sqrt hh.le]

lemma BoundedData.drift_error (hv : BoundedData M v)
    (hh : 0 < h) (hd : 0 < d) (hx : d ≤ x) :
    |convolve (dx kernel) h (evenPart v) x - deriv (heat h v) x| ≤
      128*Real.sqrt h/d^2 * (M+M) := by
  have hb : BoundedData M (evenPart v) := by
    have he : evenPart v = (Ici 0).indicator v + (Ici 0)ᶜ.indicator (v ∘ Neg.neg) := by
      funext y
      rcases le_or_gt 0 y with hy|hy
      · simp [evenPart,abs_of_nonneg hy,hy]
      simp [evenPart,abs_of_neg hy,hy,not_le.mpr hy]
    refine ⟨?_,fun _ => hv.bound _⟩
    rw [he]
    exact (hv.meas.indicator measurableSet_Ici).add
      ((hv.meas.comp_quasiMeasurePreserving
        (Measure.measurePreserving_neg _).quasiMeasurePreserving).indicator measurableSet_Ici.compl)
  rw [smooth_dx hv hh,← dx_gaussian.conv_sub hb hv hh,convolve,← Real.norm_eq_abs]
  have hp : 0 < 2*(2*h) := by positivity
  have hi := (((kernel_int hp).comp_sub_left x).const_mul (128*Real.sqrt h/d^2)).mul_const (M+M)
  have hM := hv.nonneg
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono (dx_gaussian.conv_int (hb.sub hv) hh x).norm hi (fun y => ?_)).trans_eq ?_)
  · rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
    rcases le_or_gt 0 y with hy|hy
    · have := kernel_nonneg (2*(2*h)) (x-y)
      simp only [evenPart,abs_of_nonneg hy,sub_self,abs_zero,mul_zero]
      positivity
    exact mul_le_mul (dx_kernel_far hh hd ((show d ≤ x-y by linarith).trans (le_abs_self _)))
      ((hb.sub hv).bound y) (abs_nonneg _) (mul_nonneg (by positivity) (kernel_nonneg _ _))
  rw [integral_mul_const,integral_const_mul,kernel_translate_mass hp,mul_one]

end FrontSelection
