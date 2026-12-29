module

public import Solutions.Support.KernelBounds
public import Solutions.Support.HeatSemigroup
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Joint estimates for the convolution operators -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

def convolve (k : Field) (t : ℝ) (v : Scalar) (x : ℝ) :=
  ∫ y, k t (x-y) * v y

def gradNorm (t : ℝ) := 4 / Real.sqrt t

/-- A convolution kernel with a Gaussian majorant. -/
structure GaussianBound (k : Field) (c : Scalar) : Prop where
  cont : ContinuousOn (Function.uncurry k) (Ioi 0 ×ˢ univ)
  coeff : ContinuousOn c (Ioi 0)
  nonneg : ∀ t > 0, 0 ≤ c t
  bound : ∃ d > (0 : ℝ), ∀ t > 0, ∀ x, |k t x| ≤ c t * kernel (d*t) x

variable {t r x M : ℝ} {k : Field} {c v : Scalar}

lemma gaussian_bound : GaussianBound kernel (fun _ => 1) := by
  refine ⟨?_,continuousOn_const,fun _ _ => zero_le_one,1,one_pos,fun t _ x => ?_⟩
  · exact fun _ h => kernel_joint h.1 continuous_fst.continuousWithinAt
      continuous_snd.continuousWithinAt
  simp [abs_of_nonneg (kernel_nonneg t x)]

lemma dx_gaussian : GaussianBound (dx kernel) gradNorm := by
  refine ⟨?_,?_,fun t _ => by unfold gradNorm; positivity,2,by norm_num,fun _ => kernel_dx_bound⟩
  · have he : Function.uncurry (dx kernel) = fun p : ℝ × ℝ =>
        -p.2/(2*p.1)*kernel p.1 p.2 := funext fun _ => kernel_deriv_eq _ _
    rw [he]
    apply ContinuousOn.mul _ gaussian_bound.cont
    exact continuous_snd.continuousOn.neg.div
      (continuousOn_const.mul continuous_fst.continuousOn)
      (fun _ h => mul_ne_zero two_ne_zero (ne_of_gt h.1))
  exact continuousOn_const.div Real.continuous_sqrt.continuousOn
    (fun _ h => (Real.sqrt_pos.mpr h).ne')

lemma dxx_gaussian : GaussianBound (dxx kernel) (fun t => 4/t) := by
  refine ⟨?_,continuousOn_const.div continuousOn_id (fun _ h => ne_of_gt h),
    fun t ht => by positivity,2,by norm_num,fun _ => kernel_dxx_bound⟩
  have he : Function.uncurry (dxx kernel) = fun p : ℝ × ℝ =>
      (p.2^2/(4*p.1^2)-1/(2*p.1))*kernel p.1 p.2 := funext fun _ => kernel_deriv2_eq _ _
  rw [he]
  apply ContinuousOn.mul _ gaussian_bound.cont
  apply ContinuousOn.sub
  · exact (continuous_snd.continuousOn.pow 2).div
      (continuousOn_const.mul (continuous_fst.continuousOn.pow 2))
      (fun p h => by have : 0 < p.1 := h.1; positivity)
  exact continuousOn_const.div (continuousOn_const.mul continuous_fst.continuousOn)
    (fun _ h => mul_ne_zero two_ne_zero (ne_of_gt h.1))

namespace GaussianBound

variable (hk : GaussianBound k c)
include hk

lemma joint {α : Type*} {l : Filter α} {f g : α → ℝ}
    (ht : 0 < t) (hf : Tendsto f l (𝓝 t)) (hg : Tendsto g l (𝓝 x)) :
    Tendsto (fun i => k (f i) (g i)) l (𝓝 (k t x)) := by
  apply (hk.cont (t,x) ⟨ht,mem_univ _⟩).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hf.prodMk_nhds hg,?_⟩)
  exact (hf.eventually (lt_mem_nhds ht)).mono fun _ h => ⟨h,mem_univ _⟩

lemma space (ht : 0 < t) : Continuous (k t) :=
  continuous_iff_continuousAt.mpr fun _ => hk.joint ht tendsto_const_nhds tendsto_id

lemma int (ht : 0 < t) : Integrable (k t) := by
  obtain ⟨d,hd,h⟩ := hk.bound
  exact ((kernel_int (mul_pos hd ht)).const_mul (c t)).mono'
    (hk.space ht).aestronglyMeasurable (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs]; exact h _ ht _)

lemma conv_int (hv : BoundedData M v) (ht : 0 < t) (x : ℝ) :
    Integrable (fun y => k t (x-y) * v y) :=
  hv.product ((hk.int ht).comp_sub_left x)

lemma estimate (hv : BoundedData M v) (ht : 0 < t) (x : ℝ) :
    |convolve k t v x| ≤ c t * M := by
  obtain ⟨d,hd,h⟩ := hk.bound
  rw [convolve,← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  have hi := (((kernel_int (mul_pos hd ht)).comp_sub_left x).const_mul (c t)).mul_const M
  refine le_trans (integral_mono (hk.conv_int hv ht x).norm hi (fun y => ?_)) ?_
  · rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
    exact mul_le_mul (h _ ht _) (hv.bound y) (abs_nonneg _) ((abs_nonneg _).trans (h _ ht _))
  rw [integral_mul_const,integral_const_mul,kernel_translate_mass (mul_pos hd ht),mul_one]

end GaussianBound

lemma moving_gaussian (hr : 0 < r) (ht : r ≤ t) (x z y : ℝ) :
    kernel r (z-y) ≤
      Real.exp ((z-x)^2/(4*r)) / Real.sqrt (4*Real.pi*r) *
        Real.exp (-(x-y)^2/(8*t)) := by
  have ht' := hr.trans_le ht
  rw [kernel,div_mul_eq_mul_div,← Real.exp_add]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  rw [Real.exp_le_exp]
  have hx : (x-y)^2/(8*t) ≤ (x-y)^2/(8*r) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by gcongr)
  rw [neg_div,neg_div]
  apply le_trans _ (add_le_add_right (neg_le_neg hx) _)
  field_simp
  nlinarith [sq_nonneg ((z-x)+(z-y))]

namespace GaussianBound

variable (hk : GaussianBound k c)
include hk

lemma majorant {α : Type*} {l : Filter α} {f g : α → ℝ}
    (ht : 0 < t) (hf : Tendsto f l (𝓝 t)) (hg : Tendsto g l (𝓝 x)) :
    ∃ p : Scalar, Integrable p ∧ ∀ᶠ i in l, ∀ y, |k (f i) (g i-y)| ≤ p y := by
  obtain ⟨d,hd,h⟩ := hk.bound
  have hc := (hk.coeff t ht).continuousAt (Ioi_mem_nhds ht)
  have hx := (hc.tendsto.comp hf).mul
    ((((hg.sub_const x).pow 2).div ((hf.const_mul d).const_mul 4) (by positivity)).rexp.div
      ((hf.const_mul d).const_mul (4*Real.pi)).sqrt (by positivity))
  let C := c t * (Real.exp ((x-x)^2/(4*(d*t))) / Real.sqrt (4*Real.pi*(d*t))) + 1
  have hp : Integrable (fun y => Real.exp (-(y^2)/(8*(d*(2*t))))) := by
    convert! integrable_exp_neg_mul_sq (show 0 < 1/(8*(d*(2*t))) by positivity) using 1
    funext y
    rw [neg_div,neg_mul,div_mul_eq_mul_div,one_mul]
  refine ⟨_,(hp.comp_sub_left x).const_mul C,?_⟩
  filter_upwards [hf.eventually (Ioo_mem_nhds ht (show t < 2*t by linarith)),
    hx.eventually (gt_mem_nhds (lt_add_one _))] with i hi hi'
  intro y
  refine (h _ hi.1 _).trans ?_
  apply le_trans (mul_le_mul_of_nonneg_left
    (moving_gaussian (mul_pos hd hi.1) (mul_le_mul_of_nonneg_left hi.2.le hd.le) x (g i) y)
    (hk.nonneg _ hi.1))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_of_lt hi') (Real.exp_pos _).le

lemma tendsto {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {f g : α → ℝ} {w : α → Scalar} (ht : 0 < t) (hf : Tendsto f l (𝓝 t))
    (hg : Tendsto g l (𝓝 x)) (hw : ∀ᶠ i in l, BoundedData M (w i))
    (hl : ∀ᵐ y, Tendsto (fun i => w i y) l (𝓝 (v y))) :
    Tendsto (fun i => convolve k (f i) (w i) (g i)) l (𝓝 (convolve k t v x)) := by
  obtain ⟨p,hp,he⟩ := hk.majorant ht hf hg
  refine tendsto_integral_filter_of_dominated_convergence (fun y => p y*M) ?_ ?_
    (hp.mul_const _) ?_
  · filter_upwards [hw,hf.eventually (lt_mem_nhds ht)] with i hi hi'
    exact (hk.conv_int hi hi' _).aestronglyMeasurable
  · filter_upwards [hw,he] with i hi he'
    exact Eventually.of_forall fun y => by
      rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
      exact mul_le_mul (he' y) (hi.bound y) (abs_nonneg _) ((abs_nonneg _).trans (he' y))
  filter_upwards [hl] with y hy
  exact (hk.joint ht hf (hg.sub_const y)).mul hy

end GaussianBound

end FrontSelection
