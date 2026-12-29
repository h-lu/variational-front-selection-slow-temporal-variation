module

public import Solutions.Support.ParabolicKernel

/-! # Differentiation of the heat evolution from measurable initial values -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {t x M : ℝ} {v : Scalar} {k : Field} {c : Scalar}

namespace GaussianBound

variable (hk : GaussianBound k c)
include hk

lemma fixed {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {f g : α → ℝ} (hv : BoundedData M v)
    (ht : 0 < t) (hf : Tendsto f l (𝓝 t)) (hg : Tendsto g l (𝓝 x)) :
    Tendsto (fun i => convolve k (f i) v (g i)) l (𝓝 (convolve k t v x)) :=
  hk.tendsto (w := fun _ => v) ht hf hg (Eventually.of_forall fun _ => hv)
    (Eventually.of_forall fun _ => tendsto_const_nhds)

lemma conv_cont (hv : BoundedData M v) (ht : 0 < t) : Continuous (convolve k t v) :=
  continuous_iff_continuousAt.mpr fun _ => hk.fixed hv ht tendsto_const_nhds tendsto_id

lemma conv_bound (hv : BoundedData M v) (ht : 0 < t) :
    BoundedData (c t * M) (convolve k t v) :=
  ⟨(hk.conv_cont hv ht).aemeasurable,hk.estimate hv ht⟩

lemma conv_diff {k' : Field} {c' : Scalar} (hk' : GaussianBound k' c')
    (hv : BoundedData M v) (ht : 0 < t) (x : ℝ)
    (hd : ∀ y, HasDerivAt (k t) (k' t y) y) :
    HasDerivAt (convolve k t v) (convolve k' t v x) x := by
  obtain ⟨p,hp,he⟩ := hk'.majorant ht tendsto_const_nhds (tendsto_id (x := 𝓝 x))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z y => k t (z-y) * v y) (F' := fun z y => k' t (z-y) * v y)
    (show {z | ∀ y, |k' t (z-y)| ≤ p y} ∈ 𝓝 x from he)
    (Eventually.of_forall fun z => (hk.conv_int hv ht z).aestronglyMeasurable)
    (hk.conv_int hv ht x) (hk'.conv_int hv ht x).aestronglyMeasurable
    (Eventually.of_forall fun y z hz => ?_) (hp.mul_const M)
    (Eventually.of_forall fun y z _ => ?_)).2
  · rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
    exact mul_le_mul (hz y) (hv.bound y) (abs_nonneg _) ((abs_nonneg _).trans (hz y))
  simpa [Function.comp_def] using ((hd (z-y)).comp z
    ((hasDerivAt_id' z).sub_const y)).mul_const (v y)

end GaussianBound

namespace BoundedData

variable (hv : BoundedData M v)
include hv

lemma heat_cont (ht : 0 < t) : Continuous (heat t v) := gaussian_bound.conv_cont hv ht

lemma heat_bdd (ht : 0 < t) : BoundedData M (heat t v) :=
  ⟨(hv.heat_cont ht).aemeasurable,hv.abs_heat ht⟩

lemma heat_dx (ht : 0 < t) (x : ℝ) :
    HasDerivAt (heat t v) (convolve (dx kernel) t v x) x :=
  gaussian_bound.conv_diff dx_gaussian hv ht x (fun y => (kernel_deriv t y).differentiableAt.hasDerivAt)

lemma heat_dxx (ht : 0 < t) (x : ℝ) :
    HasDerivAt (convolve (dx kernel) t v) (convolve (dxx kernel) t v x) x :=
  dx_gaussian.conv_diff dxx_gaussian hv ht x (fun y => (kernel_deriv2 t y).differentiableAt.hasDerivAt)

lemma heat_time (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s => heat s v x) (convolve (dxx kernel) t v x) t := by
  obtain ⟨p,hp,he⟩ := dxx_gaussian.majorant ht (tendsto_id (x := 𝓝 t))
    (tendsto_const_nhds (x := x))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s y => kernel s (x-y) * v y) (F' := fun s y => dxx kernel s (x-y) * v y)
    (show {s | 0 < s ∧ ∀ y, |dxx kernel s (x-y)| ≤ p y} ∈ 𝓝 t from
      inter_mem (Ioi_mem_nhds ht) he)
    ((eventually_gt_nhds ht).mono fun s hs => (hv.heat_int hs x).aestronglyMeasurable)
    (hv.heat_int ht x) (dxx_gaussian.conv_int hv ht x).aestronglyMeasurable
    (Eventually.of_forall fun y s hs => ?_) (hp.mul_const M)
    (Eventually.of_forall fun y s hs => (kernel_time hs.1 _).mul_const _)).2
  rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
  exact mul_le_mul (hs.2 y) (hv.bound y) (abs_nonneg _) ((abs_nonneg _).trans (hs.2 y))

end BoundedData

end FrontSelection
