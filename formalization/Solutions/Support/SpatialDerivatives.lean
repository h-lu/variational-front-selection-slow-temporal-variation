module

public import Solutions.Support.NonlinearRegularity

/-! # Second-order chain and product rules in space -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {u v : Field} {f g : Scalar} {S T t x : ℝ}

lemma has_first (hf : ContDiffAt ℝ 2 f x) : HasDerivAt f (deriv f x) x :=
  (hf.differentiableAt (by norm_num)).hasDerivAt

lemma has_second (hf : ContDiffAt ℝ 2 f x) : HasDerivAt (deriv f) (deriv (deriv f) x) x :=
  ((hf.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt

lemma second_mul (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    deriv (deriv (fun y => f y * g y)) x =
      deriv (deriv f) x*g x + 2*deriv f x*deriv g x + f x*deriv (deriv g) x := by
  have hd : deriv (fun y => f y * g y) =ᶠ[𝓝 x]
      (fun y => deriv f y*g y + f y*deriv g y) := by
    filter_upwards [hf.eventually (by norm_num),hg.eventually (by norm_num)] with y hy hz
    exact ((has_first hy).mul (has_first hz)).deriv
  refine hd.deriv_eq.trans ?_
  convert! (((has_second hf).mul (has_first hg)).add
    ((has_first hf).mul (has_second hg))).deriv using 1
  ring

lemma second_sub (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    deriv (deriv (fun y => f y - g y)) x =
      deriv (deriv f) x - deriv (deriv g) x := by
  have hd : deriv (fun y => f y - g y) =ᶠ[𝓝 x] (deriv f - deriv g) := by
    filter_upwards [hf.eventually (by norm_num),hg.eventually (by norm_num)] with y hy hz
    exact ((has_first hy).sub (has_first hz)).deriv
  exact hd.deriv_eq.trans ((has_second hf).sub (has_second hg)).deriv

lemma second_comp (hf : ContDiff ℝ 2 f) (hg : ContDiffAt ℝ 2 g x) :
    deriv (deriv (fun y => f (g y))) x =
      deriv (deriv f) (g x)*(deriv g x)^2 + deriv f (g x)*deriv (deriv g) x := by
  have hd : deriv (fun y => f (g y)) =ᶠ[𝓝 x]
      (fun y => deriv f (g y)*deriv g y) := by
    filter_upwards [hg.eventually (by norm_num)] with y hy
    exact ((has_first hf.contDiffAt).comp y (has_first hy)).deriv
  refine hd.deriv_eq.trans ?_
  convert! (((has_second hf.contDiffAt).comp x (has_first hg)).mul
    (has_second hg)).deriv using 1
  simp only [Function.comp_apply]
  ring

lemma second_div_mul (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    (hne : g x ≠ 0) :
    let R := fun y => f y / g y
    deriv (deriv f) x =
      deriv (deriv R) x*g x + 2*deriv R x*deriv g x + R x*deriv (deriv g) x := by
  have he : f =ᶠ[𝓝 x] (fun y => (f y/g y)*g y) :=
    (hg.continuousAt.eventually_ne hne).mono fun _ h => (div_mul_cancel₀ _ h).symm
  exact he.deriv.deriv_eq.trans (second_mul (hf.div hg hne) hg)

namespace Parabolic

variable {g : Medium} {v : Scalar} (p : Parabolic S T g v u)
include p

lemma time (ht : t ∈ Ioo 0 (S*T)) (x : ℝ) :
    HasDerivAt (fun r => u r x) (dxx u t x + reaction g (t/T) (u t x)) t :=
  (p.path.time p.first (Ioo_subset_Ioc_self ht) x).hasDerivAt (Ioc_mem_nhds ht.1 ht.2)

lemma time_dx (ht : t ∈ Ioo 0 (S*T)) (x : ℝ) :
    HasDerivAt (fun r => dx u r x)
      (dxx (dx u) t x + reactionD g (t/T) (u t x)*dx u t x) t := by
  have he := p.first.time p.second (Ioo_subset_Ioc_self ht) x
  rw [show dx (forcing (reaction g) T u) t x = _ from
    (p.force_deriv (Ioo_subset_Ioc_self ht) x).deriv] at he
  exact he.hasDerivAt (Ioc_mem_nhds ht.1 ht.2)

lemma anti_second (ht : t ∈ Ioc 0 (S*T)) (x : ℝ) :
    deriv (deriv (fun y => -dx u t y)) x = -dxx (dx u) t x := by
  have he : deriv (fun y => -dx u t y) =
      fun y => -deriv (dx u t) y := funext fun y => ((p.first.diff ht y).hasDerivAt.neg).deriv
  rw [he]
  exact ((p.second.diff ht x).hasDerivAt.neg).deriv

end Parabolic

end FrontSelection
