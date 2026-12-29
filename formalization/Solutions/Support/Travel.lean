module

public import Solutions.Support.LowerSolution

/-! # Derivatives of translated profiles with a time dependent multiplier -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {A X f : Scalar} {x t c d : ℝ}

def travel (A f X : Scalar) : Field := fun t x => A t*f (x-X t)

lemma travel_joint {a b : ℝ} (hA : ContinuousOn A (Icc a b))
    (hf : Continuous f) (hX : Continuous X) :
    ContinuousOn (Function.uncurry (travel A f X)) (Icc a b ×ˢ univ) :=
  (hA.comp (continuous_fst.continuousOn (s := Icc a b ×ˢ (univ : Set ℝ))) (fun _ h => h.1)).mul
    (hf.comp (continuous_snd.sub (hX.comp continuous_fst))).continuousOn

lemma travel_smooth (A X : Scalar) (hf : ContDiffAt ℝ 2 f (x-X t)) :
    ContDiffAt ℝ 2 (travel A f X t) x :=
  contDiffAt_const.mul (hf.comp x (contDiffAt_id.sub contDiffAt_const))

lemma travel_time (hA : HasDerivAt A d t) (hX : HasDerivAt X c t)
    (hf : ContDiffAt ℝ 2 f (x-X t)) :
    HasDerivAt (fun r => travel A f X r x)
      (d*f (x-X t) - A t*c*deriv f (x-X t)) t := by
  convert! hA.mul ((has_first hf).comp t (hX.const_sub x)) using 1
  simp only [Function.comp_apply]
  ring

lemma travel_second (A X : Scalar) (hf : ContDiffAt ℝ 2 f (x-X t)) :
    dxx (travel A f X) t x = A t*deriv (deriv f) (x-X t) := by
  have hc : ContDiffAt ℝ 2 (fun y => f (y-X t)) x :=
    hf.comp x (contDiffAt_id.sub contDiffAt_const)
  have he : deriv (fun y => f (y-X t)) =ᶠ[𝓝 x] fun y => deriv f (y-X t) := by
    have ha : ContinuousAt (fun y => y-X t) x := by fun_prop
    filter_upwards [ha.eventually (hf.eventually (by norm_num))] with y hy
    simpa using! ((has_first hy).comp y ((hasDerivAt_id' y).sub_const (X t))).deriv
  unfold dxx dx travel
  rw [scale_second hc,he.deriv_eq]
  congr 1
  simpa using! ((has_second hf).comp x ((hasDerivAt_id' x).sub_const (X t))).deriv

def originAt (v x a : ℝ) : ℝ → ℝ := fun t => x+v*(t-a)

@[fun_prop] lemma origin_cont (v x a : ℝ) : Continuous (originAt v x a) := by
  unfold originAt
  fun_prop

lemma origin_deriv (v x a t : ℝ) : HasDerivAt (originAt v x a) v t := by
  simpa only [mul_one] using! ((((hasDerivAt_id' t).sub_const a).const_mul v).const_add x)

end FrontSelection
