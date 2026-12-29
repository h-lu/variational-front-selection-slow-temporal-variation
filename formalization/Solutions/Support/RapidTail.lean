module

public import Solutions.Support.TailCalculus

/-! # Conversion from height to space and the normalized rapid-wave tail -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

namespace Tail

variable {P W f : Scalar} {s c b K : ℝ} {g : Medium}

lemma normalized (hg : Frozen g s) (hw : Wave g s c W) (hp : SlopeODE g s c P)
    (hK : 0 < K) (ht : Tendsto (fun y => Real.exp (b*spatial P y-y) / f (spatial P y))
      atTop (𝓝 K)) :
    Tendsto (fun x => W x / (K*f x*Real.exp (-b*x))) atTop (𝓝 1) := by
  have hu := (((logistic_top.const_sub 1).mul ht).div_const K).comp hw.height_top
  rw [sub_zero,one_mul,div_self hK.ne'] at hu
  refine hu.congr' (Eventually.of_forall fun x => ?_)
  have hpos := (hw.range x).1
  have hl := sub_pos.mpr (hw.range x).2
  simp only [Function.comp_apply,logistic_height (hw.range x),hg.slope_unique hp,hw.coordinate hg x]
  rw [Real.exp_sub,height,Real.exp_log (div_pos hl hpos),neg_mul,Real.exp_neg]
  by_cases hfx : f x = 0
  · simp [hfx]
  field_simp

end Tail

namespace RapidPair

open Tail
variable {a b : ℝ} {h : Scalar} {p : ℝ × Scalar} (H : Perturbation a b h) (hp : RapidPair a b h p)
include hp

lemma half (hb : 0 < b) : Tendsto (fun y => (p.2 y-b)*wt y) atTop (𝓝 0) :=
  half_error (k := b*(3/100)) fun y => (hp.deviation hb y).trans_eq (by ring)

include H

lemma spatial_limit : ∃ K, Tendsto (fun y => b*spatial p.2 y-y) atTop (𝓝 K) := by
  have hd (y : ℝ) : HasDerivAt (fun z => b*spatial p.2 z-z) ((b-p.2 y)/p.2 y) y := by
    convert! ((spatial_deriv hp.2.1.cont hp.slope_pos y).const_mul b).sub
      (hasDerivAt_id' y) using 1
    have := hp.slope_pos y
    field_simp
  apply limit_of_deriv hd
  have ht := (hp.half H.1).neg.div (hp.limit H.1) H.1.ne'
  rw [neg_zero,zero_div] at ht
  exact ht.congr' (Eventually.of_forall fun y => by rw [Pi.div_apply]; ring)

lemma normalized_tail (hw : Wave (perturbed a p.1 h) 0 (b+a/b)
    (profile (perturbed a p.1 h) 0 (b+a/b))) :
    ∃ K > (0 : ℝ), Tendsto (fun x => profile (perturbed a p.1 h) 0 (b+a/b) x /
      (K * Real.exp (-b*x))) atTop (𝓝 1) := by
  obtain ⟨K,ht⟩ := hp.spatial_limit H
  exact ⟨Real.exp K,Real.exp_pos _,by simpa using
    (normalized (b := b) (f := fun _ => 1) (hp.frozen H) hw hp.2.1 (Real.exp_pos K)
      (by simpa using ht.rexp))⟩

end RapidPair

end FrontSelection
