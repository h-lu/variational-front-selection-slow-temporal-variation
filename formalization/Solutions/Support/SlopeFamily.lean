module

public import Solutions.Support.SlopeConvergence
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Smooth blending of bounded positive slopes -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

structure SlopeFamily (P : Field) : Prop where
  cont : Continuous (Function.uncurry P)
  space : ∀ s, ContDiff ℝ 1 (P s)
  time : ∀ y, Differentiable ℝ (fun s => P s y)
  partial_cont : ∀ s, Continuous (fun y => deriv (fun r => P r y) s)
  bounds : ∃ m > (0:ℝ), ∃ C > (0:ℝ), ∀ s y,
    P s y ∈ Icc m C ∧ |dx P s y| ≤ C ∧ |deriv (fun r => P r y) s| ≤ C

variable {u v p q s y A B : ℝ} {P Q : Field} {f w : Scalar} {g : Medium}

lemma SlopeFamily.pos (hp : SlopeFamily P) (s y : ℝ) : 0 < P s y := by
  obtain ⟨m,hm,C,_,h⟩ := hp.bounds
  exact hm.trans_le (h _ _).1.1

lemma SlopeFamily.one : SlopeFamily (fun _ _ => 1) :=
  ⟨continuous_const,fun _ => contDiff_const,fun _ => differentiable_const _,
    fun _ => by simp; fun_prop,1,one_pos,1,one_pos,by simp [dx]⟩

lemma Frozen.family (hg : Frozen g s) : SlopeFamily (fun _ => leastSlope g s) := by
  refine ⟨hg.star.cont.comp continuous_snd,fun _ => hg.star.c1 hg,
    fun _ => differentiable_const _,fun _ => by simp; fun_prop,?_⟩
  obtain ⟨m,hm,h⟩ := hg.star_floor
  obtain ⟨M,hM⟩ := hg.star.1
  obtain ⟨S,hS,hs⟩ := hg
  have hG := hS.frozen hs
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := 0) (b := 1)).exists_bound_of_continuousOn
    (hS.2.1 _ hs).1.continuousOn
  have hc : 0 ≤ C := (norm_nonneg _).trans (hC _ (left_mem_Icc.mpr zero_le_one))
  have h₁ := hG.least_pos
  have h₂ := (hG.star.pos 0).trans_le (hM 0).2
  refine ⟨m,hm,M+C/m+leastSpeed g s,by positivity,fun t y =>
    ⟨⟨h y,(hM y).2.trans (by linarith [div_nonneg hc hm.le])⟩,?_,by simp; positivity⟩⟩
  have h₃ : |skew y * leastSlope g s y| ≤ M := by
    rw [abs_mul,abs_of_pos (hG.star.pos y)]
    exact (mul_le_of_le_one_left (hG.star.pos y).le (skew_abs _)).trans (hM y).2
  have h₄ : |g s (logistic y) / leastSlope g s y| ≤ C/m := by
    rw [abs_div,abs_of_pos (hG.star.pos y)]
    exact div_le_div₀ hc (by rw [← Real.norm_eq_abs]; exact hC _ (logistic_unit _)) hm (h y)
  rw [dx,(hG.star.2 y).deriv]
  exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h₃ h₄)) (abs_of_pos h₁).le)

def mix (w u v : ℝ) := (1-w)*u + w*v

lemma mix_lower {w : ℝ} (hw : w ∈ unitI) (hu : A ≤ u) (hv : A ≤ v) : A ≤ mix w u v := by
  unfold mix
  nlinarith only [mul_nonneg (sub_nonneg.mpr hw.2) (sub_nonneg.mpr hu),
    mul_nonneg hw.1 (sub_nonneg.mpr hv)]

lemma mix_bounds {w : ℝ} (hw : w ∈ unitI) (hu : u ∈ Icc A B) (hv : v ∈ Icc A B) :
    mix w u v ∈ Icc A B := by
  unfold mix
  constructor
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hw.2) (sub_nonneg.mpr hu.1),
      mul_nonneg hw.1 (sub_nonneg.mpr hv.1)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hw.2) (sub_nonneg.mpr hu.2),
    mul_nonneg hw.1 (sub_nonneg.mpr hv.2)]

def blend (w : Scalar) (P Q : Field) (s y : ℝ) := mix (w s) (P s y) (Q s y)

lemma blend_dx (hp : SlopeFamily P) (hq : SlopeFamily Q) (w : Scalar) (s y : ℝ) :
    dx (blend w P Q) s y = mix (w s) (dx P s y) (dx Q s y) :=
  (((hp.space s).differentiable one_ne_zero y).hasDerivAt.const_mul (1-w s)).add
    (((hq.space s).differentiable one_ne_zero y).hasDerivAt.const_mul (w s)) |>.deriv

lemma blend_dt (hp : SlopeFamily P) (hq : SlopeFamily Q) (hw : Differentiable ℝ w) (s y : ℝ) :
    deriv (fun r => blend w P Q r y) s =
      mix (w s) (deriv (fun r => P r y) s) (deriv (fun r => Q r y) s) +
      deriv w s * (Q s y - P s y) := by
  refine ((((hw s).hasDerivAt.const_sub 1).mul (hp.time y s).hasDerivAt).add
    ((hw s).hasDerivAt.mul (hq.time y s).hasDerivAt)).deriv.trans ?_
  dsimp only [mix]
  ring

structure BlendWeight (w : Scalar) : Prop where
  smooth : ContDiff ℝ 1 w
  range : ∀ t, w t ∈ unitI
  bound : ∃ L > (0:ℝ), ∀ t, |deriv w t| ≤ L

lemma mix_abs {w : ℝ} (hw : w ∈ unitI) (hu : |u| ≤ A) (hv : |v| ≤ B) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    |mix w u v| ≤ A+B := by
  have ha := le_add_of_nonneg_right (a := A) hB
  have hb := le_add_of_nonneg_left (a := B) hA
  exact abs_le.mpr (mix_bounds hw (abs_le.mp (hu.trans ha)) (abs_le.mp (hv.trans hb)))

lemma SlopeFamily.blend (hp : SlopeFamily P) (hq : SlopeFamily Q) (hw : BlendWeight w) :
    SlopeFamily (FrontSelection.blend w P Q) := by
  have hd := hw.smooth.differentiable one_ne_zero
  have hc := hw.smooth.continuous.comp (continuous_fst (Y := ℝ))
  refine ⟨((continuous_const.sub hc).mul hp.cont).add (hc.mul hq.cont),
    fun s => (contDiff_const.mul (hp.space s)).add (contDiff_const.mul (hq.space s)),
    fun y => ((differentiable_const _ |>.sub hd).mul (hp.time y)).add (hd.mul (hq.time y)),?_,?_⟩
  · intro s
    simp only [blend_dt hp hq hd,mix]
    exact ((continuous_const.mul (hp.partial_cont s)).add
      (continuous_const.mul (hq.partial_cont s))).add
        (continuous_const.mul ((hq.space s).continuous.sub (hp.space s).continuous))
  obtain ⟨m,hm,C,hC,h₁⟩ := hp.bounds
  obtain ⟨n,hn,D,hD,h₂⟩ := hq.bounds
  obtain ⟨L,hL,h₃⟩ := hw.bound
  have he : C+D ≤ C+D+L*(D+C) := le_add_of_nonneg_right (by positivity)
  refine ⟨min m n,lt_min hm hn,C+D+L*(D+C),by positivity,fun s y => ?_⟩
  obtain ⟨hp',hp₁,hp₂⟩ := h₁ s y
  obtain ⟨hq',hq₁,hq₂⟩ := h₂ s y
  have hp₃ := (abs_of_pos (hm.trans_le hp'.1)).trans_le hp'.2
  have hq₃ := (abs_of_pos (hn.trans_le hq'.1)).trans_le hq'.2
  refine ⟨mix_bounds (hw.range s)
    ((Icc_subset_Icc (min_le_left m n) ((le_add_of_nonneg_right hD.le).trans he)) hp')
    ((Icc_subset_Icc (min_le_right m n) ((le_add_of_nonneg_left hC.le).trans he)) hq'),?_,?_⟩
  · rw [blend_dx hp hq]
    exact (mix_abs (hw.range s) hp₁ hq₁ hC.le hD.le).trans he
  rw [blend_dt hp hq hd]
  refine (abs_add_le _ _).trans (add_le_add (mix_abs (hw.range s) hp₂ hq₂ hC.le hD.le) ?_)
  rw [abs_mul]
  exact mul_le_mul (h₃ s) ((abs_sub _ _).trans (add_le_add hq₃ hp₃)) (abs_nonneg _) hL.le

end FrontSelection
