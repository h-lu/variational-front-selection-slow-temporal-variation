module

public import Solutions.Support.KatoLaw
public import Solutions.Support.RightStrip
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Comparison waves with sufficient decay of the frozen source -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {S s a c z y d m : ℝ} {g : Medium} {Q : Scalar} {one : Bool}

lemma cutoff_nonempty : ∃ χ, Cutoff χ := by
  refine ⟨fun y => Real.smoothTransition (2*y-1),Real.smoothTransition.contDiff.comp (by fun_prop),
    fun x y h => Real.smoothTransition.monotone (by linarith),?_,?_⟩
  · exact fun x hx => Real.smoothTransition.zero_of_nonpos (by linarith)
  exact fun x hx => Real.smoothTransition.one_of_one_le (by linarith)

lemma SlopeODE.c2 (h : SlopeODE g s c Q) (hf : Frozen g s) : ContDiff ℝ 2 Q := by
  have hQ := h.c1 hf
  obtain ⟨S,hg,hs⟩ := hf
  have h₁ : ContDiff ℝ 1 (fun y => g s (logistic y)) :=
    ((hg.2.1 _ hs).1.of_le (by decide : (1 : ℕ∞ω) ≤ 2)).comp_contDiff (logistic_smooth 1) logistic_unit
  have h₂ : ContDiff ℝ 1 skew := contDiff_const.sub (contDiff_const.mul (logistic_smooth 1))
  refine (contDiff_succ_iff_deriv (n := 1)).mpr ⟨fun _ => (h.2 _).differentiableAt,by simp,?_⟩
  rw [show deriv Q = _ from funext fun y => (h.2 y).deriv]
  exact ((h₂.mul hQ).add (h₁.div hQ (fun _ => (h.pos _).ne'))).sub contDiff_const

lemma SlopeODE.deriv_bound (h : SlopeODE g s c Q) (hf : Frozen g s)
    (hm : 0 < m) (hl : ∀ y, m ≤ Q y) :
    ∃ C > (0:ℝ), ∀ y, |deriv Q y| ≤ C := by
  obtain ⟨S,hg,hs⟩ := hf
  obtain ⟨D,hD,hd⟩ := field_bound hg.continuous
  obtain ⟨B,hb⟩ := h.1
  have hB := (h.pos 0).trans_le (hb 0).2
  refine ⟨B+D/m+|c|,by positivity,fun y => ?_⟩
  rw [(h.2 y).deriv]
  refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) le_rfl)
  rw [abs_mul,abs_div,abs_of_pos (h.pos _)]
  exact add_le_add ((mul_le_of_le_one_left (h.pos _).le (skew_abs _)).trans (hb _).2)
    (div_le_div₀ hD.le (hd _ hs _ (logistic_unit _)) hm (hl _))

structure TestingWave (g : Medium) (s : ℝ) (one : Bool) (Q : Scalar) : Prop where
  ode : ∃ c, SlopeODE g s c Q
  floor : ∃ m > (0:ℝ), ∀ y, m ≤ Q y
  decay : one = true → ∃ C > (0:ℝ), ∃ ρ > (0:ℝ),
    ∀ᶠ y in atTop, |deriv Q y| ≤ C*Real.exp (-ρ*y)

lemma Frozen.star_test (h : Frozen g s) : TestingWave g s false (leastSlope g s) :=
  ⟨⟨_,h.star⟩,h.star_floor,by simp⟩

lemma Frozen.faster_test (h : Frozen g s) (ha : 0 < growth g s) (hc : leastSpeed g s < c) :
    TestingWave g s true (frozenSlope g s c) := by
  have hp := h.slope hc.le
  refine ⟨⟨_,hp⟩,positive_infimum (h.left_pos _) (nuMinus_pos ha (h.least_lower.trans hc.le))
    hp.cont hp.pos (hp.left_limit h) (h.faster_top hc),?_⟩
  intro _
  obtain ⟨C,hC,ρ,hr,_,hh⟩ := h.faster_ends ha hc
  exact ⟨C,hC,ρ,hr,hh.mono fun y hy => (le_add_of_nonneg_left (abs_nonneg _)).trans hy⟩

lemma jac_small (y : ℝ) : jac y ≤ Real.exp (-y) ∧ jac y ≤ 1 := by
  have h : jac y ≤ logistic y := mul_le_of_le_one_right (logistic_pos y).le
    (sub_le_self _ (logistic_pos y).le)
  exact ⟨h.trans (logi_bound _),h.trans (logistic_lt y).le⟩


namespace TestingWave

variable (h : TestingWave g s one Q)
include h

lemma smooth (hf : Frozen g s) : ContDiff ℝ 2 Q := h.ode.choose_spec.c2 hf

lemma ceiling : ∃ C > (0:ℝ), ∀ y, Q y ≤ C := by
  obtain ⟨C,hC⟩ := h.ode.choose_spec.1
  exact ⟨C,(hC 0).1.trans_le (hC 0).2,fun _ => (hC _).2⟩

lemma pos (y : ℝ) : 0 < Q y := h.ode.choose_spec.pos y

lemma small_exponents (hf : Frozen g s) :
    ∀ᶠ γ in 𝓝[>] (0:ℝ), ∃ C > (0:ℝ), ∀ y,
      referenceWeight one γ y*(jac y+|deriv Q y|) ≤ C*Real.exp (-γ*|y|) := by
  obtain ⟨m,hm,h₀⟩ := h.floor
  obtain ⟨M,hM,h₁⟩ := h.ode.choose_spec.deriv_bound hf hm h₀
  have hb (y) := add_le_add (jac_small y).2 (h₁ y)
  by_cases he : one = false
  · exact Eventually.of_forall fun γ => ⟨1+M,by positivity,fun y => by
      rw [he,referenceWeight,ite_eq_right (by simp),mul_comm]
      exact mul_le_mul_of_nonneg_right (hb y) (Real.exp_pos _).le⟩
  have he' : one = true := by cases one <;> simp_all
  obtain ⟨C,hC,ρ,hr,h₂⟩ := h.decay he'
  obtain ⟨Y,h₃'⟩ := ((eventually_ge_atTop (0:ℝ)).and h₂).exists_forall_of_atTop
  have hY := (h₃' Y le_rfl).1
  have h₃ (y) (h : Y ≤ y) := (h₃' y h).2
  filter_upwards [Ioo_mem_nhdsGT (lt_min (half_pos one_pos) (half_pos hr))] with γ hγ
  have hg := hγ.1
  obtain ⟨hg₁,hg₂⟩ := lt_min_iff.mp hγ.2
  let D := (1+M)*Real.exp (2*γ*Y)
  have hD : 0 < D := by unfold D; positivity
  have h₄ : 1+M ≤ D := le_mul_of_one_le_right (by positivity)
    (Real.one_le_exp_iff.mpr (by positivity))
  refine ⟨D+(1+C),by positivity,fun y => ?_⟩
  rw [he',referenceWeight,ite_eq_left rfl]
  rcases le_total y 0 with hy|hy
  · rw [abs_of_nonpos hy,neg_mul_neg,mul_comm]
    exact mul_le_mul_of_nonneg_right ((hb y).trans
      (h₄.trans (le_add_of_nonneg_right (by positivity)))) (Real.exp_pos _).le
  rw [abs_of_nonneg hy,mul_comm]
  rcases le_total y Y with he|he
  · refine (mul_le_mul_of_nonneg_right (hb y) (Real.exp_pos _).le).trans
      (le_trans ?_ (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (a := D) (show 0 ≤ 1+C by positivity)) (Real.exp_pos _).le))
    unfold D
    rw [mul_assoc,← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by linarith only [mul_le_mul_of_nonneg_left he hg.le])) (by positivity)
  have h₅ : jac y ≤ Real.exp (-2*γ*y) :=
    (jac_small y).1.trans (Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right hg₁.le hy]))
  have h₆ : |deriv Q y| ≤ C*Real.exp (-2*γ*y) :=
    (h₃ y he).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      linarith only [mul_le_mul_of_nonneg_right hg₂.le hy])) hC.le)
  have h₇ := add_le_add h₅ h₆
  rw [← one_add_mul] at h₇
  refine (mul_le_mul_of_nonneg_right h₇ (Real.exp_pos _).le).trans ?_
  rw [mul_assoc,← Real.exp_add,show -2*γ*y+γ*y = -γ*y by ring]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hD.le) (Real.exp_pos _).le

end TestingWave

end FrontSelection
