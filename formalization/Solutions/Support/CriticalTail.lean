module

public import Solutions.Support.CriticalPhase

/-! # The normalized least wave on the strictly subcritical branch -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

namespace RapidPair

open Tail

variable {a b : ℝ} {h : Scalar} {p : ℝ × Scalar} (H : Perturbation a b h)
  (hp : RapidPair a b h p)
include H hp

lemma comparison {q : ℝ × Scalar} {P : Scalar} {c : ℝ}
    (H' : Perturbation a (Real.sqrt a) h) (hq : RapidPair a (Real.sqrt a) h q) (hinc : p.1 < q.1)
    (hq' : SlopeODE (perturbed a q.1 h) 0 c q.2)
    (hd : SlopeODE (perturbed a p.1 h) 0 c P) (ht : Tendsto P atTop (𝓝 (Real.sqrt a))) :
    ComparedSlopes (Real.sqrt a) (2*(q.1^2-p.1^2)) P q.2
      (fun y => perturbed a p.1 h 0 (logistic y)) := by
  have hg := hp.frozen H
  have he := Real.sq_sqrt H.nonneg
  have hsq : p.1^2 < q.1^2 := pow_lt_pow_left₀ hinc hp.1.le (by decide)
  refine ⟨H'.1,by linarith only [hsq],hd.pos,hq.slope_pos,hd.cont,ht,hq.limit H'.1,?_,
    hq.half H'.1,?_,?_,?_⟩
  · rw [he]
    have heq : perturbed a p.1 h 0 0 = a := H.growth _ _
    conv_rhs => rw [← heq]
    exact (hg.cont 0 (left_mem_Icc.mpr zero_le_one)).tendsto.comp logistic_top_within
  · rw [he]
    apply half_error (k := 2*p.1^2+b^2/20)
    intro y
    rw [perturbed,abs_le]
    have hh := abs_le.mp (H.small (logistic_unit y))
    have hu := mul_nonneg (sq_nonneg p.1) (logistic_pos y).le
    constructor <;> linarith only [hh.1,hh.2,hu]
  · have hl : leftRoot (perturbed a p.1 h) 0 c < leftRoot (perturbed a q.1 h) 0 c := by
      unfold leftRoot
      have hpos := hg.pos (right_mem_Ioc.mpr zero_lt_one)
      apply div_lt_div_of_pos_right _ (by norm_num)
      apply sub_lt_sub_right
      apply Real.sqrt_lt_sqrt (by positivity)
      unfold perturbed
      linarith only [hsq]
    exact (hd.left_limit hg).eventually_lt (hq'.left_limit (hq.frozen H')) hl
  intro y
  have h₁ := hd.pos y
  have h₂ := hq.slope_pos y
  convert! (hq'.2 y).sub (hd.2 y) using 1
  unfold perturbed
  field_simp
  ring


lemma least_tail (hlt : b^2 < a) :
    let g := perturbed a p.1 h
    let W := profile g 0 (leastSpeed g 0)
    Wave g 0 (leastSpeed g 0) W ∧
      ∃ K > (0 : ℝ), Tendsto (fun x => W x / (K*x*Real.exp (-Real.sqrt a*x))) atTop (𝓝 1) := by
  intro g W
  have hg : Frozen g 0 := hp.frozen H
  have hw : Wave g 0 (leastSpeed g 0) W := hg.profile_wave le_rfl
  refine ⟨hw,?_⟩
  obtain ⟨H',q,hq,hinc,hq'⟩ := critical_data H hp hlt
  have ha : growth g 0 = a := H.growth p.1 0
  have hc : leastSpeed g 0 = 2*Real.sqrt a := by
    have he := (hp.branch H).2.2
    change leastSpeed g 0 = if growth g 0 ≤ b^2 then _ else _ at he
    rwa [ha,ite_eq_right hlt.not_ge] at he
  have ht : Tendsto (movingSlope g 0 (leastSpeed g 0)) atTop (𝓝 (Real.sqrt a)) := by
    have he := hg.star_top
    rw [leastSlope,hg.frozen_eq le_rfl,betaStar,nuPlus,ha,hc,
      show (2*Real.sqrt a)^2-4*a = 0 by nlinarith only [Real.sq_sqrt H.nonneg],
      Real.sqrt_zero,add_zero,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at he
    rwa [hc]
  rw [← hc] at hq'
  have hh := hp.comparison H H' hq hinc hq' (hw.slope hg) ht
  obtain ⟨K,hK,hv⟩ := hh.linear_tail
  exact ⟨K,hK,normalized (f := fun x => x) hg hw (hw.slope hg) hK hv⟩

end RapidPair

end FrontSelection
