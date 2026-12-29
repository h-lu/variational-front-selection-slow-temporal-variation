module

public import Solutions.Support.BackwardHeat

/-! # Preservation of the determinant sign by a common linear potential -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

structure LinearPair (b L : ℝ) (k : Field) (v z : Scalar) (u w : Field) : Prop where
  pos : 0 < L
  coeff : StripData 0 b L k
  nonneg : ∀ t ∈ Ioc 0 b, ∀ x, 0 ≤ k t x
  first : ∃ M, BoundedData M v
  second : ∃ N, BoundedData N z
  left : ∃ M, StripData 0 b M u
  right : ∃ N, StripData 0 b N w
  eq_left : HeatFlow 0 b v (linearForce k u) u
  eq_right : HeatFlow 0 b z (linearForce k w) w
  initial : ∀ x y, x ≤ y → 0 ≤ detPair v z x y

namespace LinearPair

variable {b L A : ℝ} {v z : Scalar} {u w k : Field}
    (p : LinearPair b L k v z u w)
include p

lemma improve (hA : 0 ≤ A)
    (hh : ∀ t ∈ Ioc 0 b, ∀ x y, x ≤ y → -(A*Real.exp (4*L*t)) ≤ detPair (u t) (w t) x y) :
    ∀ t ∈ Ioc 0 b, ∀ x y, x ≤ y → -(A/2*Real.exp (4*L*t)) ≤ detPair (u t) (w t) x y := by
  intro t ht x y hxy
  let U := backward v (linearForce k u) t
  let W := backward z (linearForce k w) t
  let P := fun r => detPair (U r) (W r) x y + A/2*Real.exp (4*L*r)
  obtain ⟨M,hM⟩ := p.left
  obtain ⟨N,hN⟩ := p.right
  obtain ⟨M',hv⟩ := p.first
  obtain ⟨N',hz⟩ := p.second
  have hf : StripData 0 b (L*M) (linearForce k u) := p.coeff.mul hM
  have hg : StripData 0 b (L*N) (linearForce k w) := p.coeff.mul hN
  have hc : ContinuousOn P (Icc 0 t) := by
    apply ContinuousOn.add
    · exact ((backward_cont v hf ht x).mul (backward_cont z hg ht y)).sub
        ((backward_cont z hg ht x).mul (backward_cont v hf ht y))
    exact continuousOn_const.mul ((continuousOn_const.mul continuousOn_id).rexp)
  have hd (r : ℝ) (hr : r ∈ Ioo 0 t) : ∃ d ≥ (0 : ℝ), HasDerivAt P d r := by
    have hu := backward_diff v hf ht hr
    have hw := backward_diff z hg ht hr
    have he := (((hasDerivAt_id' r).const_mul (4*L)).exp).const_mul (A/2)
    refine ⟨_,?_,(((hu x).mul (hw y)).sub ((hw x).mul (hu y))).add he⟩
    have hr' := open_time ht hr
    have hb := det_source_bound (sub_pos.mpr hr.2) hxy
      (mul_nonneg hA (Real.exp_pos (4*L*r)).le) (p.coeff.data hr') (p.nonneg _ hr')
      (hM.data hr') (hN.data hr') (hh _ hr')
    rw [p.eq_left.inside_back hv hf ht hr,p.eq_right.inside_back hz hg ht hr]
    simp only [detPair] at hb
    unfold linearForce
    linarith only [hb]
  have hm : MonotoneOn P (Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc
    · rw [interior_Icc]
      intro r hr
      obtain ⟨_,_,h⟩ := hd _ hr
      exact h.differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro r hr
    obtain ⟨d,h,h'⟩ := hd _ hr
    exact h'.deriv.symm ▸ h
  have hi : 0 ≤ detPair (heat t v) (heat t z) x y := by
    simpa using (HeatTensor.det ht.1 hv hz).order ht.1 hxy (A := 0) le_rfl
      (detPair_swap _ _) (detPair_swap _ _ x y) (by simpa using p.initial)
  have hh₀ : 0 ≤ P 0 := by
    have he (v : Scalar) (f : Field) : backward v f t 0 = heat t v := by
      funext z; simp [backward]
    unfold P U W
    rw [he,he]
    exact add_nonneg hi (by positivity)
  have hj := hh₀.trans (hm (left_mem_Icc.mpr ht.1.le) (right_mem_Icc.mpr ht.1.le) ht.1.le)
  unfold P U W at hj
  rw [p.eq_left.end_back ht,p.eq_right.end_back ht] at hj
  linarith

lemma order (t : ℝ) (ht : t ∈ Ioc 0 b) (x y : ℝ) (hxy : x ≤ y) :
    0 ≤ detPair (u t) (w t) x y := by
  obtain ⟨M,hM⟩ := p.left
  obtain ⟨N,hN⟩ := p.right
  have hm := (hM.data ht).nonneg
  have hn := (hN.data ht).nonneg
  have h (i : ℕ) : ∀ r ∈ Ioc 0 b, ∀ x y, x ≤ y →
      -(2*M*N*(1/2:ℝ)^i*Real.exp (4*L*r)) ≤ detPair (u r) (w r) x y := by
    induction i with
    | zero =>
      intro r hr x y _
      rw [pow_zero,mul_one]
      have hf (a b : ℝ) : |u r a*w r b| ≤ M*N := by
        rw [abs_mul]; exact mul_le_mul (hM.bound _ hr _) (hN.bound _ hr _) (abs_nonneg _) hm
      have he := Real.one_le_exp_iff.mpr (mul_nonneg (mul_pos (by norm_num) p.pos).le hr.1.le :
        0 ≤ 4*L*r)
      unfold detPair
      linarith only [abs_le.mp (hf x y),abs_le.mp (hf y x),
        le_mul_of_one_le_right (mul_nonneg (mul_nonneg (by norm_num) hm) hn : 0 ≤ 2*M*N) he]
    | succ n ih =>
      rw [pow_succ,← mul_assoc,mul_one_div]
      exact p.improve (by positivity) ih
  have he : Tendsto (fun n : ℕ => -(2*M*N*(1/2:ℝ)^n*Real.exp (4*L*t))) atTop (𝓝 0) := by
    simpa using (((tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (1/2:ℝ) by norm_num)
      (by norm_num)).const_mul (2*M*N)).mul_const (Real.exp (4*L*t))).neg
  exact le_of_tendsto he (Eventually.of_forall fun n => h n _ ht x y hxy)

end LinearPair

end FrontSelection
