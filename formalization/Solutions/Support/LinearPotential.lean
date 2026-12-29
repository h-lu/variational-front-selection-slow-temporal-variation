module

public import Solutions.Support.ReactionSecant

/-! # Linear heat evolution in a bounded space-time potential -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {b L M N t : ℝ} {v : Scalar} {k u : Field}

namespace Picard

def linearStep (L : ℝ) (k : Field) (v : Scalar) (f : Space b) : Field :=
  fun t x => heat t v x + potential kernel 0 (linearForce k (lift L v f)) t x

lemma linear_data (hv : BoundedData M v) (hL : 0 < L) (hk : StripData 0 b L k)
    (f : Space b) : StripData 0 b
      (M + ∫ _r in Ioo 0 (b-0), 1*(L*(Real.exp (2*L*b)*‖f‖))) (linearStep L k v f) := by
  have hi : StripData 0 b M (fun t => heat t v) :=
    ⟨fun _ h => gaussian_bound.fixed hv h.1.1 continuous_fst.continuousWithinAt
      continuous_snd.continuousWithinAt,fun _ ht => hv.abs_heat ht.1⟩
  exact hi.add (gaussian_bound.potential_data constant_lag (hk.mul (lift_bdd hL v f)))

lemma linear_contraction (hv : BoundedData M v) (hL : 0 < L) (hk : StripData 0 b L k) :
    ContractingWith (1/2) (fun f => lower hL (linear_data hv hL hk f)) := by
  refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun f g => ?_⟩
  simp only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
  apply (BoundedContinuousFunction.dist_le (by positivity)).mpr
  rintro ⟨⟨t,x⟩,ht,hx⟩
  have ht' : t ∈ Ioc 0 b := ht
  rw [Real.dist_eq,lower_eq,lower_eq,← sub_div,abs_div,abs_of_pos (Real.exp_pos _),
    div_le_iff₀ (Real.exp_pos _)]
  dsimp only [linearStep]
  rw [add_sub_add_left_eq_sub,one_div,inv_mul_eq_div]
  have hf := hk.mul (lift_bdd hL v f)
  have hg := hk.mul (lift_bdd hL v g)
  refine potential_dist ht'.1 x hL dist_nonneg
    (fun _ hr => hf.data (open_time ht' hr)) (fun _ hr => hg.data (open_time ht' hr))
    (gaussian_bound.time_int constant_lag hf ht' x) (gaussian_bound.time_int constant_lag hg ht' x) ?_
  intro r hr y
  have hr' := open_time ht' hr
  rw [linearForce,linearForce,← mul_sub,abs_mul]
  exact mul_le_mul (hk.bound _ hr' _) (lift_dist L v f g hr' y) (abs_nonneg _) hL.le

lemma linear_solution (hv : BoundedData M v) (hL : 0 < L) (hk : StripData 0 b L k) :
    ∃ u N, StripData 0 b N u ∧ HeatFlow 0 b v (linearForce k u) u := by
  let P := fun f => lower hL (linear_data hv hL hk f)
  let f := ContractingWith.fixedPoint P (linear_contraction hv hL hk)
  have he : P f = f := (linear_contraction hv hL hk).fixedPoint_isFixedPt
  refine ⟨lift L v f,_,lift_bdd hL v f,?_⟩
  intro t ht x
  rw [sub_zero]
  change lift L v f t x = linearStep L k v f t x
  have hi := congrArg (fun q : Space b => q ⟨(t,x),ht,mem_univ _⟩) he
  change linearStep L k v f t x / Real.exp (2*L*t) = f _ at hi
  rw [lift_eq _ _ _ ht,← hi,mul_div_cancel₀ _ (Real.exp_pos _).ne']

end Picard

lemma linear_positive (hv₀ : ∀ x, 0 ≤ v x)
    (hL : 0 < L) (hk : StripData 0 b L k) (hk₀ : ∀ s ∈ Ioc 0 b, ∀ x, 0 ≤ k s x)
    (hu : StripData 0 b N u) (hf : HeatFlow 0 b v (linearForce k u) u)
    (ht : t ∈ Ioc 0 b) (x : ℝ) : heat t v x ≤ u t x := by
  have hz : StripData 0 b 0 (fun _ _ => 0) := ⟨continuousOn_const,by simp⟩
  have hh : ∀ s ∈ Ioc 0 b, ∀ y, -u s y ≤ 0 := by
    refine volterra_zero (u := fun s y => -u s y) hL (hu.data ht).nonneg
      (fun _ hr y => (neg_le_abs _).trans (hu.bound _ hr y)) ?_
    intro D hD he r hr y
    have hi : 0 ≤ heat r v y := integral_nonneg fun z => mul_nonneg (kernel_nonneg _ _) (hv₀ z)
    have hj : potential kernel 0 (fun _ _ => 0) r y = 0 := by simp [potential,convolve]
    have hq := hk.mul hu
    rw [hf _ hr,sub_zero]
    apply le_trans (show -(heat r v y + potential kernel 0 (linearForce k u) r y) ≤
        potential kernel 0 (fun _ _ => 0) r y - potential kernel 0 (linearForce k u) r y by
      rw [hj]; linarith)
    refine potential_cmp hr.1 y hL hD (fun _ hs => hz.data (open_time hr hs))
      (fun _ hs => hq.data (open_time hr hs))
      (gaussian_bound.time_int constant_lag hz hr y) (gaussian_bound.time_int constant_lag hq hr y) ?_
    intro s hs z
    have hs' := open_time hr hs
    rw [linearForce,zero_sub,← mul_neg]
    exact (mul_le_mul_of_nonneg_left (he _ hs' z) (hk₀ _ hs' _)).trans
      (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hk.bound _ hs' _)) (by positivity))
  rw [hf _ ht,sub_zero]
  exact le_add_of_nonneg_right (potential_nonneg _ _ _ _ (fun _ _ => kernel_nonneg _)
    (fun _ hr y => mul_nonneg (hk₀ _ (open_time ht hr) y)
      (neg_nonpos.mp (hh _ (open_time ht hr) y))))

end FrontSelection
