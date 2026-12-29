module

public import Solutions.Support.TimeSlide

/-! # Uniform dependence on the source over a fixed terminal window -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {H L M N δ : ℝ} {v : Scalar} {u w f k : Field}

def flowError (H L δ : ℝ) := 2*δ*Real.exp (2*(L+1)*H)

def flowGradError (H L δ : ℝ) :=
  (∫ r in Ioo 0 H, gradNorm r)*(L*flowError H L δ + δ)

lemma HeatFlow.stability (p : HeatFlow 0 H v f u) (q : HeatFlow 0 H v k w)
    (hf : StripData 0 H M f) (hk : StripData 0 H N k)
    (hb : ∀ r ∈ Ioc 0 H, ∀ y, |u r y - w r y| ≤ 1)
    (hL : 0 < L) (hδ : 0 ≤ δ)
    (he : ∀ r ∈ Ioc 0 H, ∀ y, |f r y - k r y| ≤ L*|u r y - w r y| + δ) :
    ∀ t ∈ Ioc 0 H, ∀ x, |u t x - w t x| ≤ flowError H L δ := by
  have hL' : 0 < L+1 := by positivity
  let e := fun t => Real.exp (2*(L+1)*t)
  have h₀ (r : ℝ) : 0 < e r := Real.exp_pos _
  have h₁ : ∀ t ∈ Ioc 0 H, ∀ x, |u t x - w t x| - 2*δ*e t ≤ 0 := by
    refine volterra_zero (u := fun t x => |u t x - w t x| - 2*δ*e t)
      hL' zero_le_one ?_ ?_
    · exact fun t ht x => (sub_le_self _ (mul_nonneg (by positivity) (h₀ t).le)).trans (hb t ht x)
    intro D hD h t ht x
    rw [p _ ht,q _ ht,add_sub_add_left_eq_sub,sub_le_iff_le_add]
    have hm := potential_dist ht.1 x hL' (show 0 ≤ D+2*δ by positivity)
      (fun r hr => hf.data (open_time ht hr)) (fun r hr => hk.data (open_time ht hr))
      (gaussian_bound.time_int constant_lag hf ht x)
      (gaussian_bound.time_int constant_lag hk ht x)
    refine (hm ?_).trans ?_
    · intro r hr y
      have hr' := open_time ht hr
      have hw : |u r y - w r y| ≤ (D+2*δ)*e r := by
        rw [add_mul]
        exact sub_le_iff_le_add.mp (h _ hr' y)
      have h₃ : δ ≤ (D+2*δ)*e r := (show δ ≤ D+2*δ by linarith).trans
        (le_mul_of_one_le_right (by positivity) (Real.one_le_exp_iff.mpr
          (mul_nonneg (by positivity) hr.1.le)))
      rw [add_mul L,one_mul]
      exact (he _ hr' y).trans (add_le_add (mul_le_mul_of_nonneg_left hw hL.le) h₃)
    change (D+2*δ)/2 * e t ≤ D/2 * e t + 2*δ*e t
    linarith only [mul_nonneg hδ (h₀ t).le]
  intro t ht x
  exact (sub_nonpos.mp (h₁ _ ht x)).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (by positivity))) (by positivity))

lemma HeatFlow.stability_c1 (p : HeatFlow 0 H v f u) (q : HeatFlow 0 H v k w) (hv : Trace v)
    (hf : StripData 0 H M f) (hk : StripData 0 H N k)
    (hb : ∀ r ∈ Ioc 0 H, ∀ y, |u r y - w r y| ≤ 1)
    (hH : 0 < H) (hL : 0 < L) (hδ : 0 ≤ δ)
    (he : ∀ r ∈ Ioc 0 H, ∀ y, |f r y - k r y| ≤ L*|u r y - w r y| + δ) (x : ℝ) :
    |u H x - w H x| ≤ flowError H L δ ∧
    |dx u H x - dx w H x| ≤ flowGradError H L δ := by
  have ha := p.stability q hf hk hb hL hδ he
  have ht := right_mem_Ioc.mpr hH
  refine ⟨ha H ht x,?_⟩
  have hd : StripData 0 H (L * flowError H L δ + δ) (fun r y => f r y - k r y) :=
    ⟨(hf.sub hk).cont, fun r hr y => (he r hr y).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left (ha r hr y) hL.le) δ)⟩
  have h := (p.sub q hv.bdd hv.bdd hf hk).space (hv.bdd.sub hv.bdd) hd ht x
  have hd' : HasDerivAt (fun y => u H y - w H y) (dx u H x - dx w H x) x :=
    ((p.space hv.bdd hf ht x).differentiableAt.hasDerivAt).sub
      (q.space hv.bdd hk ht x).differentiableAt.hasDerivAt
  rw [hd'.unique h]
  simpa only [convolve,sub_self,mul_zero,integral_zero,zero_add,sub_zero,integral_mul_const,
    flowGradError] using (dx_gaussian.potential_data gradNorm_int hd).bound _ ht x

end FrontSelection
