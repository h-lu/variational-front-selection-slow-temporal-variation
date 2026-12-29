module

public import Solutions.Support.HeatTangent
public import Solutions.Support.ExteriorHeat

/-! # Relative limits for moving heat averages and the tangent transfer -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {ι : Type*} {f : Filter ι} {U F G D τ : ι → ℝ} {η p : ℝ}

/-- Limits needed to transfer the heat tangent inequality. -/
lemma heat_ratios (hT : Tendsto τ f atTop) (hη : 0 < η)
    (hp : Tendsto (fun i => -Real.log (U i)/τ i) f (𝓝 p))
    (he : ∀ᶠ i in f, 0 < U i ∧
      |U i-F i| + |D i-G i| ≤ Real.exp (-η*τ i)*U i) :
    (∀ᶠ i in f, 0 < F i) ∧
      Tendsto (fun i => F i/U i) f (𝓝 1) ∧
      Tendsto (fun i => (G i-D i)/U i) f (𝓝 0) ∧
      Tendsto (fun i => -Real.log (F i)/τ i) f (𝓝 p) := by
  have ht := Real.tendsto_exp_atBot.comp (hT.const_mul_atTop_of_neg (neg_neg_of_pos hη))
  have hF : ∀ᶠ i in f, 0 < F i := by
    filter_upwards [he,ht.eventually (gt_mem_nhds zero_lt_one)] with i hi hj
    simp only [Function.comp_apply] at hj
    linarith only [hi.2,abs_nonneg (D i-G i),le_abs_self (U i-F i),
      mul_lt_mul_of_pos_right hj hi.1]
  have h : Tendsto (fun i => F i/U i) f (𝓝 1) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [he,ht.eventually (gt_mem_nhds hε)] with i hi hj
    rw [Real.dist_eq,div_sub_one hi.1.ne',abs_div,abs_of_pos hi.1,div_lt_iff₀ hi.1,abs_sub_comm]
    exact lt_of_le_of_lt ((le_add_of_nonneg_right (abs_nonneg _)).trans hi.2)
      (mul_lt_mul_of_pos_right hj hi.1)
  refine ⟨hF,h,?_,?_⟩
  · rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [he,ht.eventually (gt_mem_nhds hε)] with i hi hj
    rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hi.1,div_lt_iff₀ hi.1,abs_sub_comm]
    exact lt_of_le_of_lt ((le_add_of_nonneg_left (abs_nonneg _)).trans hi.2)
      (mul_lt_mul_of_pos_right hj hi.1)
  have hq := hp.sub ((h.log one_ne_zero).div_atTop hT)
  rw [sub_zero] at hq
  apply hq.congr'
  filter_upwards [hF,he] with i hi hj
  rw [Real.log_div hi.ne' hj.1.ne']
  ring

lemma tangent_transfer {T s h x d : ℝ} {a : Scalar} {u : Field}
    (hv : Trace (u ((s-h)*T))) (hT : 0 < T) (hh : 0 < h)
    (hu : 0 < u (s*T) (x*T)) (hf : 0 < lastHeat a u T s h (x*T)) :
    let H := lastHeat a u T s h
    let z := u (s*T) (x*T)
    H (x*T)/z * (-Real.log (H ((x+d)*T))/T - (-Real.log (H (x*T))/T) - d^2/(4*h)) +
      d*((deriv H (x*T)-dx u (s*T) (x*T))/z) ≤ d*logSlope u (s*T) (x*T) := by
  intro H z
  have he := last_log_tangent hv hT hh (A := a) rfl hf d
  refine (add_le_add_left (mul_le_mul_of_nonneg_left he (div_pos hf hu).le) _).trans_eq ?_
  unfold H z logSlope
  field_simp
  ring

end FrontSelection
