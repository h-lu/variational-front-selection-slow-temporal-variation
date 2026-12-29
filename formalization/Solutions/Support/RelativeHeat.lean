module

public import Solutions.Support.LocalRemainder

/-! # Relative error over the last physical time interval -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

/-- Pointwise approximation with an exponential relative error. Both the length
and the position are expressed in slow coordinates. -/
def HeatAccurate (a : Scalar) (u : Field) (T s h ξ η : ℝ) :=
  let w := u (s*T) (ξ*T)
  let f := lastHeat a u T s h
  0 < w ∧ DifferentiableAt ℝ f (ξ*T) ∧
    |w - f (ξ*T)| + |dx u (s*T) (ξ*T) - deriv f (ξ*T)| ≤ Real.exp (-η*T)*w

variable {S T s h ρ p q M C x η : ℝ} {g : Medium} {v : Scalar} {u : Field}

lemma linear_le_exp (hη : 0 < η) (C : ℝ) :
    ∀ᶠ t : ℝ in atTop, C*t ≤ Real.exp (η*t) := by
  have ht := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_id.const_mul_atTop hη)
  have hi := ht.const_mul (C/η)
  rw [mul_zero] at hi
  filter_upwards [hi.eventually (gt_mem_nhds zero_lt_one)] with t h
  simp only [Function.comp_apply,id_eq,pow_one,Real.exp_neg] at h
  rw [← mul_assoc,show C/η*(η*t) = C*t by field_simp,← div_eq_mul_inv,
    div_lt_iff₀ (Real.exp_pos _),one_mul] at h
  exact h.le

lemma relative_decay (hT : 0 < T)
    (hm : M*h ≤ η) (hp : q+3*η ≤ 2*p) (h₀ : 30*(h*T)*C ≤ Real.exp (η*T)) :
    30*(h*T)*(Real.exp (T*(M*h))*C)*Real.exp (-T*(2*p)) ≤
      Real.exp (-η*T)*Real.exp (-T*q) := by
  rw [show 30*(h*T)*(Real.exp (T*(M*h))*C) =
    30*(h*T)*C*Real.exp (T*(M*h)) by ring]
  have he := Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hm hT.le] :
    T*(M*h) ≤ η*T)
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul h₀ he (Real.exp_pos _).le (Real.exp_pos _).le) (Real.exp_pos _).le)
  rw [← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hp hT.le]

lemma HeatAccurate.weaken {a : Scalar} (ha : HeatAccurate a u T s h x η)
    (hT : 0 < T) {δ : ℝ} (hd : δ ≤ η) : HeatAccurate a u T s h x δ :=
  ⟨ha.1,ha.2.1,ha.2.2.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hd) hT.le)) ha.1.le)⟩

lemma Parabolic.heat_accurate (P : Parabolic S T g v u)
    (hs : s ∈ Ioc 0 S) (hh : h ∈ Ioo 0 s)
    (hM : ∀ z ∈ Icc 0 S, growth g z ≤ M) (hm : 0 ≤ M)
    (hr : LinearRemainder S g C) (hC : 0 ≤ C) (hp : 0 ≤ p)
    (hρ : 0 < ρ) (h₁ : 32*p*h ≤ ρ^2) (h₂ : M*h ≤ η)
    (h₃ : q+3*η ≤ 2*p) (h₄ : 1 ≤ h*T) (h₅ : 30*(h*T)*C ≤ Real.exp (η*T))
    (hu : ∀ t ∈ Icc (s-h) s, ∀ y, |x-y| < ρ → u (t*T) (y*T) ≤ Real.exp (-T*p))
    (hl : Real.exp (-T*q) ≤ u (s*T) (x*T)) :
    HeatAccurate (growth g) u T s h x η := by
  obtain ⟨w,N,hw,hw',he⟩ := P.final_remainder hs hh hm hM hr
  obtain ⟨hd,he₁,he₂⟩ := he (x*T)
  have hT := P.scale
  have ht : s*T-(s-h)*T = h*T := by ring
  let D := Real.exp (T*(M*h))*C
  let B := Real.exp (-T*(2*p))
  have hD : 0 ≤ D := mul_nonneg (Real.exp_pos _).le hC
  have h₀ (r) (hr : r ∈ Ioc ((s-h)*T) (s*T)) (y) : u r y ∈ unitI :=
    P.range _ ⟨(mul_nonneg (sub_nonneg.mpr hh.2.le) hT.le).trans hr.1.le,
      hr.2.trans (mul_le_mul_of_nonneg_right hs.2 hT.le)⟩ _
  refine ⟨(Real.exp_pos _).trans_le hl,hd,?_⟩
  rw [he₁,he₂]
  refine (local_heat_error hw (by rwa [ht]) (mul_pos hρ hT).le hD
    (show 0 ≤ B from (Real.exp_pos _).le) ?_ ?_ ?_).trans ?_
  · intro r hr y
    have hy := h₀ r hr y
    exact (hw' r hr y).trans (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right hC (by nlinarith [hy.1,hy.2])) (Real.exp_pos _).le)
  · intro r hr y hy
    have hy' : |x-y/T| < ρ := by
      rw [← mul_lt_mul_iff_left₀ hT,← abs_of_pos hT,← abs_mul,abs_of_pos hT,sub_mul,
        div_mul_cancel₀ _ hT.ne']
      exact hy
    have hr' := hu _ (physical_closed hT (Ioc_subset_Icc_self hr)) _ hy'
    rw [div_mul_cancel₀ _ hT.ne',div_mul_cancel₀ _ hT.ne'] at hr'
    have hub : (u r y)^2 ≤ B := by
      refine (pow_le_pow_left₀ (h₀ _ hr y).1 hr' 2).trans_eq ?_
      rw [sq,← Real.exp_add]
      unfold B
      congr 1
      ring
    rw [show D*B = Real.exp (T*(M*h))*(C*B) by unfold D; ring]
    exact (hw' _ hr _).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hub hC)
      (Real.exp_pos _).le)
  · intro r hr
    rw [ht] at hr
    have hr' := hr.1
    unfold B
    rw [Real.exp_le_exp,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg T),
      mul_le_mul_of_nonneg_right hr.2.le (mul_nonneg hT.le hp)]
  rw [ht]
  exact (relative_decay hT h₂ h₃ h₅).trans (mul_le_mul_of_nonneg_left hl
    (Real.exp_pos _).le)

end FrontSelection
