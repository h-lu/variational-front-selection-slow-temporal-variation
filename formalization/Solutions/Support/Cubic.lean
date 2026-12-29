module

public import Solutions.Support.SpatialRoot

/-! # The cubic continuation without an upper bound on the ratio -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {s a b : ℝ} {g : Medium}

lemma Frozen.cubic (h : Frozen g s) (hb : 0 < b) (he : ∀ u ∈ unitI, g s u = a + 2*b^2*u) :
    BranchAt g s b ∧ Wave g s (b+a/b) (fun x => logistic (b*x)) ∧
    frozenSlope g s (b+a/b) = fun _ => b := by
  have ha : growth g s = a := by
    simpa [growth] using he 0 (left_mem_Icc.mpr zero_le_one)
  have hp : SlopeODE g s (b+a/b) (fun _ => b) := by
    refine ⟨⟨b,fun _ => ⟨hb,le_rfl⟩⟩,fun y => ?_⟩
    rw [he _ (logistic_unit y),skew]
    convert! hasDerivAt_const y b using 1
    field_simp
    ring
  have hl (hlt : b^2 < a) : 2*Real.sqrt a ∈ speeds g s := by
    have ha' := (sq_nonneg b).trans_lt hlt
    have hq := Real.sqrt_pos.mpr ha'
    apply h.upper_test (differentiable_const (Real.sqrt a))
      ⟨_,fun _ => ⟨hq,le_rfl⟩⟩
    intro y
    rw [deriv_const,he _ (logistic_unit y),skew]
    field_simp
    nlinarith only [Real.sq_sqrt ha'.le,mul_le_mul_of_nonneg_right hlt.le (logistic_pos y).le,
      congrArg (· * logistic y) (Real.sq_sqrt ha'.le)]
  refine ⟨h.rapid_branch (P := fun _ => b) (by rwa [ha]) hb tendsto_const_nhds (by rwa [ha]),
    ?_,(h.slope_of_ode hp).2⟩
  obtain ⟨S,hg,hs⟩ := h
  obtain ⟨W,hw,hw'⟩ := hp.reconstruct hg hs
  have heq : W = fun x => logistic (b*x) := by
    funext x
    have hz := hw' (b*x)
    rw [spatial,intervalIntegral.integral_const,smul_eq_mul,sub_zero,
      show b*x*b⁻¹ = x by field_simp] at hz
    exact hz
  rwa [← heq]

lemma frozen_const {f : Scalar} (hc : ContDiffOn ℝ 2 f unitI)
    (hp : ∀ u ∈ Ioc (0:ℝ) 1, 0 < f u) (h₀ : 0 ≤ f 0)
    (h₁ : f 0 = 0 → 0 < derivWithin f unitI 0) :
    Frozen (fun _ => f) 0 := by
  refine ⟨1,⟨zero_lt_one,fun _ _ => ⟨hc,hp,h₀,h₁⟩,
    1,right_mem_Ioc.mpr zero_lt_one,1,zero_lt_one,?_⟩,left_mem_Icc.mpr zero_le_one⟩
  intro x _ y _ j _ u _
  simp

lemma cubic_frozen (ha : 0 ≤ a) (hb : 0 < b) :
    Frozen (perturbed a b (fun _ => 0)) 0 := by
  apply frozen_const (f := fun u => a + 2*b^2*u + 0)
  · fun_prop
  · intro u hu
    have := hu.1
    positivity
  · simpa using ha
  intro _
  have hd := (((hasDerivAt_id' (0:ℝ)).const_mul (2*b^2)).const_add a).add_const (0:ℝ)
  unfold unitI
  rw [hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one 0
    (left_mem_Icc.mpr zero_le_one))]
  positivity

end FrontSelection
