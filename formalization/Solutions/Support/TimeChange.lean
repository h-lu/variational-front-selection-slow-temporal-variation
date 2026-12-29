module

public import Solutions.Support.Primitive
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! # Change of variable in the Duhamel term -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {U T : ℝ} {D : Scalar}

lemma diffusionTime_eq (D : Scalar) (hT : 0 < T) (τ : ℝ) :
    diffusionTime D T τ = T * primitive D (τ/T) := by
  rw [diffusionTime, intervalIntegral.integral_comp_div D hT.ne', zero_div, smul_eq_mul]
  rfl

@[simp] lemma diffusionTime_zero (D : Scalar) (T : ℝ) : diffusionTime D T 0 = 0 := by
  simp [diffusionTime]

lemma clock_continuous (hT : 0 < T) (hD : ContinuousOn D (Icc 0 U)) :
    ContinuousOn (fun τ => D (τ/T)) (Icc 0 (U*T)) :=
  hD.comp (continuousOn_id.div_const T) (fun _ h => div_mem_window hT h)

lemma clock_deriv (hT : 0 < T) (hD : ContinuousOn D (Icc 0 U)) {τ : ℝ} (hτ : τ ∈ Icc 0 (U*T)) :
    HasDerivWithinAt (diffusionTime D T) (D (τ/T)) (Icc 0 (U*T)) τ :=
  primitive_deriv (clock_continuous hT hD) hτ

lemma clock_mono (hT : 0 < T) (hD : ContinuousOn D (Icc 0 U))
    (hp : ∀ s ∈ Icc 0 U, 0 < D s) : StrictMonoOn (diffusionTime D T) (Icc 0 (U*T)) :=
  primitive_strictMono (clock_continuous hT hD) fun _ h => hp _ (div_mem_window hT h)

lemma clock_image (hU : 0 < U) (hT : 0 < T) (hD : ContinuousOn D (Icc 0 U))
    (hp : ∀ s ∈ Icc 0 U, 0 < D s) :
    diffusionTime D T '' Icc 0 (U*T) = Icc 0 (primitive D U * T) := by
  have hc : ContinuousOn (diffusionTime D T) (Icc 0 (U*T)) :=
    primitive_continuous (clock_continuous hT hD)
  rw [hc.image_Icc_of_monotoneOn (mul_pos hU hT).le (clock_mono hT hD hp).monotoneOn,
    diffusionTime_zero, diffusionTime_eq D hT, mul_div_cancel_right₀ _ hT.ne', mul_comm T]

lemma clock_duhamel (hT : 0 < T) (hD : ContinuousOn D (Icc 0 U))
    (hp : ∀ s ∈ Icc 0 U, 0 < D s) (g : Medium) (u : Field) {τ : ℝ}
    (hτ : τ ∈ Ioc 0 (U*T)) (x : ℝ)
    (hi : IntegrableOn (source (reaction g) T u (diffusionTime D T τ) x)
      (Ioo 0 (diffusionTime D T τ))) :
    let t := diffusionTime D T
    let w := inPhysicalClock D T u
    let q := fun r => heat (t τ - t r) (fun y => originalReaction D g (r/T) (w r y)) x
    IntegrableOn q (Ioo 0 τ) ∧
    (∫ r in Ioo 0 (t τ), source (reaction g) T u (t τ) x r) = ∫ r in Ioo 0 τ, q r := by
  intro t w q
  let F := source (reaction g) T u (t τ) x
  have sub : Icc 0 τ ⊆ Icc 0 (U*T) := Icc_subset_Icc_right hτ.2
  have hc : ContinuousOn t (Icc 0 τ) :=
    (primitive_continuous (clock_continuous hT hD)).mono sub
  have hm := (clock_mono hT hD hp).mono sub
  have he : t '' Ioo 0 τ = Ioo 0 (t τ) := by
    rw [hc.image_Ioo_of_strictMonoOn hτ.1.le hm, show t 0 = 0 from diffusionTime_zero D T]
  have hd : ∀ r ∈ Ioo 0 τ, HasDerivWithinAt t (D (r/T)) (Ioo 0 τ) r := by
    intro r hr
    exact (clock_deriv hT hD (sub (Ioo_subset_Icc_self hr))).mono (Ioo_subset_Icc_self.trans sub)
  have hq : q = fun r => D (r/T) • F (t r) := by
    funext r
    have er : t r / T = primitive D (r/T) := by
      rw [show t r = _ from diffusionTime_eq D hT r, mul_div_cancel_left₀ _ hT.ne']
    dsimp only [q, F, source, originalReaction, heat, heatTerm, smul_eq_mul]
    rw [er, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    change _ * (D (r/T) * reaction g _ (u (t r) y)) = _
    ring
  rw [hq, ← he]
  rw [← he] at hi
  exact ⟨(integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn measurableSet_Ioo hd
    (hm.monotoneOn.mono Ioo_subset_Icc_self) F).mp hi,
    integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioo hd
      (hm.monotoneOn.mono Ioo_subset_Icc_self) F⟩

end FrontSelection
