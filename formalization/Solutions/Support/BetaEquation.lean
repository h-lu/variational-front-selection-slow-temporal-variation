module

public import Solutions.Support.BetaTails

/-! # Weighted primitives, the inverse equation and uniqueness -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

namespace Beta

structure Data (F : Scalar) : Prop where
  cont : Continuous F
  bound : ∃ M, ∀ y, |F y| ≤ M

variable {γ y x A D : ℝ} {F G : Scalar} {p q : ℝ × Scalar}

lemma Data.sub (h : Data F) (k : Data G) : Data (fun x => F x - G x) := by
  obtain ⟨M,hM⟩ := h.bound
  obtain ⟨N,hN⟩ := k.bound
  exact ⟨h.cont.sub k.cont, M+N,fun x => (abs_sub _ _).trans (add_le_add (hM x) (hN x))⟩

lemma Data.scale (h : Data F) (c : ℝ) : Data (fun x => c * F x) := by
  obtain ⟨M,hM⟩ := h.bound
  exact ⟨continuous_const.mul h.cont,|c| * M,fun x => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM _) (abs_nonneg _)⟩

lemma logistic_data : Data logistic :=
  ⟨logistic_continuous,1,fun y => by rw [abs_of_pos (logistic_pos y)]; exact (logistic_lt y).le⟩

def weighted (γ : ℝ) (F : Scalar) (y : ℝ) :=
  betaDensity γ y * (F y - betaMean γ F)

lemma deriv_Iic (hc : Continuous F) (hi : Integrable F) (y : ℝ) :
    HasDerivAt (fun x => ∫ z in Iic x, F z) (F y) y := by
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 y)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have he (x : ℝ) : (∫ z in (0:ℝ)..x, F z) + (∫ z in Iic (0:ℝ), F z) =
      ∫ z in Iic x, F z := by
    rw [← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn,sub_add_cancel]
  exact (hd.add_const _).congr_of_eventuallyEq (Eventually.of_forall fun x => (he x).symm)

lemma inverse_deriv (y : ℝ) (h : Data F) (hi : Integrable (weighted γ F)) :
    HasDerivAt (betaInverse γ F).2
      ((γ-5*logistic y)*(betaInverse γ F).2 y + (betaInverse γ F).1 + F y) y := by
  have hc : Continuous (weighted γ F) := (density_cont _).mul (h.cont.sub continuous_const)
  have hp := pos γ y
  convert! (deriv_Iic hc hi y).div (density_deriv γ y) hp.ne' using 1
  simp only [betaInverse,weighted]
  field_simp
  ring

lemma modulated_deriv (hp : BoundedCorrection γ F p) (y : ℝ) :
    HasDerivAt (fun x => betaDensity γ x * p.2 x)
      (betaDensity γ y * (F y + p.1)) y := by
  convert! (density_deriv γ y).mul (hp.2 y) using 1
  ring

lemma decay {f : Filter ℝ} (hp : BoundedCorrection γ F p)
    (ht : Tendsto (betaDensity γ) f (𝓝 0)) :
    Tendsto (fun x => betaDensity γ x * p.2 x) f (𝓝 0) := by
  obtain ⟨M,hM⟩ := hp.1
  apply squeeze_zero_norm (a := fun x => betaDensity γ x * M) (fun x => ?_)
  · simpa using ht.mul_const M
  rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (pos _ _)]
  exact mul_le_mul_of_nonneg_left (hM _) (pos _ _).le

variable (hγ : γ ∈ Ioc (0:ℝ) 2) (h : Data F)
include hγ h

lemma Data.int : Integrable (fun x => betaDensity γ x * F x) := product hγ h.cont h.bound

lemma shifted (A : ℝ) : Integrable (fun y => betaDensity γ y * (F y + A)) := by
  simp_rw [mul_add]
  exact (h.int hγ).add ((integrable hγ).mul_const _)

lemma weighted_int : Integrable (weighted γ F) := by
  unfold weighted
  simpa [sub_eq_add_neg] using shifted hγ h (-betaMean γ F)

lemma total : (∫ y, weighted γ F y) = 0 := by
  simp only [weighted,mul_sub]
  rw [integral_sub (h.int hγ) ((integrable hγ).mul_const _),integral_mul_const,betaMean,
    mul_div_cancel₀ _ (mass_pos hγ).ne',sub_self]

lemma from_right (y : ℝ) :
    (∫ v in Iic y, weighted γ F v) = -(∫ v in Ioi y, weighted γ F v) := by
  rw [eq_neg_iff_add_eq_zero,intervalIntegral.integral_Iic_add_Ioi
    (weighted_int hγ h).integrableOn (weighted_int hγ h).integrableOn,total hγ h]

lemma unique (hp : BoundedCorrection γ F p) : p = betaInverse γ F := by
  have hu := integral_of_hasDerivAt_of_tendsto (modulated_deriv hp) (shifted hγ h p.1)
    (decay hp (bot hγ)) (decay hp (top hγ))
  simp_rw [mul_add] at hu
  rw [integral_add (h.int hγ) ((integrable hγ).mul_const _),integral_mul_const] at hu
  have he : p.1 = -betaMean γ F := by
    rw [betaMean,← neg_div,eq_div_iff (mass_pos hγ).ne']
    linarith only [hu]
  refine Prod.ext he (funext fun y => ?_)
  have hi := integral_Iic_of_hasDerivAt_of_tendsto' (a := y)
    (fun x _ => modulated_deriv hp x) (shifted hγ h p.1).integrableOn (decay hp (bot hγ))
  rw [he,sub_zero] at hi
  rw [betaInverse,eq_div_iff (pos γ y).ne',mul_comm]
  simpa only [sub_eq_add_neg] using hi.symm

end Beta

end FrontSelection
