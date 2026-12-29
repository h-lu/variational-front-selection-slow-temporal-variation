module

public import Solutions.Support.Logistic

/-! # Global spatial coordinate of a positive bounded height slope -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {S s c x y : ℝ} {g : Medium} {P : Scalar}

def spatial (P : Scalar) (y : ℝ) := ∫ z in (0:ℝ)..y, (P z)⁻¹

@[simp] lemma spatial_zero (P : Scalar) : spatial P 0 = 0 := by simp [spatial]

lemma spatial_deriv (hc : Continuous P) (hp : ∀ y, 0 < P y) (y : ℝ) :
    HasDerivAt (spatial P) (P y)⁻¹ y := by
  have h := hc.inv₀ (fun t => (hp t).ne')
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

lemma spatial_mono (hc : Continuous P) (hp : ∀ y, 0 < P y) : StrictMono (spatial P) :=
  strictMono_of_deriv_pos fun y => (inv_pos.mpr (hp y)).trans_eq (spatial_deriv hc hp y).deriv.symm

lemma spatial_surj (hc : Continuous P) (hb : ∃ M, ∀ y, P y ∈ Ioc 0 M) :
    Function.Surjective (spatial P) := by
  obtain ⟨M,hM⟩ := hb
  have hp : 0 < M := (hM 0).1.trans_le (hM 0).2
  have h := hc.inv₀ (fun t => (hM t).1.ne')
  have hle (a b : ℝ) (hab : a ≤ b) : (b-a)*M⁻¹ ≤ ∫ z in a..b, (P z)⁻¹ := by
    have h' := intervalIntegral.integral_mono_on hab (intervalIntegrable_const (c := M⁻¹))
      (h.intervalIntegrable (μ := volume) a b) (fun t _ => inv_anti₀ (hM t).1 (hM t).2)
    rwa [intervalIntegral.integral_const,smul_eq_mul] at h'
  have hbot : Tendsto (spatial P) atBot atBot := by
    apply tendsto_atBot_mono' _ _ (tendsto_id.atBot_mul_const (inv_pos.mpr hp))
    filter_upwards [eventually_le_atBot (0:ℝ)] with z hz
    have hz' := hle z 0 hz
    rw [intervalIntegral.integral_symm] at hz'
    change spatial P z ≤ z * M⁻¹
    unfold spatial
    linarith only [hz']
  have htop : Tendsto (spatial P) atTop atTop := by
    apply tendsto_atTop_mono' _ _ (tendsto_id.atTop_mul_const (inv_pos.mpr hp))
    filter_upwards [eventually_ge_atTop (0:ℝ)] with z hz
    simpa [spatial] using hle 0 z hz
  intro x
  obtain ⟨a,ha⟩ := (hbot.eventually (eventually_le_atBot x)).exists
  obtain ⟨b,hb⟩ := (htop.eventually (eventually_ge_atTop x)).exists
  exact intermediate_value_univ a b (continuous_iff_continuousAt.mpr
    (fun y => (spatial_deriv hc (fun t => (hM t).1) y).continuousAt)) ⟨ha,hb⟩

namespace SlopeODE

variable (h : SlopeODE g s c P)
include h

lemma pos (y : ℝ) : 0 < P y := (h.1.choose_spec y).1

lemma cont : Continuous P := continuous_iff_continuousAt.mpr fun _ => (h.2 _).continuousAt

lemma inverse : ∃ e : ℝ ≃o ℝ, (∀ y, e (spatial P y) = y) ∧
    ∀ x, HasDerivAt e (P (e x)) x := by
  let z := (spatial_mono h.cont h.pos).orderIsoOfSurjective _ (spatial_surj h.cont h.1)
  refine ⟨z.symm,z.symm_apply_apply,fun x => ?_⟩
  have hd := HasDerivAt.of_local_left_inverse z.symm.continuous.continuousAt
    (spatial_deriv h.cont h.pos (z.symm x)) (inv_ne_zero (h.pos _).ne')
    (Eventually.of_forall z.apply_symm_apply)
  rwa [inv_inv] at hd

end SlopeODE

end FrontSelection
