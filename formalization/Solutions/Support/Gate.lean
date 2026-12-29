module

public import Solutions.Support.LowerTouch

/-! # Smooth gates and a convex approximation to the positive part -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

def posGate (x : ℝ) : ℝ := if 0 < x then 1 else 0

lemma posGate_unit (x : ℝ) : posGate x ∈ Icc (0:ℝ) 1 := by
  unfold posGate
  split <;> simp

lemma posGate_mul (x : ℝ) : posGate x*x = max x 0 := by
  unfold posGate
  split
  · next h => simp [max_eq_left h.le]
  · next h => simp [max_eq_right (le_of_not_gt h)]

lemma posGate_le (x y : ℝ) : posGate x*y ≤ max y 0 := by
  unfold posGate
  split <;> simp

def gateFun (χ : Scalar) (ε z : ℝ) := χ (z/ε)

def posSmooth (χ : Scalar) (ε z : ℝ) := ∫ w in (0:ℝ)..z, gateFun χ ε w

variable {χ : Scalar} {ε x z : ℝ}

namespace Cutoff
variable (h : Cutoff χ)
include h

lemma unit (x : ℝ) : χ x ∈ Icc (0:ℝ) 1 := by
  constructor
  · rcases le_total x (1/4) with h₁|h₁
    · exact (h.2.2.1 _ h₁).ge
    exact (h.2.2.1 _ le_rfl).symm.trans_le (h.2.1 h₁)
  rcases le_total 1 x with h₁|h₁
  · exact (h.2.2.2 _ h₁).le
  exact (h.2.1 h₁).trans_eq (h.2.2.2 _ le_rfl)

lemma cont_gate (ε : ℝ) : Continuous (gateFun χ ε) :=
  h.1.continuous.comp (continuous_id.div_const ε)

lemma gate_deriv (ε x : ℝ) : HasDerivAt (gateFun χ ε) (deriv (gateFun χ ε) x) x :=
  ((h.1.differentiable (by simp)).comp (differentiable_id.div_const ε) x).hasDerivAt

lemma gate_mono (hε : 0 < ε) : Monotone (gateFun χ ε) :=
  fun _ _ hx => h.2.1 (div_le_div_of_nonneg_right hx hε.le)

lemma smooth_deriv (ε x : ℝ) : HasDerivAt (posSmooth χ ε) (gateFun χ ε x) x :=
  intervalIntegral.integral_hasDerivAt_right ((h.cont_gate ε).intervalIntegrable _ _)
    ((h.cont_gate ε).stronglyMeasurableAtFilter _ _) (h.cont_gate ε).continuousAt

lemma gate_eq_zero (hε : 0 < ε) (hx : x ≤ 0) : gateFun χ ε x = 0 :=
  h.2.2.1 _ ((div_nonpos_of_nonpos_of_nonneg hx hε.le).trans (by norm_num))

lemma gate_eq_one (hε : 0 < ε) (hx : ε ≤ x) : gateFun χ ε x = 1 :=
  h.2.2.2 _ ((one_le_div hε).mpr hx)

lemma gate_limit (x : ℝ) : Tendsto (fun ε => gateFun χ ε x) (𝓝[>] 0) (𝓝 (posGate x)) := by
  refine tendsto_const_nhds.congr' ?_
  rcases lt_or_ge 0 x with hx|hx
  · filter_upwards [Ioc_mem_nhdsGT hx] with ε hε
    rw [h.gate_eq_one hε.1 hε.2,posGate,ite_eq_left hx]
  filter_upwards [eventually_mem_nhdsWithin] with ε hε
  rw [h.gate_eq_zero hε hx,posGate,ite_eq_right hx.not_gt]

lemma smooth_zero (hε : 0 < ε) (hx : x ≤ 0) : posSmooth χ ε x = 0 := by
  rw [posSmooth,intervalIntegral.integral_congr (g := fun _ => (0:ℝ)),intervalIntegral.integral_zero]
  rw [uIcc_of_ge hx]
  exact fun _ hz => h.gate_eq_zero hε hz.2


lemma smooth_bounds (hε : 0 < ε) (x : ℝ) :
    0 ≤ posSmooth χ ε x ∧ posSmooth χ ε x ≤ max x 0 ∧
      max x 0 - ε ≤ posSmooth χ ε x := by
  rcases le_total x 0 with hx|hx
  · rw [h.smooth_zero hε hx,max_eq_right hx]
    exact ⟨le_rfl,le_rfl,sub_le_self _ hε.le⟩
  rw [max_eq_left hx]
  have h₀ (z : ℝ) (hz : 0 ≤ z) : 0 ≤ posSmooth χ ε z :=
    intervalIntegral.integral_nonneg hz fun _ _ => (h.unit _).1
  refine ⟨h₀ _ hx,?_,?_⟩
  · have h₁ := intervalIntegral.integral_mono_on hx
      ((h.cont_gate ε).intervalIntegrable (μ := volume) _ _)
      (intervalIntegrable_const (c := (1:ℝ))) (fun _ _ => (h.unit _).2)
    simpa [posSmooth] using h₁
  rcases le_total x ε with he|he
  · exact (sub_nonpos.mpr he).trans (h₀ _ hx)
  have h₁ := intervalIntegral.integral_add_adjacent_intervals
    ((h.cont_gate ε).intervalIntegrable (μ := volume) 0 ε)
    ((h.cont_gate ε).intervalIntegrable ε x)
  have h₂ : (∫ z in ε..x, gateFun χ ε z) = x-ε := by
    rw [intervalIntegral.integral_congr (g := fun _ => (1:ℝ))]
    · simp
    rw [uIcc_of_le he]
    exact fun _ hz => h.gate_eq_one hε hz.1
  rw [posSmooth,← h₁,h₂]
  exact le_add_of_nonneg_left (h₀ _ hε.le)

lemma smooth_limit (x : ℝ) : Tendsto (fun ε => posSmooth χ ε x) (𝓝[>] 0) (𝓝 (max x 0)) := by
  have ht : Tendsto (fun ε => max x 0-ε) (𝓝[>] (0:ℝ)) (𝓝 (max x 0)) := by
    simpa using! ((tendsto_id (x := 𝓝 (0:ℝ))).mono_left nhdsWithin_le_nhds).const_sub (max x 0)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds
    (eventually_mem_nhdsWithin.mono fun _ hε => (h.smooth_bounds hε _).2.2)
    (eventually_mem_nhdsWithin.mono fun _ hε => (h.smooth_bounds hε _).2.1)

end Cutoff

end FrontSelection
