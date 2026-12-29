module

public import Statement
public import Mathlib.Data.EReal.Inv

/-! # Mass of bounded traces and the scaled logarithm -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {v : Scalar} {x y T : ℝ}

lemma negLog_zero (hT : 0 < T) : negLog T 0 = ⊤ := by
  simp [negLog, EReal.coe_mul_top_of_pos (inv_pos.mpr hT)]

lemma negLog_top (hT : 0 < T) : negLog T ⊤ = ⊥ := by
  simp [negLog, EReal.coe_mul_bot_of_pos (inv_pos.mpr hT)]

lemma negLog_ofReal (T : ℝ) (hy : 0 < y) :
    negLog T (ENNReal.ofReal y) = ↑(-Real.log y / T) := by
  rw [negLog, ENNReal.log_ofReal_of_pos hy, ← EReal.coe_neg, ← EReal.coe_mul,
    div_eq_inv_mul]

lemma negLog_antitone (hT : 0 < T) : Antitone (negLog T) := by
  intro a b hab
  exact mul_le_mul_of_nonneg_left (EReal.neg_le_neg_iff.mpr (ENNReal.log_le_log hab))
    (EReal.coe_nonneg.mpr (inv_pos.mpr hT).le)

lemma negLog_nonneg {m : ℝ≥0∞} (hT : 0 < T) (hm : m ≤ 1) : 0 ≤ negLog T m :=
  EReal.mul_nonneg (EReal.coe_nonneg.mpr (inv_pos.mpr hT).le)
    (EReal.neg_nonneg.mpr (ENNReal.log_le_zero_iff.mpr hm))

lemma Trace.integrableOn (hv : Trace v) (x y : ℝ) : IntegrableOn v (Icc x y) := by
  refine IntegrableOn.of_bound (measure_Icc_lt_top) hv.1.restrict.aestronglyMeasurable 1 ?_
  exact Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hv.2 z).1]
    exact (hv.2 z).2

lemma Trace.intervalIntegrable (hv : Trace v) (x y : ℝ) : IntervalIntegrable v volume x y := by
  rcases le_total x y with h|h
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le h).mpr (hv.integrableOn x y)
  · exact ((intervalIntegrable_iff_integrableOn_Icc_of_le h).mpr (hv.integrableOn y x)).symm

lemma Trace.mass_eq (hv : Trace v) (h : x ≤ y) :
    mass v (Icc x y) = ENNReal.ofReal (∫ z in x..y, v z) := by
  unfold mass
  rw [← ofReal_integral_eq_lintegral_ofReal (hv.integrableOn x y)
    (Eventually.of_forall fun z => (hv.2 z).1), integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le h]

lemma Trace.integral_nonneg (hv : Trace v) (h : x ≤ y) : 0 ≤ ∫ z in x..y, v z :=
  intervalIntegral.integral_nonneg h fun z _ => (hv.2 z).1

lemma Trace.integral_le (hv : Trace v) (h : x ≤ y) {c : ℝ}
    (hc : ∀ z ∈ Icc x y, v z ≤ c) : (∫ z in x..y, v z) ≤ (y-x)*c := by
  simpa [intervalIntegral.integral_const] using
    intervalIntegral.integral_mono_on h (hv.intervalIntegrable x y)
      (intervalIntegrable_const (c := c)) hc

lemma unitMass_antitone (v : Scalar) : Antitone (unitMass v) := by
  intro x y h
  exact iSup_le fun w => iSup_le fun hw =>
    le_iSup₂ (f := fun w (_ : x ≤ w) => mass v (Icc w (w+1))) w (h.trans hw)

lemma Trace.unitMass_le (hv : Trace v) (x : ℝ) : unitMass v x ≤ 1 := by
  refine iSup_le fun w => iSup_le fun _ => ?_
  have h : w ≤ w+1 := by linarith
  rw [hv.mass_eq h]
  simpa using ENNReal.ofReal_le_ofReal (hv.integral_le h (fun z _ => (hv.2 z).2))

lemma Trace.unitMass_ne_top (hv : Trace v) (x : ℝ) : unitMass v x ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (hv.unitMass_le x)

lemma Trace.unitMass_lub (hv : Trace v) (x : ℝ) :
    IsLUB ((fun w => ∫ z in w..(w+1), v z) '' Ici x) (unitMass v x).toReal := by
  constructor
  · rintro _ ⟨w, hw, rfl⟩
    have h : w ≤ w+1 := by linarith
    have hle : mass v (Icc w (w+1)) ≤ unitMass v x := le_iSup₂
      (f := fun w (_ : x ≤ w) => mass v (Icc w (w+1))) w hw
    rw [hv.mass_eq h] at hle
    simpa only [ENNReal.toReal_ofReal (hv.integral_nonneg h)] using
      ENNReal.toReal_mono (hv.unitMass_ne_top x) hle
  · intro b hb
    have h0 : 0 ≤ b := (hv.integral_nonneg (show x ≤ x+1 by linarith)).trans
      (hb ⟨x, le_rfl, rfl⟩)
    rw [← ENNReal.ofReal_le_ofReal_iff h0, ENNReal.ofReal_toReal (hv.unitMass_ne_top x)]
    refine iSup_le fun w => iSup_le fun hw => ?_
    rw [hv.mass_eq (show w ≤ w + 1 by linarith)]
    exact ENNReal.ofReal_le_ofReal (hb ⟨w, hw, rfl⟩)

lemma Trace.antitone_bounds (hv : Trace v) (ha : Antitone v) (x : ℝ) :
    v (x+1) ≤ (unitMass v x).toReal ∧ (unitMass v x).toReal ≤ v x := by
  constructor
  · apply le_trans _ ((hv.unitMass_lub x).1 ⟨x, le_rfl, rfl⟩)
    simpa using intervalIntegral.integral_mono_on (show x ≤ x+1 by linarith)
      (intervalIntegrable_const (c := v (x+1))) (hv.intervalIntegrable x (x+1))
      (fun _ hz => ha hz.2)
  · apply (hv.unitMass_lub x).2
    rintro _ ⟨w, hw, rfl⟩
    simpa using hv.integral_le (show w ≤ w+1 by linarith) (fun z hz => ha (le_trans hw hz.1))

end FrontSelection
