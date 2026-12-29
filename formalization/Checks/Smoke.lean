/- SPDX-License-Identifier: Apache-2.0 -/
module
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! Dependency check only. No front selection assertion is used or proved here. -/
public section
open MeasureTheory
open scoped ENNReal

/-- Library sanity check for a Gaussian and the two extended logarithmic endpoints. -/
theorem FrontSmoke.dependencies (b : ℝ) (h : 0 < b) :
    Integrable (fun x : ℝ => Real.exp (-b * x ^ 2)) ∧
    (∫ x : ℝ, Real.exp (-b * x ^ 2)) = Real.sqrt (Real.pi / b) ∧
    ENNReal.log 0 = ⊥ ∧ ENNReal.log ⊤ = ⊤ :=
  ⟨integrable_exp_neg_mul_sq h, integral_gaussian b, ENNReal.log_zero, ENNReal.log_top⟩

#print axioms FrontSmoke.dependencies
