module

public import Statement
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Cumulative growth on a closed time window -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {S r s : ℝ} {a : Scalar}

lemma window_integrable (ha : ContinuousOn a (Icc 0 S))
    (hr : r ∈ Icc 0 S) (hs : s ∈ Icc 0 S) : IntervalIntegrable a volume r s :=
  (ha.mono (uIcc_subset_Icc hr hs)).intervalIntegrable

@[simp] lemma primitive_zero (a : Scalar) : primitive a 0 = 0 := by simp [primitive]

lemma primitive_sub (ha : ContinuousOn a (Icc 0 S)) (hr : r ∈ Icc 0 S)
    (hs : s ∈ Icc 0 S) : primitive a s - primitive a r = ∫ v in r..s, a v := by
  exact sub_eq_iff_eq_add.mpr (by
    rw [add_comm]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (window_integrable ha (left_mem_Icc.mpr (hr.1.trans hr.2)) hr)
      (window_integrable ha hr hs)).symm)

lemma primitive_deriv (ha : ContinuousOn a (Icc 0 S)) (hs : s ∈ Icc 0 S) :
    HasDerivWithinAt (primitive a) (a s) (Icc 0 S) s := by
  have : Fact (s ∈ Icc 0 S) := ⟨hs⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right
    (window_integrable ha (left_mem_Icc.mpr (hs.1.trans hs.2)) hs)
    (ha.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s) (ha s hs)

lemma primitive_deriv_interior (ha : ContinuousOn a (Icc 0 S)) (hs : s ∈ Ioo 0 S) :
    HasDerivAt (primitive a) (a s) s :=
  (primitive_deriv ha (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)

lemma primitive_continuous (ha : ContinuousOn a (Icc 0 S)) :
    ContinuousOn (primitive a) (Icc 0 S) :=
  fun _ hs => (primitive_deriv ha hs).continuousWithinAt

lemma primitive_strictMono (ha : ContinuousOn a (Icc 0 S)) (hp : ∀ x ∈ Icc 0 S, 0 < a x) :
    StrictMonoOn (primitive a) (Icc 0 S) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (primitive_continuous ha)
  rw [interior_Icc]
  intro s hs
  rw [(primitive_deriv_interior ha hs).deriv]
  exact hp s (Ioo_subset_Icc_self hs)

lemma div_mem_window {T : ℝ} (hT : 0 < T) (hs : s ∈ Icc 0 (S*T)) : s/T ∈ Icc 0 S :=
  ⟨div_nonneg hs.1 hT.le, (div_le_iff₀ hT).mpr hs.2⟩

end FrontSelection
