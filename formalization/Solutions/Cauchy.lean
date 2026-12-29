/- SPDX-License-Identifier: Apache-2.0
Mathematics adapted from Haibo Lu, A variational law for front selection under
slow temporal variation, 27 December 2026, 37-page edition (CC BY 4.0). -/
module

public import Statement
public import Solutions.Support.TraceRecovery
public import Solutions.Support.NonlinearRegularity
public import Solutions.Support.PointSolution

/-! # Heat propagation and the Cauchy problem -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

/-- Section 2.1, including data without a seed. -/
theorem cauchy_problem :
  ∀ (S T : ℝ) (g : Medium) (v : Scalar), Admissible S g → 0 < T → Trace v →
    WellPosed S T g v := by
  exact fun _ _ _ _ hg hT hv => hg.well_posed hT hv

/-- Recovery of a rough initial trace by the heat formula in §2.1.
No convergence at each discontinuity and no global uniform convergence
is demanded. A change on a null set does not affect positive times. -/
theorem trace_recovery :
  ∀ (S T : ℝ) (g : Medium) (v : Scalar) (u : Field),
    Admissible S g → 0 < T → Trace v → Solves S T g v u →
    (∀ᵐ x ∂volume, Tendsto (fun t => u t x) (𝓝[>] 0) (𝓝 (v x))) ∧
    (∀ B > (0 : ℝ), Tendsto (fun t => ∫ x in -B..B, |u t x - v x|) (𝓝[>] 0) (𝓝 0)) ∧
    ∀ (w : Scalar) (z : Field), Trace w → v =ᵐ[volume] w → Solves S T g w z →
      EqOn u z (Ioc 0 (S*T)) := by
  intro S T g v u hg hT hv hu
  have p := hu.regular hg hT hv
  exact ⟨p.recovery,p.local_recovery,fun _ _ _ he hw => p.representative he hw⟩

/-- Elementary linear solution before Definition 2.2, including its initial
measure, evolution and the exact logarithmic prefactor along each ray. -/
theorem linear_propagation :
  ∀ (S : ℝ) (a : Scalar), 0 < S → ContinuousOn a (Icc 0 S) →
    ∀ r ∈ Ico 0 S, ∀ h ≥ (0 : ℝ), ∀ T > (0 : ℝ),
      let w := pointSolution a T r h
      (∀ φ : Scalar, Continuous φ → (∃ C, ∀ x, |φ x| ≤ C) →
        (∀ t ∈ Ioc (T*r) (S*T), Integrable (fun x => w t x * φ x)) ∧
        Tendsto (fun t => ∫ x, w t x * φ x) (𝓝[>] (T*r)) (𝓝 (Real.exp (-T*h) * φ 0))) ∧
      (∀ t ∈ Ioc (T*r) (S*T), ContDiff ℝ 2 (w t) ∧ ∀ x,
        HasDerivWithinAt (fun τ => w τ x) (dxx w t x + a (t/T)*w t x) (Ioc (T*r) (S*T)) t) ∧
      ∀ v ∈ Ioc r S, ∀ lam : ℝ,
        Real.log (w (v*T) (2*lam*T*(v-r))) / T =
          primitive a v - primitive a r - h - lam^2*(v-r) -
          Real.log (4*Real.pi*T*(v-r)) / (2*T) := by
  intro S a _ ha r hr h _ T hT
  refine ⟨?_,fun t ht => ⟨point_space _ _ _ _ _,point_equation ha hr.1 hT ht h⟩,
    fun v hv lam => point_ray a hT hv.1 h lam⟩
  rintro φ hc ⟨C,hb⟩
  refine ⟨fun t ht => ?_,point_initial ha hr hT h hc hb⟩
  have hφ : BoundedData C φ := ⟨hc.aemeasurable,hb⟩
  exact hφ.product ((kernel_int (sub_pos.mpr ht.1)).const_mul _)

end FrontSelection
