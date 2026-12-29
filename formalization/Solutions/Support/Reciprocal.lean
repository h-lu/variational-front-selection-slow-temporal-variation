module

public import Solutions.Support.BranchEquations

/-! # Divergence form of the reciprocal slope equation -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

namespace OpenBranch

variable {S T t y : ℝ} {g : Medium} {v Q : Scalar} {u X : Field} {O : Set (ℝ × ℝ)}
    (h : OpenBranch S T g v u X O)
include h

lemma flux (hQ : ContDiff ℝ 2 Q) (hq : ∀ y, 0 < Q y) (hd : (t,y) ∈ O) :
    let p := branchSlope u X
    let W := reciprocal p Q
    let D := heightDiffusion p Q
    let b := heightDrift g T p Q
    heightSpeed g T p t y = deriv (fun z => D t z*W t z) y + b t y*W t y +
      heightSpeedAt g (t/T) Q y := by
  let p := branchSlope u X
  have he : (fun z => heightDiffusion p Q t z * reciprocal p Q t z) =ᶠ[𝓝 y]
      (fun z => Q z - p t z) := by
    filter_upwards [h.section_mem hd] with z hz
    have hp : 0 < p t z := h.pos hz
    have hj := hq z
    unfold heightDiffusion reciprocal
    field_simp
  have hp := h.pos hd
  have hj := hq y
  dsimp only
  rw [he.deriv_eq,deriv_fun_sub (has_first hQ.contDiffAt).differentiableAt
    (has_first (h.smooth hd)).differentiableAt]
  unfold heightSpeed heightSpeedAt heightDrift heightDiffusion reciprocal
  field_simp
  ring

lemma reciprocal_equation (hQ : ContDiff ℝ 2 Q) (hq : ∀ y, 0 < Q y) (hd : (t,y) ∈ O) :
    let p := branchSlope u X
    let W := reciprocal p Q
    let D := heightDiffusion p Q
    let b := heightDrift g T p Q
    HasDerivAt (fun τ => W τ y)
      (dxx (fun τ z => D τ z * W τ z) t y +
       dx (fun τ z => b τ z * W τ z) t y + slopeSource g T Q t y) t := by
  let p := branchSlope u X
  let W := reciprocal p Q
  let D := heightDiffusion p Q
  let b := heightDrift g T p Q
  have ht := Ioo_subset_Ioc_self (h.time hd)
  have h₁ := derivative_speed h.pde.adm h.pde.scale ht (h.smooth hd) (h.pos hd)
  have h₂ := derivative_speed (P := fun _ => Q) h.pde.adm h.pde.scale ht
    hQ.contDiffAt (hq y)
  have hp : ContDiffAt ℝ 2 (p t) y := h.smooth hd
  have hD : ContDiffAt ℝ 2 (fun z => D t z*W t z) y :=
    (hp.mul hQ.contDiffAt).mul ((hp.inv (h.pos hd).ne').sub (hQ.contDiffAt.inv (hq y).ne'))
  have he : (fun z => b t z * W t z) =ᶠ[𝓝 y] (fun z =>
      heightSpeed g T p t z - deriv (fun z => D t z * W t z) z - heightSpeedAt g (t/T) Q z) := by
    filter_upwards [h.section_mem hd] with z hz
    rw [h.flux hQ hq hz]
    ring
  have h₃ : HasDerivAt (heightSpeedAt g (t/T) Q)
      (slopeSource g T Q t y) y := h₂.differentiableAt.hasDerivAt
  have h₄ := ((h₁.sub (has_second hD)).sub h₃).congr_of_eventuallyEq he
  refine (((h.slope_time hd).inv (h.pos hd).ne').sub_const (Q y)⁻¹).congr_deriv ?_
  change _ = deriv (deriv (fun z => D t z*W t z)) y + deriv (fun z => b t z*W t z) y + _
  rw [h₄.deriv]
  ring

end OpenBranch

end FrontSelection
