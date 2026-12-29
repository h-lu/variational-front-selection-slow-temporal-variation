module

public import Solutions.Support.OpenBranch

/-! # Inverse velocity and the parabolic equation for the slope -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {S T t y : ℝ} {g : Medium} {v : Scalar} {u X P : Field} {D : Set (ℝ × ℝ)}

lemma derivative_speed (hg : Admissible S g) (hT : 0 < T) (ht : t ∈ Ioc 0 (S*T))
    (hc : ContDiffAt ℝ 2 (P t) y) (hp : 0 < P t y) :
    HasDerivAt (heightSpeed g T P t) (-(slopeRHS g T P t y)/(P t y)^2) y := by
  have hd : DifferentiableAt ℝ (g (t/T)) (logistic y) :=
    (hg.amp_deriv (div_mem_window hT (Ioc_subset_Icc_self ht))
      (logistic_unit _)).hasDerivAt (Icc_mem_nhds (logistic_pos y) (logistic_lt y)) |>.differentiableAt
  have h₁ := has_first hc
  have h₂ := (hd.hasDerivAt.comp y (logistic_deriv y)).div h₁ hp.ne'
  convert! ((has_second hc).neg.add ((skew_deriv y).mul h₁)).add h₂ using 1
  simp only [slopeRHS,dx,dxx,show dx P t = deriv (P t) from rfl,Function.comp_apply]
  field_simp
  ring

namespace OpenBranch

variable (h : OpenBranch S T g v u X D)
include h

lemma slope_space (hd : (t,y) ∈ D) :
    let p := branchSlope u X
    dx p t y = skew y * p t y - dxx u t (X t y) / (p t y * jac y) := by
  have hd' := h.pde.first.diff (Ioo_subset_Ioc_self (h.time hd)) (X t y)
  have h₁ := (hd'.hasDerivAt.comp y (h.derivative hd)).neg.div (jac_deriv y) (jac_pos y).ne'
  have hx := (h.neg hd).ne
  have hj := jac_pos y
  refine h₁.deriv.trans ?_
  simp only [Pi.neg_apply,Function.comp_apply,branchSlope,slopeAt]
  change (- (dxx u t (X t y) * _) * _ - _ * _) / _ = _
  field_simp
  ring

lemma speed_eq (hd : (t,y) ∈ D) :
    heightSpeed g T (branchSlope u X) t y =
      (dxx u t (X t y) + reaction g (t/T) (logistic y)) / (-dx u t (X t y)) := by
  have hx := (h.neg hd).ne
  have hj := jac_pos y
  change -dx (branchSlope u X) t y + _ + _ = _
  rw [h.slope_space hd]
  simp only [branchSlope,slopeAt,neg_sub,sub_add_cancel]
  rw [show reaction g (t/T) (logistic y) = jac y*g (t/T) (logistic y) from rfl]
  field_simp
  ring

lemma x_time (hd : (t,y) ∈ D) :
    HasDerivAt (fun r => X r y) (heightSpeed g T (branchSlope u X) t y) t :=
  (h.speed_eq hd).symm ▸ h.velocity hd

lemma slope_time (hd : (t,y) ∈ D) :
    HasDerivAt (fun r => branchSlope u X r y)
      (slopeRHS g T (branchSlope u X) t y) t := by
  let p := branchSlope u X
  let q := X t y
  let f := reaction g (t/T)
  have ht := h.time hd
  have ht' := Ioo_subset_Ioc_self ht
  have hv := moving_value (u := dx u) (fun _ hr => h.pde.first.diff hr)
    h.pde.first.gradient.cont ht (h.x_time hd) (h.pde.time_dx ht q)
  have hn := (h.neg hd).ne
  have hj := jac_pos y
  have hp := h.pos hd
  have hd₁ : HasDerivAt (dxx u t) (dxx (dx u) t q) q :=
    (h.pde.second.diff ht' _).hasDerivAt
  have hd₂ : HasDerivAt (dx u t) (dxx u t q) q :=
    (h.pde.first.diff ht' _).hasDerivAt
  have hu : HasDerivAt (u t) (dx u t q) q := (h.pde.path.diff ht' _).hasDerivAt
  have hf : HasDerivAt f (reactionD g (t/T) (u t q)) (u t q) :=
    (h.pde.adm.react_deriv (div_mem_window h.pde.scale (Ioc_subset_Icc_self ht'))
      (h.pde.range _ (Ioc_subset_Icc_self ht') _)).hasDerivAt
        (by rw [show u t q = _ from h.value hd]; exact Icc_mem_nhds (logistic_pos y) (logistic_lt y))
  have H := ((hd₁.add (hf.comp q hu)).div hd₂.neg (neg_ne_zero.mpr hn)).comp y (h.derivative hd)
  have he : heightSpeed g T p t =ᶠ[𝓝 y] (fun z =>
      (dxx u t (X t z) + f (u t (X t z))) / (-dx u t (X t z))) := by
    filter_upwards [h.section_mem hd] with z hz
    exact (h.speed_eq hz).trans (by rw [h.value hz])
  have hs := (derivative_speed h.pde.adm h.pde.scale ht' (h.smooth hd) hp).unique
    (H.congr_of_eventuallyEq he)
  refine (hv.neg.div_const (jac y)).congr_deriv ?_
  simp only [Pi.neg_apply,Pi.add_apply,Function.comp_apply] at hs
  rw [h.speed_eq hd,← h.value hd]
  unfold f q at hs
  unfold q
  simp only [branchSlope,slopeAt] at hs ⊢
  field_simp at hs ⊢
  rw [show dx (dx u) t = dxx u t from rfl]
  linarith only [hs]

end OpenBranch

end FrontSelection
