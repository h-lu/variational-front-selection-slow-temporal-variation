module

public import Solutions.Support.SpatialDerivatives
public import Solutions.Support.SlopeCoercivity

/-! # Defect and normalized slope equations at intermediate heights -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

lemma defect_algebra (f f' F F' F'' d d₂ d₃ : ℝ) (hne : F ≠ 0) :
    -(d₃+f'*d)-F'*(d₂+f) =
      -d₃-(F''*d^2+F'*d₂) + (f'+F''*(-d-F+2*F))*(-d-F) +
        F^2*((f'*F-f*F')/F^2+F'') := by
  field_simp
  ring

lemma ratio_algebra (f f' F F' F'' d d₂ d₃ R' R'' : ℝ) (hne : F ≠ 0)
    (he : -d₃ = R''*F + 2*R'*(F'*d) + (-d/F)*(F''*d^2+F'*d₂)) :
    (-(d₃+f'*d)*F-(-d)*(F'*(d₂+f)))/F^2 =
      R''-2*F'*(-d/F)*R'+(-d/F)*F*((f'*F-f*F')/F^2+F''*(-d/F)^2) := by
  rw [show -(d₃+f'*d) = -d₃-f'*d by ring,he]
  field_simp
  ring

namespace Parabolic

variable {S T t x : ℝ} {g : Medium} {v F : Scalar} {u : Field}
    (p : Parabolic S T g v u)
include p

lemma reaction_at (ht : t ∈ Ioc 0 (S*T)) (hz : u t x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (reaction g (t/T)) (reactionD g (t/T) (u t x)) (u t x) :=
  (p.adm.react_deriv (div_mem_window p.scale (Ioc_subset_Icc_self ht))
    (Ioo_subset_Icc_self hz)).hasDerivAt (Icc_mem_nhds hz.1 hz.2)

lemma identities (hF : ContDiff ℝ 2 F) (ht : t ∈ Ioo 0 (S*T))
    (hz : u t x ∈ Ioo (0:ℝ) 1) (hne : F (u t x) ≠ 0) :
    let z := u t x
    let f := reaction g (t/T)
    let w := slopeDefect u F
    let R := slopeRatio u F
    let h := deriv (fun y => f y / F y) z
    let F₂ := deriv (deriv F) z
    ContDiffAt ℝ 2 (w t) x ∧ ContDiffAt ℝ 2 (R t) x ∧
    HasDerivAt (fun τ => w τ x)
      (dxx w t x + (deriv f z + F₂*(w t x + 2*F z))*w t x + (F z)^2*(h + F₂)) t ∧
    HasDerivAt (fun τ => R τ x)
      (dxx R t x - 2*deriv F z*R t x*dx R t x + R t x*F z*(h + F₂*(R t x)^2)) t := by
  have ht' := Ioo_subset_Ioc_self ht
  have hu : ContDiffAt ℝ 2 (u t) x := (p.path.c2 p.first ht').contDiffAt
  have ha : ContDiffAt ℝ 2 (fun y => -dx u t y) x := (p.first.c2 p.second ht').contDiffAt.neg
  have hb : ContDiffAt ℝ 2 (fun y => F (u t y)) x := hF.contDiffAt.comp x hu
  have hf := p.reaction_at ht' hz
  have hh := (hf.div (has_first hF.contDiffAt) hne).deriv
  have hc := (has_first hF.contDiffAt).comp t (p.time ht x)
  have hd := (p.time_dx ht x).neg
  have he : dxx (slopeDefect u F) t x =
      -dxx (dx u) t x -
        (deriv (deriv F) (u t x)*(dx u t x)^2 + deriv F (u t x)*dxx u t x) := by
    refine (second_sub ha hb).trans ?_
    simp only [p.anti_second ht',second_comp hF hu]
    rfl
  have hr : -dxx (dx u) t x =
      dxx (slopeRatio u F) t x * F (u t x) +
      2 * dx (slopeRatio u F) t x * (deriv F (u t x)*dx u t x) +
      (-dx u t x/F (u t x)) * (deriv (deriv F) (u t x)*(dx u t x)^2 +
        deriv F (u t x)*dxx u t x) := by
    have h := second_div_mul ha hb hne
    have h₁ : deriv (fun y => F (u t y)) x = deriv F (u t x)*deriv (u t) x :=
      ((has_first hF.contDiffAt).comp x (has_first hu)).deriv
    dsimp only at h
    rw [p.anti_second ht',second_comp hF hu,h₁] at h
    exact h
  refine ⟨ha.sub hb,ha.div hb hne,?_,?_⟩
  · rw [he,hf.deriv]
    change HasDerivAt _ (_ + _ + _ * (deriv (reaction g (t/T) / F) (u t x) + _)) _
    rw [hh]
    convert! hd.sub hc using 1
    exact (defect_algebra _ _ _ _ _ _ _ _ hne).symm
  change HasDerivAt _ (_ - _ + _ * (deriv (reaction g (t/T) / F) (u t x) + _)) _
  rw [hh]
  convert! hd.div hc hne using 1
  exact (ratio_algebra _ _ _ _ _ _ _ _ _ _ hne hr).symm

end Parabolic

end FrontSelection
