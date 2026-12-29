module

public import Solutions.Support.NagumoStep
public import Solutions.Support.Exposed

/-! # A continued path forces the cost at every positive slow distance -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

namespace Nagumo

variable {H : Cost} {s l : ℝ}

lemma launch_time (hl : 0 < l) : ∃ s > (1:ℝ), s*(s-1)/2 = qN*l := by
  have hq := pos
  have h₀ : 1 < 1+8*qN*l := by nlinarith
  have h₁ : 1 < Real.sqrt (1+8*qN*l) := by
    rw [Real.lt_sqrt zero_le_one]
    simpa using h₀
  exact ⟨(1+Real.sqrt (1+8*qN*l))/2,by linarith,
    by nlinarith [Real.sq_sqrt (zero_le_one.trans h₀.le)]⟩

lemma forced_exponent (hH : Regular H)
    (he : EqOn (position nagumo H) nagumoC (Ioi 0)) (hs : 1 < s) :
    qN ∈ exponents (growth nagumo) (leastSpeed nagumo) H s := by
  have hp := one_pos.trans hs
  have ha := medium (s+1) (by linarith)
  have G := (branch _).geometry ha
  have hs' : s ∈ Ioo 0 (s+1) := ⟨hp,lt_add_one _⟩
  have hd : HasDerivAt (path (growth nagumo) (leastSpeed nagumo) H)
      (qN + s/qN) s := (derivC s).congr_of_eventuallyEq
    (eventually_of_mem (Ioi_mem_nhds hp) (fun _ h => he h))
  obtain ⟨d,h⟩ := hH
  have hv := (velocity_max G h (Ioo_subset_Ioc_self hs')).1
  rw [← derivative_right_eq hd.differentiableAt (velocity_sides G h hs').rightDeriv,
    hd.deriv] at hv
  have hl : qN^2 < growth nagumo s := by rw [square,growth_eq]; linarith
  rcases hv with h₁|⟨k,hk,_⟩
  · have hm := (cubic hp.le).1.2.2
    rw [ite_eq_right hl.not_ge,growth_eq] at hm
    exact False.elim ((speed_strict hp.le pos (by rw [square]; linarith)).ne
      (hm.symm.trans h₁.symm))
  obtain ⟨r,u,p,ac⟩ := hk
  have he' := ac.small_root G ⟨d,h⟩ hs' hd.differentiableAt
  have hn := nuMinus_of_sum pos hl.le
  rw [hd.deriv] at he'
  rw [growth_eq] at hn he'
  rw [← he'.trans hn]
  exact ⟨r,u,p,ac⟩

lemma forced_cost (hH : Regular H)
    (he : EqOn (position nagumo H) nagumoC (Ioi 0)) (hl : 0 < l) :
    H l = ↑(qN*l) := by
  obtain ⟨s,hs,hℓ⟩ := launch_time hl
  obtain ⟨r,u,p,hr,hlau,hc,hy⟩ := forced_exponent hH he hs
  have hh := hc.2.2.2.1
  rw [primitive_eq,primitive_eq,square] at hh
  rcases hlau with ⟨rfl,rfl⟩|⟨rfl,hu,hp⟩
  · have h₁ : 0 < (s-r)*(s+r-1) :=
      mul_pos (sub_pos.mpr hc.1) (by linarith)
    linarith only [h₁,hh]
  have hp' : p = qN*l := by linarith only [hh,hℓ]
  rw [launchPoint,ite_eq_right hu.ne',sub_zero] at hy
  have he' : nagumoC s = u+2*qN*s := (he (one_pos.trans hs)).symm.trans hy
  have hq := pos
  unfold nagumoC at he'
  field_simp at he'
  have hu' : u = l := by
    apply mul_left_cancel₀ hq.ne'
    linarith only [he',hℓ,congrArg (· * s) square]
  rwa [hu',hp'] at hp

end Nagumo

end FrontSelection
