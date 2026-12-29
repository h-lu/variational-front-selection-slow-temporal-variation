module

public import Solutions.Support.HeatTrace
public import Solutions.Support.NonlinearRegularity

/-! # Almost-everywhere and local integral convergence for the nonlinear equation -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {S T : ℝ} {g : Medium} {v z : Scalar} {u w : Field}

namespace Parabolic
variable (p : Parabolic S T g v u)
include p

lemma recovery :
    ∀ᵐ x, Tendsto (fun t => u t x) (𝓝[>] 0) (𝓝 (v x)) := by
  obtain ⟨M,hm⟩ := forcing_strip p.adm.react_cont p.scale le_rfl p.joint p.range
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioc 0 (S*T) := by
    rw [← nhdsWithin_Ioc_eq_nhdsGT (mul_pos p.adm.1 p.scale)]
    exact eventually_mem_nhdsWithin
  filter_upwards [p.initial.heat_recovery] with x hx
  have hi : Tendsto (fun t => u t x - heat t v x) (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero_norm' (he.mono fun t ht => ?_) (a := fun t => (t-0)*M)
    · simpa using ((show Tendsto (fun t => t) (𝓝[>] (0:ℝ)) (𝓝 0) from
        continuousWithinAt_id).mul_const M)
    rw [Real.norm_eq_abs,p.mild.law _ ht,sub_zero,add_sub_cancel_left]
    simpa using potential_bound hm ht x
  simpa using hi.add hx

lemma local_recovery (B : ℝ) (hB : 0 < B) :
    Tendsto (fun t => ∫ x in -B..B, |u t x-v x|) (𝓝[>] 0) (𝓝 0) := by
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioc 0 (S*T) := by
    rw [← nhdsWithin_Ioc_eq_nhdsGT (mul_pos p.adm.1 p.scale)]
    exact eventually_mem_nhdsWithin
  simp_rw [intervalIntegral.integral_of_le (neg_le_self hB.le)]
  have h : Tendsto (fun t => ∫ x in Ioc (-B) B, |u t x - v x|) (𝓝[>] 0)
      (𝓝 (∫ _x in Ioc (-B) B, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      (he.mono fun _ ht => (((p.joint.slice ht).aemeasurable.sub p.initial.1).norm.restrict
        |>.aestronglyMeasurable)) (he.mono fun t ht => Eventually.of_forall fun x => ?_)
      (integrableOn_const (by simp)) ?_
    · rw [Real.norm_eq_abs,abs_abs]
      exact unit_dist (p.range _ (Ioc_subset_Icc_self ht) x) (p.initial.2 x)
    exact ae_restrict_of_ae (p.recovery.mono fun x hx => by simpa using (hx.sub_const (v x)).abs)
  simpa only [integral_zero] using h

lemma representative (he : v =ᵐ[volume] z)
    (hw : Solves S T g z w) : EqOn u w (Ioc 0 (S*T)) := by
  obtain ⟨L,hF⟩ := p.adm.extension
  exact (p.mild.extended p.range).unique (hw.1.extended hw.2.1) hF p.scale he

end Parabolic

end FrontSelection
