module

public import Solutions.Support.ShootingExtension

/-! # Smooth local dependence in the complete jet and correction spaces -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

namespace Shooting

variable {a b : ℝ} {h : Scalar} {J : JetSpace} (H : Perturbation a b h)
  (hj : Represents J h)
include H hj

lemma ext_lip : LipschitzOnWith (369/500)
    (fun x => mapExt H.ratio ((a,b,J),x)) disk := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx z hz
  simp only [NNReal.coe_div,NNReal.coe_ofNat]
  rw [dist_iff (by positivity),map_eval H hj hx,map_eval H hj hz]
  exact contracts H (disk_iff.mp hx) (disk_iff.mp hz) dist_nonneg ((dist_iff dist_nonneg).mp le_rfl)

lemma ext_fixed :
    ∃ x : Space, disk ∈ 𝓝 x ∧ x ∈ disk ∧ mapExt H.ratio ((a,b,J),x) = x := by
  obtain ⟨p,⟨hp,he⟩,_⟩ := fixedPoint H
  let x := bundle hp
  have hx : x ∈ disk := disk_iff.mpr hp
  have hi := inside H hp
  rw [he] at hi
  have hn : ‖x‖ ≤ 1/40 := (norm_iff (by norm_num)).mpr hi
  have he' : mapExt H.ratio ((a,b,J),x) = x := by
    apply raw_injective
    rw [map_eval H hj hx]
    exact he
  refine ⟨x,Metric.closedBall_mem_nhds_of_mem ?_,hx,he'⟩
  rw [Metric.mem_ball,dist_zero_right]
  exact hn.trans_lt (by norm_num)

/-- Analyticity of a local extension at its center gives a single open
neighborhood of smoothness. The validity assertions are restricted to
jets coming from actual admissible perturbations. -/
lemma local_output :
    ∃ (V : Set Parameters) (F : Parameters → CorrectionSpace),
      IsOpen V ∧ (a,b,J) ∈ V ∧ ContDiffOn ℝ ∞ F V ∧
      ∀ p ∈ V, ∀ h' : Scalar, Represents p.2.2 h' → Perturbation p.1 p.2.1 h' →
        let w : Scalar := (F p).2.1
        let P := fun y => p.2.1 * (1 + logistic y * w y)
        RapidPair p.1 p.2.1 h' ((F p).1, P) ∧ ∀ y, HasDerivAt w ((F p).2.2 y) y := by
  let p : Parameters := (a,b,J)
  obtain ⟨x,hD,hx,he⟩ := ext_fixed H hj
  have hb : p.2.1 ≠ 0 := H.1.ne'
  obtain ⟨w,hw,hc,hf⟩ := SmoothFixedPoint.exists_solution
    (map_smooth H.ratio hb hx) he (by norm_num) hD (ext_lip H hj)
  let F := fun v => output v (w v)
  have hF : ContDiffAt ℝ ω F p := by
    have ho := output_smooth hb (x := w p) (by rwa [hw])
    exact ho.comp p (contDiffAt_id.prodMk hc)
  have hV : ∀ᶠ v in 𝓝 p, w v ∈ disk ∧ mapExt H.ratio (v,w v) = w v ∧ ContDiffAt ℝ ω F v :=
    (hc.continuousAt.eventually (show ∀ᶠ y in 𝓝 (w p), y ∈ disk by rwa [hw])).and
      (hf.and (hF.eventually (by simp)))
  obtain ⟨V,hsub,hopen,hp⟩ := mem_nhds_iff.mp hV
  refine ⟨V,F,hopen,hp,fun v hv => ((hsub hv).2.2.of_le le_top).contDiffWithinAt,?_⟩
  rintro ⟨a',b',J'⟩ hv h' hj' H'
  exact ext_solution H.ratio H' hj' (hsub hv).1 (hsub hv).2.1

end Shooting

end FrontSelection
