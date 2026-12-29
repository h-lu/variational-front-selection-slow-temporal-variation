module

public import Solutions.Support.InitialIntervals

/-! # Uniform decay margin on short intervals of emission -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

def localWeight (c : Scalar) (κ r : ℝ) := c r / 2 - κ

structure ShortWall (S : ℝ) (a c : Scalar) (H : Cost) (d η σ κ ρ : ℝ) (F : Scalar)
    : Prop extends MovingWall S a c H d η σ F where
  weight : κ ∈ Ioo 0 (floorSpeed S c/2)
  radius : 0 < ρ
  pos : ∀ r ∈ Icc 0 S, 0 < localWeight c κ r
  variation : ∀ r ∈ Icc 0 S, ∀ z ∈ Icc r (min S (r+ρ)),
    localWeight c κ r ≤ localWeight c κ z + κ/4
  gap : ∀ r ∈ Icc 0 S, ∀ᵐ z ∂volume.restrict (Icc r (min S (r+ρ))),
    (localWeight c κ r)^2 - localWeight c κ r * deriv F z + a z + σ ≤ -σ

variable {S d η σ κ ρ r s : ℝ} {a c F : Scalar} {H : Cost}

lemma shifted_deriv (hg : Geometry S a c) (hH : Regular H) (η : ℝ) :
    ∀ᵐ z ∂volume.restrict (Icc 0 S),
      DifferentiableAt ℝ (shifted (path a c H) η) z ∧
      c z + η ≤ deriv (shifted (path a c H) η) z := by
  obtain ⟨L,hL⟩ := path_lip hg hH
  obtain ⟨d,hd⟩ := hH
  filter_upwards [ae_Icc_open 0 S,ae_diff_ac (ac_lip hL hg.1.le) hg.1.le] with z hz h
  have h₁ := ((hasDerivAt_id' z).const_add (1:ℝ)).const_mul η
  rw [mul_one] at h₁
  have h₂ : HasDerivAt (shifted (path a c H) η) (deriv (path a c H) z + η) z :=
    h.hasDerivAt.add h₁
  refine ⟨h₂.differentiableAt,?_⟩
  rw [h₂.deriv,derivative_right_eq h (velocity_sides hg hd hz).rightDeriv]
  exact add_le_add (velocity_wave hg hd (Ioo_subset_Ioc_self hz)) le_rfl

lemma localWeight_cont (hg : Geometry S a c) (κ : ℝ) :
    ContinuousOn (localWeight c κ) (Icc 0 S) :=
  (hg.2.2.1.div_const _).sub continuousOn_const

lemma short_radius (hg : Geometry S a c) (he : 0 < η) (hk : 0 < κ)
    (hk' : κ ≤ floorSpeed S c/4) (hk'' : κ^2 ≤ η*floorSpeed S c/16)
    (hs : σ ≤ η*floorSpeed S c/32) :
    ∃ ρ > (0:ℝ), ∀ r ∈ Icc 0 S, ∀ z ∈ Icc r (min S (r+ρ)),
    localWeight c κ r ≤ localWeight c κ z + κ/4 ∧
    (localWeight c κ r)^2 - localWeight c κ r * (c z+η) + a z + σ ≤ -σ := by
  let k := localWeight c κ
  let G := fun p : ℝ × ℝ => (k p.1)^2 - k p.1 * (c p.2+η) + a p.2
  let I := Icc (0:ℝ) S
  have hc := localWeight_cont hg κ
  have h₁ : ContinuousOn (fun p : ℝ × ℝ => k p.1) (I ×ˢ I) :=
    hc.comp continuous_fst.continuousOn (fun _ hp => hp.1)
  have h₂' : ContinuousOn (fun p : ℝ × ℝ => c p.2) (I ×ˢ I) :=
    hg.2.2.1.comp continuous_snd.continuousOn (fun _ hp => hp.2)
  have h₂ : ContinuousOn G (I ×ˢ I) := ((h₁.pow 2).sub (h₁.mul
    (h₂'.add continuousOn_const))).add
      (hg.2.1.comp continuous_snd.continuousOn (fun _ hp => hp.2))
  have hf := hg.floor.1
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous h₂)
    (η*floorSpeed S c/16) (by positivity)
  obtain ⟨δ',hδ',hd'⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hc) _ (by positivity : 0 < κ/4)
  let ρ := min δ δ'/2
  refine ⟨ρ,by unfold ρ; positivity,fun r hr z hz => ?_⟩
  have hz' : z ∈ I := ⟨hr.1.trans hz.1,hz.2.trans (min_le_left _ _)⟩
  have hm : dist z r < δ ∧ dist z r < δ' := by
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hz.1)]
    have h := hz.2.trans (min_le_right _ _)
    unfold ρ at h
    constructor <;> linarith [min_le_left δ δ',min_le_right δ δ']
  have h₃ := hd (r,z) ⟨hr,hz'⟩ (r,r) ⟨hr,hr⟩ (by simp [Prod.dist_eq,hm.1])
  have h₄ := hd' z hz' r hr hm.2
  rw [Real.dist_eq] at h₃ h₄
  refine ⟨by linarith [(abs_lt.mp h₄).1],?_⟩
  have h₅ := hg.floor.2.2 (mem_image_of_mem c hr)
  have h₆ := (hg.2.2.2 _ hr).2.1
  have h₇ : 4*a r ≤ (c r)^2 := by
    nlinarith [sq_le_sq₀ (by positivity : 0 ≤ 2*Real.sqrt (a r))
      (hg.2.2.2 _ hr).2.2.le |>.mpr h₆,Real.sq_sqrt (hg.2.2.2 _ hr).1]
  have h₈ := (abs_lt.mp h₃).2
  dsimp only [G,k,localWeight] at h₈ ⊢
  linarith only [h₈,h₇,hk'',hs,mul_le_mul_of_nonneg_left h₅ he.le,
    mul_le_mul_of_nonneg_left hk' he.le,mul_pos he hf]

lemma short_wall (hg : Geometry S a c) (hH : RegularWith H d) (he : 0 < η) :
    ∃ κ σ ρ, ShortWall S a c H d η σ κ ρ (shifted (path a c H) η) := by
  let F := shifted (path a c H) η
  let M := floorSpeed S c
  have hm : 0 < M := hg.floor.1
  have hd := hH.2.1
  have hS := hg.1
  obtain ⟨κ,hk,hk'⟩ := exists_between (show 0 < min (M/4) (min 1 (η*M/16)) by positivity)
  obtain ⟨hk₁,hk₂,hk₃⟩ := (show κ < M/4 ∧ κ < 1 ∧ κ < η*M/16 by
    simpa only [lt_min_iff] using hk')
  obtain ⟨σ,hs,hs'⟩ := exists_between (show 0 < min (η^2/8) (min (η*M/32) (d*η/8/S))
    by positivity)
  simp only [lt_min_iff,lt_div_iff₀ hS] at hs'
  obtain ⟨ρ,hr,hρ⟩ := short_radius hg he hk hk₁.le (by change κ^2 ≤ η*M/16; nlinarith)
    hs'.2.1.le
  have hp (r : ℝ) (hr : r ∈ Icc 0 S) : 0 < localWeight c κ r := by
    have h₁ : M ≤ c r := hg.floor.2.2 (mem_image_of_mem c hr)
    unfold localWeight
    linarith
  refine ⟨κ,σ,ρ,⟨hg,hH,he,hs,hs'.1,hs'.2.2,rfl⟩,
    ⟨hk,by change κ < M/2; linarith⟩,hr,hp,fun _ hr _ hz => (hρ _ hr _ hz).1,?_⟩
  intro r hrr
  have h₁ := ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc hrr.1 (min_le_left S (r+ρ)))
    (shifted_deriv hg ⟨d,hH⟩ η)
  filter_upwards [h₁,ae_restrict_mem measurableSet_Icc] with z hz hz'
  linarith only [(hρ _ hrr _ hz').2,mul_le_mul_of_nonneg_left hz.2 (hp _ hrr).le]

end FrontSelection
