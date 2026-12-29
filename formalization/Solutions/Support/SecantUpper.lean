module

public import Solutions.Support.LocalCut

/-! # Two local upper estimates for secants -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {a c : Scalar} {H : Cost} {S s d u v ε δ : ℝ}

lemma local_secant (hg : Geometry S a c) (hH : RegularWith H d)
    (hs : s ∈ Ioc 0 S) (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ v ∈ Ioc 0 S, ∀ u ∈ Ico 0 v, |u-s| < δ → |v-s| < δ →
      path a c H v ≤ path a c H u + (velocity a c H s + ε)*(v-u) := by
  let Y := path a c H
  let V := velocity a c H s
  have hf := (general_of_regular hH).floor
  obtain ⟨ρ,hρ,hcut⟩ := local_cut hg hH hs (half_pos hε)
  obtain ⟨γ,hγ,hfast⟩ := near_velocity hg hH hs (half_pos hε)
  obtain ⟨η,hη,hc⟩ := window_radius hg.2.2.1 (Ioc_subset_Icc_self hs) hε
  obtain ⟨L,B⟩ := motion_bound hg hH.2.1
  obtain ⟨θ,hθ,hL⟩ := positive_scale (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) B.nonneg) hγ
  let δ := min (min ρ γ) (min η θ)
  refine ⟨δ,lt_min (lt_min hρ hγ) (lt_min hη hθ),?_⟩
  intro v hv u hu hu' hv'
  have hcl (x : ℝ) (hx : x ∈ Icc u v) :
      |x-s| < ρ ∧ |x-s| < γ ∧ |x-s| < η ∧ |x-s| < θ := by
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp (close_middle hu' hv' hx)
    exact ⟨(lt_min_iff.mp h₁).1,(lt_min_iff.mp h₁).2,lt_min_iff.mp h₂⟩
  have hc' (x : ℝ) (hx : x ∈ Icc u v) : c x ≤ V + ε := by
    have h := (abs_lt.mp (hc x (Icc_subset_Icc hu.1 hv.2 hx) (hcl x hx).2.2.1)).2
    unfold V
    linarith only [h,velocity_wave hg hH hs]
  have hw (x y : ℝ) (hx : u ≤ x) (hxy : x < y) (hy : y ≤ v) :
      (∫ z in x..y, c z) ≤ (V + ε)*(y-x) :=
    integral_bound hg.2.2.1 (hu.1.trans hx) hxy.le (hy.trans hv.2)
      (fun _ h => hc' _ (Icc_subset_Icc hx hy h))
  have hw' (x : ℝ) (hx : x ∈ Icc 0 u) := path_wave hg hf hx (hu.2.le.trans hv.2)
  refine crossing_upper hu.1 hu.2.le (fun _ hx => trim_eq hg hH le_rfl hx.1 (hx.2.trans hv.2))
    hw (fun _ _ hx h₁ h₂ hy => crossing_wave hg (Ico_subset_Icc_self hu) hv.2 hw' hw
      le_rfl hx h₁ h₂ hy) ?_ ?_ le_rfl
  · intro x y k hx hy C
    have hy' : y ∈ Icc u v := ⟨(hx.trans C.1).le,hy⟩
    exact le_trans (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le
      (C.endpoint hg.window (hu.1.trans hx.le) (hy.trans hv.2) le_rfl)) (by norm_num))
      ((hg.2.2.2 y (Icc_subset_Icc hu.1 hv.2 hy')).2.1.trans (hc' y hy'))
  intro r b l h k hr hru hub hb hl C hk
  have hb' : b ∈ Ioc 0 S := ⟨hu.1.trans_lt hub,hb.trans hv.2⟩
  have hu₀ := hcl u (left_mem_Icc.mpr hu.2.le)
  have hb₀ := hcl b ⟨hub.le,hb⟩
  have hz := Flight.of_chord hg hH hr hb'.2 hl C hk
  rcases le_or_gt (Flight.deficit a c H (Flight.make b l h r k)) γ with hdef|hdef
  · have hspeed : arrival a s k < V + ε/2 :=
      (le_max_right _ _).trans_lt (hfast _ hz hb₀.2.1.le hdef)
    have hcut' := hcut b hb' u ⟨hu.1,hub⟩ hu₀.1 hb₀.1 r ⟨hr,hru⟩ l h k hl C hk
    change _ ≤ _ + (V+ε)*_
    linarith only [hcut',mul_le_mul_of_nonneg_right hspeed.le (sub_pos.mpr hub).le]
  change γ < Y b - (Y r + l + 2*k*(b-r)) at hdef
  have hinc : Y b ≤ Y u + L*(b-u) := B.path_inc hg hH ⟨hu.1,hub.le⟩ hb'.2
  have hlen : b-u ≤ 2*θ := by
    linarith only [(abs_lt.mp hu₀.2.2.2).1,(abs_lt.mp hb₀.2.2.2).2]
  have hpos : 0 < V+ε := add_pos ((hg.2.2.2 s (Ioc_subset_Icc_self hs)).2.2.trans_le
    (velocity_wave hg hH hs)) hε
  change Y r + _ ≤ Y u + (V+ε)*(b-u)
  linarith only [hdef,hinc,hL,mul_le_mul_of_nonneg_left hlen B.nonneg,
    mul_pos hpos (sub_pos.mpr hub)]

lemma upper_secant_facts (hg : Geometry S a c) (hH : RegularWith H d)
    (hs : s ∈ Ioc 0 S) (hε : 0 < ε) :
    let Y := path a c H
    let V := velocity a c H
    ∃ δ > (0:ℝ), ∀ b ∈ Ioc 0 S, ∀ u ∈ Ico 0 b, |u-s| < δ → |b-s| < δ →
      Y b - Y u ≤ (V s + ε)*(b-u) ∧
      ∀ r ∈ Icc 0 u, ∀ l h k : ℝ, Launch H r l h → Chord a r b h k →
        (if l = 0 then floorSpeed S c / 2 else d) ≤ k →
        let error := Y b - launchPoint Y r l - 2*k*(b-r)
        error ≤ δ → Y b - Y u ≤ (arrival a s k + ε)*(b-u) + error := by
  intro Y V
  obtain ⟨δ,hδ,h⟩ := local_secant hg hH hs hε
  obtain ⟨ρ,hρ,h'⟩ := local_cut hg hH hs hε
  refine ⟨min δ ρ,lt_min hδ hρ,?_⟩
  intro b hb u hu hu' hb'
  refine ⟨sub_le_iff_le_add'.mpr (h b hb u hu (lt_min_iff.mp hu').1 (lt_min_iff.mp hb').1),?_⟩
  intro r hr l hp k hl C hk E _
  have hc := h' b hb u hu (lt_min_iff.mp hu').2 (lt_min_iff.mp hb').2 r hr l hp k hl C hk
  unfold E Y
  rw [launch_add hl (path_zero _ _ _)]
  linarith only [hc]

end FrontSelection
