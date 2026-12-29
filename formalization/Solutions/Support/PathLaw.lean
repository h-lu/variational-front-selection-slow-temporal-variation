module

public import Solutions.Support.PairLimits

/-! # Velocity law at regular and singular times -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {a c : Scalar} {H : Cost} {S s d r l h k : ℝ}

lemma path_continuous (hg : Geometry S a c) (hH : Regular H) :
    ContinuousOn (path a c H) (Icc 0 S) := by
  obtain ⟨d,h⟩ := hH
  obtain ⟨L,B⟩ := motion_bound hg h.2.1
  exact (B.path_lipschitz hg h).continuousOn

lemma velocity_sides (hg : Geometry S a c) (hH : RegularWith H d)
    (hs : s ∈ Ioo 0 S) : VelocitySides (path a c H) (velocity a c H) s := by
  have P := velocity_pairs hg hH hs
  have hr := P.right_limit hs (fun _ => velocity_upper hg hH hs)
  have hn : ∀ᶠ v in 𝓝[<] s, 0 ≤ velocity a c H v := by
    filter_upwards [Ioo_mem_nhdsLT hs.1] with v hv
    have hv' : v ∈ Ioc 0 S := ⟨hv.1,hv.2.le.trans hs.2.le⟩
    exact (hg.2.2.2 v (Ioc_subset_Icc_self hv')).2.2.le.trans (velocity_wave hg hH hv')
  obtain ⟨l,hle,hl⟩ := P.left_limit hs hn
  have hc := (path_continuous hg ⟨d,hH⟩ s
    (Ioo_subset_Icc_self hs)).continuousAt (Icc_mem_nhds hs.1 hs.2)
  exact ⟨hr,P.right_derivative hs hr,l,hl,P.left_derivative hs hc hl,hle⟩

lemma path_law (hg : Geometry S a c) (hH : Regular H) :
    PathLaw S a c H := by
  obtain ⟨d,h⟩ := hH
  obtain ⟨L,B⟩ := motion_bound hg h.2.1
  refine ⟨path_zero _ _ _,fun _ hs => path_lub hg (general_of_regular h).floor hs,
    ⟨_,B.path_lipschitz hg h⟩,?_,?_,?_,?_⟩
  · rintro s hs k ⟨r,l,hp,ac⟩
    exact ac.positive hg h hs.2
  · intro s hs
    have hc := velocity_sides hg h hs
    exact ⟨velocity_max hg h (Ioo_subset_Ioc_self hs),hc.right,hc.rightDeriv,hc.left⟩
  · exact (countable_left_jumps _).mono fun _ h' =>
      ((velocity_sides hg h h'.1).jump h'.2).2
  · exact fun _ hs hd => ((velocity_sides hg h hs).jump hd).1

lemma Active.derivative_upper (ac : Active a c H s r l h k)
    (hg : Geometry S a c) (hH : RegularWith H d) (hs : s ∈ Ioo 0 S)
    (hd : DifferentiableAt ℝ (path a c H) s) :
    deriv (path a c H) s ≤ arrival a s k := by
  by_contra! hgt
  obtain ⟨w,hw,hw'⟩ := exists_between hgt
  obtain ⟨δ,hδ,hc⟩ := local_cut hg hH (Ioo_subset_Ioc_self hs) (sub_pos.mpr hw)
  have hlim := hd.hasDerivAt.tendsto_slope.mono_left (nhdsLT_le_nhdsNE s)
  apply hw'.not_ge
  apply le_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsLT ac.2.2.1.1,(near_abs s hδ).filter_mono nhdsWithin_le_nhds]
    with u hu hu'
  have hcut := hc _ (Ioo_subset_Ioc_self hs) u ⟨ac.1.trans hu.1.le,hu.2⟩ hu' (by simpa)
    r ⟨ac.1,hu.1.le⟩ _ _ _ ac.2.1 ac.2.2.1 (ac.exponent_lower hg hH hs.2.le)
  have he := ac.2.2.2
  rw [launch_add ac.2.1 (path_zero _ _ _)] at he
  rw [slope_comm,slope_le_iff hu.2]
  linarith only [he,hcut]

lemma Active.derivative (ac : Active a c H s r l h k)
    (hg : Geometry S a c) (hH : RegularWith H d) (hs : s ∈ Ioo 0 S)
    (hd : DifferentiableAt ℝ (path a c H) s) :
    arrival a s k = deriv (path a c H) s := by
  have he := derivative_right_eq hd (velocity_sides hg hH hs).rightDeriv
  exact le_antisymm ((active_velocity hg hH (Ioo_subset_Ioc_self hs) ac).trans_eq he.symm)
    (ac.derivative_upper hg hH hs hd)

lemma path_strict_deriv (hg : Geometry S a c) (hH : RegularWith H d) (hs : s ∈ Ioo 0 S)
    (hd : DifferentiableAt ℝ (path a c H) s) :
    ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ u v : ℝ,
      u < v → |u-s| < δ → |v-s| < δ →
      |(path a c H v - path a c H u)/(v-u) - deriv (path a c H) s| < ε := by
  have h := velocity_sides hg hH hs
  rw [derivative_right_eq hd h.rightDeriv]
  exact fun _ => (velocity_pairs hg hH hs).strict_slopes hs (h.cont hd)

end FrontSelection
