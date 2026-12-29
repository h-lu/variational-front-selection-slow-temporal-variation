module

public import Solutions.Support.Crossing

/-! # Uniform Lipschitz estimates under regular cost hypotheses -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {a c Y : Scalar} {H : Cost} {S t u v r s k L d : ℝ}

namespace MotionBound

variable (B : MotionBound S a c d L)
include B

lemma increments (hg : Geometry S a c) (hH : RegularWith H d)
    (ht : 0 ≤ t) (hu : u ∈ Icc t v) (hv : v ≤ S)
    (hlub : ∀ x ∈ Icc t v, IsLUB (sums a c H (floorSpeed S c/2) d t x) (Y x))
    (hwave : ∀ x ∈ Icc t u, Y x + (∫ z in x..u, c z) ≤ Y u)
    (heff : ∀ x ∈ Icc t u, ∀ l h, Launch H x l h →
      h ≤ primitive a u - primitive a x → Y x + l + effective a x u h ≤ Y u) :
    Y v ≤ Y u + L*(v-u) := by
  have hw (x y : ℝ) (hx : u ≤ x) (hxy : x < y) (hy : y ≤ v) :
      (∫ z in x..y, c z) ≤ L*(y-x) :=
    integral_bound hg.2.2.1 ((ht.trans hu.1).trans hx) hxy.le (hy.trans hv)
      (fun _ h => B.wave _ (Icc_subset_Icc ((ht.trans hu.1).trans hx) (hy.trans hv) h))
  refine crossing_upper hu.1 hu.2 hlub hw
    (fun _ _ h₁ h₂ h₃ h₄ => crossing_wave hg ⟨ht.trans hu.1,hu.2⟩ hv hwave hw ht h₁ h₂ h₃ h₄)
    (fun x y k hx hy => B.chord x y k ((ht.trans hu.1).trans hx.le) (hy.trans hv)) ?_ ht
  intro x y l h k hx hxu huy hy hl C hk
  have hr := ht.trans hx
  have hlow : min (floorSpeed S c/2) d ≤ k := by
    split at hk
    · exact (min_le_left _ _).trans hk
    exact (min_le_right _ _).trans hk
  have hcut := B.cut x y u h k l hr (hy.trans hv) ⟨hxu,huy⟩ (launch_nonneg hl hH.1)
    (launch_lower hl (fun _ => regular_lower hH)).2 hlow C
  rcases le_or_gt h (primitive a u - primitive a x) with h|h
  · linarith only [hcut.1 h,heff x ⟨hx,hxu⟩ _ _ hl h]
  have hw' := hwave x ⟨hx,hxu⟩
  have hi := hg.wave_lower hr hxu (hu.2.trans hv)
  linarith only [hcut.2 h,hw',hi,mul_nonneg hg.floor.1.le (sub_nonneg.mpr hxu)]

lemma path_inc (hg : Geometry S a c) (hH : RegularWith H d)
    (hu : u ∈ Icc 0 v) (hv : v ≤ S) :
    path a c H v ≤ path a c H u + L*(v-u) := by
  have hf := (general_of_regular hH).floor
  apply B.increments hg hH le_rfl hu hv
    (fun _ h => trim_eq hg hH le_rfl h.1 (h.2.trans hv))
    (fun _ h => path_wave hg hf h (hu.2.trans hv))
  intro x hx l h hl hh
  have he := path_effective hg hf hx (hu.2.trans hv) hl hh
  rwa [launch_add hl (path_zero _ _ _)] at he

lemma ordinary_inc (hg : Geometry S a c) (hd : 0 < d) (ht : 0 ≤ t)
    (hu : u ∈ Icc t v) (hv : v ≤ S) :
    ordinary a c t v ≤ ordinary a c t u + L*(v-u) := by
  have hH := step_regular hd
  apply B.increments hg hH ht hu hv
    (fun _ h => trim_eq hg hH ht h.1 (h.2.trans hv))
    (fun _ h => ordinary_wave hg ht h (hu.2.trans hv))
  intro x hx l h hl _
  obtain ⟨rfl,rfl⟩ := launch_step hl
  rw [add_zero]
  exact (add_le_add le_rfl
    (ordinary_effective hg (ht.trans hx.1) hx.2 (hu.2.trans hv))).trans
    (ordinary_concat hg ht hx (hu.2.trans hv))

lemma path_lipschitz (hg : Geometry S a c) (hH : RegularWith H d) :
    LipschitzOnWith ⟨L,B.nonneg⟩ (path a c H) (Icc 0 S) := by
  have hm := (path_mono hg (general_of_regular hH).floor).monotoneOn
  have h (x : ℝ) (hx : x ∈ Icc 0 S) (y : ℝ) (hy : y ∈ Icc 0 S) (hxy : x ≤ y) :
      dist (path a c H x) (path a c H y) ≤ L * dist x y := by
    rw [dist_comm,dist_comm x,Real.dist_eq,Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr (hm hx hy hxy)),abs_of_nonneg (sub_nonneg.mpr hxy)]
    linarith only [B.path_inc hg hH ⟨hx.1,hxy⟩ hy.2]
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rcases le_total x y with e|e
  · exact h _ hx _ hy e
  rw [dist_comm,dist_comm x]
  exact h _ hy _ hx e

end MotionBound

lemma ordinary_nonneg (hg : Geometry S a c) (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s ≤ S) :
    0 ≤ ordinary a c r s :=
  ((mul_nonneg hg.floor.1.le (sub_nonneg.mpr hrs)).trans
    (hg.wave_lower hr hrs hs)).trans ((ordinary_lub hg ⟨hr,hrs⟩ hs).1 (sums_wave _ _ _ _ _ hrs))

lemma ordinary_extend (hg : Geometry S a c) (hr : 0 ≤ r)
    (hu : u ∈ Icc r v) (hv : v ≤ S) : ordinary a c r u ≤ ordinary a c r v :=
  (le_add_of_nonneg_right (ordinary_nonneg hg (hr.trans hu.1) hu.2 hv)).trans
    (ordinary_concat hg hr hu hv)

lemma ordinary_prepend (hg : Geometry S a c) (hr : 0 ≤ r)
    (hu : u ∈ Icc r v) (hv : v ≤ S) : ordinary a c u v ≤ ordinary a c r v :=
  (le_add_of_nonneg_left (ordinary_nonneg hg hr hu.1 (hu.2.trans hv))).trans
    (ordinary_concat hg hr hu hv)

namespace MotionBound

variable (B : MotionBound S a c d L)
include B

lemma ordinary_delete (hg : Geometry S a c) (hd : 0 < d) (hr : 0 ≤ r)
    (hu : u ∈ Icc r v) (hv : v ≤ S) :
    ordinary a c r v ≤ L*(u-r) + ordinary a c u v := by
  apply (ordinary_lub hg ⟨hr,hu.1.trans hu.2⟩ hv).2
  intro z hz
  have hub {t y : ℝ} (ht : r ≤ t) (hts : t ≤ S)
      (hy : y ∈ sums a c stepCost 0 0 r t) : y ≤ L*(t-r) := by
    have h := B.ordinary_inc hg hd hr (left_mem_Icc.mpr ht) hts
    rw [ordinary_diag,zero_add] at h
    exact ((ordinary_lub hg ⟨hr,ht⟩ hts).1 hy).trans h
  suffices u ≤ v → z ≤ L*(u-r) + ordinary a c u v from this hu.2
  refine sums_induction (P := fun t y => u ≤ t → y ≤ L*(u-r) + ordinary a c u t) hz ?_ ?_
  · intro hur
    have e := le_antisymm hu.1 hur
    simp [e]
  intro x y z w i hx hy hw hz' ih huy
  have hy' := hy.trans hv
  have hx' := hw.1.le.trans hy'
  have hu' := hr.trans hu.1
  rcases le_total u x with hux|hxu
  · have hw' : w ≤ ordinary a c x y := by
      apply (ordinary_lub hg ⟨hr.trans hx,hw.1.le⟩ hy').1
      exact sums_single (segment_ordinary hw _ _)
    linarith only [hw',ih hux,ordinary_concat hg hu' ⟨hux,hw.1.le⟩ hy']
  have hpre := hub hx hx' hz'
  rcases hw.2 with rfl|⟨l,h,k,hl,_,C,_,rfl⟩
  · have h0 : x ∈ Icc 0 S := ⟨hr.trans hx,hx'⟩
    have h₁ : u ∈ Icc 0 S := ⟨hu',huy.trans hy'⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (window_integrable hg.2.2.1 h0 h₁)
      (window_integrable hg.2.2.1 h₁ ⟨hu'.trans huy,hy'⟩)]
    have hle := integral_bound hg.2.2.1 h0.1 hxu h₁.2
      (fun _ h => B.wave _ (Icc_subset_Icc h0.1 h₁.2 h))
    have hmem := (ordinary_lub hg ⟨hu',huy⟩ hy').1 (sums_wave _ _ _ _ _ huy)
    linarith only [hpre,hle,hmem]
  obtain ⟨rfl,rfl⟩ := launch_step hl
  have hk := B.chord x y k (hr.trans hx) hy' C
  have hsuf := C.suffix_path hg (hr.trans hx) hy' le_rfl ⟨hxu,huy⟩
  linarith only [hpre,mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr hxu),hsuf]

lemma ordinary_change (hg : Geometry S a c) (hd : 0 < d)
    (hr : r ∈ Icc 0 S) (hs : s ∈ Icc r S) (hu : u ∈ Icc 0 S) (hv : v ∈ Icc u S) :
    ordinary a c r s - ordinary a c u v ≤ L*|r-u| + L*|s-v| := by
  let z := max s v
  have hz : z ≤ S := max_le hs.2 hv.2
  have hsz : s ≤ z := le_max_left _ _
  have hvz : v ≤ z := le_max_right _ _
  have h1 := ordinary_extend hg hr.1 (show s ∈ Icc r z from ⟨hs.1,hsz⟩) hz
  have h2 := B.ordinary_inc hg hd hu.1 (show v ∈ Icc u z from ⟨hv.1,hvz⟩) hz
  have h3 : z-v ≤ |s-v| := by
    unfold z
    rw [← max_sub_sub_right,sub_self]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have h4 : ordinary a c r z ≤ L*|r-u| + ordinary a c u z := by
    rcases le_total r u with h|h
    · have hle : u-r ≤ |r-u| := by rw [abs_sub_comm]; exact le_abs_self _
      exact (B.ordinary_delete hg hd hr.1 ⟨h,hv.1.trans hvz⟩ hz).trans
        (add_le_add (mul_le_mul_of_nonneg_left hle B.nonneg) le_rfl)
    exact (ordinary_prepend hg hu.1 ⟨h,hs.1.trans hsz⟩ hz).trans
      (le_add_of_nonneg_left (mul_nonneg B.nonneg (abs_nonneg _)))
  linarith only [h1,h2,mul_le_mul_of_nonneg_left h3 B.nonneg,h4]

lemma ordinary_lipschitz (hg : Geometry S a c) (hd : 0 < d) :
    LipschitzOnWith ⟨2*L,mul_nonneg (by norm_num) B.nonneg⟩
      (Function.uncurry (ordinary a c))
      {p : ℝ × ℝ | p.1 ∈ Icc 0 S ∧ p.2 ∈ Icc p.1 S} := by
  apply LipschitzOnWith.of_dist_le_mul
  rintro ⟨r,s⟩ ⟨hr,hs⟩ ⟨u,v⟩ ⟨hu,hv⟩
  change dist (ordinary a c r s) (ordinary a c u v) ≤ 2*L * dist (r,s) (u,v)
  rw [Real.dist_eq,Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  have h₁ := B.ordinary_change hg hd hr hs hu hv
  have h₂ := B.ordinary_change hg hd hu hv hr hs
  rw [abs_sub_comm u,abs_sub_comm v] at h₂
  have h₃ := mul_le_mul_of_nonneg_left (le_max_left |r-u| |s-v|) B.nonneg
  have h₄ := mul_le_mul_of_nonneg_left (le_max_right |r-u| |s-v|) B.nonneg
  exact abs_le.mpr ⟨by linarith only [h₂,h₃,h₄],by linarith only [h₁,h₃,h₄]⟩

end MotionBound

end FrontSelection
