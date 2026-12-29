module

public import Solutions.Support.TruncatedPath

/-! # Positive active exponents, suffix support, and strict price at the front -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {a c : Scalar} {S r s u t k h d l : ℝ} {H : Cost}

lemma path_wave_lower (hg : Geometry S a c) (hf : PriceFloor H) (hr : r ∈ Icc 0 s)
    (hs : s ≤ S) : floorSpeed S c*(s-r) ≤ path a c H s - path a c H r :=
  (hg.wave_lower hr.1 hr.2 hs).trans (le_sub_iff_add_le'.mpr (path_wave hg hf hr hs))

lemma path_pos (hg : Geometry S a c) (hf : PriceFloor H) (hs : s ∈ Ioc 0 S) :
    0 < path a c H s := by
  have h := path_wave_lower hg hf (left_mem_Icc.mpr hs.1.le) hs.2
  rw [path_zero,sub_zero,sub_zero] at h
  exact (mul_pos hg.floor.1 hs.1).trans_le h

lemma path_mono (hg : Geometry S a c) (hf : PriceFloor H) :
    StrictMonoOn (path a c H) (Icc 0 S) :=
  fun _ hx _ hy hxy => sub_pos.mp ((mul_pos hg.floor.1 (sub_pos.mpr hxy)).trans_le
    (path_wave_lower hg hf ⟨hx.1,hxy.le⟩ hy.2))

lemma Chord.endpoint (C : Chord a r s h k) (A : GrowthWindow S a)
    (hr : 0 ≤ r) (hs : s ≤ S) (hh : 0 ≤ h) : k^2 ≤ a s := by
  have hc : ContinuousOn (fun t => average a t s) (Icc r s) :=
    (average_continuous A.cont).comp (continuousOn_id.prodMk continuousOn_const)
      (fun _ h => ⟨hr.trans h.1,h.2,hs⟩)
  have ht := (hc s (right_mem_Icc.mpr C.1.le)).tendsto.mono_left
    (nhdsWithin_le_of_mem (mem_of_superset (Ico_mem_nhdsLT C.1) Ico_subset_Icc_self))
  rw [← average_diag a s]
  apply ge_of_tendsto ht
  filter_upwards [Ico_mem_nhdsLT C.1] with v hv
  apply le_of_mul_le_mul_right _ (sub_pos.mpr hv.2)
  rw [average_mul]
  exact C.suffix hh (Ico_subset_Icc_self hv)

lemma Chord.suffix_path (C : Chord a r s h k) (hg : Geometry S a c)
    (hr : 0 ≤ r) (hs : s ≤ S) (hh : 0 ≤ h) (hu : u ∈ Icc r s) :
    2*k*(s-u) ≤ ordinary a c u s := by
  rcases hu.2.eq_or_lt with e|e
  · simp [e]
  exact (hg.window.free_lower (hr.trans hu.1) e hs
    (fun v hv => C.suffix hh ⟨hu.1.trans hv.1,hv.2.le⟩)).trans
    (ordinary_effective hg (hr.trans hu.1) hu.2 hs)

lemma Chord.replacement (C : Chord a 0 s h k) (hg : Geometry S a c)
    (hH : RegularWith H d) (hs : s ≤ S) (hl : 0 < l) (he : H l = ↑h) (hkd : k < d) :
    l + 2*k*(s-0) < path a c H s := by
  obtain ⟨y,b,hb,ha,_,hgt⟩ := C.improve hg.window hs hH hl he hkd
  have hle := path_effective hg (general_of_regular hH).floor (left_mem_Icc.mpr C.1.le)
    hs hb ha.2
  rw [launch_add hb (path_zero _ _ _),path_zero,zero_add] at hle
  exact hgt.trans_le hle

namespace Active

variable (ac : Active a c H s r l h k)
include ac

lemma exponent_lower (hg : Geometry S a c) (hH : RegularWith H d) (hs : s ≤ S) :
    (if l = 0 then floorSpeed S c/2 else d) ≤ k := by
  obtain ⟨hr,hl,C,he⟩ := ac
  rw [launch_add hl (path_zero _ _ _)] at he
  rcases hl with ⟨rfl,rfl⟩|⟨rfl,hp,he'⟩
  · rw [ite_eq_left rfl]
    have h := path_wave_lower hg (general_of_regular hH).floor ⟨hr,C.1.le⟩ hs
    apply le_of_mul_le_mul_right _ (sub_pos.mpr C.1)
    linarith only [he,h]
  rw [path_zero,zero_add] at he
  rw [ite_eq_right hp.ne']
  exact le_of_not_gt fun h => (C.replacement hg hH hs hp he' h).ne' he

lemma positive (hg : Geometry S a c) (hH : RegularWith H d) (hs : s ≤ S) : 0 < k := by
  apply lt_of_lt_of_le _ (ac.exponent_lower hg hH hs)
  split
  · exact half_pos hg.floor.1
  exact hH.2.1

lemma support (hg : Geometry S a c) (hf : PriceFloor H) (hs : s ≤ S)
    (hu : u ∈ Icc r s) :
    path a c H u ≤ launchPoint (path a c H) r l + 2*k*(u-r) := by
  obtain ⟨hr,hl,C,he⟩ := ac
  have hle := C.suffix_path hg hr hs (launch_floor hl hf).2.1 hu
  have hp := path_concat hg hf ⟨hr.trans hu.1,hu.2⟩ hs
  linarith only [he,hle,hp]

lemma endpoint (hg : Geometry S a c) (hf : PriceFloor H) (hs : s ≤ S) : k^2 ≤ a s :=
  ac.2.2.1.endpoint hg.window ac.1 hs (launch_floor ac.2.1 hf).2.1

end Active

lemma cost_strict (hg : Geometry S a c) (hH : RegularWith H d) (hs : s ∈ Ioc 0 S) :
    ↑(primitive a s) < H (path a c H s) := by
  let y := path a c H s
  have hy : 0 < y := path_pos hg (general_of_regular hH).floor hs
  by_contra! hle
  have hf : Feasible a H s s y := ⟨right_mem_Icc.mpr hs.1.le,hy.le,hle⟩
  let p := (H y).toReal
  have hp := hf.price hH.1
  have hh : p ∈ Icc 0 (primitive a s - primitive a 0) := by simpa [p] using hp
  have hl := hf.launch hH.1
  have he := path_effective hg (general_of_regular hH).floor (left_mem_Icc.mpr hs.1.le)
    hs.2 hl hh.2
  rw [launch_add hl (path_zero _ _ _),path_zero,zero_add] at he
  have hz : p = primitive a s := by
    rcases hp.2.eq_or_lt with h|h
    · exact h
    have hanti := hg.window.effective_strict le_rfl hs.1 hs.2
    rw [primitive_zero,sub_zero] at hanti
    have ht := hanti hp (right_mem_Icc.mpr (hp.1.trans hp.2)) h
    have hpos : 0 ≤ effective a 0 s (primitive a s) :=
      mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg hs.1.le
        fun _ _ => Real.sqrt_nonneg _)
    change y + _ ≤ y at he
    linarith only [hpos,ht,he]
  have C : Chord a 0 s p 0 := by
    rw [hz]
    refine ⟨hs.1,le_rfl,by simp,by simp,?_⟩
    intro t ht
    have h := hg.window.mono (show t ∈ Icc 0 S from ⟨ht.1.le,ht.2.le.trans hs.2⟩)
      (Ioc_subset_Icc_self hs) ht.2.le
    simpa using sub_nonpos.mpr h
  have h := C.replacement hg hH hs.2 hy (hf.finite hH.1) hH.2.1
  simp [y] at h

end FrontSelection
