module

public import Solutions.Support.VelocityMax

/-! # Lower bounds on shortened slopes near a moving terminal point -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {a c : Scalar} {H : Cost} {S b r s u t l h k d ε ξ : ℝ}

lemma close_middle {δ x : ℝ} (hu : |u-s| < δ) (hb : |b-s| < δ) (hx : x ∈ Icc u b) :
    |x-s| < δ :=
  (abs_le_max_abs_abs (sub_le_sub hx.1 (le_refl s)) (sub_le_sub hx.2 (le_refl s))).trans_lt
    (max_lt hu hb)

lemma window_radius {f : Scalar} (hf : ContinuousOn f (Icc 0 S))
    (hs : s ∈ Icc 0 S) (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ x ∈ Icc 0 S, |x-s| < δ → |f x - f s| < ε := by
  simpa [Real.dist_eq] using Metric.continuousWithinAt_iff.mp (hf s hs) ε hε

lemma positive_scale {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    ∃ δ > (0:ℝ), x*δ ≤ y := by
  have h : 0 < x+1 := by linarith
  exact ⟨y/(x+1),div_pos hy h,(mul_le_mul_of_nonneg_right
    (show x ≤ x+1 by linarith) (div_pos hy h).le).trans_eq (mul_div_cancel₀ _ h.ne')⟩

/-- Short suffixes use continuity at s. Long suffixes absorb the full
budget lost at the cut, including a possible initial payment. -/
lemma local_suffix (A : GrowthWindow S a) (hs : s ∈ Ioc 0 S) (hξ : 0 < ξ) :
    ∃ δ > (0:ℝ), ∀ b ∈ Ioc 0 S, ∀ u ∈ Ico 0 b, |u-s| < δ → |b-s| < δ →
      ∀ r ∈ Icc 0 u, ∀ h k, 0 ≤ h → (0 < r → h = 0) → Chord a r b h k →
        ∀ t ∈ Icc r u,
        (k^2-ξ)*(u-t) ≤ primitive a u - primitive a t - (if t = r then h else 0) := by
  obtain ⟨ρ,hρ,hclose⟩ := window_radius A.cont (Ioc_subset_Icc_self hs) (half_pos hξ)
  let q := min (s/2) (ρ/2)
  have hq : 0 < q := lt_min (half_pos hs.1) (half_pos hρ)
  have hqs : q ≤ s/2 := min_le_left _ _
  have hqρ : q ≤ ρ/2 := min_le_right _ _
  let M := sSup (a '' Icc 0 S)
  have hm (x : ℝ) (hx : x ∈ Icc 0 S) : a x ≤ M :=
    (A.max le_rfl (hs.1.le.trans hs.2) le_rfl).2 ⟨x,hx,rfl⟩
  have hM := (A.nonneg s (Ioc_subset_Icc_self hs)).trans (hm _ (Ioc_subset_Icc_self hs))
  obtain ⟨η,hη,hη'⟩ := positive_scale (show 0 ≤ 2*M by positivity) (mul_pos hξ hq)
  refine ⟨min q η,lt_min hq hη,?_⟩
  intro b hb u hu hu' hb' r hr h k hh hz C t ht
  have htu := ht.2
  have hbt := htu.trans hu.2.le
  have h0 := hr.1.trans ht.1
  have huS := hu.2.le.trans hb.2
  rcases lt_or_ge (u-t) q with hshort|hlong
  · have ht0 : 0 < t := by
      linarith only [hshort,hqs,(abs_lt.mp (lt_min_iff.mp hu').1).1]
    have he : (if t = r then h else 0) = 0 := by
      split
      next e => exact hz (e ▸ ht0)
      rfl
    rw [he,sub_zero]
    rcases htu.eq_or_lt with rfl|h
    · simp
    obtain ⟨w,hw,hwe⟩ := average_witness A.cont h0 h huS
    have hw' : |w-s| < ρ := by
      have h₁ := abs_lt.mp (lt_min_iff.mp hu').1
      exact abs_lt.mpr ⟨by linarith only [h₁.1,hshort,hqρ,hw.1],
        by linarith only [h₁.2,hw.2,hqρ,hρ]⟩
    have hy := abs_lt.mp (hclose w ⟨h0.trans hw.1.le,hw.2.le.trans huS⟩ hw')
    have hbb := abs_lt.mp (hclose b (Ioc_subset_Icc_self hb)
      ((lt_min_iff.mp hb').1.trans (by linarith)))
    rw [← average_mul,← hwe]
    exact mul_le_mul_of_nonneg_right
      (by linarith only [hy.1,hbb.2,C.endpoint A hr.1 hb.2 hh]) (sub_nonneg.mpr htu)
  have hbu := A.bound hu.1 hu.2.le hb.2 (fun _ h => hm _ (Icc_subset_Icc hu.1 hb.2 h))
  have hdist : b-u ≤ 2*η := by
    linarith only [(abs_lt.mp (lt_min_iff.mp hu').2).1,(abs_lt.mp (lt_min_iff.mp hb').2).2]
  have hcost : primitive a b - primitive a u ≤ ξ*(u-t) := by
    linarith only [hbu,mul_le_mul_of_nonneg_left hdist hM,hη',
      mul_le_mul_of_nonneg_left hlong hξ.le]
  have hzero := mul_nonneg (sq_nonneg k) (sub_pos.mpr hu.2).le
  split
  next e =>
    subst t
    linarith only [hcost,hzero,C.budget]
  linarith only [hcost,hzero,C.suffix hh ⟨ht.1,hbt⟩]

lemma paid_lower_of_suffix (A : GrowthWindow S a) (hr : 0 ≤ r) (hu : r < u)
    (hs : u ≤ S) (hh : 0 ≤ h)
    (hf : ∀ t ∈ Icc r u, k*(u-t) ≤ primitive a u - primitive a t -
      (if t = r then h else 0)) :
    ∀ᵐ x ∂volume.restrict (Icc r u), k ≤ paidSlope a r u h x := by
  have D := A.paid_data hr hu hs hh
  have hb : k ≤ sInf (finalSlopes r u (paidGrowth a r h)) := by
    apply D.glb.2
    rintro _ ⟨t,ht,rfl⟩
    apply (le_div_iff₀ (sub_pos.mpr ht.2)).mpr
    have h := hf _ (Ico_subset_Icc_self ht)
    rw [paid_value _ _ hu]
    rcases ht.1.eq_or_lt with e|e
    · subst t
      simpa using h
    rw [paid_value _ _ e]
    rw [ite_eq_right e.ne'] at h
    linarith only [h]
  filter_upwards [D.ae_diff,ae_Icc_open r u] with t hd ht
  exact hb.trans (D.last_bound ht hd)

lemma loss_to_speed {m η L w z x : ℝ}
    (hm : 0 < m) (hk : m ≤ k) (hη : 0 < η) (hε : 0 < ε) (hx : 0 ≤ x)
    (he : (L+2*m)*η ≤ 2*m*ε) (hw : w ≤ L*x)
    (hl : (2*k-η)*(w-2*k*x) ≤ 2*(z + m*η - k^2)*x) :
    w ≤ (k + z/k + ε)*x := by
  have hk' := hm.trans_le hk
  have h₁ := mul_le_mul_of_nonneg_left hw hη.le
  have h₂ := mul_le_mul_of_nonneg_right he hx
  have h₃ := mul_nonneg (mul_nonneg hη.le hk'.le) hx
  have h₄ := mul_nonneg (mul_nonneg (sub_nonneg.mpr hk) hε.le) hx
  have h₅ : 2*k*(k + z/k + ε)*x = (2*k^2 + 2*z + 2*k*ε)*x := by
    field_simp
  apply le_of_mul_le_mul_left _ (show 0 < 2*k by positivity)
  linarith only [h₁,h₂,h₃,h₄,h₅,hl]

lemma local_cut (hg : Geometry S a c) (hH : RegularWith H d) (hs : s ∈ Ioc 0 S)
    (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ b ∈ Ioc 0 S, ∀ u ∈ Ico 0 b, |u-s| < δ → |b-s| < δ →
      ∀ r ∈ Icc 0 u, ∀ l h k, Launch H r l h → Chord a r b h k →
        (if l = 0 then floorSpeed S c / 2 else d) ≤ k →
        path a c H r + l + 2*k*(b-r) ≤ path a c H u + (arrival a s k + ε)*(b-u) := by
  let m := min (floorSpeed S c / 2) d
  have hm : 0 < m := min_rate_pos hg hH
  obtain ⟨L,B⟩ := motion_bound hg hH.2.1
  obtain ⟨η₀,hη₀,hsmall⟩ := positive_scale (add_nonneg B.nonneg
    (show 0 ≤ 2*m by positivity)) (show 0 < 2*m*ε by positivity)
  let η := min η₀ m
  have hη : 0 < η := lt_min hη₀ hm
  have he : (L+2*m)*η ≤ 2*m*ε := (mul_le_mul_of_nonneg_left (min_le_left _ _)
    (add_nonneg B.nonneg (show 0 ≤ 2*m by positivity))).trans hsmall
  have hξ := mul_pos hm hη
  obtain ⟨δ,hδ,hf⟩ := local_suffix hg.window hs hξ
  obtain ⟨ρ,hρ,ha⟩ := window_radius hg.2.1 (Ioc_subset_Icc_self hs) hξ
  refine ⟨min δ ρ,lt_min hδ hρ,?_⟩
  intro b hb u hu hu' hb' r hr l h k hl C hk
  have A := hg.window
  have hflo := (general_of_regular hH).floor
  have hh := launch_nonneg hl hH.1
  have hmk : m ≤ k := by
    split at hk
    · exact (min_le_left _ _).trans hk
    exact (min_le_right _ _).trans hk
  have hle := hf b hb u hu (lt_min_iff.mp hu').1 (lt_min_iff.mp hb').1 r hr h k hh
    (fun h => (hl.resolve_right (fun h' => h.ne' h'.1)).2) C
  have hpos : 0 ≤ k^2-m*η := by
    have hη' : η ≤ m := min_le_right _ _
    nlinarith only [mul_le_mul_of_nonneg_left hη' hm.le,pow_le_pow_left₀ hm.le hmk 2]
  have haff : h ≤ primitive a u - primitive a r := by
    have h := hle _ (left_mem_Icc.mpr hr.2)
    rw [ite_eq_left rfl] at h
    exact sub_nonneg.mp ((mul_nonneg hpos (sub_nonneg.mpr hr.2)).trans h)
  have huS := hu.2.le.trans hb.2
  have hmin : ∀ᵐ x ∂volume.restrict (Icc r u),
      2*k-η ≤ k + Real.sqrt (paidSlope a r u h x) := by
    rcases hr.2.eq_or_lt with e|e
    · simp [e]
    filter_upwards [paid_lower_of_suffix A hr.1 e huS hh hle] with t ht
    have hη' : η ≤ k := (min_le_right _ _).trans hmk
    have h₁ : (k-η)^2 ≤ paidSlope a r u h t := by
      nlinarith only [ht,mul_le_mul_of_nonneg_right hmk hη.le,
        mul_le_mul_of_nonneg_right hη' hη.le]
    linarith only [Real.le_sqrt_of_sq_le h₁]
  have hloss := C.loss A hr.1 hb.2 hh (show u ∈ Icc r b from ⟨hr.2,hu.2.le⟩) haff hmin
  have hu'ρ := (lt_min_iff.mp hu').2
  have hb'ρ := (lt_min_iff.mp hb').2
  have hA := A.bound hu.1 hu.2.le hb.2 (M := a s + m*η) (fun t ht => by
    have h := (abs_lt.mp (ha _ (Icc_subset_Icc hu.1 hb.2 ht)
      (close_middle hu'ρ hb'ρ ht))).2
    linarith only [h])
  have hcut := (B.cut r b u h k l hr.1 hb.2 ⟨hr.2,hu.2⟩ hh
    (launch_lower hl (fun _ => regular_lower hH)).2 hmk C).1 haff
  have hspeed := loss_to_speed (z := a s) hm hmk hη hε (sub_pos.mpr hu.2).le he hcut
    (by linarith only [hloss,hA])
  have heff := path_effective hg hflo hr huS hl haff
  rw [launch_add hl (path_zero _ _ _)] at heff
  unfold arrival
  linarith only [hspeed,heff]

end FrontSelection
