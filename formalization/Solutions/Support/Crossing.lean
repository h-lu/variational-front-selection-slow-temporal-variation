module

public import Solutions.Support.ActiveBounds

/-! # Upper bounds on partitions by the segment that crosses a cut -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {a c Y : Scalar} {H : Cost} {S t u v r s h k l m L d f : ℝ}

lemma Chord.loss (C : Chord a r s h k) (A : GrowthWindow S a) (hr : 0 ≤ r)
    (hs : s ≤ S) (hh : 0 ≤ h) (hu : u ∈ Icc r s) (ha : h ≤ primitive a u - primitive a r)
    (hm : ∀ᵐ x ∂volume.restrict (Icc r u), m ≤ k + Real.sqrt (paidSlope a r u h x)) :
    m * (2*k*(s-r) - effective a r u h - 2*k*(s-u)) ≤
      2*(primitive a s - primitive a u - k^2*(s-u)) := by
  rcases hu.1.eq_or_lt with e|e
  · subst u
    simp only [effective_diag,sub_zero,sub_self,mul_zero,C.budget,sub_sub_cancel]
    positivity
  have hu' : u ∈ Ioc r s := ⟨e,hu.2⟩
  have hi := A.sqrt_int hr e (hu.2.trans hs) ⟨hh,ha⟩
  have h₁ := (intervalIntegrable_const (c := k)).sub hi
  have h₂ := (intervalIntegrable_const (c := k^2)).sub (A.paid_int hr e (hu.2.trans hs) hh)
  have hle : (∫ x in r..u, m * (k - Real.sqrt (paidSlope a r u h x))) ≤
      ∫ x in r..u, k^2 - paidSlope a r u h x := by
    apply intervalIntegral.integral_mono_ae_restrict e.le (h₁.const_mul m) h₂
    filter_upwards [hm,C.cut_slopes A hr hs hh hu' ha] with x hx hw
    have hw' := Real.sqrt_le_iff.mpr ⟨C.2.1,hw.2⟩
    nlinarith only [mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr hw'),
      Real.sq_sqrt hw.1]
  have hui : u ∈ Icc 0 S := ⟨hr.trans e.le,hu.2.trans hs⟩
  have hsi : s ∈ Icc 0 S := ⟨hr.trans C.1.le,hs⟩
  rw [intervalIntegral.integral_const_mul,C.cut_budget A hr hs hh hu',
    intervalIntegral.integral_sub (window_integrable A.cont hui hsi) intervalIntegrable_const,
    intervalIntegral.integral_const,smul_eq_mul,← primitive_sub A.cont hui hsi] at hle
  rw [Chord.cut_difference A hr hs hh hu' ha]
  linarith only [hle]

/-- An affine upper bound beyond u follows from bounds on late waves and
chords and on full endpoint values of each crossing linear segment. -/
lemma crossing_upper (ht : t ≤ u) (hu : u ≤ v)
    (hlub : ∀ x ∈ Icc t v, IsLUB (sums a c H f d t x) (Y x))
    (hw : ∀ x y, u ≤ x → x < y → y ≤ v → (∫ z in x..y, c z) ≤ L*(y-x))
    (hw' : ∀ x y, t ≤ x → x < u → u < y → y ≤ v →
      Y x + (∫ z in x..y, c z) ≤ Y u + L*(y-u))
    (hlate : ∀ x y k, u < x → y ≤ v → Chord a x y 0 k → 2*k ≤ L)
    (hcross : ∀ x y l h k, t ≤ x → x ≤ u → u < y → y ≤ v →
      Launch H x l h → Chord a x y h k → (if l = 0 then f else d) ≤ k →
      Y x + (l + 2*k*(y-x)) ≤ Y u + L*(y-u))
    (ht₀ : 0 ≤ t) : Y v ≤ Y u + L*(v-u) := by
  apply (hlub _ (right_mem_Icc.mpr (ht.trans hu))).2
  intro z hz
  rcases hu.eq_or_lt with eq|hu'
  · subst v
    simpa using (hlub _ (right_mem_Icc.mpr ht)).1 hz
  suffices u < v → z ≤ Y u + L*(v-u) from this hu'
  refine sums_induction (P := fun x y => u < x → y ≤ Y u + L*(x-u)) hz
    (fun h => (h.not_ge ht).elim) ?_
  intro x y z w i hx hy hseg hz' ih e
  have hz₀ := (hlub _ ⟨hx,hseg.1.le.trans hy⟩).1 hz'
  rcases hseg.2 with rfl|⟨l,h,k,hl,_,C,hk,rfl⟩
  · rcases lt_or_ge x u with h|h
    · exact (add_le_add hz₀ le_rfl).trans (hw' x y hx h e hy)
    have hix : z ≤ Y u + L*(x-u) := by
      rcases h.eq_or_lt with rfl|h
      · simpa using hz₀
      exact ih h
    linarith only [hix,hw x y h hseg.1 hy]
  rcases le_or_gt x u with h|h
  · exact (add_le_add hz₀ le_rfl).trans (hcross x y _ _ _ hx h e hy hl C hk)
  have hz := ((ht₀.trans ht).trans_lt h).ne'
  obtain ⟨rfl,rfl⟩ := hl.resolve_right (fun h => hz h.1)
  linarith only [ih h,mul_le_mul_of_nonneg_right (hlate x y _ h hy C) (sub_pos.mpr C.1).le]

lemma crossing_wave (hg : Geometry S a c) (hu : u ∈ Icc 0 v) (hv : v ≤ S)
    (hwave : ∀ x ∈ Icc t u, Y x + (∫ z in x..u, c z) ≤ Y u)
    (hw : ∀ x y, u ≤ x → x < y → y ≤ v → (∫ z in x..y, c z) ≤ L*(y-x))
    (ht : 0 ≤ t) (hx : t ≤ r) (hr : r < u) (hy : u < s) (hs : s ≤ v) :
    Y r + (∫ z in r..s, c z) ≤ Y u + L*(s-u) := by
  have hui := Icc_subset_Icc_right hv hu
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (window_integrable hg.2.2.1 ⟨ht.trans hx,hr.le.trans hui.2⟩ hui)
    (window_integrable hg.2.2.1 hui ⟨hui.1.trans hy.le,hs.trans hv⟩),← add_assoc]
  exact add_le_add (hwave r ⟨hx,hr.le⟩) (hw u s le_rfl hy hs)

lemma integral_bound (hc : ContinuousOn c (Icc 0 S)) (hr : 0 ≤ r) (hrs : r ≤ s)
    (hs : s ≤ S) (hb : ∀ v ∈ Icc r s, c v ≤ L) : (∫ v in r..s, c v) ≤ L*(s-r) := by
  have h := intervalIntegral.integral_mono_on hrs
    (window_integrable hc (show r ∈ Icc 0 S from ⟨hr,hrs.trans hs⟩) ⟨hr.trans hrs,hs⟩)
    (intervalIntegrable_const (c := L)) hb
  simpa [mul_comm] using h

/-- Uniform constants, chosen before the endpoints and initial cost. -/
structure MotionBound (S : ℝ) (a c : Scalar) (d L : ℝ) : Prop where
  nonneg : 0 ≤ L
  wave : ∀ x ∈ Icc 0 S, c x ≤ L
  chord : ∀ r s k, 0 ≤ r → s ≤ S → Chord a r s 0 k → 2*k ≤ L
  cut : ∀ r s u h k l, 0 ≤ r → s ≤ S → u ∈ Ico r s → 0 ≤ h → d*l ≤ h →
    min (floorSpeed S c/2) d ≤ k → Chord a r s h k →
    (h ≤ primitive a u - primitive a r →
      2*k*(s-r) - effective a r u h ≤ L*(s-u)) ∧
    (primitive a u - primitive a r < h → l + 2*k*(s-r) ≤ L*(s-u))

lemma motion_bound (hg : Geometry S a c) (hd : 0 < d) :
    ∃ L, MotionBound S a c d L := by
  let A := sSup (a '' Icc 0 S)
  let C := sSup (c '' Icc 0 S)
  let K := Real.sqrt A
  let m := min (floorSpeed S c/2) d
  let W := A/d + 2*K
  let L := C + W + W*(A/m^2) + 2*(A/m)
  have hm : 0 < m := lt_min (half_pos hg.floor.1) hd
  have ha (x : ℝ) (hx : x ∈ Icc 0 S) : a x ≤ A := (window_max hg.2.1 hg.1.le).2 ⟨x,hx,rfl⟩
  have hc (x : ℝ) (hx : x ∈ Icc 0 S) : c x ≤ C := (window_max hg.2.2.1 hg.1.le).2 ⟨x,hx,rfl⟩
  have h0 := left_mem_Icc.mpr hg.1.le
  have hA := (hg.window.nonneg _ h0).trans (ha _ h0)
  have hC := (hg.2.2.2 _ h0).2.2.trans_le (hc _ h0)
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  have hW : 0 ≤ W := by unfold W; positivity
  have hL : 2*K + 2*(A/m) ≤ L := by
    unfold L W
    linarith only [hC,div_nonneg hA hd.le,mul_nonneg hW (div_nonneg hA (sq_nonneg m))]
  have hL' : W*(A/m^2) ≤ L := by
    unfold L
    linarith only [hC,hW,div_nonneg hA hm.le]
  refine ⟨L,⟨by unfold L; positivity,?_,?_,?_⟩⟩
  · intro x hx
    apply (hc x hx).trans
    unfold L
    linarith only [hW,mul_nonneg hW (div_nonneg hA (sq_nonneg m)),div_nonneg hA hm.le]
  · intro r s k hr hs C'
    have h : k ≤ K := (chord_estimate hg.2.1 hr hs le_rfl C').1
    linarith only [h,hL,div_nonneg hA hm.le]
  intro r s u h k l hr hs hu hh hl hmk C'
  have hmk' : m ≤ k := hmk
  have hk : k ≤ K := (chord_estimate hg.2.1 hr hs hh C').1
  have hsr := sub_pos.mpr C'.1
  have hsu := sub_pos.mpr hu.2
  have hb := hg.window.bound (hr.trans hu.1) hu.2.le hs
    (fun x hx => ha _ (Icc_subset_Icc (hr.trans hu.1) hs hx))
  constructor
  · intro he
    have hc' := C'.loss hg.window hr hs hh (Ico_subset_Icc_self hu) he
      (m := m) (Eventually.of_forall fun _ => hmk'.trans (le_add_of_nonneg_right
        (Real.sqrt_nonneg _)))
    have hd' : 2*k*(s-r) - effective a r u h - 2*k*(s-u) ≤ 2*(A/m)*(s-u) := by
      apply le_of_mul_le_mul_left _ hm
      rw [show m*(2*(A/m)*(s-u)) = 2*(A*(s-u)) by field_simp]
      linarith only [hc',hb,mul_nonneg (sq_nonneg k) hsu.le]
    linarith only [hd',mul_le_mul_of_nonneg_right hL hsu.le,
      mul_le_mul_of_nonneg_right hk hsu.le]
  intro he
  have hlen : s-r ≤ A/m^2 * (s-u) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hm),mul_comm]
    have hsq := pow_le_pow_left₀ hm.le hmk' 2
    linarith only [mul_le_mul_of_nonneg_right hsq hsr.le,C'.budget,he,hb]
  have hl' : l ≤ A/d*(s-r) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hd,mul_comm l]
    exact hl.trans (chord_estimate hg.2.1 hr hs hh C').2
  have hw : l + 2*k*(s-r) ≤ W*(s-r) := by
    unfold W
    linarith only [hl',mul_le_mul_of_nonneg_right hk hsr.le]
  exact hw.trans ((mul_le_mul_of_nonneg_left hlen hW).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hL' hsu.le))

end FrontSelection
