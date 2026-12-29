module

public import Solutions.Support.Partitions

/-! # Finiteness and concatenation under a positive price floor -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {S f d r s b l h k : ℝ} {a c : Scalar} {H : Cost}

lemma window_max (ha : ContinuousOn a (Icc r s)) (h : r ≤ s) :
    IsGreatest (a '' Icc r s) (sSup (a '' Icc r s)) := by
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr h) ha
  have m : IsGreatest (a '' Icc r s) (a x) := by
    refine ⟨mem_image_of_mem a hx, ?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact hm hy
  rw [m.csSup_eq]
  exact m

lemma Geometry.floor (hg : Geometry S a c) :
    0 < floorSpeed S c ∧ IsLeast (c '' Icc 0 S) (floorSpeed S c) := by
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hg.1.le) hg.2.2.1
  have m : IsLeast (c '' Icc 0 S) (c x) := by
    refine ⟨mem_image_of_mem c hx, ?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact hm hy
  rw [floorSpeed,m.csInf_eq]
  exact ⟨(hg.2.2.2 _ hx).2.2,m⟩

/-- Only the linear lower bound is needed to bound every sum. -/
def PriceFloor (H : Cost) : Prop := ∃ d > (0 : ℝ), ∀ l ≥ (0 : ℝ), ↑(d*l) ≤ H l

lemma step_floor : PriceFloor stepCost := by
  refine ⟨1,one_pos,fun l hl => ?_⟩
  rcases hl.eq_or_lt with rfl|h <;> simp [stepCost, *]

lemma rate_floor {k : ℝ} (hk : 0 < k) : PriceFloor (rateCost k) := by
  refine ⟨k,hk,fun l hl => ?_⟩
  rcases hl.eq_or_lt with rfl|h <;> simp [rateCost,EReal.coe_mul, *]

lemma regular_lower (hH : RegularWith H d) (hl : 0 ≤ l) : ↑(d*l) ≤ H l := by
  rcases hl.eq_or_lt with rfl|h
  · simp [hH.1.1]
  rcases hH.2.2 with hinf|hfin
  · rw [hinf l h]
    exact le_top
  simpa [hH.1.1] using hfin.2.2 0 l le_rfl h

lemma Regular.floor (hH : Regular H) : PriceFloor H := by
  obtain ⟨d,hd⟩ := hH
  exact ⟨d,hd.2.1,fun _ => regular_lower hd⟩

lemma launch_lower (hl : Launch H r l h) (hd : ∀ x ≥ (0 : ℝ), ↑(d*x) ≤ H x) :
    0 ≤ l ∧ d*l ≤ h := by
  rcases hl with ⟨rfl,rfl⟩|⟨_,hp,he⟩
  · simp
  exact ⟨hp.le,EReal.coe_le_coe_iff.mp (he ▸ hd l hp.le)⟩

lemma launch_nonneg (hl : Launch H r l h) (hH : IsCost H) : 0 ≤ h := by
  rcases hl with ⟨_,rfl⟩|⟨_,hp,he⟩
  · exact le_rfl
  exact EReal.coe_nonneg.mp (he ▸ hH.2 l hp)

lemma chord_estimate (ha : ContinuousOn a (Icc 0 S))
    (hr : 0 ≤ r) (hs : s ≤ S) (hh : 0 ≤ h) (hc : Chord a r s h k) :
    k ≤ Real.sqrt (sSup (a '' Icc 0 S)) ∧ h ≤ sSup (a '' Icc 0 S) * (s-r) := by
  obtain ⟨v,hv,he⟩ := average_witness ha hr hc.1 hs
  have hv' := Ioo_subset_Icc_self (Ioo_subset_Ioo hr hs hv)
  have hle := (window_max ha (hv'.1.trans hv'.2)).2 (mem_image_of_mem a hv')
  rw [he] at hle
  have heq := (mul_le_mul_of_nonneg_right hle (sub_pos.mpr hc.1).le)
  rw [average_mul] at heq
  constructor
  · apply Real.le_sqrt_of_sq_le
    apply le_of_mul_le_mul_right _ (sub_pos.mpr hc.1)
    rw [hc.2.2.2.1]
    linarith
  · linarith [hc.2.2.1]

lemma sums_upper {L : ℝ} (hr : 0 ≤ r) (hs : s ≤ S)
    (hw : ∀ t u : ℝ, 0 ≤ t → t < u → u ≤ S → (∫ v in t..u, c v) ≤ L * (u-t))
    (hc : ∀ t u l h k : ℝ, 0 ≤ t → u ≤ S → Launch H t l h → Chord a t u h k →
      l + 2*k*(u-t) ≤ L * (u-t)) :
    ∀ y ∈ sums a c H f d r s, y ≤ L * (s-r) := by
  intro y hy
  refine sums_induction (P := fun t w => w ≤ L * (t-r)) hy (by simp) ?_
  intro t u z w i ht hu hseg _ ih
  have hw' : w ≤ L * (u-t) := by
    rcases hseg.2 with rfl|⟨l,h,k,hl,_,hk,_,rfl⟩
    · exact hw t u (hr.trans ht) hseg.1 (hu.trans hs)
    · exact hc t u l h k (hr.trans ht) (hu.trans hs) hl hk
  linarith only [ih,hw']

lemma sums_bdd (hg : Geometry S a c) (hH : PriceFloor H) (hr : 0 ≤ r) (hs : s ≤ S) :
    BddAbove (sums a c H f d r s) := by
  obtain ⟨d',hd',hfloor⟩ := hH
  let A := sSup (a '' Icc 0 S)
  let C := sSup (c '' Icc 0 S)
  let L := max C (A/d' + 2*Real.sqrt A)
  refine ⟨L * (s-r),sums_upper hr hs ?_ ?_⟩
  · intro t u ht htu hu
    obtain ⟨x,hx,he⟩ := average_witness hg.2.2.1 ht htu hu
    have hm : c x ≤ C := (window_max hg.2.2.1 hg.1.le).2
      (mem_image_of_mem c (Ioo_subset_Icc_self (Ioo_subset_Ioo ht hu hx)))
    rw [← primitive_sub hg.2.2.1 ⟨ht,htu.le.trans hu⟩ ⟨ht.trans htu.le,hu⟩,
      ← average_mul, ← he]
    exact mul_le_mul_of_nonneg_right (hm.trans (le_max_left _ _)) (sub_pos.mpr htu).le
  · intro t u l h k ht hu hl hc
    obtain ⟨hl',hh⟩ := launch_lower hl hfloor
    obtain ⟨hk,hb⟩ := chord_estimate hg.2.1 ht hu
      ((mul_nonneg hd'.le hl').trans hh) hc
    have hlb : l ≤ A/d' * (u-t) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hd', mul_comm l]
      exact hh.trans hb
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right C _) (sub_pos.mpr hc.1).le)
    rw [add_mul]
    exact add_le_add hlb (mul_le_mul_of_nonneg_right (by linarith only [hk]) (sub_pos.mpr hc.1).le)

lemma path_lub (hg : Geometry S a c) (hH : PriceFloor H) (hs : s ∈ Icc 0 S) :
    IsLUB (sums a c H 0 0 0 s) (path a c H s) :=
  isLUB_csSup (sums_nonempty _ _ _ _ _ hs.1) (sums_bdd hg hH le_rfl hs.2)

lemma ordinary_lub (hg : Geometry S a c) (hr : r ∈ Icc 0 s) (hs : s ≤ S) :
    IsLUB (sums a c stepCost 0 0 r s) (ordinary a c r s) :=
  isLUB_csSup (sums_nonempty _ _ _ _ _ hr.2) (sums_bdd hg step_floor hr.1 hs)

lemma add_le_of_lub {A B : Set ℝ} {x y z : ℝ}
    (hx : IsLUB A x) (hy : IsLUB B y) (h : ∀ u ∈ A, ∀ v ∈ B, u+v ≤ z) : x+y ≤ z := by
  apply le_sub_iff_add_le.mp
  apply hx.2
  intro u hu
  apply le_sub_iff_add_le.mpr
  apply le_sub_iff_add_le'.mp
  exact hy.2 fun _ hv => le_sub_iff_add_le'.mpr (h u hu _ hv)

lemma path_concat (hg : Geometry S a c) (hH : PriceFloor H) (hr : r ∈ Icc 0 s)
    (hs : s ≤ S) : path a c H r + ordinary a c r s ≤ path a c H s := by
  refine add_le_of_lub (path_lub hg hH ⟨hr.1,hr.2.trans hs⟩) (ordinary_lub hg hr hs) ?_
  intro u hu v hv
  exact (path_lub hg hH ⟨hr.1.trans hr.2,hs⟩).1 (sums_concat hu hv)

lemma ordinary_concat (hg : Geometry S a c) (hr : 0 ≤ r)
    (hb : b ∈ Icc r s) (hs : s ≤ S) :
    ordinary a c r b + ordinary a c b s ≤ ordinary a c r s := by
  refine add_le_of_lub (ordinary_lub hg ⟨hr,hb.1⟩ (hb.2.trans hs))
    (ordinary_lub hg ⟨hr.trans hb.1,hb.2⟩ hs) ?_
  intro u hu v hv
  exact (ordinary_lub hg ⟨hr,hb.1.trans hb.2⟩ hs).1 (sums_concat hu hv)

lemma path_wave (hg : Geometry S a c) (hH : PriceFloor H) (hr : r ∈ Icc 0 s)
    (hs : s ≤ S) : path a c H r + (∫ v in r..s, c v) ≤ path a c H s :=
  le_trans (add_le_add le_rfl ((ordinary_lub hg hr hs).1
    (sums_wave _ _ _ _ _ hr.2))) (path_concat hg hH hr hs)

lemma path_chord (hg : Geometry S a c) (hH : PriceFloor H) (hr : 0 ≤ r)
    (hs : s ≤ S) (hl : Launch H r l h) (hk : Chord a r s h k) :
    launchPoint (path a c H) r l + 2*k*(s-r) ≤ path a c H s := by
  rcases hl with ⟨rfl,rfl⟩ | ⟨rfl,hpos,he⟩
  · rw [launchPoint,ite_eq_left rfl]
    refine le_trans (add_le_add le_rfl ((ordinary_lub hg ⟨hr,hk.1.le⟩ hs).1 ?_))
      (path_concat hg hH ⟨hr,hk.1.le⟩ hs)
    exact sums_single ⟨hk.1,.inr ⟨0,0,k,.inl ⟨rfl,rfl⟩,fun _ => rfl,hk,by simpa using hk.2.1,
      (zero_add _).symm⟩⟩
  · rw [launchPoint,ite_eq_right hpos.ne']
    exact (path_lub hg hH ⟨hk.1.le,hs⟩).1 (sums_single ⟨hk.1,.inr
      ⟨l,h,k,.inr ⟨rfl,hpos,he⟩,fun _ => rfl,hk,by simpa using hk.2.1,rfl⟩⟩)

lemma path_linear (hg : Geometry S a c) (hm : MonotoneOn a (Icc 0 S))
    (hH : PriceFloor H) (hr : r ∈ Icc 0 s) (hs : s ≤ S) :
    path a c H r + linear a r s ≤ path a c H s := by
  rcases hr.2.eq_or_lt with he|he
  · simp [he, linear]
  have hk := chord_of_monotone hg.2.1 hm hr.1 he hs
    (hg.2.2.2 r ⟨hr.1, hr.2.trans hs⟩).1
  have h := path_chord hg hH hr.1 hs (.inl ⟨rfl,rfl⟩) hk
  simpa [launchPoint,linear,mul_right_comm] using h

lemma path_upper {Y : Scalar} (hs : 0 ≤ s) (h0 : 0 ≤ Y 0)
    (hw : ∀ v u, 0 ≤ v → v < u → u ≤ s → Y v + (∫ t in v..u, c t) ≤ Y u)
    (hc : ∀ v u l h k, 0 ≤ v → u ≤ s → Launch H v l h → Chord a v u h k →
      Y v + (l + 2*k*(u-v)) ≤ Y u) :
    path a c H s ≤ Y s := by
  refine csSup_le (sums_nonempty _ _ _ _ _ hs) ?_
  intro y hy
  refine sums_induction (P := fun t z => z ≤ Y t) hy h0 ?_
  intro v u y z i hv hu hseg _ ih
  apply le_trans (add_le_add ih le_rfl)
  rcases hseg.2 with rfl|⟨l,h,k,hl,_,hk,_,rfl⟩
  · exact hw _ _ hv hseg.1 hu
  · exact hc _ _ _ _ _ hv hu hl hk

end FrontSelection
