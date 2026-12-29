module

public import Solutions.Support.TrimPrice

/-! # Trimming both ordinary and paid segments -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {a c : Scalar} {S r s u t k h b d l y : ℝ} {H : Cost}

lemma Geometry.wave_lower (hg : Geometry S a c) (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s ≤ S) :
    floorSpeed S c*(s-r) ≤ ∫ v in r..s, c v := by
  have hi := window_integrable hg.2.2.1 (show r ∈ Icc 0 S from ⟨hr,hrs.trans hs⟩)
    (show s ∈ Icc 0 S from ⟨hr.trans hrs,hs⟩)
  have h := intervalIntegral.integral_mono_on hrs
    (intervalIntegrable_const (c := floorSpeed S c)) hi
    (fun x hx => hg.floor.2.2 ⟨x,Icc_subset_Icc hr hs hx,rfl⟩)
  simpa [mul_comm] using h

def trimmed (S : ℝ) (a c : Scalar) (H : Cost) (d r s : ℝ) :=
  sSup (sums a c H (floorSpeed S c / 2) d r s)

@[simp] lemma trimmed_diag (S : ℝ) (a c : Scalar) (H : Cost) (d r : ℝ) :
    trimmed S a c H d r r = 0 := by simp [trimmed]

lemma trim_lub (hg : Geometry S a c) (hH : PriceFloor H) (d : ℝ)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s ≤ S) :
    IsLUB (sums a c H (floorSpeed S c / 2) d r s) (trimmed S a c H d r s) :=
  isLUB_csSup (sums_nonempty _ _ _ _ _ hrs) (sums_bdd hg hH hr hs)

lemma trim_concat (hg : Geometry S a c) (hH : PriceFloor H) (hr : 0 ≤ r)
    (hu : u ∈ Icc r s) (hs : s ≤ S)
    (hy : y ∈ sums a c stepCost (floorSpeed S c / 2) d u s) :
    trimmed S a c H d r u + y ≤ trimmed S a c H d r s := by
  apply le_sub_iff_add_le.mp
  apply (trim_lub hg hH d hr hu.1 (hu.2.trans hs)).2
  intro z hz
  exact le_sub_iff_add_le.mpr ((trim_lub hg hH d hr (hu.1.trans hu.2) hs).1 (sums_concat hz hy))

lemma trim_wave (hg : Geometry S a c) (hH : PriceFloor H) (d : ℝ) (hr : 0 ≤ r)
    (hu : u ∈ Icc r s) (hs : s ≤ S) :
    trimmed S a c H d r u + (∫ v in u..s, c v) ≤ trimmed S a c H d r s :=
  trim_concat hg hH hr hu hs (sums_wave _ _ _ _ _ hu.2)

lemma trim_free (hg : Geometry S a c) (hH : PriceFloor H) (d : ℝ) (hr : 0 ≤ r)
    (hu : r ≤ u) (hs : s ≤ S) (hk : Chord a u s 0 k) :
    trimmed S a c H d r u + 2*k*(s-u) ≤ trimmed S a c H d r s := by
  rcases le_total (floorSpeed S c / 2) k with h|h
  · apply trim_concat hg hH hr ⟨hu,hk.1.le⟩ hs
    exact sums_single ⟨hk.1,.inr ⟨0,0,k,.inl ⟨rfl,rfl⟩,fun _ => rfl,hk,
      by simpa using h,(zero_add _).symm⟩⟩
  apply le_trans _ (trim_wave hg hH d hr ⟨hu,hk.1.le⟩ hs)
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right (by linarith only [h])
    (sub_pos.mpr hk.1).le).trans (hg.wave_lower (hr.trans hu) hk.1.le hs))

lemma trim_paid (hg : Geometry S a c) (hH : PriceFloor H) (hs : s ≤ S)
    (hl : 0 < l) (he : H l = ↑h) (hk : Chord a 0 s h k) (hd : d ≤ k) :
    l + 2*k*(s-0) ≤ trimmed S a c H d 0 s := by
  exact (trim_lub hg hH d le_rfl hk.1.le hs).1 (sums_single ⟨hk.1,.inr
    ⟨l,h,k,.inr ⟨rfl,hl,he⟩,fun _ => rfl,hk,by simpa [hl.ne'] using hd,rfl⟩⟩)

lemma trim_effective (hg : Geometry S a c) (hH : PriceFloor H) (hs : s ∈ Icc 0 S)
    (hl : Launch H 0 l h) (hh : h ∈ Icc 0 (primitive a s - primitive a 0))
    (hd : l ≠ 0 → d^2 ≤ cap a 0 s h) :
    l + effective a 0 s h ≤ trimmed S a c H d 0 s := by
  obtain ⟨hl',_,hz⟩ := launch_floor hl hH
  let Z := trimmed S a c H d 0
  suffices Z 0 + l + effective a 0 s h ≤ Z s by simpa [Z]
  refine effective_lower hg le_rfl hs.1 hs.2 hh hl' hz
    (fun _ hu _ hv => trim_wave hg hH d le_rfl ⟨hu.1,hv.1⟩ (hv.2.trans hs.2)) ?_
  intro i
  have C := i.chord hg.window le_rfl hs.2 hh
  have hsi := i.hi.trans hs.2
  rcases i.lo.eq_or_lt with e|e
  · have he := e.symm
    have hex := i.exponent_at_left hg.window le_rfl hs.2 hh.1 he
    rw [Gap.price,ite_eq_left he,he] at C
    rw [ite_eq_left he,he]
    rcases hl with ⟨rfl,rfl⟩|⟨_,hp,he'⟩
    · rw [add_zero]
      exact trim_free hg hH d le_rfl le_rfl hsi C
    rw [show Z 0 = 0 from trimmed_diag _ _ _ _ _ _,zero_add]
    exact trim_paid hg hH hsi hp he' C ((Real.le_sqrt_of_sq_le (hd hp.ne')).trans_eq hex.symm)
  rw [Gap.price,ite_eq_right e.ne'] at C
  rw [ite_eq_right e.ne',add_zero]
  exact trim_free hg hH d le_rfl i.lo hsi C

lemma trim_dominates (hg : Geometry S a c) (hH : RegularWith H d)
    (hr : 0 ≤ r) (hs : s ≤ S) (hy : y ∈ sums a c H 0 0 r s) :
    y ≤ trimmed S a c H d r s := by
  have hf : PriceFloor H := (general_of_regular hH).floor
  refine sums_induction (P := fun t z => z ≤ trimmed S a c H d r t) hy (by simp) ?_
  intro t u z w i ht hu hseg _ ih
  have hus := hu.trans hs
  apply (add_le_add ih le_rfl).trans
  rcases hseg.2 with rfl|⟨l,h,k,hl,_,hk,_,rfl⟩
  · exact trim_wave hg hf d hr ⟨ht,hseg.1.le⟩ hus
  rcases hl with ⟨rfl,rfl⟩|⟨rfl,hp,he⟩
  · rw [zero_add]
    exact trim_free hg hf d hr ht hus hk
  have e := le_antisymm ht hr
  subst r
  rw [trimmed_diag,zero_add]
  rcases le_or_gt d k with hkd|hkd
  · exact trim_paid hg hf hus hp he hk hkd
  obtain ⟨y,b,hb,ha,hcap,hgt⟩ := hk.improve hg.window hus hH hp he hkd
  exact hgt.le.trans (trim_effective hg hf ⟨hk.1.le,hus⟩ hb ha hcap)

lemma step_regular (hd : 0 < d) : RegularWith stepCost d :=
  ⟨⟨by simp [stepCost],fun _ h => by simp [stepCost,h]⟩,hd,.inl (fun _ h => ite_eq_left h)⟩

lemma trim_eq (hg : Geometry S a c) (hH : RegularWith H d)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s ≤ S) :
    IsLUB (sums a c H (floorSpeed S c/2) d r s) (sSup (sums a c H 0 0 r s)) := by
  have hf := (general_of_regular hH).floor
  have hm := trim_lub hg hf d hr hrs hs
  have hsub := sums_weaken (a := a) (c := c) (H := H) (r := r) (s := s)
    (half_pos hg.floor.1).le hH.2.1.le
  have he : sSup (sums a c H 0 0 r s) = trimmed S a c H d r s := by
    apply le_antisymm (csSup_le (sums_nonempty _ _ _ _ _ hrs)
      (fun _ hy => trim_dominates hg hH hr hs hy))
    exact hm.2 fun _ hy => le_csSup (sums_bdd hg hf hr hs) (hsub hy)
  rwa [he]

end FrontSelection
