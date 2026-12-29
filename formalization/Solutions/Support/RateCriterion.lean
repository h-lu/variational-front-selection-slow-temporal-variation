module

public import Solutions.Support.Gain

/-! # Threshold and strict improvement by a smaller positive rate -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {s k j h : ℝ} {g : Medium}

@[simp] lemma rate_top : rateCost ⊤ = stepCost := by
  ext x
  unfold rateCost stepCost
  split
  next h => exact EReal.top_mul_of_pos (EReal.coe_pos.mpr h)
  rfl

@[simp] lemma path_top (g : Medium) : ratePath g ⊤ = stepPath g := by
  rw [ratePath,rate_top]
  rfl

namespace GlobalMedium

variable (hg : GlobalMedium g)
include hg

lemma free_le (hs : 0 ≤ s) : effective (growth g) 0 s 0 ≤ stepPath g s :=
  ordinary_effective (hg.geometry hs) le_rfl hs (by linarith)

lemma sufficient_iff (hs : 0 < s) (hk : 0 < k) :
    gain (growth g) k s ≤ stepPath g s ↔ sInf (sufficientRates g s) ≤ (k:EReal) := by
  refine ⟨fun h => sInf_le (show (k:EReal) ∈ sufficientRates g s from ⟨k,hk,rfl,h⟩),fun hle => ?_⟩
  obtain ⟨h,hh,he⟩ := (hg.gain_max hs.le hk).2.1
  rw [← he]
  rcases hh.1.eq_or_lt with h₀|h₀
  · simpa [← h₀] using hg.free_le hs.le
  let E := effective (growth g) 0 s h
  have hpos : 0 < stepPath g s - E := by
    obtain ⟨_,j,hj,_,hj'⟩ := (hg.sufficient hs).1
    have h₁ : h/j + E ≤ stepPath g s := ((hg.gain_max hs.le hj).2.2 ⟨_,hh,rfl⟩).trans hj'
    linarith only [div_pos h₀ hj,h₁]
  have hbound : (↑(h/(stepPath g s - E)) : EReal) ≤ sInf (sufficientRates g s) := by
    apply le_sInf
    rintro _ ⟨j,hj,rfl,hj'⟩
    have h₁ : h/j + E ≤ stepPath g s := ((hg.gain_max hs.le hj).2.2 ⟨_,hh,rfl⟩).trans hj'
    rw [EReal.coe_le_coe_iff,div_le_iff₀ hpos,mul_comm,← div_le_iff₀ hj]
    linarith only [h₁]
  have h₁ := EReal.coe_le_coe_iff.mp (hbound.trans hle)
  rw [div_le_iff₀ hpos,mul_comm,← div_le_iff₀ hk] at h₁
  exact le_sub_iff_add_le.mp h₁

lemma step_iff_real (hk : 0 < k) :
    EqOn (ratePath g k) (stepPath g) (Ici 0) ↔ criticalRate g ≤ (k:EReal) := by
  constructor
  · intro h
    apply sSup_le
    rintro _ ⟨s,hs,rfl⟩
    exact (hg.sufficient_iff hs hk).mp ((hg.gain_le (le_of_lt hs) hk).trans_eq (h (le_of_lt hs)))
  intro h s hs
  refine le_antisymm ?_ (hg.step_le hs hk)
  obtain ⟨r,hr,he⟩ := (hg.rate_max hs hk).1
  have hle : gain (growth g) k r ≤ stepPath g r := by
    rcases hr.1.eq_or_lt with e|e
    · simp [← e,gain,stepPath,position]
    exact (hg.sufficient_iff e hk).mpr ((le_sSup (s := (fun s => sInf (sufficientRates g s))
      '' Ioi 0) ⟨r,e,rfl⟩).trans h)
  rw [← he]
  exact (add_le_add hle le_rfl).trans
    (ordinary_concat (hg.geometry hs) le_rfl hr (by change 0 ≤ s at hs; linarith))

lemma step_iff {k : EReal} (hk : 0 < k) :
    EqOn (ratePath g k) (stepPath g) (Ici 0) ↔ criticalRate g ≤ k := by
  cases k using EReal.rec with
  | bot => exact False.elim (not_lt_bot hk)
  | top => simp [EqOn]
  | coe k => exact hg.step_iff_real (EReal.coe_pos.mp hk)

lemma common_real (hk : 0 < k) (hkj : k < j)
    (he : EqOn (ratePath g k) (ratePath g j) (Ici 0)) :
    EqOn (ratePath g k) (stepPath g) (Ici 0) := by
  intro s hs
  have hs' : 0 ≤ s := hs
  have hj := hk.trans hkj
  obtain ⟨r,hr,hr'⟩ := (hg.rate_max hs' hj).1
  obtain ⟨h,hh,hh'⟩ := (hg.gain_max hr.1 hj).2.1
  dsimp only at hr' hh'
  have hle : h/k + effective (growth g) 0 r h ≤ gain (growth g) k r :=
    (hg.gain_max hr.1 hk).2.2 ⟨_,hh,rfl⟩
  have hle' : gain (growth g) k r ≤ gain (growth g) j r := by
    have hq := (hg.rate_max hs' hk).2 ⟨r,hr,rfl⟩
    rw [he hs,← hr'] at hq
    exact le_of_add_le_add_right hq
  have h₀ : h = 0 := hh.1.eq_of_not_lt (fun hp => by
    rw [← hh'] at hle'
    exact (div_lt_div_of_pos_left hp hk hkj).not_ge (le_of_add_le_add_right (hle.trans hle')))
    |>.symm
  refine le_antisymm ?_ (hg.step_le hs' hk)
  rw [he hs,← hr',← hh',h₀,zero_div,zero_add]
  exact (add_le_add (hg.free_le hr.1) le_rfl).trans
    (ordinary_concat (hg.geometry hs') le_rfl hr (by linarith))

lemma common {k j : EReal} (hk : 0 < k) (hkj : k < j)
    (he : EqOn (ratePath g k) (ratePath g j) (Ici 0)) :
    EqOn (ratePath g k) (stepPath g) (Ici 0) := by
  cases j using EReal.rec with
  | bot => exact False.elim (not_lt_bot hkj)
  | top => rwa [path_top] at he
  | coe j =>
    cases k using EReal.rec with
    | bot => exact False.elim (not_lt_bot hk)
    | top => exact False.elim (not_top_lt hkj)
    | coe k => exact hg.common_real (EReal.coe_pos.mp hk) (EReal.coe_lt_coe_iff.mp hkj) he

end GlobalMedium

end FrontSelection
