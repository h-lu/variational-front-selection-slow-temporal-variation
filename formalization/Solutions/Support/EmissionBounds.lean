module

public import Solutions.Support.EmissionTime

/-! # Recent and older emissions at an arbitrary terminal time -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {S T d η σ κ ρ r s t B C R L : ℝ} {a c F : Scalar} {H : Cost} {u : Field}

def pulse (c : Scalar) (κ T R B C r s : ℝ) :=
  timeBin T r s (cutoffSource (localWeight c κ) κ T R B C)

namespace ShortWall

variable (h : ShortWall S a c H d η σ κ ρ F)
    (hT : 0 < T) (hR : 0 ≤ R) (hB : 0 < B) (hC : 0 < C)
    (hr : r ∈ Icc 0 S) (hs : s ∈ Ioc r (min S (r+ρ/2)))
    (hb : DriftBounds 1 (S*T) L (graphDrift F T) (graphRate a T σ))
    (hu : Reflected 1 (S*T) (graphDrift F T) (graphRate a T σ) 0 (pulse c κ T R B C r s) u)

include h hT hR hC hu hb hr hs

lemma recent (ht : t ∈ Icc 1 (S*T)) (ht' : t ≤ (r+ρ)*T) (x : ℝ) (hx : 0 < x) :
    u t x ≤ C*Real.exp (localWeight c κ r*(1+B)-R*(κ/4))/σ := by
  have hσ := h.positive
  rcases le_or_gt t (max 1 (r*T)) with he|he
  · rw [hu.before_bin hb ht he]
    exact div_nonneg (by positivity) hσ.le
  have hw := (h.measured hT hR B hC).timeBin T r s
  have hi := hu.bin_start hb hw ⟨he,ht.2⟩
  have hm := hb.restrict (le_max_left 1 (r*T)) ht.2 he
  have hp := (cutoff_positive (localWeight c κ) κ T R B hC (S := S)).timeBin T r s
  have ht'' : t ≤ min S (r+ρ)*T := (div_le_iff₀ hT).mp
    (le_min ((div_le_iff₀ hT).mpr ht.2) ((div_le_iff₀ hT).mpr ht'))
  have hq : s ≤ min S (r+ρ) :=
    hs.2.trans (min_le_min le_rfl (by linarith [h.radius]))
  let D := C*Real.exp (localWeight c κ r*(1+B)-R*(κ/4))
  have hd : 0 ≤ D := by unfold D; positivity
  have hh := hi.exponential hm half_zero (hw.mono (le_max_left _ _) ht.2)
    (fun _ _ => le_rfl) (fun _ h y hy => hp _ (Ioc_subset_Ioc (le_max_left _ _) ht.2 h) y hy)
    (h.barrier hT hr (le_max_right _ _) ht'' hm hd) (h.pos _ hr).le hd
    (Eventually.of_forall fun _ => mul_nonneg (div_nonneg hd hσ.le) (Real.exp_pos _).le)
    (fun _ _ _ _ => h.short_emission hT hR B hC hr hq _ _) (right_mem_Ioc.mpr he) hx
  exact hh.trans (mul_le_of_le_one_right (div_nonneg hd hσ.le) (exp_unit (h.pos _ hr).le hx.le))

omit hr in
lemma active {K : ℝ} (hK : 0 ≤ K) (ht : 1 < s*T)
    (x : ℝ) (hx : 0 < x) :
    u (s*T) x ≤ C*Real.exp (K*(R+1+B)) * Real.exp (pulseRate L K * ((s-r)*T)) *
      Real.exp (-K*x) := by
  have hs₀ := hs.2.trans (min_le_left _ _)
  have he := max_lt ht (mul_lt_mul_of_pos_right hs.1 hT)
  have ht' := mul_le_mul_of_nonneg_right hs₀ hT.le
  have hw := (h.measured hT hR B hC).timeBin T r s
  have hp := (cutoff_positive (localWeight c κ) κ T R B hC (S := S)).timeBin T r s
  have hi := hu.bin_start hb hw ⟨he,ht'⟩
  have hm := hb.restrict (le_max_left 1 (r*T)) ht' he
  have hh := hi.forced_bound hm (hw.mono (le_max_left _ _) ht')
    (fun _ h y hy => hp _ (Ioc_subset_Ioc (le_max_left _ _) ht' h) y hy)
    hK (D := C*Real.exp (K*(R+1+B))) (by positivity)
    (fun _ hj _ _ => h.large_emission hT hR B hC hK _ (Ioc_subset_Ioc (le_max_left _ _) ht' hj)
      _ r s) x hx
  have hv := pulseRate_pos hb.nonneg hK
  refine hh.trans ?_
  gcongr
  rw [sub_mul]
  exact sub_le_sub_left (le_max_right _ _) _

lemma older {K : ℝ≥0} (hK : LipschitzOnWith K F (Icc 0 S))
    (ht : 1 < s*T) (ht' : t ∈ Ioc ((r+ρ)*T) (S*T))
    (hlen : pulseRate L K * (s-r) ≤ σ*ρ/4)
    (x : ℝ) (hx : 0 < x) :
    u t x ≤ C*Real.exp (K*(R+1+B)) * Real.exp (-(T*(σ*ρ/4))) := by
  have hσ := h.positive
  have hρ := h.radius
  have h₁ := hs.2.trans (min_le_right _ _)
  have h₂ : s < r+ρ := by linarith
  let z := t/T
  have hz : z ∈ Ioc (r+ρ) S := scale_Ioc hT ht'
  have hs' : s ∈ Ico 0 z := ⟨hr.1.trans hs.1.le,h₂.trans hz.1⟩
  have he : z*T = t := div_mul_cancel₀ _ hT.ne'
  have hst : s*T < t := (mul_lt_mul_of_pos_right h₂ hT).trans ht'.1
  have hw := (h.measured hT hR B hC).timeBin T r s
  have hp := (cutoff_positive (localWeight c κ) κ T R B hC (S := S)).timeBin T r s
  have hi := hu.after_bin hb hw ht.le (show z*T ∈ Ioc (s*T) (S*T) by rw [he]; exact ⟨hst,ht'.2⟩)
  obtain ⟨M,hm⟩ := hu.strip
  have hst' : s*T ∈ Ioc 1 (S*T) := ⟨ht,hst.le.trans ht'.2⟩
  obtain ⟨k,hk,hk',hgap⟩ := h.free_gap hs' hz.2 hK
  let D := C*Real.exp (K*(R+1+B))*Real.exp (pulseRate L K * ((s-r)*T))
  have hd : 0 ≤ D := by unfold D; positivity
  have h₃ : ∀ y > 0, u (s*T) y ≤ D * Real.exp (-(initialWeight k s)*y) := by
    intro y hy
    exact (h.active hT hR hC hs hb hu K.coe_nonneg ht y hy).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg hk') hy.le)) hd)
  rw [← he]
  refine (hi.slow_bound hT hs'.2 (h.growth hs'.1 hz.2) (h.lip_on hs'.1 hz.2)
    (hm.data hst').half (fun y hy => hu.nonneg hb half_zero hw
      (fun _ _ => le_rfl) hp hst' hy.le) hk hd h₃ x hx).trans ?_
  unfold D
  rw [mul_assoc (C*_ : ℝ),← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have h₄ : σ*(ρ/2) ≤ σ*(z-s) := mul_le_mul_of_nonneg_left (by linarith [hz.1]) hσ.le
  linarith only [mul_le_mul_of_nonneg_right hlen hT.le,mul_le_mul_of_nonneg_left hgap hT.le,
    mul_le_mul_of_nonneg_left h₄ hT.le]

end ShortWall

end FrontSelection
