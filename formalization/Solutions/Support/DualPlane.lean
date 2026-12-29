module

public import Solutions.Support.PlaneCover
public import Solutions.Support.DualLower

/-! # Selecting exponential supersolutions from unrestricted dual starts -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {r s S : ℝ} {p : Scalar}
lemma Weight.extend_trim (hp : Weight r s p) (hrs : r < s) (S : ℝ) :
    ∃ k, Weight 0 S k ∧ (∀ t ≤ r, k t = initialWeight p r) ∧
      (∀ t ≥ s, k t = finalWeight p s) ∧ EqOn k p (Ioo r s) := by
  obtain ⟨j,hj,h₁,h₂,he⟩ := hp.trimmed hrs
  let m := fun z => max r (min s z)
  have hm (t : ℝ) : m t ∈ Icc r s := ⟨le_max_left _ _,max_le hrs.le (min_le_left _ _)⟩
  refine ⟨j ∘ m,⟨fun x _ y _ h => hj.1 (hm x) (hm y)
    (max_le_max le_rfl (min_le_min le_rfl h)),fun _ _ => hj.2 _ (hm _)⟩,?_,?_,?_⟩
  · intro t ht
    simp [m,max_eq_left ((min_le_right s t).trans ht),h₁]
  · intro t ht
    simp [m,min_eq_left ht,max_eq_right hrs.le,h₂]
  intro t ht
  simpa only [Function.comp_apply,m,min_eq_right ht.2.le,max_eq_right ht.1.le] using! he ht

namespace PlaneWeight

def effective (w : PlaneWeight S) (X A : Scalar) (s ξ c : ℝ) : Prop :=
  (∀ t ∈ Icc 0 S, w.k s ≤ w.k t) ∧ w.phase X A s - w.k s*(ξ-X s) < -c

def flat (S d : ℝ) : PlaneWeight S := ⟨fun _ => 0,⟨fun _ _ _ _ _ => le_rfl,fun _ _ => le_rfl⟩,d⟩

lemma flat_phase (S d : ℝ) (X A : Scalar) (r : ℝ) :
    (flat S d).phase X A r = d+primitive A r := by
  simp [flat,phase,rate,primitive,weightedRate,tiltRate]

end PlaneWeight

variable {l h ξ k L R : ℝ} {g : Medium} {v : Traces} {u : Fields} {T : ℕ → ℝ}
local notation "X" => upperPath g v
local notation "A" => growth g
local notation "H₀" => subCost v T
local notation "I" => exteriorRate A X H₀
local notation "K" => halfSlopes A X H₀

namespace ExteriorWindow

variable (E : ExteriorWindow S g v u T L R)

variable {c : ℝ}

lemma effective_plane (hs : E.inside s ξ) (hc : c < I s ξ) (e : Emission X H₀ s r l h) :
    ∃ w : PlaneWeight S, w.effective X A s ξ c ∧
      -h < w.phase X A r - w.k 0*(l-X r) := by
  have ht := E.window hs.1
  have hr : r ∈ Icc 0 S := ⟨e.1,e.2.1.le.trans ht.2⟩
  have hs' := Ioc_subset_Icc_self ht
  obtain ⟨_,⟨p,hp,rfl⟩,ha,_⟩ := (E.payoff_lub ht.2 e ξ).exists_between
    (sub_lt_sub_right (hc.trans_le (E.dual_lower hs e)) h)
  change Weight r s p at hp
  obtain ⟨k,hk,h₀,h₁,he⟩ := hp.extend_trim e.2.1 S
  let w₀ : PlaneWeight S := ⟨k,hk,0⟩
  have hd : w₀.phase X A s-w₀.phase X A r =
      -(∫ t in r..s, p t * deriv X t - (p t)^2 - A t) := by
    obtain ⟨M,hM⟩ := E.hc.drift
    rw [w₀.change hM hr hs',← intervalIntegral.integral_neg]
    apply integral_congr_inside e.2.1.le
    intro t ht
    change (k t)^2-k t*deriv X t+A t = _
    rw [he ht]
    ring
  rw [dualPayoff,← h₀ 0 e.1,← h₁ s le_rfl] at ha
  obtain ⟨d,h₁',h₂'⟩ := exists_between (show
    -h+k 0*(l-X r)-w₀.phase X A r < -c+k s*(ξ-X s)-w₀.phase X A s by linarith only [hd,ha])
  let w : PlaneWeight S := ⟨k,hk,d⟩
  have hw (t : ℝ) : w.phase X A t = d+w₀.phase X A t := by
    simp [w,w₀,PlaneWeight.phase,PlaneWeight.rate]
  refine ⟨w,⟨?_,?_⟩,?_⟩
  · intro t ht
    rcases le_total t s with h|h
    · exact hk.1 ht hs' h
    exact ((h₁ s le_rfl).trans (h₁ _ h).symm).le
  · rw [hw]; change d+_-k s*_ < _; linarith only [h₂']
  rw [hw]; change _ < d+_-k 0*_; linarith only [h₁']

lemma wall_plane (hs : E.inside s ξ) (hc : c < I s ξ) (hr : r ∈ Icc 0 s) :
    ∃ w : PlaneWeight S, w.effective X A s ξ c ∧ 0 < w.phase X A r := by
  rcases hr.2.eq_or_lt with h|h
  · subst r
    obtain ⟨k,hk,hk'⟩ := exists_gt (max 0 ((c+1)/(ξ-X s))) |>.imp
      (fun _ h => max_lt_iff.mp h)
    let w₀ : PlaneWeight S := ⟨fun _ => k,⟨fun _ _ _ _ _ => le_rfl,fun _ _ => hk.le⟩,0⟩
    let w : PlaneWeight S := {w₀ with offset := 1-w₀.rate X A s}
    have he : w.phase X A s = 1 := sub_add_cancel _ _
    refine ⟨w,⟨fun _ _ => le_rfl,?_⟩,he.symm ▸ zero_lt_one⟩
    rw [he]
    change 1-k*(ξ-X s) < -c
    linarith only [(div_lt_iff₀ hs.2.1).mp hk']
  obtain ⟨w,hw,hw'⟩ := E.effective_plane hs hc
    (show Emission X H₀ s r (X r) 0 from ⟨hr.1,h,.inl ⟨rfl,rfl⟩⟩)
  exact ⟨w,hw,by simpa using hw'⟩

end ExteriorWindow

end FrontSelection
