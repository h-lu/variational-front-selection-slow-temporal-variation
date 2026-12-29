module

public import Solutions.Support.NagumoSegments

/-! # Upper and lower bounds for the full family of mixed Nagumo partitions -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

namespace Nagumo

variable {s B k d y : ℝ}

lemma step_lower (hB : 0 ≤ B) (hk : 0 < k) (hs : 0 ≤ s) :
    stepPath nagumo s ≤ position nagumo (affineCost B k) s := by
  have G := (branch _).geometry (medium (s+1) (by linarith))
  have hs' : s ∈ Icc 0 (s+1) := ⟨hs,by linarith⟩
  exact (path_lub G step_floor hs').2 fun _ hy =>
    (path_lub G (regular hB hk).floor hs').1 (sums_ordinary_subset _ hy)

lemma end_lower (hB : 0 ≤ B) (hk : 0 < k) (hd : Switch B k d) (hs : d ≤ s) :
    affineEnd B k s ≤ position nagumo (affineCost B k) s := by
  have hp := (switch_pos hk hd).trans_le hs
  rcases le_or_gt (affineEnd B k s) (stepPath nagumo s) with hw|hw
  · exact hw.trans (step_lower hB hk hp.le)
  let l := affineEnd B k s - 2*k*s
  have hl : 0 < l := by
    have hr := (root_ge hk).mpr ((switch_bound hk hd).2.trans hs)
    exact sub_pos.mpr ((by nlinarith : 2*k*s ≤ 2*s*nagumoRoot s).trans_lt
      ((linear_le hp.le).trans_lt hw))
  have he : k^2*s = s^2/2 - (B + k*l) := by
    unfold l affineEnd
    field_simp
    ring
  have hc := chord_start hp (by positivity) hk.le he
  have hL : Launch (affineCost B k) 0 l (B+k*l) :=
    .inr ⟨rfl,hl,by simp [affineCost,hl]⟩
  have hv := path_chord ((branch _).geometry (medium _ hp)) (regular hB hk).floor
    le_rfl le_rfl hL hc
  rw [launchPoint,ite_eq_right hl.ne',sub_zero] at hv
  simpa only [l,sub_add_cancel,position] using hv

/-- For each prefix either the step bound holds, or the switch has
already occurred and the affine proposal bounds the sum. -/
lemma sum_cases (hB : 0 ≤ B) (hk : 0 < k) (hd : Switch B k d) (hs : 0 < s)
    (hy : y ∈ sums (growth nagumo) (leastSpeed nagumo) (affineCost B k) 0 0 0 s) :
    y ≤ stepPath nagumo s ∨ d ≤ s ∧ y ≤ affineEnd B k s := by
  have G := (branch _).geometry (medium _ hs)
  refine sums_induction (P := fun t z =>
    z ≤ stepPath nagumo t ∨ d ≤ t ∧ z ≤ affineEnd B k t) hy
    (.inl (by simp [stepPath,position])) ?_
  rintro t b v z i ht hb ⟨htb,rfl|⟨l,h,w,hl,_,hc,_,rfl⟩⟩ hv ih
  · rcases ih with hw|⟨ht',he⟩
    · exact .inl ((add_le_add hw le_rfl).trans (path_wave G step_floor ⟨ht,htb.le⟩ hb))
    exact .inr ⟨ht'.trans htb.le,(add_le_add he le_rfl).trans
      (wave_bound hk _ ((switch_bound hk hd).1.trans ht') htb.le)⟩
  rcases hl with ⟨rfl,rfl⟩|⟨rfl,hpos,heq⟩
  · rw [zero_add]
    rcases ih with hw|⟨ht',he⟩
    · have hh := path_chord G step_floor ht hb (.inl ⟨rfl,rfl⟩) hc
      rw [launchPoint,ite_eq_left rfl] at hh
      exact .inl ((add_le_add hw le_rfl).trans hh)
    exact .inr ⟨ht'.trans htb.le,(add_le_add he le_rfl).trans (chord_bound hk _ hc)⟩
  rw [affineCost,ite_eq_left hpos,EReal.coe_eq_coe_iff] at heq
  subst h
  rw [(sums_bounds hv).2 rfl,zero_add,sub_zero]
  have hp := paid_bound hB hk hpos hc
  rcases le_total d b with hle|hle
  · exact .inr ⟨hle,hp.1⟩
  left
  rcases le_total b (2*k^2) with hl|hl
  · exact hp.2 hl
  exact hp.1.trans (before hB hk hd hl hle)

lemma positions (hB : 0 ≤ B) (hk : 0 < k) (hd : Switch B k d) :
    EqOn (position nagumo (affineCost B k)) (stepPath nagumo) (Icc 0 d) ∧
    EqOn (position nagumo (affineCost B k)) (affineEnd B k) (Ici d) := by
  have H := (regular hB hk).floor
  constructor
  · intro s hs
    rcases hs.1.eq_or_lt with he|hp
    · subst s; simp [stepPath,position]
    refine le_antisymm ((path_lub ((branch _).geometry (medium _ hp)) H
      (right_mem_Icc.mpr hp.le)).2 ?_) (step_lower hB hk hp.le)
    intro y hy
    rcases sum_cases hB hk hd hp hy with h|⟨hle,h⟩
    · exact h
    exact h.trans (before hB hk hd ((switch_bound hk hd).2.trans hle) hs.2)
  intro s hs
  have hp := (switch_pos hk hd).trans_le (show d ≤ s from hs)
  refine le_antisymm ((path_lub ((branch _).geometry (medium _ hp)) H
    (right_mem_Icc.mpr hp.le)).2 ?_) (end_lower hB hk hd hs)
  intro y hy
  rcases sum_cases hB hk hd hp hy with h|⟨_,h⟩
  · exact h.trans (after hk hd hs)
  exact h

lemma critical_switch : Switch 0 qN 1 := by
  rw [Switch,ite_eq_right (fun h => (lt_irrefl _) h.1),root_one,twice]
  simp

lemma critical_end (s : ℝ) : affineEnd 0 qN s = nagumoC s := by
  rw [affineEnd,nagumoC]
  ring

lemma critical_path : EqOn (position nagumo (affineCost 0 qN)) nagumoC (Ici 0) := by
  intro s hs
  obtain ⟨hw,he⟩ := positions le_rfl pos critical_switch
  rcases le_total s 1 with hh|hh
  · exact (hw ⟨hs,hh⟩).trans (step_early ⟨hs,hh⟩)
  exact (he hh).trans (critical_end _)

end Nagumo

end FrontSelection
