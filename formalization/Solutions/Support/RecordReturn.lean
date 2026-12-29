module

public import Solutions.Support.RecordBound

/-! # Last returns and the two persistence criteria -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

/-- Propagate a non-strict bound by excluding the infimum of the set of
failures. No continuity of the candidate path is needed. -/
lemma propagate_closed_interval {s : ℝ} {P : ℝ → Prop} 
    (extend : ∀ x ∈ Icc 0 s, (∀ y ∈ Ico 0 x, P y) →
      ∃ δ > (0 : ℝ), ∀ t ∈ Icc x s, t < x+δ → P t) :
    ∀ t ∈ Icc 0 s, P t := by
  intro t ht
  by_contra hn
  let B := {u | u ∈ Icc 0 s ∧ ¬ P u}
  have hne : B.Nonempty := ⟨t,ht,hn⟩
  have hbb : BddBelow B := ⟨0,fun _ h => h.1.1⟩
  have hg : ∀ y ∈ Ico 0 (sInf B), P y := by
    intro y hy
    by_contra hf
    have hys := hy.2.le.trans ((csInf_le hbb (show t ∈ B from ⟨ht,hn⟩)).trans ht.2)
    exact hy.2.not_ge (csInf_le hbb (show y ∈ B from ⟨⟨hy.1,hys⟩,hf⟩))
  have hx : sInf B ∈ Icc 0 s := ⟨le_csInf hne (fun _ h => h.1.1),
    (csInf_le hbb (show t ∈ B from ⟨ht,hn⟩)).trans ht.2⟩
  obtain ⟨δ,hδ,hstep⟩ := extend _ hx hg
  obtain ⟨v,hv,hv'⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right _ hδ)
  exact hv.2 (hstep v ⟨csInf_le hbb hv,hv.1.2⟩ hv')

/-- Last intersection at or before y with the height of a later endpoint. -/
lemma last_return {F : Scalar} {y w : ℝ} 
    (hc : ContinuousOn F (Icc 0 y)) (hw : F y ≤ w)
    (hex : ∃ r ∈ Icc 0 y, w ≤ F r) :
    ∃ r ∈ Icc 0 y, F r = w ∧ ∀ v ∈ Ioc r y, F v < w := by
  let K := {x | x ∈ Icc 0 y ∧ F x = w}
  have hi : ∀ x ∈ Icc 0 y, w ≤ F x → ∃ v ∈ Icc x y, F v = w := by
    intro x hx he
    exact intermediate_value_Icc' hx.2 (hc.mono (Icc_subset_Icc_left hx.1)) ⟨hw,he⟩
  have hk : IsClosed K := isClosed_Icc.isClosed_eq hc continuousOn_const
  have hb : BddAbove K := ⟨y,fun _ h => h.1.2⟩
  obtain ⟨x,hx,h⟩ := hex
  obtain ⟨v,hv,he⟩ := hi x hx h
  have hmem := hk.csSup_mem ⟨v,⟨hx.1.trans hv.1,hv.2⟩,he⟩ hb
  refine ⟨_,hmem.1,hmem.2,?_⟩
  intro u hu
  by_contra! hwu
  have hu0 := hmem.1.1.trans hu.1.le
  obtain ⟨z,hz,hez⟩ := hi u ⟨hu0,hu.2⟩ hwu
  have hz' : z ∈ K := ⟨⟨hu0.trans hz.1,hz.2⟩,hez⟩
  exact hu.1.not_ge (hz.1.trans (le_csSup hb hz'))

namespace Record
variable {S b r s t v ε : ℝ} {a : Scalar} {g : Medium} {H : Cost}

lemma return_chord (hb : 0 < b) (hrt : r < t) (h : ℝ)
    (he : difference a b t - difference a b r = h)
    (hpre : ∀ v ∈ Ioo r t, difference a b v ≤ difference a b t) : Chord a r t h b := by
  unfold difference at he hpre
  have eq : b^2*(t-r) = primitive a t - primitive a r - h := by linarith
  refine ⟨hrt,hb.le,eq ▸ (show 0 ≤ b^2*(t-r) by have := sub_pos.mpr hrt; positivity),eq,?_⟩
  intro v hv
  linarith only [hpre v hv,he]

lemma return_cost (hg : Admissible S g) (hb : Branch S g (fun _ => b)) (hH : PriceFloor H)
    (hr : 0 ≤ r) (ht : t ≤ S) {l h : ℝ} (hl : Launch H r l h) (he : h = b*l)
    (hk : Chord (growth g) r t h b) :
    let X := position g H
    let C := continued (growth g) (fun _ => b)
    C t - C r ≤ X t - X r := by
  intro X C
  have hb0 : 0 < b := hb.pos 0 (left_mem_Icc.mpr hg.1.le)
  have h1 := chord_loss hg.growth_continuous hb0 hr ht hk he
  have h2 := path_chord (hb.geometry hg) hH hr ht hl hk
  have h3 : launchPoint X r l = X r + l := by
    rcases hl with ⟨rfl,_⟩ | ⟨rfl,hp,_⟩
    · simp [launchPoint]
    · simp [launchPoint,hp.ne',X,position]
  have h4 : C t - C r - (l + 2*b*(t-r)) = 0 := by
    apply (mul_eq_zero.mp (show b*(C t-C r-(l+2*b*(t-r))) = 0 by simpa using h1)).resolve_left hb0.ne'
  change launchPoint X r l + _ ≤ X t at h2
  rw [h3] at h2
  linarith only [h2,h4]

lemma high_growth (hg : Admissible S g) (hb : Branch S g (fun _ => b)) (hH : PriceFloor H)
    (ht : t ∈ Ioc 0 S) (hr : r ∈ Ico 0 t)
    (hhi : ∀ v ∈ Ico r t, difference (growth g) b v < difference (growth g) b t)
    (hcost : ∀ l > (0 : ℝ), difference (growth g) b t = b*l → H l = ↑(b*l)) :
    let C := continued (growth g) (fun _ => b)
    let X := position g H
    ∃ v ∈ Icc 0 r, C t - C v ≤ X t - X v := by
  intro C X
  let D := difference (growth g) b
  have hb0 : 0 < b := hb.pos 0 (left_mem_Icc.mpr hg.1.le)
  by_cases h : ∃ v ∈ Icc 0 r, D t ≤ D v
  · have hrt := hr.2
    have hcont : ContinuousOn D (Icc 0 r) :=
      (difference_continuous hg.growth_continuous b).mono (Icc_subset_Icc_right (hr.2.le.trans ht.2))
    obtain ⟨v,hv,he,hh⟩ := last_return hcont (hhi r (left_mem_Ico.mpr hrt)).le h
    refine ⟨v,hv,return_cost hg hb hH hv.1 ht.2 (.inl ⟨rfl,rfl⟩) (by simp) ?_⟩
    refine return_chord hb0 (hv.2.trans_lt hrt) _ (sub_eq_zero.mpr he.symm) ?_
    intro w hw
    rcases le_total w r with hwr|hrw
    · exact (hh w ⟨hw.1,hwr⟩).le
    exact (hhi w ⟨hrw,hw.2⟩).le
  · push Not at h
    have he := h 0 (left_mem_Icc.mpr hr.1)
    have hp : 0 < D t := by simpa [D] using he
    have hl := div_pos hp hb0
    have eq : D t = b*(D t/b) := (mul_div_cancel₀ _ hb0.ne').symm
    refine ⟨0,left_mem_Icc.mpr hr.1,return_cost hg hb hH le_rfl ht.2
      (.inr ⟨rfl,hl,hcost _ hl eq⟩) rfl ?_⟩
    refine return_chord hb0 ht.1 _ (by rw [difference_zero,sub_zero]; exact eq) ?_
    intro w hw
    rcases le_total w r with hwr|hrw
    · exact (h w ⟨hw.1.le,hwr⟩).le
    exact (hhi w ⟨hrw,hw.2⟩).le

lemma local_increment (hg : Admissible S g) (hb : Branch S g (fun _ => b)) (hH : PriceFloor H)
    (hs : s ∈ Icc 0 S) (hcost : ∀ t ∈ Ioc 0 s, ∀ l > (0 : ℝ),
      difference (growth g) b t = b*l → H l = ↑(b*l))
    (hε : 0 < ε) {x : ℝ} (hx : x ∈ Icc 0 s) :
    let C := continued (growth g) (fun _ => b)
    let X := position g H
    ∃ δ > (0 : ℝ), ∀ t ∈ Icc x s, t < x+δ → 0 < t →
      ∃ v ∈ Icc 0 x, (v < x ∨ v = 0) ∧ C t - C v ≤ X t - X v + ε*(t-v) := by
  intro C X
  have hx' := Icc_subset_Icc_right hs.2 hx
  have ha := hg.growth_continuous
  have hc := hb.speed_continuous hg
  have hgeo := hb.geometry hg
  let gap := fun v => branchSpeed (growth g) (fun _ => b) v - leastSpeed g v
  have hgap : ContinuousOn gap (Icc 0 S) := hc.sub hgeo.2.2.1
  have hd : ∃ δ > (0 : ℝ),
      (∀ v ∈ Icc 0 S, dist v x < δ → gap v ≤ ε) ∨
      (∀ v ∈ Icc 0 S, dist v x < δ → b^2 < growth g v) := by
    by_cases h : growth g x ≤ b^2
    · have hz : gap x = 0 := by unfold gap; rw [hb.least_eq x hx',ite_eq_left h,sub_self]
      obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhdsWithin_iff.mp
        ((hgap x hx').preimage_mem_nhdsWithin (gt_mem_nhds (show gap x < ε by rwa [hz])))
      exact ⟨δ,hδ,.inl fun v hv hv' => le_of_lt (hsub ⟨hv',hv⟩)⟩
    obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhdsWithin_iff.mp
      ((ha x hx').preimage_mem_nhdsWithin (lt_mem_nhds (not_le.mp h)))
    exact ⟨δ,hδ,.inr fun v hv hv' => hsub ⟨hv',hv⟩⟩
  obtain ⟨δ,hδ,hnear⟩ := hd
  refine ⟨δ,hδ,?_⟩
  intro t ht ht' ht0
  let y := max 0 (x-δ/2)
  have hy : 0 ≤ y := le_max_left _ _
  have hyx : y ≤ x := max_le hx.1 (by linarith)
  have hyt : y < t := max_lt ht0 (by linarith [ht.1])
  have hts := ht.2.trans hs.2
  have hloc : ∀ z ∈ Icc y t, z ∈ Icc 0 S ∧ dist z x < δ := by
    intro z hz
    refine ⟨Icc_subset_Icc hy hts hz,?_⟩
    rw [Real.dist_eq, abs_lt]
    have h := le_max_right (0:ℝ) (x-δ/2)
    change x-δ/2 ≤ y at h
    constructor <;> linarith [hz.1,hz.2]
  have hearly : ∀ v ∈ Icc 0 y, v < x ∨ v = 0 := by
    intro v hv
    rcases hx.1.eq_or_lt with he|he
    · exact .inr (by linarith [hv.1,hv.2])
    exact .inl (hv.2.trans_lt (max_lt he (by linarith)))
  rcases hnear with hw|hgrowth
  · refine ⟨y,⟨hy,hyx⟩,hearly _ (right_mem_Icc.mpr hy),?_⟩
    have hy' := (hloc y (left_mem_Icc.mpr hyt.le)).1
    have ht'' := (hloc t (right_mem_Icc.mpr hyt.le)).1
    have hi := window_integrable hc hy' ht''
    have hj := window_integrable hgeo.2.2.1 hy' ht''
    have h := intervalIntegral.integral_mono_on hyt.le (hi.sub hj) (intervalIntegrable_const (c := ε))
      (fun z hz => hw _ (hloc z hz).1 (hloc z hz).2)
    rw [intervalIntegral.integral_sub hi hj,intervalIntegral.integral_const,
      smul_eq_mul,← primitive_sub hc hy' ht''] at h
    have h2 := path_wave hgeo hH ⟨hy,hyt.le⟩ hts
    dsimp only [C,X,continued,position]
    linarith only [h,h2]
  · have hhi : ∀ v ∈ Ico y t, difference (growth g) b v < difference (growth g) b t := by
      intro v hv
      obtain ⟨u,hu,he⟩ := average_witness ha (hy.trans hv.1) hv.2 hts
      have hu' : u ∈ Icc y t := ⟨hv.1.trans hu.1.le,hu.2.le⟩
      have h := hgrowth u (hloc u hu').1 (hloc u hu').2
      rw [he] at h
      unfold difference
      linarith only [mul_lt_mul_of_pos_right h (sub_pos.mpr hv.2),average_mul (growth g) v t]
    obtain ⟨v,hv,h⟩ := high_growth hg hb hH ⟨ht0,hts⟩ ⟨hy,hyt⟩ hhi (hcost t ⟨ht0,ht.2⟩)
    exact ⟨v,⟨hv.1,hv.2.trans hyx⟩,hearly v hv,h.trans
      (le_add_of_nonneg_right (mul_nonneg hε.le (sub_nonneg.mpr (hv.2.trans hyt.le))))⟩

lemma persists (hg : Admissible S g) (hb : Branch S g (fun _ => b)) (hH : PriceFloor H)
    (hs : s ∈ Icc 0 S) (hcost : ∀ t ∈ Ioc 0 s, ∀ l > (0 : ℝ),
      difference (growth g) b t = b*l → H l = ↑(b*l)) :
    continued (growth g) (fun _ => b) s ≤ position g H s := by
  let C := continued (growth g) (fun _ => b)
  let X := position g H
  have h0 : C 0 = X 0 := by simp [C,X,position,continued]
  rcases hs.1.eq_or_lt with hz|hpos
  · subst s
    exact h0.le
  apply le_of_forall_pos_le_add
  intro η hη
  let ε := η/s
  have hε := div_pos hη hpos
  have h : ∀ t ∈ Icc 0 s, C t ≤ X t + ε*t := by
    apply propagate_closed_interval
    intro x hx ih
    obtain ⟨δ,hδ,hn⟩ := local_increment hg hb hH hs hcost hε hx
    refine ⟨δ,hδ,?_⟩
    intro t ht ht'
    rcases (hx.1.trans ht.1).eq_or_lt with h|h
    · simp [← h,h0]
    obtain ⟨v,hv,he,hi⟩ := hn t ht ht' h
    have hv' : C v ≤ X v + ε*v := by
      rcases he with e|rfl
      · exact ih v ⟨hv.1,e⟩
      simp [h0]
    change C t-C v ≤ X t-X v + ε*(t-v) at hi
    linarith only [hi,hv']
  simpa only [ε,div_mul_cancel₀ _ hpos.ne'] using h s (right_mem_Icc.mpr hs.1)

lemma step_iff (hg : Admissible S g) (hb : Branch S g (fun _ => b)) (hs : s ∈ Ioc 0 S) :
    stepPath g s = continued (growth g) (fun _ => b) s ↔ excess (growth g) b s = 0 := by
  have hs' := Ioc_subset_Icc_self hs
  have hb0 : 0 < b := hb.pos s hs'
  have hs0 := hs.1
  have h := sharp_deficit hg hb hs
  have hd : 0 < b*(b+Real.sqrt (sSup (growth g '' Icc 0 S)))^2*s := by positivity
  constructor
  · intro he
    rw [he,sub_self] at h
    have hn := (div_le_iff₀ hd).mp h
    nlinarith
  intro he
  have h' := maximum hg.growth_continuous b hs'
  simp only [he, zero_pow (by decide : 2 ≠ 0), zero_div] at h
  refine le_antisymm (sub_nonneg.mp h) (persists hg hb step_floor hs' ?_)
  intro t ht l hl heq
  have ht' := h'.2 (mem_image_of_mem _ (Ioc_subset_Icc_self ht))
  exact False.elim ((mul_pos hb0 hl).not_ge (by rw [← heq,← he]; exact ht'))

end Record

end FrontSelection
