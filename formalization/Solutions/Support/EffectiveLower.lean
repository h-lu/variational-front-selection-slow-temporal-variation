module

public import Solutions.Support.GapChord

/-! # From finite concatenations to the effective lower bound -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {r s u v S x h k l : ℝ} {a c Y : Scalar} {H : Cost}

@[simp] lemma effective_diag (a : Scalar) (r h : ℝ) : effective a r r h = 0 := by
  simp [effective]

lemma launch_add (hl : Launch H r l h) (hz : Y 0 = 0) :
    launchPoint Y r l = Y r + l := by
  rcases hl with ⟨rfl,_⟩|⟨rfl,hp,_⟩
  · simp [launchPoint]
  · simp [launchPoint,hp.ne',hz]

lemma launch_floor (hl : Launch H r l h) (hf : PriceFloor H) :
    0 ≤ l ∧ 0 ≤ h ∧ (h = 0 → l = 0) := by
  obtain ⟨d,hd,hd'⟩ := hf
  obtain ⟨hl',hle⟩ := launch_lower hl hd'
  exact ⟨hl',(mul_nonneg hd.le hl').trans hle,fun e => hl'.eq_of_not_lt
    (fun p => (mul_pos hd p).not_ge (hle.trans_eq e)) |>.symm⟩

lemma effective_lower (hg : Geometry S a c) (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s ≤ S)
    (hh : h ∈ Icc 0 (primitive a s - primitive a r)) (hl : 0 ≤ l) (hz : h = 0 → l = 0)
    (hw : ∀ u ∈ Icc r s, ∀ v ∈ Icc u s, Y u + (∫ x in u..v, c x) ≤ Y v)
    (hgaps : ∀ i : Gap r s (paidGrowth a r h),
      Y i.left + (if i.left = r then l else 0) + 2*i.exponent*(i.right-i.left) ≤ Y i.right) :
    Y r + l + effective a r s h ≤ Y s := by
  rcases hrs.eq_or_lt with rfl|hrs
  · have he : h = 0 := le_antisymm (by simpa using hh.2) hh.1
    simp [hz he]
  have A := hg.window
  let F := fun x => 2 * Real.sqrt (paidSlope a r s h x)
  let D := fun x => Y x - primitive c x
  have hr' : r ∈ Icc 0 S := ⟨hr,hrs.le.trans hs⟩
  have hs' : s ∈ Icc 0 S := ⟨hr.trans hrs.le,hs⟩
  have hi : IntervalIntegrable F volume r s := (A.sqrt_int hr hrs hs hh).const_mul _
  have hc := window_integrable hg.2.2.1 hr' hs'
  have H' := A.paid_data hr hrs hs hh.1
  have hm : MonotoneOn D (Icc r s) := by
    intro u hu v hv huv
    have he := hw u hu v ⟨huv,hv.2⟩
    rw [← primitive_sub hg.2.2.1 (Icc_subset_Icc hr hs hu) (Icc_subset_Icc hr hs hv)] at he
    unfold D
    linarith only [he]
  have he : l = 0 ∨ ∃ i : Gap r s (paidGrowth a r h), i.left = r :=
    hh.1.eq_or_lt.imp (fun e => hz e.symm) (A.first_gap hr hrs hs)
  have hres : l + (∫ x in r..s, F x - c x) ≤ D s - D r := by
    refine H'.integral_le_increment (A.paid_raised hr hrs.le hs hh.1) (hi.sub hc) ?_ hm hl he ?_
    · filter_upwards [A.paid_contact hr hrs hs hh.1,ae_restrict_mem measurableSet_Icc] with x hx hx'
      intro h
      unfold F
      rw [hx h]
      exact sub_nonpos.mpr (hg.2.2.2 x (Icc_subset_Icc hr hs hx')).2.1
    intro i
    rw [intervalIntegral.integral_sub (ii_subinterval hi hrs.le i.left_mem i.right_mem)
      (ii_subinterval hc hrs.le i.left_mem i.right_mem),
      ← primitive_sub hg.2.2.1 (Icc_subset_Icc hr hs i.left_mem) (Icc_subset_Icc hr hs i.right_mem)]
    have hF : (∫ x in i.left..i.right, F x) = _ := i.integral A hr hs hh.1
    unfold D
    linarith only [hF,hgaps i]
  rw [intervalIntegral.integral_sub hi hc,← primitive_sub hg.2.2.1 hr' hs'] at hres
  unfold F D at hres
  rw [intervalIntegral.integral_const_mul] at hres
  unfold effective
  linarith only [hres]

lemma path_effective (hg : Geometry S a c) (hf : PriceFloor H) (hr : r ∈ Icc 0 s)
    (hs : s ≤ S) (hl : Launch H r l h) (hh : h ≤ primitive a s - primitive a r) :
    launchPoint (path a c H) r l + effective a r s h ≤ path a c H s := by
  obtain ⟨hl',hh',hz⟩ := launch_floor hl hf
  rw [launch_add hl (path_zero _ _ _)]
  refine effective_lower hg hr.1 hr.2 hs ⟨hh',hh⟩ hl' hz
    (fun u hu v hv => path_wave hg hf ⟨hr.1.trans hu.1,hv.1⟩ (hv.2.trans hs)) ?_
  intro i
  have hli : Launch H i.left (if i.left = r then l else 0) i.price := by
    unfold Gap.price
    split
    next e => rwa [e]
    exact .inl ⟨rfl,rfl⟩
  rw [← launch_add hli (path_zero _ _ _)]
  exact path_chord hg hf (hr.1.trans i.lo) (i.hi.trans hs) hli
    (i.chord hg.window hr.1 hs ⟨hh',hh⟩)

lemma ordinary_wave (hg : Geometry S a c) (hr : 0 ≤ r) (hu : u ∈ Icc r v) (hv : v ≤ S) :
    ordinary a c r u + (∫ x in u..v, c x) ≤ ordinary a c r v :=
  le_trans (add_le_add le_rfl ((ordinary_lub hg ⟨hr.trans hu.1,hu.2⟩ hv).1
    (sums_wave _ _ _ _ _ hu.2))) (ordinary_concat hg hr hu hv)

lemma ordinary_chord (hg : Geometry S a c) (hr : 0 ≤ r) (hu : r ≤ u)
    (hv : v ≤ S) (hk : Chord a u v 0 k) :
    ordinary a c r u + 2*k*(v-u) ≤ ordinary a c r v := by
  apply le_trans _ (ordinary_concat hg hr ⟨hu,hk.1.le⟩ hv)
  refine add_le_add le_rfl ((ordinary_lub hg ⟨hr.trans hu,hk.1.le⟩ hv).1 (sums_single ?_))
  exact ⟨hk.1,.inr ⟨0,0,k,.inl ⟨rfl,rfl⟩,fun _ => rfl,hk,by simpa using hk.2.1,
    (zero_add _).symm⟩⟩

lemma ordinary_effective (hg : Geometry S a c) (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s ≤ S) :
    effective a r s 0 ≤ ordinary a c r s := by
  have hh : (0:ℝ) ∈ Icc 0 (primitive a s - primitive a r) :=
    ⟨le_rfl,sub_nonneg.mpr (hg.window.mono ⟨hr,hrs.trans hs⟩ ⟨hr.trans hrs,hs⟩ hrs)⟩
  suffices ordinary a c r r + 0 + effective a r s 0 ≤ ordinary a c r s by simpa
  refine effective_lower hg hr hrs hs hh le_rfl (fun _ => rfl)
    (fun _ hu _ hv => ordinary_wave hg hr ⟨hu.1,hv.1⟩ (hv.2.trans hs)) ?_
  intro i
  have hc := i.chord hg.window hr hs hh
  simp only [Gap.price,ite_self] at hc
  simp only [ite_self,add_zero]
  exact ordinary_chord hg hr i.lo (i.hi.trans hs) hc

end FrontSelection
