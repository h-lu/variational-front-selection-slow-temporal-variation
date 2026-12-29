module

public import Solutions.Support.LinearDual
public import Solutions.Support.EffectiveContinuity
public import Solutions.Support.MeanGrowth

/-! # The optimization over affordable starts and ordinary continuations -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {a c : Scalar} {S s r v h k l z : ℝ} {H K : Cost}

lemma GeneralCost.floor (hh : GeneralCost H) : PriceFloor H := hh.2.2.2

lemma IsCost.nonneg (hH : IsCost H) (hl : 0 ≤ l) : 0 ≤ H l := by
  rcases hl.eq_or_lt with e|e
  · rw [← e,hH.1]
  exact hH.2 _ e

lemma Feasible.finite (hf : Feasible a H s r l) (hH : IsCost H) :
    H l = ↑(H l).toReal :=
  (EReal.coe_toReal (hf.2.2.trans_lt (EReal.coe_lt_top _)).ne
    ((EReal.bot_lt_coe 0).trans_le (by simpa using hH.nonneg hf.2.1)).ne').symm

lemma Feasible.price (hf : Feasible a H s r l) (hH : IsCost H) :
    (H l).toReal ∈ Icc 0 (primitive a r) := by
  have h := hf.2.2
  have h' := hH.nonneg hf.2.1
  rw [hf.finite hH] at h h'
  exact ⟨EReal.coe_nonneg.mp h',EReal.coe_le_coe_iff.mp h⟩

lemma Feasible.launch (hf : Feasible a H s r l) (hH : IsCost H) :
    Launch H 0 l (H l).toReal := by
  rcases hf.2.1.eq_or_lt with e|e
  · exact .inl ⟨e.symm, by simp [← e,hH.1]⟩
  exact .inr ⟨rfl,e,hf.finite hH⟩

lemma Feasible.start_le (hf : Feasible a H s r l) (hg : Geometry S a c)
    (hH : GeneralCost H) (hs : s ≤ S) : startValue a c H s r l ≤ path a c H s := by
  have hl := hf.launch hH.1
  have hh := hf.price hH.1
  have he := path_effective hg hH.floor (left_mem_Icc.mpr hf.1.1)
    (hf.1.2.trans hs) hl (by simpa using hh.2)
  rw [launch_add hl (path_zero _ _ _),path_zero,zero_add] at he
  exact (add_le_add he le_rfl).trans (path_concat hg hH.floor hf.1 hs)

lemma Feasible.reduce (hf : Feasible a H s r l) (h : ∀ v ≥ (0:ℝ), K v ≤ H v) :
    Feasible a K s r l := ⟨hf.1,hf.2.1,(h l hf.2.1).trans hf.2.2⟩

lemma Feasible.mono (hf : Feasible a H s r l) (hg : Geometry S a c)
    (hH : IsCost H) (hK : IsCost K) (hs : s ≤ S) (h : ∀ v ≥ (0:ℝ), K v ≤ H v) :
    startValue a c H s r l ≤ startValue a c K s r l := by
  unfold startValue
  refine add_le_add (add_le_add le_rfl ?_) le_rfl
  rcases hf.1.1.eq_or_lt with e|e
  · simp [← e]
  have hf' := hf.reduce h
  have hle := h l hf.2.1
  rw [hf.finite hH,hf'.finite hK] at hle
  have ha := hg.window.effective_strict le_rfl e (hf.1.2.trans hs)
  rw [primitive_zero,sub_zero] at ha
  exact ha.antitoneOn (hf'.price hK) (hf.price hH) (EReal.coe_le_coe_iff.mp hle)

lemma feasible_origin (a : Scalar) (hH : IsCost H) (hs : 0 ≤ s) : Feasible a H s 0 0 :=
  ⟨left_mem_Icc.mpr hs,le_rfl,by simp [hH.1]⟩

@[simp] lemma start_origin (a c : Scalar) (H : Cost) (s : ℝ) :
    startValue a c H s 0 0 = ordinary a c 0 s := by simp [startValue]

lemma priced_chord (hg : Geometry S a c) (hH : IsCost H) (hs : s ≤ S)
    (hl : 0 < l) (he : H l = ↑h) (C : Chord a 0 s h k) :
    Feasible a H s s l ∧ startValue a c H s s l = l + 2*k*s := by
  have hh : 0 ≤ h := EReal.coe_nonneg.mp (he ▸ hH.2 _ hl)
  have hle : h ≤ primitive a s := by simpa using C.affordable
  refine ⟨⟨right_mem_Icc.mpr C.1.le,hl.le,he.trans_le (EReal.coe_le_coe_iff.mpr hle)⟩,?_⟩
  simp [startValue,he,C.effective_eq hg.window le_rfl hs hh]

lemma sum_le_start (hg : Geometry S a c) (hH : IsCost H) (hs : s ≤ S)
    (hz : z ∈ sums a c H 0 0 0 s) :
    ∃ r l, Feasible a H s r l ∧ z ≤ startValue a c H s r l := by
  refine sums_induction (P := fun t y =>
    ∃ r l, Feasible a H t r l ∧ y ≤ startValue a c H t r l) hz
    ⟨0,0,feasible_origin a hH le_rfl,by simp⟩ ?_
  intro t u y w i ht hu hw hy ih
  have free (h : w ∈ sums a c stepCost 0 0 t u) :
      ∃ r l, Feasible a H u r l ∧ y + w ≤ startValue a c H u r l := by
    obtain ⟨r,l,hf,hz'⟩ := ih
    have hrt := hf.1.2
    have htu := hw.1.le
    have hu' := hu.trans hs
    refine ⟨r,l,⟨⟨hf.1.1,hrt.trans htu⟩,hf.2⟩,?_⟩
    unfold startValue at *
    linarith only [hz',(ordinary_lub hg ⟨ht,htu⟩ hu').1 h,
      ordinary_concat hg hf.1.1 (show t ∈ Icc r u from ⟨hrt,htu⟩) hu']
  rcases hw.2 with h|⟨l,h,k,hl,_,hk,hk',he⟩
  · exact free (sums_single ⟨hw.1,.inl h⟩)
  rcases hl with ⟨rfl,rfl⟩|⟨rfl,hp,he'⟩
  · exact free (sums_single ⟨hw.1,.inr ⟨0,0,k,.inl ⟨rfl,rfl⟩,fun _ => rfl,hk,hk',he⟩⟩)
  obtain ⟨hf,hcost⟩ := priced_chord hg hH (hu.trans hs) hp he' hk
  exact ⟨u,l,hf,by rw [hcost,(sums_bounds hy).2 rfl,he,zero_add,sub_zero]⟩

lemma starts_lub (hg : Geometry S a c) (hH : GeneralCost H) (hs : s ∈ Icc 0 S) :
    IsLUB (starts a c H s) (path a c H s) := by
  constructor
  · rintro _ ⟨r,l,hf,rfl⟩
    exact hf.start_le hg hH hs.2
  intro w hw
  apply (path_lub hg hH.floor hs).2
  intro z hz
  obtain ⟨r,l,hf,hz'⟩ := sum_le_start hg hH.1 hs.2 hz
  exact hz'.trans (hw ⟨r,l,hf,rfl⟩)

lemma path_cost_anti (hg : Geometry S a c) (hH : GeneralCost H) (hK : GeneralCost K)
    (h : ∀ l ≥ (0:ℝ), K l ≤ H l) (hs : s ∈ Icc 0 S) :
    path a c H s ≤ path a c K s := by
  apply (starts_lub hg hH hs).2
  rintro _ ⟨r,l,hf,rfl⟩
  exact (hf.mono hg hH.1 hK.1 hs.2 h).trans ((hf.reduce h).start_le hg hK hs.2)

lemma chord_of_cap (A : GrowthWindow S a) (hr : 0 ≤ r) (hrs : r < s) (hs : s ≤ S)
    (hh : 0 ≤ h) (hv : v ∈ Ioc r s)
    (he : primitive a v - primitive a r - h = cap a r s h * (v-r)) (hp : 0 ≤ cap a r s h) :
    Chord a r v h (Real.sqrt (cap a r s h)) := by
  refine ⟨hv.1,Real.sqrt_nonneg _,(mul_nonneg hp (sub_pos.mpr hv.1).le).trans_eq he.symm,?_,?_⟩
  · rw [Real.sq_sqrt hp,he]
  intro t ht
  rw [Real.sq_sqrt hp]
  exact (div_le_iff₀ (sub_pos.mpr ht.1)).mp
    ((A.cap_lub hr hrs hs hh).1 ⟨t,⟨ht.1,ht.2.le.trans hv.2⟩,rfl⟩)

lemma cap_attained (A : GrowthWindow S a) (hr : 0 ≤ r) (hrs : r < s) (hs : s ≤ S)
    (hh : h ∈ Icc 0 (primitive a s - primitive a r)) :
    (h = 0 ∧ cap a r s h ≤ a r) ∨
      ∃ v ∈ Ioc r s, Chord a r v h (Real.sqrt (cap a r s h)) := by
  rcases hh.1.eq_or_lt with e|e
  · subst h
    have hc : ContinuousOn (average a r) (Icc r s) :=
      (average_continuous A.cont).comp (continuousOn_const.prodMk continuousOn_id)
        (fun _ h => ⟨hr,h.1,h.2.trans hs⟩)
    obtain ⟨v,hv,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hrs.le) hc
    have hm' : cap a r s 0 ≤ average a r v := by
      apply A.cap_le hr hrs hs le_rfl
      intro y hy
      rw [sub_zero,← average_mul]
      exact mul_le_mul_of_nonneg_right (hm (Ioc_subset_Icc_self hy)) (sub_pos.mpr hy.1).le
    rcases hv.1.eq_or_lt with e|e
    · subst v
      exact .inl ⟨rfl,by simpa using hm'⟩
    have hv' : v ∈ Ioc r s := ⟨e,hv.2⟩
    have he : cap a r s 0 = average a r v := le_antisymm hm' (by
      rw [average,ite_eq_right e.ne,← sub_zero (primitive a v - primitive a r)]
      exact (A.cap_lub hr hrs hs le_rfl).1 ⟨v,hv',rfl⟩)
    have hp : 0 ≤ cap a r s 0 :=
      (div_nonneg (sub_nonneg.mpr hh.2) (sub_pos.mpr hrs).le).trans
        ((A.cap_lub hr hrs hs le_rfl).1 ⟨s,⟨hrs,le_rfl⟩,rfl⟩)
    exact .inr ⟨v,hv',chord_of_cap A hr hrs hs le_rfl hv'
      (by rw [he,average_mul,sub_zero]) hp⟩
  obtain ⟨i,hi⟩ := A.first_gap hr hrs hs e
  have C := i.chord A hr hs hh
  rw [i.exponent_at_left A hr hs hh.1 hi,Gap.price,ite_eq_left hi,hi] at C
  exact .inr ⟨i.right,⟨C.1,i.hi⟩,C⟩

lemma path_line (hg : Geometry S a c) (hH : PriceFloor H) (hr : r ∈ Icc 0 s)
    (hs : s ≤ S) (hl : Launch H r l h) (_hk : 0 ≤ k)
    (hline : ∀ t ∈ Icc r s, path a c H t ≤ launchPoint (path a c H) r l + 2*k*(t-r))
    (hv : v ∈ Icc r s) : primitive a v - primitive a r - h ≤ k^2*(v-r) := by
  by_contra! hgt
  obtain ⟨_,hp,hz⟩ := launch_floor hl hH
  have hp' := (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hv.1)).trans_lt hgt
  have hrv : r < v := hv.1.lt_of_ne (by rintro rfl; simp at hp'; linarith)
  have hrs := hrv.trans_le hv.2
  have hh : h ≤ primitive a s - primitive a r := (sub_pos.mp hp').le.trans
    (sub_le_sub (hg.window.mono ⟨hr.1.trans hv.1,hv.2.trans hs⟩ ⟨hr.1.trans hr.2,hs⟩ hv.2) le_rfl)
  have hcap : k^2 < cap a r s h :=
    ((lt_div_iff₀ (sub_pos.mpr hrv)).mpr hgt).trans_le
      ((hg.window.cap_lub hr.1 hrs hs hp).1 ⟨v,⟨hrv,hv.2⟩,rfl⟩)
  have hroot := Real.lt_sqrt_of_sq_lt hcap
  rcases cap_attained hg.window hr.1 hrs hs ⟨hp,hh⟩ with ⟨e,he⟩|⟨u,hu,C⟩
  · have hcr := (mul_lt_mul_of_pos_left (hroot.trans_le (Real.sqrt_le_sqrt he))
      (show (0:ℝ) < 2 by norm_num)).trans_le (hg.2.2.2 r ⟨hr.1,hr.2.trans hs⟩).2.1
    have hc : ContinuousOn (average c r) (Icc r s) :=
      (average_continuous hg.2.2.1).comp (continuousOn_const.prodMk continuousOn_id)
        (fun _ h => ⟨hr.1,h.1,h.2.trans hs⟩)
    have hct := (hc r (left_mem_Icc.mpr hrs.le)).tendsto.mono_left
      (nhdsWithin_le_of_mem (mem_of_superset (Ioc_mem_nhdsGT hrs) Ioc_subset_Icc_self))
    obtain ⟨t,ht,ht'⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT hrs)).and
      (tendsto_const_nhds.eventually_lt hct (show 2*k < average c r r by simpa using hcr))).exists
    have hw := path_wave hg hH (show r ∈ Icc 0 t from ⟨hr.1,ht.1.le⟩) (ht.2.trans hs)
    have hlt := hline t (Ioc_subset_Icc_self ht)
    rw [launch_add hl (path_zero _ _ _),hz e,add_zero] at hlt
    rw [← primitive_sub hg.2.2.1 ⟨hr.1,hr.2.trans hs⟩ ⟨hr.1.trans ht.1.le,ht.2.trans hs⟩,
      ← average_mul] at hw
    exact (mul_lt_mul_of_pos_right ht' (sub_pos.mpr ht.1)).not_ge (le_of_add_le_add_left
      (hw.trans hlt))
  have hle := (path_chord hg hH hr.1 (hu.2.trans hs) hl C).trans
    (hline _ (Ioc_subset_Icc_self hu))
  exact (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hroot (show (0:ℝ) < 2 by norm_num))
    (sub_pos.mpr hu.1)).not_ge (le_of_add_le_add_left hle)

end FrontSelection
