module

public import Solutions.Support.CompactStarts

/-! # A compact family of arrivals allowing surplus budget and vanishing duration -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {S s r b k l h d : ℝ} {a c : Scalar} {H : Cost}

/-- A candidate arrival packages the terminal time, start coordinate, price,
launch time and exponent. -/
abbrev Flight := (ℝ × ℝ × ℝ) × ℝ × ℝ

namespace Flight

def make (b l h r k : ℝ) : Flight := ((b,l,h),r,k)
abbrev stop (z : Flight) := z.1.1
abbrev length (z : Flight) := z.1.2.1
abbrev price (z : Flight) := z.1.2.2
abbrev start (z : Flight) := z.2.1
abbrev rate (z : Flight) := z.2.2

def value (a c : Scalar) (H : Cost) (z : Flight) :=
  path a c H (start z) + length z + 2 * rate z * (stop z - start z)
def deficit (a c : Scalar) (H : Cost) (z : Flight) :=
  path a c H (stop z) - value a c H z
def speed (a : Scalar) (z : Flight) := arrival a (stop z) (rate z)

def box (S : ℝ) (a c : Scalar) (H : Cost) (d : ℝ) : Set Flight :=
  startSet a H S ×ˢ Icc 0 S ×ˢ Icc (min (floorSpeed S c/2) d) (Real.sqrt (sSup (a '' Icc 0 S)))

structure Valid (S : ℝ) (a c : Scalar) (H : Cost) (d : ℝ) (z : Flight) : Prop where
  bounds : z ∈ box S a c H d
  order : start z ≤ stop z
  launch : start z = 0 ∨ (length z = 0 ∧ price z = 0 ∧
    rate z ^ 2 = average a (start z) (stop z))
  balance : rate z ^ 2 * (stop z - start z) =
    primitive a (stop z) - primitive a (start z) - price z
  below : ∀ v ∈ Ioo (start z) (stop z),
    primitive a v - primitive a (start z) - price z ≤ rate z ^ 2 * (v-start z)
  terminal : rate z ^ 2 ≤ a (stop z)

variable {z : Flight}

lemma Valid.finish (h : Valid S a c H d z) : stop z ∈ Icc 0 S := h.bounds.1.1

lemma Valid.begin_mem (h : Valid S a c H d z) : start z ∈ Icc 0 S := h.bounds.2.1

lemma Valid.pos (h : Valid S a c H d z) (hg : Geometry S a c) (hd : 0 < d) :
    0 < rate z := (lt_min (half_pos hg.floor.1) hd).trans_le h.bounds.2.2.1

lemma Valid.chord (h : Valid S a c H d z) (hg : Geometry S a c) (hd : 0 < d)
    (ht : start z < stop z) : Chord a (start z) (stop z) (price z) (rate z) :=
  ⟨ht,(h.pos hg hd).le,(mul_nonneg (sq_nonneg _) (sub_pos.mpr ht).le).trans_eq h.balance,
    h.balance,h.below⟩

lemma of_chord (hg : Geometry S a c) (hH : RegularWith H d)
    (hr : 0 ≤ r) (hb : b ≤ S) (hl : Launch H r l h) (C : Chord a r b h k)
    (hk : (if l = 0 then floorSpeed S c/2 else d) ≤ k) :
    Valid S a c H d (make b l h r k) := by
  obtain ⟨hl',hh,_⟩ := launch_floor hl (general_of_regular hH).floor
  have hmk : min (floorSpeed S c/2) d ≤ k := by
    split at hk
    · exact (min_le_left _ _).trans hk
    exact (min_le_right _ _).trans hk
  have hprice : H l = ↑h := by
    rcases hl with ⟨rfl,rfl⟩|⟨_,_,he⟩
    · simp [hH.1.1]
    exact he
  have hle := C.affordable.trans (sub_le_self _ (hg.window.prim_nonneg ⟨hr,C.1.le.trans hb⟩))
  refine ⟨⟨⟨⟨hr.trans C.1.le,hb⟩,hl',hprice.le,hh,hle⟩,⟨hr,C.1.le.trans hb⟩,hmk,
    (chord_estimate hg.2.1 hr hb hh C).1⟩,C.1.le,?_,C.budget,C.2.2.2.2,
    C.endpoint hg.window hr hb hh⟩
  rcases hl with ⟨rfl,rfl⟩|⟨e,_⟩
  · refine .inr ⟨rfl,rfl,?_⟩
    change k^2 = average a r b
    apply mul_right_cancel₀ (sub_ne_zero.mpr C.1.ne')
    rw [C.budget,average_mul,sub_zero]
  exact .inl e

lemma box_compact (hg : Geometry S a c) (hH : RegularWith H d) :
    IsCompact (box S a c H d) :=
  (startSet_compact hg.window (general_of_regular hH) le_rfl).prod
    (isCompact_Icc.prod isCompact_Icc)

lemma closed (hg : Geometry S a c) (hH : RegularWith H d) :
    IsClosed {z | Valid S a c H d z} := by
  apply isClosed_iff_forall_filter.mpr
  intro z F hF hmem ht
  have hz : ∀ᶠ w in F, Valid S a c H d w := le_principal_iff.mp hmem
  have hl : Tendsto (fun w : Flight => w) F (𝓝 z) := tendsto_id.mono_left ht
  have hb := (box_compact hg hH).isClosed.mem_of_tendsto hl (hz.mono fun _ h => h.bounds)
  have hr : Tendsto start F (𝓝 (start z)) := hl.snd_nhds.fst_nhds
  have hs : Tendsto stop F (𝓝 (stop z)) := hl.fst_nhds.fst_nhds
  have hk : Tendsto rate F (𝓝 (rate z)) := hl.snd_nhds.snd_nhds
  have hy : Tendsto length F (𝓝 (length z)) := hl.fst_nhds.snd_nhds.fst_nhds
  have hp : Tendsto price F (𝓝 (price z)) := hl.fst_nhds.snd_nhds.snd_nhds
  have horder := le_of_tendsto_of_tendsto hr hs (hz.mono fun _ h => h.order)
  have hr' := tendsto_nhdsWithin_iff.mpr
    ⟨hr,hz.mono fun _ h => h.begin_mem⟩
  have hs' := tendsto_nhdsWithin_iff.mpr
    ⟨hs,hz.mono fun _ h => h.finish⟩
  have hAr := (primitive_continuous hg.2.1 _ hb.2.1).tendsto.comp hr'
  have hAs := (primitive_continuous hg.2.1 _ hb.1.1).tendsto.comp hs'
  have has := (hg.2.1 _ hb.1.1).tendsto.comp hs'
  refine ⟨hb,horder,?_,tendsto_nhds_unique_of_eventuallyEq
    ((hk.pow 2).mul (hs.sub hr)) ((hAs.sub hAr).sub hp) (hz.mono fun _ h => h.balance),
    ?_,le_of_tendsto_of_tendsto (hk.pow 2) has (hz.mono fun _ h => h.terminal)⟩
  · by_cases he : start z = 0
    · exact .inl he
    have hf : ∀ᶠ w in F, length w = 0 ∧ price w = 0 ∧ rate w ^ 2 = average a (start w) (stop w) := by
      filter_upwards [hz,hr.eventually_ne he] with w h h' using h.launch.resolve_left h'
    have ha := ((average_continuous hg.2.1) (start z,stop z)
      ⟨hb.2.1.1,horder,hb.1.1.2⟩).tendsto.comp (tendsto_nhdsWithin_iff.mpr
        ⟨hr.prodMk_nhds hs,hz.mono fun _ h => ⟨h.begin_mem.1,h.order,h.finish.2⟩⟩)
    exact .inr ⟨tendsto_nhds_unique_of_eventuallyEq hy tendsto_const_nhds (hf.mono fun _ h => h.1),
      tendsto_nhds_unique_of_eventuallyEq hp tendsto_const_nhds (hf.mono fun _ h => h.2.1),
      tendsto_nhds_unique_of_eventuallyEq (hk.pow 2) ha (hf.mono fun _ h => h.2.2)⟩
  intro v hv
  refine le_of_tendsto_of_tendsto ((tendsto_const_nhds.sub hAr).sub hp)
    ((hk.pow 2).mul (tendsto_const_nhds.sub hr)) ?_
  filter_upwards [hz,hr.eventually_lt tendsto_const_nhds hv.1,
    tendsto_const_nhds.eventually_lt hs hv.2] with w h h₁ h₂ using h.below _ ⟨h₁,h₂⟩

lemma compact (hg : Geometry S a c) (hH : RegularWith H d) :
    IsCompact {z | Valid S a c H d z} :=
  (box_compact hg hH).of_isClosed_subset (closed hg hH) (fun _ h => h.bounds)

lemma cost_of_valid (hg : Geometry S a c) (hH : RegularWith H d)
    (h : Valid S a c H d z) (ht : start z < stop z) :
    ∃ b ≤ price z, Launch H (start z) (length z) b ∧
      (b < price z → value a c H z < path a c H (stop z)) := by
  obtain ⟨b,hb,hl⟩ : ∃ b ≤ price z, Launch H (start z) (length z) b := by
    rcases h.bounds.1.2.1.eq_or_lt with e|e
    · exact ⟨0,h.bounds.1.2.2.2.1,.inl ⟨e.symm,rfl⟩⟩
    have he := h.bounds.1.2.2.1
    have heq := cost_real hH.1 e.le (he.trans_lt (EReal.coe_lt_top _))
    rw [heq] at he
    exact ⟨_,EReal.coe_le_coe_iff.mp he,.inr
      ⟨h.launch.resolve_right fun h' => e.ne' h'.1,e,heq⟩⟩
  refine ⟨b,hb,hl,?_⟩
  intro hbp
  have C := h.chord hg hH.2.1 ht
  have hbp' := launch_nonneg hl hH.1
  have hin := h.begin_mem.1
  have hs := h.finish.2
  have hm := hg.window.effective_strict hin ht hs
    (show b ∈ Icc _ _ from ⟨hbp',hb.trans C.affordable⟩) ⟨h.bounds.1.2.2.2.1,C.affordable⟩ hbp
  have he := path_effective hg (general_of_regular hH).floor ⟨hin,ht.le⟩ hs hl
    (hb.trans C.affordable)
  rw [launch_add hl (path_zero _ _ _)] at he
  rw [C.effective_eq hg.window hin hs h.bounds.1.2.2.2.1] at hm
  exact (add_lt_add_right hm _).trans_le he

lemma tight (hg : Geometry S a c) (hH : RegularWith H d)
    (h : Valid S a c H d z) (hs : 0 < stop z) (he : deficit a c H z ≤ 0) :
    speed a z ≤ c (stop z) ∨
      Active a c H (stop z) (start z) (length z) (price z) (rate z) := by
  rcases h.order.eq_or_lt with e|ht
  · have ho := h.launch.resolve_left (hs.trans_eq e.symm).ne'
    have heq := ho.2.2
    rw [e,average_diag] at heq
    have hp := h.pos hg hH.2.1
    left
    apply le_trans _ (hg.2.2.2 _ h.finish).2.1
    rw [speed,arrival,← heq,Real.sqrt_sq hp.le]
    field_simp
    exact le_of_eq (by ring)
  obtain ⟨b,hb,hl,him⟩ := cost_of_valid hg hH h ht
  have he' := sub_nonpos.mp he
  have heq : b = price z := hb.eq_of_not_lt fun h' => (him h').not_ge he'
  subst b
  have C := h.chord hg hH.2.1 ht
  right
  refine ⟨h.begin_mem.1,hl,C,le_antisymm ?_ (path_chord hg
    (general_of_regular hH).floor h.begin_mem.1 h.finish.2 hl C)⟩
  rw [launch_add hl (path_zero _ _ _)]
  exact he'

lemma active_mem (hg : Geometry S a c) (hH : RegularWith H d) (hs : s ≤ S)
    (ac : Active a c H s r l h k) :
    Valid S a c H d (make s l h r k) ∧ deficit a c H (make s l h r k) = 0 := by
  refine ⟨of_chord hg hH ac.1 hs ac.2.1 ac.2.2.1 (ac.exponent_lower hg hH hs),?_⟩
  apply sub_eq_zero.mpr
  have he := ac.2.2.2
  rw [launch_add ac.2.1 (path_zero _ _ _)] at he
  exact he

lemma cont_stop : Continuous stop := continuous_fst.comp continuous_fst
lemma cont_start : Continuous start := continuous_fst.comp continuous_snd
lemma cont_rate : Continuous rate := continuous_snd.comp continuous_snd
lemma cont_length : Continuous length := continuous_fst.comp (continuous_snd.comp continuous_fst)

lemma deficit_cont (hg : Geometry S a c) (hH : RegularWith H d) :
    ContinuousOn (deficit a c H) {z | Valid S a c H d z} := by
  obtain ⟨L,B⟩ := motion_bound hg hH.2.1
  have h := (B.path_lipschitz hg hH).continuousOn
  exact (h.comp cont_stop.continuousOn (fun _ (h : _ ∈ {z | Valid S a c H d z}) => Valid.finish h)).sub
    (((h.comp cont_start.continuousOn (fun _ (h : _ ∈ {z | Valid S a c H d z}) => Valid.begin_mem h)).add cont_length.continuousOn).add
      ((continuous_const.mul cont_rate).mul (cont_stop.sub cont_start)).continuousOn)

lemma speed_cont (hg : Geometry S a c) (hH : RegularWith H d) :
    ContinuousOn (speed a) {z | Valid S a c H d z} :=
  cont_rate.continuousOn.add
    ((hg.2.1.comp cont_stop.continuousOn (fun _ (h : _ ∈ {z | Valid S a c H d z}) => Valid.finish h)).div cont_rate.continuousOn
      (fun _ (h : Valid S a c H d _) => (h.pos hg hH.2.1).ne'))

lemma speed_at_cont (hg : Geometry S a c) (hH : RegularWith H d) (s : ℝ) :
    ContinuousOn (fun z => arrival a s (rate z)) {z | Valid S a c H d z} :=
  cont_rate.continuousOn.add (continuousOn_const.div cont_rate.continuousOn
    (fun _ (h : Valid S a c H d _) => (h.pos hg hH.2.1).ne'))

end Flight

end FrontSelection
