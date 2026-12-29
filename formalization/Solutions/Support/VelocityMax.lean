module

public import Solutions.Support.Flight

/-! # The maximum speed and uniform exclusion of nearly optimal fast arrivals -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {a c : Scalar} {H : Cost} {S s r k l h d ε : ℝ}

lemma compact_exclusion {X : Type*} [TopologicalSpace X] [T2Space X] {K : Set X}
    {f g : X → ℝ} {b : ℝ} (hK : IsCompact K)
    (hf : ContinuousOn f K) (hg : ContinuousOn g K) (h : ∀ x ∈ K, f x ≤ 0 → g x < b) :
    ∃ δ > (0:ℝ), ∀ x ∈ K, f x ≤ δ → g x < b := by
  let J := {x ∈ K | b ≤ g x}
  have hJ : IsCompact J := by
    exact hK.of_isClosed_subset (hK.isClosed.isClosed_le continuousOn_const hg)
      (fun _ hj => hj.1)
  rcases J.eq_empty_or_nonempty with h₁|h₁
  · exact ⟨1,one_pos,fun x hx _ => lt_of_not_ge fun h' =>
      Set.notMem_empty x (h₁ ▸ (show x ∈ J from ⟨hx,h'⟩))⟩
  obtain ⟨z,hz,hm⟩ := hJ.exists_isMinOn h₁ (hf.mono (fun _ hx => hx.1))
  have hz' : 0 < f z := lt_of_not_ge fun h' => (h z hz.1 h').not_ge hz.2
  exact ⟨f z/2,half_pos hz',fun x hx hle => lt_of_not_ge fun h' =>
    (half_lt_self hz').not_ge ((hm (show x ∈ J from ⟨hx,h'⟩)).trans hle)⟩

namespace Flight
variable {z : Flight}

def tightAt (a c : Scalar) (H : Cost) (s : ℝ) (z : Flight) :=
  max |stop z - s| (deficit a c H z)

lemma tightAt_cont (hg : Geometry S a c) (hH : RegularWith H d) (s : ℝ) :
    ContinuousOn (tightAt a c H s) {z | Valid S a c H d z} :=
  (cont_stop.sub continuous_const).abs.continuousOn.sup (deficit_cont hg hH)

lemma tightAt_zero (h : tightAt a c H s z ≤ 0) : stop z = s ∧ deficit a c H z ≤ 0 :=
  ⟨sub_eq_zero.mp (abs_nonpos_iff.mp (le_trans (le_max_left _ _) h)),(le_max_right _ _).trans h⟩

lemma controls (hg : Geometry S a c) (hH : RegularWith H d) (hs : 0 < s)
    (hz : Valid S a c H d z) (he : tightAt a c H s z ≤ 0) :
    speed a z ≤ c s ∨ speed a z ∈ velocities a c H s := by
  obtain ⟨rfl,h⟩ := tightAt_zero he
  rcases tight hg hH hz hs h with h|h
  · exact .inl h
  · exact .inr (mem_insert_of_mem _ ⟨_,⟨_,_,_,h⟩,rfl⟩)

lemma compact_tight (hg : Geometry S a c) (hH : RegularWith H d) (s : ℝ) :
    IsCompact {z | Valid S a c H d z ∧ tightAt a c H s z ≤ 0} := by
  have hc := compact hg hH
  exact hc.of_isClosed_subset (hc.isClosed.isClosed_le
    (tightAt_cont hg hH s) continuousOn_const) (fun _ h => h.1)

end Flight

lemma velocity_max (hg : Geometry S a c) (hH : RegularWith H d) (hs : s ∈ Ioc 0 S) :
    IsGreatest (velocities a c H s) (velocity a c H s) := by
  let J := {z | Flight.Valid S a c H d z ∧ Flight.tightAt a c H s z ≤ 0}
  let K := insert (c s) (Flight.speed a '' J)
  have hc : IsCompact K := ((Flight.compact_tight hg hH s).image_of_continuousOn
    ((Flight.speed_cont hg hH).mono (show J ⊆ _ from fun _ h => h.1))).insert _
  have hsub : velocities a c H s ⊆ K := by
    rintro v (rfl|⟨k,⟨r,l,h,ac⟩,rfl⟩)
    · exact mem_insert _ _
    obtain ⟨hvalid,he⟩ := Flight.active_mem hg hH hs.2 ac
    refine mem_insert_of_mem _ ⟨_,⟨hvalid,?_⟩,rfl⟩
    rw [Flight.tightAt,he]
    simp [Flight.stop,Flight.make]
  obtain ⟨v,hv⟩ := hc.exists_isGreatest ⟨c s,mem_insert _ _⟩
  have hmem : v ∈ velocities a c H s := by
    rcases hv.1 with h|⟨z,hz,e⟩
    · rw [h]; exact mem_insert _ _
    rcases Flight.controls hg hH hs.1 hz.1 hz.2 with h|h
    · have he := le_antisymm (e.symm.trans_le h) (hv.2 (mem_insert _ _))
      rw [he]; exact mem_insert _ _
    exact e ▸ h
  have hm : IsGreatest (velocities a c H s) v := ⟨hmem,fun _ h => hv.2 (hsub h)⟩
  rwa [velocity,hm.csSup_eq]

lemma velocity_wave (hg : Geometry S a c) (hH : RegularWith H d) (hs : s ∈ Ioc 0 S) :
    c s ≤ velocity a c H s := (velocity_max hg hH hs).2 (mem_insert _ _)

lemma active_velocity (hg : Geometry S a c) (hH : RegularWith H d)
    (hs : s ∈ Ioc 0 S) (ac : Active a c H s r l h k) :
    arrival a s k ≤ velocity a c H s :=
  (velocity_max hg hH hs).2 (mem_insert_of_mem _ ⟨k,⟨r,l,h,ac⟩,rfl⟩)

lemma near_velocity (hg : Geometry S a c) (hH : RegularWith H d) (hs : s ∈ Ioc 0 S)
    (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ z, Flight.Valid S a c H d z → |Flight.stop z-s| ≤ δ →
      Flight.deficit a c H z ≤ δ →
      max (Flight.speed a z) (arrival a s (Flight.rate z)) < velocity a c H s + ε := by
  obtain ⟨δ,hd,h⟩ := compact_exclusion (b := velocity a c H s + ε) (Flight.compact hg hH)
    (Flight.tightAt_cont hg hH s) ((Flight.speed_cont hg hH).sup (Flight.speed_at_cont hg hH s))
    (by
      intro z hz ht
      have hle := (Flight.controls hg hH hs.1 hz ht).elim
        (fun h => h.trans (velocity_wave hg hH hs)) (fun h => (velocity_max hg hH hs).2 h)
      have he : arrival a s (Flight.rate z) = Flight.speed a z := by
        rw [Flight.speed,(Flight.tightAt_zero ht).1]
      simp only [he,max_self]
      exact hle.trans_lt (lt_add_of_pos_right _ hε))
  exact ⟨δ,hd,fun z hz hs hd => h z hz (max_le hs hd)⟩

lemma min_rate_pos (hg : Geometry S a c) (hH : RegularWith H d) :
    0 < min (floorSpeed S c/2) d := lt_min (half_pos hg.floor.1) hH.2.1

lemma velocity_upper (hg : Geometry S a c) (hH : RegularWith H d) (hs : s ∈ Ioo 0 S)
    (hε : 0 < ε) : ∀ᶠ v in 𝓝 s, velocity a c H v < velocity a c H s + ε := by
  obtain ⟨δ,hδ,h⟩ := near_velocity hg hH (Ioo_subset_Ioc_self hs) hε
  have hc := (hg.2.2.1 s (Ioo_subset_Icc_self hs)).continuousAt (Icc_mem_nhds hs.1 hs.2)
  have hlt := (velocity_wave hg hH (Ioo_subset_Ioc_self hs)).trans_lt
    (lt_add_of_pos_right _ hε)
  filter_upwards [Ioc_mem_nhds hs.1 hs.2,Metric.ball_mem_nhds s hδ,
    hc.eventually_lt continuousAt_const hlt] with v hv hv' hc'
  rcases (velocity_max hg hH hv).1 with he|⟨k,⟨r,l,hp,ac⟩,he⟩
  · exact he.trans_lt hc'
  obtain ⟨hz,he'⟩ := Flight.active_mem hg hH hv.2 ac
  rw [← he]
  exact (le_max_left _ _).trans_lt (h _ hz (by
    change |v-s| ≤ δ
    rw [← Real.dist_eq]; exact (Metric.mem_ball.mp hv').le
    ) (he'.trans_le hδ.le))

end FrontSelection
