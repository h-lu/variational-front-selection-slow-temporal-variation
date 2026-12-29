module

public import Solutions.Support.SecantUpper

/-! # Compactness and the uniform speed of a rightward extension -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {a c : Scalar} {H : Cost} {S s d ε g : ℝ}

/-- Control a whole neighborhood of a compact fiber. -/
lemma compact_near {X : Type*} [TopologicalSpace X] [T2Space X] {K : Set X}
    {f : X → ℝ} {P : X → Prop} (hK : IsCompact K) (hf : ContinuousOn f K)
    (h : ∀ x ∈ K, f x ≤ 0 → ∀ᶠ y in 𝓝[K] x, P y) :
    ∃ δ > (0:ℝ), ∀ x ∈ K, f x ≤ δ → P x := by
  let J := {x ∈ K | ¬P x}
  have hi : J ⊆ K := fun _ hx => hx.1
  have hi' : closure J ⊆ K := closure_minimal hi hK.isClosed
  have hJ := hK.of_isClosed_subset isClosed_closure hi'
  have hpos (x : X) (hx : x ∈ closure J) : 0 < f x := by
    by_contra! he
    have : NeBot (𝓝[J] x) := mem_closure_iff_nhdsWithin_neBot.mp hx
    obtain ⟨y,hy,hy'⟩ := (eventually_mem_set.mpr (self_mem_nhdsWithin (a := x) (s := J)) |>.and
      ((h x (hi' hx) he).filter_mono (nhdsWithin_mono _ hi))).exists
    exact hy.2 hy'
  obtain ⟨δ,hδ,h'⟩ := compact_exclusion (b := 0) hJ (hf.mono hi')
    (continuousOn_const (c := (0:ℝ))) (fun x hx he => ((hpos x hx).not_ge he).elim)
  exact ⟨δ,hδ,fun x hx he => by
    by_contra hn
    exact (lt_irrefl _) (h' x (subset_closure (show x ∈ J from ⟨hx,hn⟩)) he)⟩

namespace Flight

def nextSquare (a : Scalar) (z : Flight) (v : ℝ) :=
  (primitive a v - primitive a (start z) - price z) / (v-start z)

def gainSpeed (a : Scalar) (z : Flight) (v x : ℝ) :=
  2*rate z + 2*(a x-rate z^2)/(Real.sqrt (nextSquare a z v)+rate z)

def Extendible (a c : Scalar) (s g ε : ℝ) (p : Flight × ℝ × ℝ) : Prop :=
  (c s + g ≤ arrival a s (rate p.1) ∨ c (stop p.1) + g ≤ speed a p.1) →
    0 < nextSquare a p.1 p.2.1 ∧ nextSquare a p.1 p.2.1 < a p.2.2 ∧
      max (arrival a s (rate p.1)) (speed a p.1) - ε < gainSpeed a p.1 p.2.1 p.2.2

def trialSet (S : ℝ) (a c : Scalar) (H : Cost) (d : ℝ) :=
  {z | Valid S a c H d z} ×ˢ Icc 0 S ×ˢ Icc 0 S

lemma fast_separated (hg : Geometry S a c) (hH : RegularWith H d)
    {z : Flight} (hz : Valid S a c H d z) (hs : 0 < stop z)
    (hfast : c (stop z) < speed a z) :
    start z < stop z ∧ rate z ^ 2 < a (stop z) := by
  have hk := hz.pos hg hH.2.1
  have h₁ : rate z ^ 2 < a (stop z) := by
    refine hz.terminal.lt_of_ne ?_
    intro he
    have he' : speed a z = 2 * Real.sqrt (a (stop z)) := by
      rw [speed,arrival,← he,Real.sqrt_sq hk.le]
      field_simp
      ring
    exact hfast.not_ge (he'.trans_le (hg.2.2.2 _ hz.finish).2.1)
  refine ⟨hz.order.lt_of_ne ?_,h₁⟩
  intro e
  have h := (hz.launch.resolve_left (hs.trans_eq e.symm).ne').2.2
  rw [e,average_diag] at h
  exact h₁.ne h

lemma test_near (hg : Geometry S a c) (hH : RegularWith H d) (hg' : 0 < g) (hε : 0 < ε)
    (hs : 0 < s) {z : Flight} (hz : Valid S a c H d z) (he : stop z = s) :
    ∀ᶠ p in 𝓝[trialSet S a c H d] (z,s,s), Extendible a c s g ε p := by
  subst s
  let K := trialSet S a c H d
  let F := 𝓝[K] (z,stop z,stop z)
  have ht : Tendsto (fun p : Flight × ℝ × ℝ => p) F (𝓝 (z,stop z,stop z)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hK : ∀ᶠ p in F, p ∈ K := self_mem_nhdsWithin
  have h1 := tendsto_nhdsWithin_iff.mpr
    ⟨ht.fst_nhds,hK.mono (fun _ h => h.1)⟩
  have hc := (hg.2.2.1 _ hz.finish).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨cont_stop.continuousAt.tendsto.comp ht.fst_nhds,
      hK.mono (fun _ h => Valid.finish h.1)⟩)
  have hk := cont_rate.continuousAt.tendsto.comp ht.fst_nhds
  have hsp := (speed_cont hg hH z hz).tendsto.comp h1
  have hsp' := (speed_at_cont hg hH (stop z) z hz).tendsto.comp h1
  rcases lt_or_ge (speed a z) (c (stop z)+g) with hslow|hfast
  · have h₂ := hsp'.eventually_lt tendsto_const_nhds hslow
    have h₃ := hsp.eventually_lt (hc.add_const g) hslow
    filter_upwards [h₂,h₃] with p hp hp'
    exact fun h => False.elim (h.elim hp.not_ge hp'.not_ge)
  obtain ⟨hpos,hstrict⟩ := fast_separated hg hH hz hs
    ((lt_add_of_pos_right _ hg').trans_le hfast)
  have hrate := hz.pos hg hH.2.1
  have heq : nextSquare a z (stop z) = rate z ^ 2 := by
    rw [nextSquare,← hz.balance,mul_div_cancel_right₀ _ (sub_ne_zero.mpr hpos.ne')]
  have hr := cont_start.continuousAt.tendsto.comp ht.fst_nhds
  have hAr := (primitive_continuous hg.2.1 _ hz.begin_mem).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hr,hK.mono fun _ h => Valid.begin_mem h.1⟩)
  have hAv := (primitive_continuous hg.2.1 _ hz.finish).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨ht.snd_nhds.fst_nhds,hK.mono fun _ h => h.2.1⟩)
  have hax := (hg.2.1 _ hz.finish).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨ht.snd_nhds.snd_nhds,hK.mono fun _ h => h.2.2⟩)
  have htq : Tendsto (fun p => nextSquare a p.1 p.2.1) F (𝓝 (rate z^2)) := by
    rw [← heq]
    exact ((hAv.sub hAr).sub ht.fst_nhds.fst_nhds.snd_nhds.snd_nhds).div
      (ht.snd_nhds.fst_nhds.sub hr) (sub_ne_zero.mpr hpos.ne')
  have hlim : Tendsto (fun p => gainSpeed a p.1 p.2.1 p.2.2) F (𝓝 (speed a z)) := by
    have he' : 2*rate z + 2*(a (stop z)-rate z^2)/(Real.sqrt (rate z^2)+rate z) = speed a z := by
      rw [Real.sqrt_sq hrate.le,speed,arrival]
      field_simp
      ring
    rw [← he']
    exact (hk.const_mul 2).add (((hax.sub (hk.pow 2)).const_mul 2).div (htq.sqrt.add hk)
      (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hrate).ne')
  have hgap : max (arrival a (stop z) (rate z)) (speed a z) - ε < speed a z := by
    rw [speed,max_self]
    exact sub_lt_self _ hε
  filter_upwards [tendsto_const_nhds.eventually_lt htq (sq_pos_of_pos hrate),
    htq.eventually_lt hax hstrict,((hsp'.max hsp).sub_const ε).eventually_lt hlim hgap]
    with p h₀ h₁ h₂ using fun _ => ⟨h₀,h₁,h₂⟩

lemma test_uniform (hg : Geometry S a c) (hH : RegularWith H d) (hg' : 0 < g)
    (hε : 0 < ε) (hs : 0 < s) :
    ∃ δ > (0:ℝ), ∀ z, Valid S a c H d z → |stop z - s| < δ →
      ∀ v ∈ Icc (stop z) S, |v-s| < δ → ∀ x ∈ Icc (stop z) v, Extendible a c s g ε (z,v,x) := by
  let K := trialSet S a c H d
  have hK : IsCompact K := (compact hg hH).prod (isCompact_Icc.prod isCompact_Icc)
  let f := fun p : Flight × ℝ × ℝ =>
    max |stop p.1 - s| (max |p.2.1-s| |p.2.2-s|)
  have hc : Continuous f :=
    ((cont_stop.comp continuous_fst).sub continuous_const).abs.max
      ((((continuous_fst.comp continuous_snd).sub continuous_const).abs).max
        (((continuous_snd.comp continuous_snd).sub continuous_const).abs))
  have h : ∀ p ∈ K, f p ≤ 0 → ∀ᶠ y in 𝓝[K] p, Extendible a c s g ε y := by
    rintro ⟨z,v,x⟩ hp h
    change max |stop z - s| (max |v-s| |x-s|) ≤ 0 at h
    simp only [max_le_iff,abs_nonpos_iff,sub_eq_zero] at h
    obtain ⟨he,rfl,rfl⟩ := h
    exact test_near hg hH hg' hε hs hp.1 he
  obtain ⟨δ,hδ,h₁⟩ := compact_near hK hc.continuousOn h
  refine ⟨δ,hδ,?_⟩
  intro z hz hz' v hv hv' x hx
  exact h₁ (z,v,x) ⟨hz,⟨hz.finish.1.trans hv.1,hv.2⟩,
    hz.finish.1.trans hx.1,hx.2.trans hv.2⟩
    (max_le hz'.le (max_le hv'.le (close_middle hz' hv' hx).le))

lemma extend_chord {z : Flight} {v : ℝ} (A : GrowthWindow S a)
    (hz : Valid S a c H d z) (hk : 0 < rate z) (hb : start z < stop z)
    (hv : v ∈ Ioc (stop z) S)
    (hfast : c s + g ≤ arrival a s (rate z) ∨ c (stop z) + g ≤ speed a z)
    (h : ∀ x ∈ Icc (stop z) v, Extendible a c s g ε (z,v,x)) :
    let k := Real.sqrt (nextSquare a z v)
    Chord a (start z) v (price z) k ∧
      2*rate z*(stop z - start z) +
        (max (arrival a s (rate z)) (speed a z) - ε)*(v-stop z) ≤ 2*k*(v-start z) := by
  intro k
  let m := nextSquare a z v
  have ht := hb.trans hv.1
  have hm : 0 < m := (h _ (right_mem_Icc.mpr hv.1.le) hfast).1
  have hkm : k^2 = m := Real.sq_sqrt hm.le
  have hmb : m*(v-start z) = primitive a v - primitive a (start z) - price z :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr ht.ne')
  have hsu (x : ℝ) (hx : x ∈ Icc (stop z) v) : m*(v-x) ≤ primitive a v - primitive a x := by
    rcases hx.2.eq_or_lt with e|e
    · simp [e]
    obtain ⟨u,hu,he⟩ := average_witness A.cont (hz.finish.1.trans hx.1) e hv.2
    rw [← average_mul,← he]
    exact mul_le_mul_of_nonneg_right
      (h _ ⟨hx.1.trans hu.1.le,hu.2.le⟩ hfast).2.1.le (sub_pos.mpr e).le
  have hmk : rate z^2 ≤ m := by
    apply le_of_mul_le_mul_right _ (sub_pos.mpr hb)
    linarith only [hz.balance,hmb,hsu _ (left_mem_Icc.mpr hv.1.le)]
  constructor
  · refine ⟨ht,Real.sqrt_nonneg _,(mul_nonneg hm.le (sub_pos.mpr ht).le).trans_eq hmb,
      by rwa [hkm],?_⟩
    intro t ht'
    rw [hkm]
    rcases lt_or_ge t (stop z) with ht''|ht''
    · exact (hz.below t ⟨ht'.1,ht''⟩).trans
        (mul_le_mul_of_nonneg_right hmk (sub_pos.mpr ht'.1).le)
    linarith only [hsu t ⟨ht'',ht'.2.le⟩,hmb]
  obtain ⟨x,hx,he⟩ := average_witness A.cont hz.finish.1 hv.1 hv.2
  have hlow := (h x (Ioo_subset_Icc_self hx) hfast).2.2
  apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hlow.le (sub_pos.mpr hv.1).le))
  change 2*rate z*(stop z - start z) +
    (2*rate z + 2*(a x - rate z^2)/(k+rate z))*(v-stop z) ≤ 2*k*(v-start z)
  have hsum : 0 < k + rate z := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hk
  have hdiff : (a x-rate z^2)*(v-stop z) = (k^2-rate z^2)*(v-start z) := by
    rw [he,hkm]
    linarith only [hmb,hz.balance,average_mul a (stop z) v]
  rw [add_mul,div_mul_eq_mul_div,mul_assoc 2 (a x - _),hdiff,sq_sub_sq]
  field_simp
  exact le_of_eq (by ring)

end Flight

lemma local_extend (hg : Geometry S a c) (hH : RegularWith H d) (hs : 0 < s)
    (hg' : 0 < g) (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ b ∈ Ioc 0 S, |b-s| < δ → ∀ v ∈ Ioc b S, |v-s| < δ →
      ∀ r ≥ (0:ℝ), ∀ l h k, Launch H r l h → Chord a r b h k →
        (if l = 0 then floorSpeed S c/2 else d) ≤ k →
        (c s + g ≤ arrival a s k ∨ c b + g ≤ arrival a b k) →
        path a c H r + l + 2*k*(b-r) + (max (arrival a s k) (arrival a b k) - ε)*(v-b) ≤
          path a c H v := by
  obtain ⟨δ,hδ,ht⟩ := Flight.test_uniform hg hH hg' hε hs
  refine ⟨δ,hδ,?_⟩
  intro b hb hb' v hv hv' r hr l h k hl C hk hf
  have hz := Flight.of_chord hg hH hr hb.2 hl C hk
  obtain ⟨C',hle⟩ := Flight.extend_chord hg.window hz (hz.pos hg hH.2.1) C.1 hv hf
    (ht _ hz hb' v (Ioc_subset_Icc_self hv) hv')
  have h := path_chord hg (general_of_regular hH).floor hr hv.2 hl C'
  rw [launch_add hl (path_zero _ _ _)] at h
  rw [add_assoc (path a c H r + l)]
  exact (add_le_add le_rfl hle).trans h

lemma velocity_extend (hg : Geometry S a c) (hH : RegularWith H d) (hs : 0 < s)
    (hg' : 0 < g) (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ u ∈ Ioo 0 S, ∀ v ∈ Ioc u S, |u-s| < δ → v-u < δ →
      c u + g ≤ velocity a c H u →
      (velocity a c H u - ε)*(v-u) ≤ path a c H v - path a c H u := by
  obtain ⟨δ,hδ,hext⟩ := local_extend hg hH hs hg' hε
  refine ⟨δ/2,half_pos hδ,?_⟩
  intro u hu v hv hu' hv' h
  have hu₁ := Ioo_subset_Ioc_self hu
  rcases (velocity_max hg hH hu₁).1 with e|⟨k,⟨r,l,hp,ac⟩,e⟩
  · exact False.elim ((lt_add_of_pos_right _ hg').not_ge (h.trans_eq e))
  have hv₁ : |v-s| < δ := by
    have h' := abs_lt.mp hu'
    exact abs_lt.mpr ⟨by linarith [hv.1],by linarith⟩
  have he := hext u hu₁ (hu'.trans (half_lt_self hδ)) v hv hv₁ r ac.1 l hp k ac.2.1 ac.2.2.1
    (ac.exponent_lower hg hH hu.2.le) (.inr (h.trans_eq e.symm))
  have ha := ac.2.2.2
  rw [launch_add ac.2.1 (path_zero _ _ _)] at ha
  rw [← ha] at he
  exact (mul_le_mul_of_nonneg_right (sub_le_sub
    (e.symm.trans_le (le_max_right _ _)) le_rfl) (sub_pos.mpr hv.1).le).trans
    (le_sub_iff_add_le'.mpr he)

end FrontSelection
