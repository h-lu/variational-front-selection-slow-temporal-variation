module

public import Solutions.Support.EdgeShort
public import Solutions.Support.DualLower

/-! # Limits of minimizing lines of positive duration -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {S s r l h ξ k L R : ℝ} {g : Medium} {v : Traces} {u : Fields} {T : ℕ → ℝ}
variable {ι : Type*} {f : Filter ι} {b y p w d : ι → ℝ}
local notation "X" => upperPath g v
local notation "A" => growth g
local notation "H₀" => subCost v T
local notation "I" => exteriorRate A X H₀
local notation "K" => halfSlopes A X H₀

namespace ExteriorWindow

variable (E : ExteriorWindow S g v u T L R)

lemma launch_limit [f.NeBot] (hr : r ∈ Icc 0 S)
    (hp : Tendsto p f (𝓝 r)) (hw : Tendsto w f (𝓝 l)) (hd : Tendsto d f (𝓝 h))
    (he : ∀ᶠ i in f, E.candidate (b i) (y i) (p i) (w i) (d i)) :
    X r ≤ l ∧ (r = 0 ∨ l = X r) ∧ lowerCost v (l-X r) ≤ ↑h := by
  have hp' := upper_limit E.hc hp (he.mono fun _ e => (candidate.bounds E e).1) hr
  have h₁ : X r ≤ l := le_of_tendsto_of_tendsto hp' hw
    (he.mono fun _ hi => (hi.2.1.1.shift (path_zero _ _ _)).1)
  refine ⟨h₁,?_,?_⟩
  · by_cases h : r = 0
    · exact .inl h
    right
    apply tendsto_nhds_unique hw
    exact hp'.congr' (by
      filter_upwards [he,hp.eventually_ne h] with i hi hi'
      exact (hi.2.1.1.2.2.resolve_right (fun h => hi' h.1)).1.symm)
  have h₂ : Tendsto (fun i => w i - X (p i)) f (𝓝[Ici 0] (l-X r)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hw.sub hp',he.mono fun _ hi => sub_nonneg.mpr
      (hi.2.1.1.shift (path_zero _ _ _)).1⟩
  by_contra! hh
  obtain ⟨z,hz,hz'⟩ := exists_between hh
  have h₃ := lowerSemicontinuousWithinAt_iff.mp
    (E.hc.lower.general.2.2.1 _ (sub_nonneg.mpr h₁)) _ hz'
  obtain ⟨i,hi,hj,hk⟩ := (he.and ((h₂.eventually h₃).and
    ((EReal.tendsto_coe.mpr hd).eventually (gt_mem_nhds hz)))).exists
  have h₄ : lowerCost v (w i-X (p i)) ≤ ↑(d i) := by
    obtain ⟨d',he',hL⟩ := E.paid_below hi.2.1.1
    apply le_trans _ (EReal.coe_le_coe_iff.mpr he')
    rcases hL with ⟨hw,hd⟩|⟨_,_,hh⟩
    · rw [hw,hd,E.hc.lower.general.1.1,EReal.coe_zero]
    exact hh.le
  exact hk.not_ge (hj.le.trans h₄)

lemma long_limit [f.NeBot] (hs : s ∈ Ioo 0 S) (hD : DifferentiableAt ℝ X s)
    (hrs : r < s) (hb : Tendsto b f (𝓝 s)) (hy : Tendsto y f (𝓝 (X s)))
    (hp : Tendsto p f (𝓝 r)) (hw : Tendsto w f (𝓝 l)) (hd : Tendsto d f (𝓝 h))
    (he : ∀ᶠ i in f, E.candidate (b i) (y i) (p i) (w i) (d i) ∧
      action A (b i) (y i) (p i) (w i) (d i) = I (b i) (y i)) :
    Tendsto (fun i => lineRate (b i) (y i) (p i) (w i)) f (𝓝 (nuMinus A s (deriv X s))) := by
  have hm := he.mono fun _ hi => Ioc_subset_Icc_self (E.window hi.1.1.1)
  have hn := he.mono fun _ hi => (candidate.bounds E hi.1).1
  have hr := isClosed_Icc.mem_of_tendsto hp hn
  have hs' := Ioo_subset_Icc_self hs
  have hx := upper_limit E.hc hb hm hs'
  have ha := action_limit E.hc hb hy hp hw hd hm hn hs' hr hrs
  have h₁ := (hy.sub hx).const_mul E.C
  rw [sub_self,mul_zero] at h₁
  have ha' : action A s (X s) r l h = 0 := by
    refine le_antisymm (le_of_tendsto_of_tendsto ha h₁ ?_) (ge_of_tendsto ha ?_)
    · exact he.mono fun _ hi => hi.2.trans_le (E.cost_upper hi.1.1)
    exact he.mono fun _ hi => (E.cost_pos hi.1.1).le.trans_eq hi.2.symm
  obtain ⟨hl,hl',hh⟩ := E.launch_limit hr hp hw hd (he.mono fun _ hi => hi.1)
  let k := lineRate s (X s) r l
  have hk : Tendsto (fun i => lineRate (b i) (y i) (p i) (w i)) f (𝓝 k) :=
    (hy.sub hw).div ((hb.sub hp).const_mul 2) (by have := sub_pos.mpr hrs; positivity)
  have h₂ : 0 ≤ k := ge_of_tendsto hk (he.mono fun _ hi => hi.1.2.1.nonneg)
  have h₃ : ∀ z ∈ Icc r s, X z ≤ l + 2*k*(z-r) := by
    intro z hz
    rcases hz.1.eq_or_lt with h|h
    · simpa [← h] using hl
    rcases hz.2.eq_or_lt with h'|h'
    · rw [h',show 2*k*(s-r) = X s-l from lineRate_eq hrs _ _,add_sub_cancel]
    refine ge_of_tendsto (hw.add ((hk.const_mul 2).mul (hp.const_sub z))) ?_
    filter_upwards [he,hp.eventually (gt_mem_nhds h),hb.eventually (lt_mem_nhds h')]
      with i hi hi' hi'' using hi.1.2.1.prefix ⟨hi'.le,hi''.le⟩
  have ac := E.hc.active_of_free_line hs.2.le hr.1 hrs hl hl' hh ha' h₃ h₂
  exact (ac.small_root E.hc.1.geometry E.hc.lower hs hD) ▸ hk

lemma near_slopes [f.IsCountablyGenerated] (hs : s ∈ Ioo 0 S) (hD : DifferentiableAt ℝ X s)
    (hb : Tendsto b f (𝓝 s)) (hy : Tendsto y f (𝓝[>] 0))
    (he : ∀ᶠ i in f, E.inside (b i) (X (b i)+y i))
    {U : Set ℝ} (hu : U ∈ 𝓝 (nuMinus A s (deriv X s)))
    (hU : leastSpeed g s < deriv X s ∨ ∃ a < deriv X s/2, Ioi a ⊆ U) :
    ∀ᶠ i in f, K (b i) (X (b i)+y i) ⊆ U := by
  by_contra! hn
  obtain ⟨j,hj,h₁⟩ := exists_seq_forall_of_frequently (hn.and_eventually he)
  let z := fun n => X (b (j n)) + y (j n)
  choose k hk hk' using fun i => not_subset.mp (h₁ i).1
  choose p w d h₂ h₃ h₄ using fun i => (show ∃ p w d, Visible X H₀ (b (j i)) (z i) p w d ∧
    action A (b (j i)) (z i) p w d = I (b (j i)) (z i) ∧
    k i = lineRate (b (j i)) (z i) p w from hk i)
  have h₅ (i) : E.candidate (b (j i)) (z i) (p i) (w i) (d i) :=
    ⟨(h₁ i).2,h₂ i,(h₃ i).trans_le (E.cost_small (h₁ i).2).le⟩
  have hi (i) : (p i,w i,d i) ∈ Icc 0 S ×ˢ Icc 0 (X S) ×ˢ Icc 0 E.limitBound := by
    obtain ⟨ha,hb,hc,_⟩ := candidate.bounds E (h₅ i)
    exact ⟨ha,hb,hc⟩
  obtain ⟨⟨r,l,h⟩,_,φ,hφ,hp⟩ := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).tendsto_subseq
    (x := fun i => (p i,w i,d i)) hi
  have hb' := hb.comp (hj.comp hφ.tendsto_atTop)
  have hy' := hy.comp (hj.comp hφ.tendsto_atTop)
  have hz : Tendsto (z ∘ φ) atTop (𝓝 (X s)) := by
    simpa only [add_zero] using! ((hD.continuousAt.tendsto.comp hb').add
      (hy'.mono_right nhdsWithin_le_nhds))
  have hp' : Tendsto (p ∘ φ) atTop (𝓝 r) := hp.fst_nhds
  have hr : r ≤ s := le_of_tendsto_of_tendsto hp' hb'
    (Eventually.of_forall fun _ => (h₂ _).1.2.1.le)
  rcases hr.eq_or_lt with h|h
  · subst r
    have hb₁ : ∀ᶠ i in atTop, p (φ i) < b (j (φ i)) :=
      Eventually.of_forall fun i => (h₂ _).1.2.1
    have ha : ∀ᶠ i in atTop, w (φ i) = X (p (φ i)) ∧ d (φ i) = 0 := by
      filter_upwards [hp'.eventually_ne hs.1.ne'] with i hi
      exact (h₂ (φ i)).1.2.2.resolve_right (fun h => hi h.1)
    rcases hU with hf|⟨a,ha',ha''⟩
    · refine E.exclude_short hs hD hf hb' hp' hy' ?_
      filter_upwards [ha,hb₁] with i hi hi'
      exact ⟨(h₁ _).2,hi',by simpa only [hi.1,hi.2] using! h₃ (φ i)⟩
    have hlim := E.hc.secant_limit hs hD hb' hp' hb₁
    obtain ⟨i,hi,hj',h₆⟩ := (ha.and (hb₁.and
      (hlim.eventually (lt_mem_nhds (show 2*a < deriv X s by linarith))))).exists
    apply hk' (φ i)
    rw [h₄,hi.1]
    apply ha''
    have h₇ := (h₁ (φ i)).2.2.1
    change 0 < z (φ i)-X (b (j (φ i))) at h₇
    change 2*a < (X (b (j (φ i)))-X (p (φ i)))/(b (j (φ i))-p (φ i)) at h₆
    change a < _/(2*_)
    apply (lt_div_iff₀ (mul_pos zero_lt_two (sub_pos.mpr hj'))).mpr
    linarith only [(lt_div_iff₀ (sub_pos.mpr hj')).mp h₆,h₇]
  have h₆ := E.long_limit hs hD h hb' hz hp' hp.snd_nhds.fst_nhds hp.snd_nhds.snd_nhds
    (Eventually.of_forall fun i => ⟨h₅ (φ i),h₃ (φ i)⟩)
  obtain ⟨i,hi⟩ := (h₆.eventually (eventually_mem_set.mpr hu)).exists
  exact hk' (φ i) (by rw [h₄]; exact hi)

end ExteriorWindow

end FrontSelection
