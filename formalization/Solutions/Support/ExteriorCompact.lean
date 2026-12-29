module

public import Solutions.Support.ExteriorWindow

/-! # Compactness of visible lines of bounded action -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {S s r l h ξ L R : ℝ} {g : Medium} {v : Traces} {u : Fields} {T : ℕ → ℝ}
variable {ι : Type*} {f : Filter ι} {b y p w d : ι → ℝ}

local notation "X" => upperPath g v
local notation "A" => growth g
local notation "H₀" => subCost v T

namespace ExteriorWindow

variable (E : ExteriorWindow S g v u T L R)

def candidate (s ξ r l h : ℝ) :=
  E.inside s ξ ∧ Visible X H₀ s ξ r l h ∧ action A s ξ r l h ≤ 2*E.C*E.z

def limitBound := primitive A S + 2*E.C*E.z

lemma candidate.start (e : E.candidate s ξ r l h) : l ≤ X s := by
  have hs := E.window e.1.1
  rcases e.2.1.1.2.2 with ⟨he,_⟩|⟨hr,hl,he⟩
  · exact he.trans_le (E.hc.strict ⟨e.2.1.1.1,e.2.1.1.2.1.le.trans hs.2⟩
      (Ioc_subset_Icc_self hs) e.2.1.1.2.1).le
  by_contra! hn
  have hh := (E.gap _ e.1.1 l (by linarith [E.margin])).trans_eq he
  have h₁ := e.2.2
  rw [action,hr,primitive_zero] at h₁
  have h₂ : 0 ≤ (ξ-l)^2/(4*(s-0)) := by have := hs.1; positivity
  linarith only [EReal.coe_le_coe_iff.mp hh,h₁,h₂,mul_pos E.pos E.width]

lemma candidate.bounds (e : E.candidate s ξ r l h) :
    r ∈ Icc 0 S ∧ l ∈ Icc 0 (X S) ∧ h ∈ Icc 0 E.limitBound ∧
      (ξ-l)^2 ≤ 4*(s-r)*E.limitBound := by
  have hs := E.window e.1.1
  have hr : r ∈ Icc 0 S := ⟨e.2.1.1.1,e.2.1.1.2.1.le.trans hs.2⟩
  have hm := E.hc.strict.monotoneOn
  have hl := (e.2.1.1.shift (show X 0 = 0 from path_zero _ _ _)).1
  have hl' := hm (left_mem_Icc.mpr E.hc.1.1.le) hr hr.1
  have hz : X 0 = 0 := path_zero _ _ _
  have hh := e.2.1.1.nonneg E.price.1
  have hp : 0 < 4*(s-r) := mul_pos (by norm_num) (sub_pos.mpr e.2.1.1.2.1)
  have ha := E.hc.1.geometry.window.mono (Ioc_subset_Icc_self hs)
    (right_mem_Icc.mpr E.hc.1.1.le) hs.2
  have hb := E.hc.1.geometry.window.mono (left_mem_Icc.mpr E.hc.1.1.le) hr hr.1
  rw [primitive_zero] at hb
  have h₁ := e.2.2
  unfold action at h₁
  have h₂ : 0 ≤ (ξ-l)^2/(4*(s-r)) := div_nonneg (sq_nonneg _) hp.le
  refine ⟨hr,⟨hz.symm.trans_le (hl'.trans hl),candidate.start E e |>.trans
    (hm (Ioc_subset_Icc_self hs) (right_mem_Icc.mpr E.hc.1.1.le) hs.2)⟩,
    ⟨hh,?_⟩,(div_le_iff₀' hp).mp ?_⟩ <;> unfold limitBound <;> linarith only [ha,hb,hh,h₁,h₂]

lemma upper_limit (hc : CommonPath S g v u) (hb : Tendsto b f (𝓝 s))
    (hm : ∀ᶠ i in f, b i ∈ Icc 0 S) (hs : s ∈ Icc 0 S) :
    Tendsto (fun i => X (b i)) f (𝓝 (X s)) :=
  (hc.cont _ hs).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hb,hm⟩)

lemma action_limit (hc : CommonPath S g v u) (hb : Tendsto b f (𝓝 s))
    (hy : Tendsto y f (𝓝 ξ)) (hp : Tendsto p f (𝓝 r)) (hw : Tendsto w f (𝓝 l))
    (hd : Tendsto d f (𝓝 h))
    (hm : ∀ᶠ i in f, b i ∈ Icc 0 S) (hn : ∀ᶠ i in f, p i ∈ Icc 0 S)
    (hs : s ∈ Icc 0 S) (hr : r ∈ Icc 0 S) (hrs : r < s) :
    Tendsto (fun i => action A (b i) (y i) (p i) (w i) (d i)) f (𝓝 (action A s ξ r l h)) := by
  have ha := primitive_continuous hc.1.geometry.2.1
  exact ((hd.add (((hy.sub hw).pow 2).div ((hb.sub hp).const_mul 4)
    (by have := sub_pos.mpr hrs; positivity))).sub
      ((ha s hs).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hb,hm⟩))).add
    ((ha r hr).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hp,hn⟩))

lemma candidate_limit [f.NeBot] (hs : E.inside s ξ) (hb : Tendsto b f (𝓝 s))
    (hy : Tendsto y f (𝓝 ξ)) (hp : Tendsto p f (𝓝 r)) (hw : Tendsto w f (𝓝 l))
    (hd : Tendsto d f (𝓝 h))
    (he : ∀ᶠ i in f, E.candidate (b i) (y i) (p i) (w i) (d i)) :
    (∃ h' ≤ h, Visible X H₀ s ξ r l h') ∧
    Tendsto (fun i => action A (b i) (y i) (p i) (w i) (d i)) f (𝓝 (action A s ξ r l h)) ∧
    Tendsto (fun i => lineRate (b i) (y i) (p i) (w i)) f (𝓝 (lineRate s ξ r l)) := by
  have hs₀ := Ioc_subset_Icc_self (E.window hs.1)
  have hm := he.mono fun _ e => Ioc_subset_Icc_self (E.window e.1.1)
  have hn := he.mono fun _ e => (candidate.bounds E e).1
  have hr := isClosed_Icc.mem_of_tendsto hp hn
  have hl := isClosed_Icc.mem_of_tendsto hw (he.mono fun _ e => (candidate.bounds E e).2.1)
  have hh := isClosed_Icc.mem_of_tendsto hd (he.mono fun _ e => (candidate.bounds E e).2.2.1)
  have h₁ := le_of_tendsto_of_tendsto hw (upper_limit E.hc hb hm hs₀)
    (he.mono fun _ e => candidate.start E e)
  have h₂ := le_of_tendsto_of_tendsto ((hy.sub hw).pow 2)
    (((hb.sub hp).const_mul 4).mul_const E.limitBound)
    (he.mono fun _ e => (candidate.bounds E e).2.2.2)
  have h₃ := le_of_tendsto_of_tendsto hp hb (he.mono fun _ e => e.2.1.1.2.1.le)
  have hx := h₁.trans_lt (E.top hs)
  have hrs := h₃.lt_of_ne (by rintro rfl; nlinarith only [h₂,sq_pos_of_pos (sub_pos.mpr hx)])
  have h₄ : Tendsto (fun i => lineRate (b i) (y i) (p i) (w i)) f (𝓝 (lineRate s ξ r l)) :=
    (hy.sub hw).div ((hb.sub hp).const_mul 2) (by have := sub_pos.mpr hrs; positivity)
  refine ⟨?_,action_limit E.hc hb hy hp hw hd hm hn hs₀ hr hrs,h₄⟩
  have h₅ := upper_limit E.hc hp hn hr
  have h₆ : X r ≤ l := le_of_tendsto_of_tendsto h₅ hw
    (he.mono fun _ e => (e.2.1.1.shift (path_zero _ _ _)).1)
  have h₇ : ∃ h' ≤ h, Emission X H₀ s r l h' := by
    by_cases e : l = X r
    · exact ⟨0,hh.1,hr.1,hrs,.inl ⟨e,rfl⟩⟩
    have hj : ∀ᶠ i in f, p i = 0 ∧ H₀ (w i) = ↑(d i) := by
      filter_upwards [he,h₅.eventually_lt hw (h₆.lt_of_ne (Ne.symm e))] with i ei hi
      obtain ⟨hi',_,hi''⟩ := ei.2.1.1.2.2.resolve_left (fun h => hi.ne h.1.symm)
      exact ⟨hi',hi''⟩
    have hr' : r = 0 := tendsto_nhds_unique hp
      (tendsto_const_nhds.congr' (hj.mono fun _ h => h.1.symm))
    have hk : H₀ l ≤ ↑h := by
      by_contra! hlt
      obtain ⟨z,hz,hz'⟩ := exists_between hlt
      have ht := lowerSemicontinuousWithinAt_iff.mp (E.price.2.2.1 _ hl.1) z hz'
      have hw' : Tendsto w f (𝓝[Ici 0] l) := tendsto_nhdsWithin_iff.mpr
        ⟨hw,he.mono fun _ e => (candidate.bounds E e).2.1.1⟩
      obtain ⟨i,hi,hj',hi'⟩ := (hj.and ((hw'.eventually ht).and
        ((EReal.tendsto_coe.mpr hd).eventually (gt_mem_nhds hz)))).exists
      exact hi'.not_ge (hj'.le.trans_eq hi.2)
    have hl' : 0 < l := hl.1.lt_of_ne (by
      intro h
      exact e (by rw [hr',show X 0 = 0 from path_zero _ _ _,h]))
    have hf := cost_real E.price.1 hl.1 (hk.trans_lt (EReal.coe_lt_top _))
    exact ⟨_,EReal.coe_le_coe_iff.mp (hf.symm.trans_le hk),hr.1,hrs,.inr ⟨hr',hl',hf⟩⟩
  obtain ⟨h',hh',hj⟩ := h₇
  refine ⟨h',hh',visible_iff.mpr ⟨hj,hx.le,fun z hz => ?_⟩⟩
  rcases hz.1.eq_or_lt with rfl|hz₁
  · simpa using h₆
  rcases hz.2.eq_or_lt with rfl|hz₂
  · rw [lineRate_eq hrs,add_sub_cancel]
    exact (E.top hs).le
  refine ge_of_tendsto (hw.add ((h₄.const_mul 2).mul (hp.const_sub z))) ?_
  filter_upwards [he,hp.eventually (gt_mem_nhds hz₁),hb.eventually (lt_mem_nhds hz₂)]
    with i ei hi hi' using ei.2.1.prefix ⟨hi.le,hi'.le⟩

lemma extract (hs : E.inside s ξ) {b y p w d : ℕ → ℝ}
    (hb : Tendsto b atTop (𝓝 s)) (hy : Tendsto y atTop (𝓝 ξ))
    (he : ∀ᶠ i in atTop, E.candidate (b i) (y i) (p i) (w i) (d i)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ r l h V, Visible X H₀ s ξ r l h ∧ action A s ξ r l h ≤ V ∧
      Tendsto (fun i => action A (b (φ i)) (y (φ i)) (p (φ i)) (w (φ i)) (d (φ i))) atTop (𝓝 V) ∧
      Tendsto (fun i => lineRate (b (φ i)) (y (φ i)) (p (φ i)) (w (φ i))) atTop
        (𝓝 (lineRate s ξ r l)) ∧ Tendsto (p ∘ φ) atTop (𝓝 r) ∧ Tendsto (w ∘ φ) atTop (𝓝 l) := by
  have hi : ∀ᶠ i in atTop, (p i,w i,d i) ∈ Icc 0 S ×ˢ Icc 0 (X S) ×ˢ Icc 0 E.limitBound := by
    filter_upwards [he] with i ei
    obtain ⟨h₁,h₂,h₃,_⟩ := candidate.bounds E ei
    exact ⟨h₁,h₂,h₃⟩
  obtain ⟨⟨r,l,h⟩,_,φ,hφ,hp⟩ := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).tendsto_subseq'
    (x := fun i => (p i,w i,d i)) hi.frequently
  have hf := hφ.tendsto_atTop
  obtain ⟨⟨h',hh',hj⟩,h₁,h₂⟩ := E.candidate_limit hs (hb.comp hf) (hy.comp hf)
    hp.fst_nhds hp.snd_nhds.fst_nhds hp.snd_nhds.snd_nhds (hf.eventually he)
  exact ⟨φ,hφ,r,l,h',action A s ξ r l h,hj,by unfold action; linarith only [hh'],h₁,h₂,hp.fst_nhds,hp.snd_nhds.fst_nhds⟩

end ExteriorWindow

end FrontSelection
