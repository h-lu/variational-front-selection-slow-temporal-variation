module

public import Solutions.Support.DualLower

/-! # Continuity on the full band and convergence of minimizing slopes -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {S s r l h ξ L R : ℝ} {g : Medium} {v : Traces} {u : Fields} {T : ℕ → ℝ}
variable {ι : Type*} {f : Filter ι} {b y : ι → ℝ}
local notation "X" => upperPath g v
local notation "A" => growth g
local notation "H₀" => subCost v T
local notation "I" => exteriorRate A X H₀
local notation "K" => halfSlopes A X H₀

namespace ExteriorWindow

variable (E : ExteriorWindow S g v u T L R)

lemma nearby_bound (_hs : E.inside s ξ) (e : Visible X H₀ s ξ r l h)
    {t z : ℝ} (ht : E.inside t z) (hr : r < t) (hx : X t ≤ ξ) :
    let k := max (lineRate s ξ r l) (lineRate t z r l)
    I t z ≤ h + k^2*(t-r) - primitive A t + primitive A r := by
  intro k
  have he : Emission X H₀ t r l h := ⟨e.1.1,hr,e.1.2.2⟩
  refine (E.dual_lower ht he).trans (E.dual_bound (E.window ht.1).2 he ?_ ?_)
  · intro v hv
    have hk : lineRate s ξ r l ≤ k := le_max_left _ _
    have h₁ := mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr hv.1)
    rcases le_total v s with h₂|h₂
    · linarith only [e.prefix (show v ∈ Icc r s from ⟨hv.1,h₂⟩),h₁]
    have h₃ := E.hc.strict.monotoneOn ⟨e.1.1.trans hv.1,hv.2.trans (E.window ht.1).2⟩
      (Ioc_subset_Icc_self (E.window ht.1)) hv.2
    linarith only [h₃,hx,h₁,lineRate_eq e.1.2.1 ξ l,
      mul_le_mul_of_nonneg_left h₂ e.nonneg]
  have hk : lineRate t z r l ≤ k := le_max_right _ _
  linarith only [lineRate_eq hr z l,mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr hr.le)]

lemma cost_upper_limit (hs : E.inside s ξ) (hb : Tendsto b f (𝓝 s))
    (hy : Tendsto y f (𝓝 ξ)) (hm : ∀ᶠ i in f, E.inside (b i) (y i)) {c : ℝ} (hc : I s ξ < c) :
    ∀ᶠ i in f, I (b i) (y i) < c := by
  obtain ⟨r,l,h,e,he⟩ := (E.least hs).1
  have hrs := e.1.2.1
  have hd := sub_pos.mpr hrs
  have hk : Tendsto (fun i => lineRate (b i) (y i) r l) f (𝓝 (lineRate s ξ r l)) :=
    (hy.sub_const l).div ((hb.sub_const r).const_mul 2) (by positivity)
  have hk' := tendsto_const_nhds.max hk (a₁ := lineRate s ξ r l)
  rw [max_self] at hk'
  have ht := hm.mono fun _ hi => Ioc_subset_Icc_self (E.window hi.1)
  have hs' := Ioc_subset_Icc_self (E.window hs.1)
  have hx := upper_limit E.hc hb ht hs'
  have ha : Tendsto (fun i => primitive A (b i)) f (𝓝 (primitive A s)) :=
    ((primitive_continuous E.hc.1.geometry.2.1) _ hs').tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hb,ht⟩)
  have h₁ := ((((hk'.pow 2).mul (hb.sub_const r)).const_add h).sub ha).add_const (primitive A r)
  rw [he,action_eq hrs] at hc
  filter_upwards [hm,hb.eventually (lt_mem_nhds hrs),hx.eventually (gt_mem_nhds (E.top hs)),
    h₁.eventually (gt_mem_nhds hc)] with i hi hi' hi'' h
  exact (E.nearby_bound hs e hi hi' hi''.le).trans_lt h

lemma cost_lower_limit [f.IsCountablyGenerated] (hs : E.inside s ξ)
    (hb : Tendsto b f (𝓝 s)) (hy : Tendsto y f (𝓝 ξ))
    (hm : ∀ᶠ i in f, E.inside (b i) (y i)) {c : ℝ} (hc : c < I s ξ) :
    ∀ᶠ i in f, c < I (b i) (y i) := by
  by_contra! hn
  obtain ⟨j,hj,h₁⟩ := exists_seq_forall_of_frequently (hn.and_eventually hm)
  choose p w d hp hd using fun n => (E.least (h₁ n).2).1
  have he : ∀ᶠ i in atTop, E.candidate (b (j i)) (y (j i)) (p i) (w i) (d i) :=
    Eventually.of_forall fun i =>
      ⟨(h₁ i).2,hp i,(hd i).symm.trans_le (E.cost_small (h₁ i).2).le⟩
  obtain ⟨φ,_,r,l,h,V,hv,h₂,h₃,_⟩ := E.extract hs (hb.comp hj) (hy.comp hj) he
  exact (hc.trans_le ((E.le_action hs hv).trans h₂)).not_ge (le_of_tendsto h₃
    (Eventually.of_forall fun i => (hd (φ i)).symm.trans_le (h₁ (φ i)).1))

lemma cost_limit [f.IsCountablyGenerated] (hs : E.inside s ξ)
    (hb : Tendsto b f (𝓝 s)) (hy : Tendsto y f (𝓝 ξ))
    (hm : ∀ᶠ i in f, E.inside (b i) (y i)) :
    Tendsto (fun i => I (b i) (y i)) f (𝓝 (I s ξ)) :=
  tendsto_order.mpr ⟨fun _ => E.cost_lower_limit hs hb hy hm,fun _ => E.cost_upper_limit hs hb hy hm⟩

lemma cost_cont : ContinuousOn (Function.uncurry I) E.closedBand := by
  intro p hp
  have h := (tendsto_id (x := 𝓝[E.closedBand] p)).mono_right nhdsWithin_le_nhds
  exact E.cost_limit hp h.fst_nhds h.snd_nhds eventually_mem_nhdsWithin

lemma scaled_neighborhood [f.IsCountablyGenerated] (hs : E.inside s ξ)
    (hb : Tendsto b f (𝓝 s)) (hy : Tendsto y f (𝓝 ξ))
    (hm : ∀ᶠ i in f, E.inside (b i) (y i)) {U : Set ℝ} (ho : IsOpen U)
    (hu : K s ξ ⊆ U) {c : ι → ℝ} (hc : Tendsto c f (𝓝 1)) :
    ∀ᶠ i in f, ∀ k ∈ K (b i) (y i), c i*k ∈ U := by
  by_contra! hn
  obtain ⟨j,hj,h₁⟩ := exists_seq_forall_of_frequently (hn.and_eventually hm)
  choose k hk hk' using fun i => (h₁ i).1
  choose p w d hp hd he using fun i => (show ∃ p w d, Visible X H₀ (b (j i)) (y (j i)) p w d ∧
    action A (b (j i)) (y (j i)) p w d = I (b (j i)) (y (j i)) ∧
    k i = lineRate (b (j i)) (y (j i)) p w from hk i)
  have h₂ : ∀ᶠ i in atTop, E.candidate (b (j i)) (y (j i)) (p i) (w i) (d i) :=
    Eventually.of_forall fun i =>
      ⟨(h₁ i).2,hp i,(hd i).trans_le (E.cost_small (h₁ i).2).le⟩
  obtain ⟨φ,hφ,r,l,h,V,hv,h₃,h₄,h₅,_⟩ := E.extract hs (hb.comp hj) (hy.comp hj) h₂
  have h₆ : V = I s ξ := tendsto_nhds_unique h₄
    (((E.cost_limit hs hb hy hm).comp (hj.comp hφ.tendsto_atTop)).congr'
      (Eventually.of_forall fun _ => (hd _).symm))
  have h₇ := hu (show lineRate s ξ r l ∈ K s ξ from
    ⟨r,l,h,hv,le_antisymm (h₃.trans_eq h₆) (E.le_action hs hv),rfl⟩)
  have h₈ := (hc.comp (hj.comp hφ.tendsto_atTop)).mul h₅
  rw [one_mul] at h₈
  obtain ⟨i,hi⟩ := (h₈.eventually (ho.eventually_mem h₇)).exists
  exact hk' (φ i) (by rw [he]; exact hi)

end ExteriorWindow

end FrontSelection
