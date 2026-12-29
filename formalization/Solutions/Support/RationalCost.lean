module

public import Solutions.Support.CommonPosition

/-! # Left-continuous costs extracted on rational distances -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {S x y t l : ℝ} {v : Traces} {T : ℕ → ℝ} {u : Fields} {g : Medium}

lemma rational_subseq (v : Traces) (hT : Tendsto T atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ RationalLimits v (T ∘ φ) := by
  let f := fun (i : ℕ) (q : ℚ) => scaleCost v (T i) q
  obtain ⟨z,_,φ,hφ,hl⟩ := isCompact_univ.tendsto_subseq (x := f) (fun _ => mem_univ _)
  exact ⟨φ,hφ,hT.comp hφ.tendsto_atTop,fun q _ => ⟨z q,tendsto_pi_nhds.mp hl q⟩⟩

lemma scale_mono (v : Traces) (ht : 0 < t) (hx : 0 < x) (hy : x ≤ y) :
    scaleCost v t x ≤ scaleCost v t y := by
  rw [scaleCost,scaleCost,ite_eq_left hx,ite_eq_left (hx.trans_le hy)]
  exact negLog_antitone ht (unitMass_antitone _ (mul_le_mul_of_nonneg_left hy ht.le))

lemma lower_subseq {ι : Type*} {f : Filter ι} [f.NeBot] {Z : ι → ℝ} (v : Traces)
    (hZ : Tendsto Z f atTop) (hl : 0 < l) :
    lowerCost v l ≤ liminf (fun i => scaleCost v (Z i) l) f := by
  rw [lowerCost,ite_eq_left hl]
  exact (liminf_le_liminf_of_le hZ).trans_eq (liminf_comp (fun t => scaleCost v t l) Z f).symm

lemma rational_le {q : ℚ} {a : EReal} (hq : 0 < q)
    (ha : Tendsto (fun i => scaleCost v (T i) q) atTop (𝓝 a)) (hl : (q:ℝ) < l) :
    a ≤ subCost v T l := by
  rw [subCost,ite_eq_left ((Rat.cast_pos.mpr hq).trans hl)]
  exact le_sSup ⟨q,hq,hl,ha⟩

lemma subCost_pos_mono (hx : 0 < x) (hy : x ≤ y) : subCost v T x ≤ subCost v T y := by
  rw [subCost,ite_eq_left hx]
  apply sSup_le
  rintro a ⟨q,hq,h,ha⟩
  exact rational_le hq ha (h.trans_le hy)

lemma subCost_near {a : EReal} (hl : 0 < l) (ha : a < subCost v T l) :
    ∀ᶠ x in 𝓝 l, a < subCost v T x := by
  rw [subCost,ite_eq_left hl] at ha
  obtain ⟨b,⟨q,hq,h,hb⟩,h'⟩ := lt_sSup_iff.mp ha
  filter_upwards [lt_mem_nhds h] with x hx using h'.trans_le (rational_le hq hb hx)

lemma subCost_left (v : Traces) (T : ℕ → ℝ) (hl : 0 < l) :
    Tendsto (subCost v T) (𝓝[<] l) (𝓝 (subCost v T l)) := by
  refine tendsto_order.mpr ⟨fun _ ha => eventually_nhdsWithin_of_eventually_nhds
    (subCost_near hl ha),fun a ha => ?_⟩
  filter_upwards [Ioo_mem_nhdsLT hl] with x hx
  exact (subCost_pos_mono hx.1 hx.2.le).trans_lt ha

namespace RationalLimits

variable (h : RationalLimits v T)
include h

lemma upper_bound (hl : 0 < l) :
    subCost v T l ≤ liminf (fun i => scaleCost v (T i) l) atTop := by
  rw [subCost,ite_eq_left hl]
  apply sSup_le
  rintro a ⟨q,hq,hql,ha⟩
  rw [← ha.liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [h.1.eventually (eventually_gt_atTop (0:ℝ))] with i hi
  exact scale_mono v hi (Rat.cast_pos.mpr hq) hql.le

lemma lower_bound (hr : Regular (lowerCost v)) (hl : 0 < l) :
    lowerCost v l ≤ subCost v T l := by
  by_contra! hh
  obtain ⟨p,hp,hp'⟩ := EReal.lt_iff_exists_real_btwn.mp hh
  obtain ⟨b,hb,hb'⟩ := hr.general.price_before hl hp'
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hb.2
  have hq₀ := hb.1.trans hq
  obtain ⟨a,ha⟩ := h.2 q (Rat.cast_pos.mp hq₀)
  exact hp.not_ge (hb'.le.trans ((hr.general.2.1 hb.1.le hq₀.le hq.le).trans
    ((lower_subseq v h.1 hq₀).trans (ha.liminf_eq.trans_le (rational_le (Rat.cast_pos.mp hq₀) ha hq')))))

lemma between (hr : Regular (lowerCost v)) (hl : 0 ≤ l) :
    lowerCost v l ≤ subCost v T l ∧ subCost v T l ≤ upperCost v l := by
  rcases hl.eq_or_lt with rfl|hl
  · simp [lowerCost,upperCost,subCost]
  exact ⟨h.lower_bound hr hl,(h.upper_bound hl).trans
    (le_trans liminf_le_limsup (upper_supply (v := v) h.1 (fun _ _ => le_rfl) _ hl))⟩

lemma general (hr : Regular (lowerCost v)) : GeneralCost (subCost v T) := by
  have hi : IsCost (subCost v T) := ⟨by simp [subCost],fun _ hl =>
    (hr.general.1.2 _ hl).trans (h.lower_bound hr hl)⟩
  obtain ⟨d,hd,h₁⟩ := hr.general.floor
  refine ⟨hi,?_,?_,d,hd,fun l hl => (h₁ _ hl).trans (h.between hr hl).1⟩
  · intro x hx y hy hxy
    rcases (show 0 ≤ x from hx).eq_or_lt with rfl|hh
    · rw [hi.1]; exact hi.nonneg hy
    exact subCost_pos_mono hh hxy
  intro x hx
  apply lowerSemicontinuousWithinAt_iff.mpr
  intro a ha
  rcases (show 0 ≤ x from hx).eq_or_lt with rfl|hh
  · rw [hi.1] at ha
    filter_upwards [self_mem_nhdsWithin] with y hy using ha.trans_le (hi.nonneg hy)
  exact eventually_nhdsWithin_of_eventually_nhds (subCost_near hh ha)

lemma path (hc : CommonPath S g v u) :
    EqOn (position g (subCost v T)) (upperPath g v) (Icc 0 S) := by
  intro s hs
  exact le_antisymm (path_cost_anti hc.1.geometry (h.general hc.lower)
    hc.lower.general (fun _ hl => (h.between hc.lower hl).1) hs)
    ((hc.equal hs).symm.trans_le (path_cost_anti hc.1.geometry hc.upper.general (h.general hc.lower)
      (fun _ hl => (h.between hc.lower hl).2) hs))

lemma point (hc : CommonPath S g v u) (hl : 0 < l)
    {z : ℕ → ℝ} (hz : Tendsto (fun i => z i/T i) atTop (𝓝 l)) :
    subCost v T l ≤ liminf (fun i => negLog (T i) (ENNReal.ofReal (u (T i) 1 (z i)))) atTop := by
  by_contra! hh
  obtain ⟨p,hp,hp'⟩ := EReal.lt_iff_exists_real_btwn.mp hh
  obtain ⟨b,hb,hb'⟩ := (h.general hc.lower).price_before hl hp'
  have h₁ := smoothed_price hc.1 hc.trace hc.flow (h.general hc.lower) h.1
    (fun _ => h.upper_bound) hb.1 hb'
  apply hp.not_ge
  refine le_liminf_of_le (h := ?_)
  filter_upwards [h₁,hz.eventually (lt_mem_nhds hb.2),h.1.eventually (eventually_gt_atTop (0:ℝ)),
    (h.1.const_mul_atTop hc.1.1).eventually (eventually_ge_atTop 1)] with i hi hi' ht ht'
  have h₂ := ((hc.pde ht).far_lub ⟨zero_le_one,ht'⟩ (T i*b)).1
    (show u (T i) 1 (z i) ∈ u (T i) 1 '' Ici (T i*b) from
      ⟨z i,(le_div_iff₀' ht).mp hi'.le,rfl⟩)
  exact (negLog_exp ht p).symm.trans_le (negLog_antitone ht (ENNReal.ofReal_le_ofReal (h₂.trans hi)))

end RationalLimits

lemma CommonPath.cost_margin (hc : CommonPath S g v u) {L R : ℝ} (hw : SlowWindow S L R) :
    ∃ δ > (0:ℝ), ∀ s ∈ Icc L R, 0 < upperPath g v s - δ ∧
      ↑(primitive (growth g) s + δ) ≤ lowerCost v (upperPath g v s - δ) := by
  let X := upperPath g v
  let A := primitive (growth g)
  let H := lowerCost v
  have hI : Icc L R ⊆ Icc 0 S := Icc_subset_Icc hw.1.le hw.2.2
  have he : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ s ∈ Icc L R, 0 < X s - δ ∧ ↑(A s + δ) ≤ H (X s - δ) := by
    apply compact_eventually isCompact_Icc
    intro s hs
    have hs' : s ∈ Ioc 0 S := ⟨hw.1.trans_le hs.1,hs.2.trans hw.2.2⟩
    have hx : 0 < X s := path_pos hc.1.geometry hc.lower.general.floor hs'
    have hh : (A s:EReal) < H (X s) := cost_strict hc.1.geometry hc.lower.choose_spec hs'
    obtain ⟨p,hp,hp'⟩ := EReal.lt_iff_exists_real_btwn.mp hh
    obtain ⟨b,hb,hb'⟩ := hc.lower.general.price_before hx hp'
    let f := 𝓝[>] (0:ℝ) ×ˢ 𝓝[Icc L R] s
    have h₁ : Tendsto Prod.fst f (𝓝 0) := tendsto_fst.mono_right nhdsWithin_le_nhds
    have h₂ : Tendsto (fun z : ℝ × ℝ => X z.2 - z.1) f (𝓝 (X s)) := by
      simpa only [sub_zero] using! (((hc.cont.mono hI) _ hs).tendsto.comp tendsto_snd).sub h₁
    have h₃ : Tendsto (fun z : ℝ × ℝ => A z.2 + z.1) f (𝓝 (A s)) := by
      simpa only [add_zero] using!
        ((((primitive_continuous hc.1.geometry.2.1).mono hI) _ hs).tendsto.comp tendsto_snd).add h₁
    filter_upwards [h₂.eventually (lt_mem_nhds hb.2),
      h₃.eventually (gt_mem_nhds (EReal.coe_lt_coe_iff.mp hp))] with z hz hz'
    have ht := hb.1.trans hz
    exact ⟨ht,(EReal.coe_le_coe_iff.mpr hz'.le).trans (hb'.le.trans
      (hc.lower.general.2.1 hb.1.le ht.le hz.le))⟩
  exact (eventually_mem_nhdsWithin.and he).exists

lemma RationalLimits.margin (h : RationalLimits v T) (hc : CommonPath S g v u)
    {L R : ℝ} (hw : SlowWindow S L R) :
    ∃ ρ > (0:ℝ), ∃ δ > (0:ℝ), ∀ s ∈ Icc L R, ∀ l ≥ upperPath g v s - ρ,
      ↑(primitive (growth g) s + δ) ≤ lowerCost v l ∧ lowerCost v l ≤ subCost v T l := by
  obtain ⟨δ,hd,h₁⟩ := hc.cost_margin hw
  refine ⟨δ,hd,δ,hd,fun s hs l hl => ?_⟩
  have hp := (h₁ s hs).1
  exact ⟨(h₁ s hs).2.trans (hc.lower.general.2.1 hp.le (hp.le.trans hl) hl),
    h.lower_bound hc.lower (hp.trans_le hl)⟩

end FrontSelection
