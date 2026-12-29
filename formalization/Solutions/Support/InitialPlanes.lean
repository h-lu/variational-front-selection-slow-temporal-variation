module

public import Solutions.Support.FinitePlanes

/-! # Finite exponential majorant for the time-one trace -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {S s r l h ξ k L R : ℝ} {g : Medium} {v : Traces} {u : Fields} {T : ℕ → ℝ}
local notation "X" => upperPath g v
local notation "A" => growth g
local notation "H₀" => subCost v T
local notation "I" => exteriorRate A X H₀
local notation "K" => halfSlopes A X H₀

namespace ExteriorWindow

variable (E : ExteriorWindow S g v u T L R)

variable {c σ : ℝ}

lemma flat_effective (S s ξ c : ℝ) (Y a : Scalar) :
    (PlaneWeight.flat S (-c-primitive a s-1)).effective Y a s ξ c := by
  refine ⟨fun _ _ => le_rfl,?_⟩
  rw [PlaneWeight.flat_phase]
  change -c-primitive a s-1+primitive a s-0*_ < _
  linarith

lemma initial_tilt (hs : E.inside s ξ) (hc : c < I s ξ) (hl : 0 ≤ l) :
    ∃ w : PlaneWeight S, w.effective X A s ξ c ∧ ↑(w.k 0*l-w.offset) < H₀ l := by
  rcases hl.eq_or_lt with h|h
  · subst l
    obtain ⟨w,hw,he⟩ := E.wall_plane hs hc (left_mem_Icc.mpr (E.window hs.1).1.le)
    rw [w.phase_zero] at he
    exact ⟨w,hw,by simp [E.price.1.1,he]⟩
  rcases lt_or_eq_of_le (le_top : H₀ l ≤ ⊤) with h'|h'
  · have he := cost_real E.price.1 hl h'
    obtain ⟨w,hw,hw'⟩ := E.effective_plane hs hc (show Emission X H₀ s 0 l (H₀ l).toReal from
      ⟨le_rfl,(E.window hs.1).1,.inr ⟨rfl,h,he⟩⟩)
    rw [w.phase_zero,show X 0 = 0 from path_zero _ _ _,sub_zero] at hw'
    refine ⟨w,hw,?_⟩
    rw [he,EReal.coe_lt_coe_iff]
    linarith only [hw']
  exact ⟨_,flat_effective S s ξ c X A,by rw [h']; exact EReal.coe_lt_top _⟩

include E

lemma time_one :
    ∀ᶠ i in atTop, 0 < T i ∧ 1 ≤ S*T i ∧ 1/T i ∈ Ioc 0 S := by
  filter_upwards [E.ht.1.eventually (eventually_gt_atTop (0:ℝ)),
    (E.ht.1.const_mul_atTop E.hc.1.1).eventually (eventually_ge_atTop 1)] with i hi ht
  exact ⟨hi,ht,div_pos one_pos hi,(div_le_iff₀ hi).mpr ht⟩

lemma one_price (hl : 0 ≤ l) (hh : (h : EReal) < H₀ l) :
    ∀ᶠ z in (atTop : Filter ℕ) ×ˢ 𝓝[Ici 0] l,
      farValue (u (T z.1)) 1 (z.2*T z.1) ≤ Real.exp (-T z.1*h) := by
  have h₁ : ∀ᶠ z in (atTop : Filter ℕ) ×ˢ 𝓝[Ici 0] l, 0 < T z.1 ∧ 1 ≤ S*T z.1 ∧
      1/T z.1 ∈ Ioc 0 S := tendsto_fst.eventually E.time_one
  rcases hl.eq_or_lt with hr|hr
  · subst l
    rw [E.price.1.1,← EReal.coe_zero,EReal.coe_lt_coe_iff] at hh
    filter_upwards [h₁] with z hz
    have q := E.hc.pde hz.1
    refine le_trans (b := (1:ℝ)) ((q.far_lub (show (1:ℝ) ∈ Icc 0 (S*T z.1) from ⟨zero_le_one,hz.2.1⟩)
      (z.2*T z.1)).2 ?_) (Real.one_le_exp_iff.mpr
        (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hz.1.le) hh.le))
    rintro _ ⟨x,_,rfl⟩
    exact (q.range 1 ⟨zero_le_one,hz.2.1⟩ _).2
  obtain ⟨b,hb,hb'⟩ := E.price.price_before hr hh
  have h₂ := smoothed_price E.hc.1 E.hc.trace E.hc.flow E.price E.ht.1
    (fun _ hy => E.ht.upper_bound hy) hb.1 hb'
  have h₃ : Tendsto Prod.snd ((atTop : Filter ℕ) ×ˢ 𝓝[Ici 0] l) (𝓝 l) :=
    tendsto_snd.mono_right nhdsWithin_le_nhds
  filter_upwards [h₁,tendsto_fst.eventually h₂,h₃.eventually (lt_mem_nhds hb.2)] with z hz hz' hbz
  have q := E.hc.pde hz.1
  have ht : (1:ℝ) ∈ Icc 0 (S*T z.1) := ⟨zero_le_one,hz.2.1⟩
  refine le_trans ((q.far_lub ht _).2 ?_) hz'
  rintro _ ⟨x,hx,rfl⟩
  exact (q.far_lub ht _).1 ⟨x,(by rw [mul_comm]; exact
    (mul_le_mul_of_nonneg_right hbz.le hz.1.le).trans hx : T z.1*b ≤ x),rfl⟩

lemma one_plane {w : PlaneWeight S} (hl : 0 ≤ l) (hσ : 0 ≤ σ)
    (he : ↑(w.k 0*l-w.offset) < H₀ l) :
    ∀ᶠ z in (atTop : Filter ℕ) ×ˢ 𝓝[Ici 0] l,
      farValue (u (T z.1)) 1 (z.2*T z.1) ≤
        w.bound X A (T z.1) σ 0 0 (1/T z.1) (z.2*T z.1) := by
  obtain ⟨h,hh,hh'⟩ := EReal.lt_iff_exists_real_btwn.mp he
  let f := (atTop : Filter ℕ) ×ˢ 𝓝[Ici 0] l
  obtain ⟨M,hM⟩ := E.hc.drift
  have h₁ : Tendsto (fun z : ℕ × ℝ => 1/T z.1) f (𝓝[Icc 0 S] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨(E.ht.1.comp tendsto_fst).const_div_atTop 1,
      tendsto_fst.eventually (E.time_one.mono fun _ hi => Ioc_subset_Icc_self hi.2.2)⟩
  have h₂ := ((w.phase_cont hM) _ (left_mem_Icc.mpr E.hc.1.1.le)).tendsto.comp h₁
  rw [w.phase_zero] at h₂
  have h₃ : Tendsto Prod.snd f (𝓝 l) := tendsto_snd.mono_right nhdsWithin_le_nhds
  have h₄ := ((h₃.const_mul (w.k 0)).sub h₂).eventually (gt_mem_nhds
    (EReal.coe_lt_coe_iff.mp hh))
  filter_upwards [E.one_price hl hh',h₄,tendsto_fst.eventually E.time_one,
    tendsto_snd.eventually (eventually_mem_nhdsWithin (s := Ici 0) (a := l))] with z hz hq ht hy
  apply hz.trans
  rw [PlaneWeight.bound,PlaneWeight.loss,zero_mul,zero_mul,add_zero,Real.exp_le_exp]
  have hm := Ioc_subset_Icc_self ht.2.2
  have hp : 0 < X (1/T z.1) := path_pos E.hc.1.geometry E.hc.lower.floor ht.2.2
  have hx : 0 ≤ z.2 := hy
  have hk := w.weight.1 (left_mem_Icc.mpr E.hc.1.1.le) hm hm.1
  change w.k 0*z.2 - w.phase X A (1/T z.1) < h at hq
  linarith only [mul_le_mul_of_nonneg_right hk (mul_nonneg hx ht.1.le),
    mul_lt_mul_of_pos_left hq ht.1,mul_nonneg ht.1.le (mul_nonneg hσ hm.1),
    mul_nonneg (w.weight.2 _ hm) (mul_nonneg ht.1.le hp.le)]


lemma start_family (hs : E.inside s ξ) (hc : c < I s ξ) (hσ : 0 ≤ σ) :
    ∃ F : Finset (PlaneWeight S), (∀ w ∈ F, w.effective X A s ξ c) ∧
      ∀ᶠ i in atTop, ∀ x ≥ (0:ℝ), ∃ w ∈ F,
        u (T i) 1 x ≤ w.bound X A (T i) σ 0 0 (1/T i) x := by
  obtain ⟨d,hd,he⟩ := E.price.2.2.2
  let w₀ := PlaneWeight.flat S (-c-primitive A s-1)
  obtain ⟨B,hB,hB'⟩ := exists_gt (max 0 (-w₀.offset/d)) |>.imp (fun _ h => max_lt_iff.mp h)
  have h₁ : ↑(w₀.k 0*B-w₀.offset) < H₀ B := by
    refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr ?_) (he _ hB.le)
    change 0*B-w₀.offset < d*B
    simpa only [zero_mul,zero_sub] using (div_lt_iff₀' hd).mp hB'
  have h₂ := E.one_plane hB.le hσ h₁
  have h₃ : ∀ᶠ i in atTop, farValue (u (T i)) 1 (B*T i) ≤
      w₀.bound X A (T i) σ 0 0 (1/T i) (B*T i) :=
    (tendsto_id.prodMk (tendsto_const_nhds.mono_right
      (nhdsWithin_eq_nhds.mpr (Ici_mem_nhds hB)).ge)).eventually h₂
  let Q := fun i y (w : PlaneWeight S) => farValue (u (T i)) 1 (y*T i) ≤
    w.bound X A (T i) σ 0 0 (1/T i) (y*T i)
  have h₄ (l : ℝ) (hl : l ∈ Icc 0 B) :
      ∃ w : PlaneWeight S, w.effective X A s ξ c ∧
        ∀ᶠ z in (atTop : Filter ℕ) ×ˢ 𝓝[Ici 0] l, Q z.1 z.2 w := by
    obtain ⟨w,hw,h⟩ := E.initial_tilt hs hc hl.1
    exact ⟨w,hw,E.one_plane hl.1 hσ h⟩
  obtain ⟨F,hF,U,_,hU,h₅⟩ := finite_selection (Q := Q)
    (P := fun w => w.effective X A s ξ c) isCompact_Icc h₄
  refine ⟨insert w₀ F,?_,?_⟩
  · intro w hw
    rcases Finset.mem_insert.mp hw with rfl|hw
    · exact flat_effective _ _ _ _ _ _
    exact hF _ hw
  filter_upwards [E.time_one,h₃,h₅] with i hi hi' hi'' x hx
  have ht : (1:ℝ) ∈ Icc 0 (S*T i) := ⟨zero_le_one,hi.2.1⟩
  have q := E.hc.pde hi.1
  rcases le_total (B*T i) x with h|h
  · refine ⟨w₀,Finset.mem_insert_self _ _,((q.far_lub ht _).1 ⟨x,h,rfl⟩).trans (hi'.trans ?_)⟩
    simp [PlaneWeight.bound,w₀,PlaneWeight.flat]
  have hl := div_nonneg hx hi.1.le
  obtain ⟨w,hw,hw'⟩ := hi'' _ ⟨hU ⟨hl,(div_le_iff₀ hi.1).mpr h⟩,hl⟩
  unfold Q at hw'
  rw [div_mul_cancel₀ _ hi.1.ne'] at hw'
  exact ⟨w,Finset.mem_insert_of_mem hw,((q.far_lub ht _).1 ⟨x,le_rfl,rfl⟩).trans hw'⟩

end ExteriorWindow

end FrontSelection
