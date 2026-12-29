module

public import Solutions.Support.OrderedSecants

/-! # One-sided derivatives from control of all ordered pairs -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {Y V : Scalar} {S s v l ε δ : ℝ}

lemma near_abs (s : ℝ) (hδ : 0 < δ) : ∀ᶠ t in 𝓝 s, |t-s| < δ := by
  simpa [Real.dist_eq] using (eventually_mem_set.mpr (Metric.ball_mem_nhds s hδ))

lemma glue_derivatives (hl : HasDerivWithinAt Y v (Iio s) s)
    (hr : HasDerivWithinAt Y v (Ioi s) s) : HasDerivAt Y v s :=
  (hl.Iic_of_Iio.union hr.Ici_of_Ioi).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)

lemma derivative_left_eq (hd : DifferentiableAt ℝ Y s) (hl : HasDerivWithinAt Y l (Iio s) s) :
    deriv Y s = l :=
  (hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio s)).symm.trans
    (hl.derivWithin (uniqueDiffWithinAt_Iio s))

lemma derivative_right_eq (hd : DifferentiableAt ℝ Y s) (hr : HasDerivWithinAt Y v (Ioi s) s) :
    deriv Y s = v :=
  (hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi s)).symm.trans
    (hr.derivWithin (uniqueDiffWithinAt_Ioi s))

lemma tendsto_two_sided (hl : Tendsto Y (𝓝[<] s) (𝓝 (Y s)))
    (hr : Tendsto Y (𝓝[>] s) (𝓝 (Y s))) : ContinuousAt Y s := by
  rw [ContinuousAt,← nhdsLT_sup_nhdsGE]
  apply hl.sup
  rw [show Ici s = insert s (Ioi s) by ext x; simp [le_iff_eq_or_lt],nhdsWithin_insert]
  exact (tendsto_pure_nhds Y s).sup hr

namespace PairControl

variable (P : PairControl S Y V s) (hs : s ∈ Ioo 0 S)
include P hs

lemma pair (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ u v : ℝ, u < v → |u-s| < δ → |v-s| < δ →
      V u - ε ≤ slope Y u v ∧ slope Y u v ≤ V v + ε := by
  obtain ⟨ρ,hρ,h⟩ := P ε hε
  obtain ⟨η,hη,h'⟩ := Metric.eventually_nhds_iff.mp
    (eventually_mem_set.mpr (Ioo_mem_nhds hs.1 hs.2))
  refine ⟨min ρ η,lt_min hρ hη,?_⟩
  intro u v huv hu hv
  exact h u (h' (by rw [Real.dist_eq]; exact (lt_min_iff.mp hu).2))
    v (h' (by rw [Real.dist_eq]; exact (lt_min_iff.mp hv).2)) huv
    (lt_min_iff.mp hu).1 (lt_min_iff.mp hv).1

lemma no_drop (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ u v : ℝ, u < v → |u-s| < δ → |v-s| < δ → V u < V v + ε := by
  obtain ⟨δ,hδ,h⟩ := P.pair hs (show 0 < ε/3 by positivity)
  refine ⟨δ,hδ,?_⟩
  intro u v huv hu hv
  have h' := h u v huv hu hv
  linarith only [h'.1,h'.2,hε]

lemma right_limit (hup : ∀ ε > (0:ℝ), ∀ᶠ v in 𝓝 s, V v < V s + ε) :
    Tendsto V (𝓝[>] s) (𝓝 (V s)) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨δ,hδ,h⟩ := P.no_drop hs (sub_pos.mpr hb)
    filter_upwards [self_mem_nhdsWithin,(near_abs s hδ).filter_mono nhdsWithin_le_nhds]
      with v hv hv'
    linarith only [h s v hv (by simpa) hv']
  intro b hb
  simpa using (hup _ (sub_pos.mpr hb)).filter_mono
    (show 𝓝[>] s ≤ 𝓝 s from nhdsWithin_le_nhds)

lemma left_limit (hn : ∀ᶠ v in 𝓝[<] s, 0 ≤ V v) :
    ∃ l ≤ V s, Tendsto V (𝓝[<] s) (𝓝 l) := by
  have hupper (b : ℝ) (hb : V s < b) : ∀ᶠ v in 𝓝[<] s, V v < b := by
    obtain ⟨δ,hδ,h⟩ := P.no_drop hs (sub_pos.mpr hb)
    filter_upwards [self_mem_nhdsWithin,(near_abs s hδ).filter_mono nhdsWithin_le_nhds]
      with v hv hv'
    linarith only [h v s hv hv' (by simpa)]
  have hB := isBoundedUnder_of_eventually_le ((hupper (V s+1) (by linarith)).mono
    fun _ h => h.le)
  have hB' : IsBoundedUnder (· ≥ ·) (𝓝[<] s) V := ⟨0,hn⟩
  have hc := hB'.isCoboundedUnder_le
  let l := limsup V (𝓝[<] s)
  have hl : l ≤ V s := by
    by_contra! h
    obtain ⟨b,hb,hb'⟩ := exists_between h
    exact hb'.not_ge (limsup_le_of_le hc ((hupper b hb).mono fun _ h => h.le))
  refine ⟨l,hl,tendsto_order.mpr ⟨?_,fun b hb => eventually_lt_of_limsup_lt hb hB⟩⟩
  intro b hb
  obtain ⟨c,hbc,hc'⟩ := exists_between hb
  obtain ⟨δ,hδ,h⟩ := P.no_drop hs (sub_pos.mpr hbc)
  obtain ⟨u,hu,hu₀,hu'⟩ := ((frequently_lt_of_lt_limsup hc hc').and_eventually
    ((eventually_mem_set.mpr self_mem_nhdsWithin).and
      ((near_abs s hδ).filter_mono nhdsWithin_le_nhds))).exists
  filter_upwards [Ioo_mem_nhdsLT (show u < s from hu₀),
    (near_abs s hδ).filter_mono nhdsWithin_le_nhds] with v hv hv'
  linarith only [hu,h u v hv.1 hu' hv']

lemma right_derivative (hlim : Tendsto V (𝓝[>] s) (𝓝 (V s))) :
    HasDerivWithinAt Y (V s) (Ioi s) s := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  apply Tendsto.mono_left _ (nhdsWithin_mono _ sdiff_subset)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hε' : 0 < ε/3 := by positivity
  obtain ⟨δ,hδ,h⟩ := P.pair hs hε'
  filter_upwards [self_mem_nhdsWithin,(near_abs s hδ).filter_mono nhdsWithin_le_nhds,
    hlim.eventually_lt tendsto_const_nhds (lt_add_of_pos_right (V s) hε')]
    with v hv hv' hv''
  obtain ⟨h₁,h₂⟩ := h s v hv (by simpa) hv'
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith only [h₁,hε],by linarith only [h₂,hv'',hε]⟩

lemma left_derivative (hc : ContinuousAt Y s) (hlim : Tendsto V (𝓝[<] s) (𝓝 l)) :
    HasDerivWithinAt Y l (Iio s) s := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  apply Tendsto.mono_left _ (nhdsWithin_mono _ sdiff_subset)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hε' : 0 < ε/3 := by positivity
  obtain ⟨δ,hδ,h⟩ := P.pair hs hε'
  have hclose := (near_abs s hδ).filter_mono (show 𝓝[<] s ≤ 𝓝 s from nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin,hclose,
    tendsto_const_nhds.eventually_lt hlim (sub_lt_self l hε')] with u hu hu' hu''
  have h₁ := (h u s hu hu' (by simpa)).1
  have hus : u < s := hu
  have ht : Tendsto (slope Y u) (𝓝[<] s) (𝓝 (slope Y u s)) := by
    simp only [slope_fun_def_field,slope_def_field]
    exact ((hc.tendsto.mono_left nhdsWithin_le_nhds).sub_const (Y u)).div
      ((tendsto_id.mono_left nhdsWithin_le_nhds).sub_const u) (sub_ne_zero.mpr hus.ne')
  have h₂ : slope Y u s ≤ l + ε/3 := by
    apply le_of_tendsto_of_tendsto ht (hlim.add_const _)
    filter_upwards [Ioo_mem_nhdsLT hus,hclose] with v hv hv' using (h u v hv.1 hu' hv').2
  rw [slope_comm,Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith only [h₁,hu'',hε],by linarith only [h₂,hε]⟩

lemma strict_slopes (hc : ContinuousAt V s) (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ u v : ℝ, u < v → |u-s| < δ → |v-s| < δ →
      |(Y v - Y u)/(v-u) - V s| < ε := by
  have hε' : 0 < ε/3 := by positivity
  obtain ⟨ρ,hρ,h⟩ := P.pair hs hε'
  obtain ⟨η,hη,h₁⟩ := Metric.continuousAt_iff.mp hc (ε/3) hε'
  simp only [Real.dist_eq] at h₁
  refine ⟨min ρ η,lt_min hρ hη,?_⟩
  intro u v huv hu hv
  obtain ⟨h₂,h₃⟩ := h _ _ huv (lt_min_iff.mp hu).1 (lt_min_iff.mp hv).1
  rw [← slope_def_field]
  have h₄ := abs_lt.mp (h₁ (lt_min_iff.mp hu).2)
  have h₅ := abs_lt.mp (h₁ (lt_min_iff.mp hv).2)
  exact abs_lt.mpr ⟨by linarith only [h₂,h₄.1,hε],by linarith only [h₃,h₅.2,hε]⟩

end PairControl

/-- A rational threshold and an earlier rational time uniquely identify
the first upward crossing after that time. -/
lemma countable_left_jumps (V : Scalar) :
    {x | ∃ l < V x, Tendsto V (𝓝[<] x) (𝓝 l)}.Countable := by
  let E (q : ℚ × ℚ) := {x : ℝ | (q.1 : ℝ) < x ∧ (q.2 : ℝ) < V x ∧
    ∀ t ∈ Ioo (q.1 : ℝ) x, V t < q.2}
  have hq (q : ℚ × ℚ) : (E q).Subsingleton := by
    intro x hx y hy
    rcases lt_trichotomy x y with h|h|h
    · exact False.elim (hx.2.1.not_ge (hy.2.2 x ⟨hx.1,h⟩).le)
    · exact h
    · exact False.elim (hy.2.1.not_ge (hx.2.2 y ⟨hy.1,h⟩).le)
  apply (countable_iUnion (fun q => (hq q).countable)).mono
  rintro x ⟨l,hl,ht⟩
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hl
  obtain ⟨y,hy,h⟩ := (nhdsLT_basis_of_exists_lt (exists_lt x)).mem_iff.mp
    (ht.eventually_lt tendsto_const_nhds hq)
  obtain ⟨p,hp,hp'⟩ := exists_rat_btwn hy
  exact mem_iUnion.mpr ⟨(p,q),hp',hq',fun _ hu => h ⟨hp.trans hu.1,hu.2⟩⟩

structure VelocitySides (Y V : Scalar) (s : ℝ) : Prop where
  right : Tendsto V (𝓝[>] s) (𝓝 (V s))
  rightDeriv : HasDerivWithinAt Y (V s) (Ioi s) s
  left : ∃ l : ℝ, Tendsto V (𝓝[<] s) (𝓝 l) ∧ HasDerivWithinAt Y l (Iio s) s ∧ l ≤ V s

lemma VelocitySides.jump (h : VelocitySides Y V s) (hd : ¬ DifferentiableAt ℝ Y s) :
    Upward Y s ∧ ∃ l < V s, Tendsto V (𝓝[<] s) (𝓝 l) := by
  obtain ⟨l,hl,hld,hle⟩ := h.left
  have hlt := hle.lt_of_ne (by
    intro he
    rw [he] at hld
    exact hd (glue_derivatives hld h.rightDeriv).differentiableAt)
  exact ⟨⟨l,V s,hld,h.rightDeriv,hlt⟩,l,hlt,hl⟩

lemma VelocitySides.cont (h : VelocitySides Y V s) (hd : DifferentiableAt ℝ Y s) :
    ContinuousAt V s := by
  obtain ⟨l,hl,hld,_⟩ := h.left
  have he := (derivative_left_eq hd hld).symm.trans (derivative_right_eq hd h.rightDeriv)
  exact tendsto_two_sided (he ▸ hl) h.right

end FrontSelection
