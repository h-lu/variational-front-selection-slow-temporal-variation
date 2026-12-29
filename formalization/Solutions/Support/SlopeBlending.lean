module

public import Solutions.Support.SlopeFamily

/-! # Convexity of the height-speed inequality and compact patches -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {x y u v w s r S η κ Y Z : ℝ} {g : Medium} {P Q : Field}

lemma mix_div (hw : w ∈ unitI) (hu : 0 < u) (hv : 0 < v) (hx : 0 ≤ x) :
    x / mix w u v ≤ mix w (x/u) (x/v) := by
  have hm := (lt_min hu hv).trans_le (mix_lower hw (min_le_left _ _) (min_le_right _ _))
  apply (div_le_iff₀ hm).mpr
  have he : mix w (x/u) (x/v) * mix w u v - x = w*(1-w)*x*(u-v)^2/(u*v) := by
    unfold mix
    field_simp
    ring
  apply sub_nonneg.mp
  rw [he]
  have h₁ := sub_nonneg.mpr hw.2
  have h₂ := hw.1
  positivity

def FitsSlope (g : Medium) (η κ Y s : ℝ) (f : Scalar) : Prop :=
  ∀ y, heightSpeedAt g s f y ≤ leastSpeed g s + η/4 ∧
    (Y ≤ y → leastSpeed g s / 2 - κ + κ/2 ≤ f y)

lemma FitsSlope.later {f : Scalar} (h : FitsSlope g η κ Y s f) (hy : Y ≤ Z) :
    FitsSlope g η κ Z s f :=
  fun y => ⟨(h y).1,fun h₁ => (h y).2 (hy.trans h₁)⟩

lemma fit_blend {w : Scalar} (hp : SlopeFamily P) (hq : SlopeFamily Q)
    (hw : BlendWeight w) (hg : Frozen g s)
    (h₁ : FitsSlope g η κ Y s (P s)) (h₂ : FitsSlope g η κ Z s (Q s)) :
    FitsSlope g η κ (max Y Z) s (blend w P Q s) := by
  intro y
  have he := hw.range s
  constructor
  · have h₃ := mix_div he (hp.pos s y) (hq.pos s y)
      (hg.pos (Ioo_subset_Ioc_self (logistic_mem y))).le
    have h₄ := mul_le_mul_of_nonneg_left (h₁ y).1 (sub_nonneg.mpr he.2)
    have h₅ := mul_le_mul_of_nonneg_left (h₂ y).1 he.1
    unfold heightSpeedAt at *
    change -dx (blend w P Q) s y + _ + _ ≤ _
    rw [blend_dx hp hq]
    unfold dx blend
    unfold mix at *
    linarith only [h₄,h₅,h₃]
  intro hy
  exact mix_lower he ((h₁ y).2 ((le_max_left _ _).trans hy)) ((h₂ y).2 ((le_max_right _ _).trans hy))

lemma blend_patch (r : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∃ w, BlendWeight w ∧ (∀ s ∈ Metric.ball r (δ/2), w s = 1) ∧
      (∀ s, w s ≠ 0 → s ∈ Metric.ball r δ) := by
  let w := fun s => Real.smoothTransition ((δ^2-(s-r)^2)/(δ^2/2))
  have hc : ContDiff ℝ 1 w :=
    (Real.smoothTransition.contDiff (n := 1)).comp (by fun_prop)
  have hz (s : ℝ) (hs : δ ≤ dist s r) : w s = 0 := by
    rw [Real.dist_eq] at hs
    have hj := sq_le_sq.mpr ((abs_of_pos hd).trans_le hs)
    exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hj) (by positivity))
  refine ⟨w,⟨hc,fun _ => ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩,?_⟩,
    ?_,fun s hs => lt_of_not_ge fun h => hs (hz _ h)⟩
  · obtain ⟨C,hC⟩ := (isCompact_closedBall r δ).exists_bound_of_continuousOn
      (hc.continuous_deriv le_rfl).continuousOn
    refine ⟨|C|+1,by positivity,fun t => ?_⟩
    rcases le_or_gt (dist t r) δ with ht|ht
    · rw [← Real.norm_eq_abs]
      exact (hC _ ht).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
    have he : w =ᶠ[𝓝 t] fun _ => 0 :=
      (((continuous_id.dist (continuous_const (y := r))).tendsto t).eventually
        (lt_mem_nhds ht)).mono fun x hx => hz x (le_of_lt hx)
    rw [he.deriv_eq,deriv_const',abs_zero]
    positivity
  intro s hs
  rw [Metric.mem_ball,Real.dist_eq] at hs
  have he := sq_lt_sq.mpr (hs.trans_le (le_abs_self _))
  exact Real.smoothTransition.one_of_one_le ((le_div_iff₀ (by positivity)).mpr (by nlinarith))

lemma Admissible.local_fit (hg : Admissible S g) (hr : r ∈ Icc 0 S) (he : 0 < η) (hk : 0 < κ) :
    ∃ Y, ∀ᶠ s in 𝓝[Icc 0 S] r, FitsSlope g η κ Y s (leastSlope g r) := by
  have h := hg.frozen hr
  obtain ⟨m,hm,h₁⟩ := h.star_floor
  obtain ⟨E,hE,h₂⟩ := hg.g_error hr (tendsto_id (x := 𝓝[Icc 0 S] r))
  have hl : leastSpeed g r/2-κ/4 < betaStar g r := by
    unfold betaStar nuPlus
    linarith [Real.sqrt_nonneg ((leastSpeed g r)^2-4*growth g r)]
  obtain ⟨Y,hY⟩ := (h.star_top.eventually (lt_mem_nhds hl)).exists_forall_of_atTop
  have hc := (hg.speed_cont _ hr).tendsto
  refine ⟨Y,?_⟩
  filter_upwards [h₂,hE.eventually (gt_mem_nhds (by positivity : 0 < η/8*m)),
    hc.eventually (Ioo_mem_nhds (show leastSpeed g r - η/8 < leastSpeed g r by linarith)
      (show leastSpeed g r < leastSpeed g r + κ/2 by linarith))] with s hs h₃ h₄ y
  obtain ⟨h₅,h₆⟩ := h₄
  refine ⟨?_,fun hy => by linarith [hY y hy]⟩
  have h₇ : g s (logistic y) - g r (logistic y) ≤ η/8*leastSlope g r y :=
    ((le_abs_self _).trans (hs _ (logistic_unit _))).trans
      (h₃.le.trans (mul_le_mul_of_nonneg_left (h₁ y) (by positivity)))
  have h₈ := (div_le_iff₀ (h.star.pos y)).mpr h₇
  rw [sub_div] at h₈
  rw [heightSpeedAt,(h.star.2 y).deriv]
  linarith only [h₈,h₅]

lemma Admissible.fit_patch (hg : Admissible S g) (hr : r ∈ Icc 0 S) (he : 0 < η) (hk : 0 < κ) :
    ∃ U : Set ℝ, IsOpen U ∧ r ∈ U ∧ ∃ Y w, BlendWeight w ∧ (∀ s ∈ U, w s = 1) ∧
      ∀ s ∈ Icc 0 S, w s ≠ 0 → FitsSlope g η κ Y s (leastSlope g r) := by
  obtain ⟨Y,hY⟩ := hg.local_fit hr he hk
  obtain ⟨δ,hd,h⟩ := Metric.mem_nhdsWithin_iff.mp hY
  obtain ⟨w,hw,h₁,h₂⟩ := blend_patch r hd
  exact ⟨_,Metric.isOpen_ball,Metric.mem_ball_self (half_pos hd),Y,w,hw,h₁,
    fun _ hs hz => h ⟨h₂ _ hz,hs⟩⟩

lemma Admissible.blended (hg : Admissible S g) (he : 0 < η) (hk : 0 < κ) :
    ∃ P, SlopeFamily P ∧ ∃ Y, ∀ s ∈ Icc 0 S, FitsSlope g η κ Y s (P s) := by
  let I := Icc 0 S
  choose U hu hi Y w hw h₁ h₂ using fun r : I => hg.fit_patch r.2 he hk
  obtain ⟨A,hA⟩ := isCompact_Icc.elim_finite_subcover U hu
    (fun r hr => mem_iUnion.mpr ⟨⟨r,hr⟩,hi _⟩)
  have hf (B : Finset I) : ∃ P, SlopeFamily P ∧ ∃ Z, ∀ s ∈ I, s ∈ ⋃ i ∈ B, U i →
      FitsSlope g η κ Z s (P s) := by
    induction B using Finset.induction_on with
    | empty => exact ⟨_,SlopeFamily.one,0,by simp⟩
    | @insert i B _ ih =>
      obtain ⟨P,hp,Z,hZ⟩ := ih
      let Q := fun _ : ℝ => leastSlope g i
      have hq : SlopeFamily Q := (hg.frozen i.2).family
      refine ⟨_,hp.blend hq (hw i),max Z (Y i),?_⟩
      intro s hs hs'
      rw [Finset.set_biUnion_insert] at hs'
      by_cases hn : w i s = 1
      · have hh : blend (w i) P Q s = leastSlope g i := by
          funext y
          simp [blend,mix,hn,Q]
        rw [hh]
        exact (h₂ i _ hs (by rw [hn]; norm_num)).later (le_max_right _ _)
      have h₃ := hZ s hs (hs'.resolve_left fun h => hn (h₁ _ _ h))
      by_cases h₄ : w i s = 0
      · have hh : blend (w i) P Q s = P s := by
          funext y
          simp [blend,mix,h₄]
        rw [hh]
        exact h₃.later (le_max_left _ _)
      exact fit_blend hp hq (hw i) (hg.frozen hs) h₃ (h₂ _ _ hs h₄)
  obtain ⟨P,hp,Z,hZ⟩ := hf A
  exact ⟨P,hp,Z,fun _ hs => hZ _ hs (hA hs)⟩

end FrontSelection
