module

public import Solutions.Support.CommonPosition

/-! # Filling compact regions behind a common path -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {ι : Type*} {f : Filter ι} {T t z : ι → ℝ} {s b S x y θ ε δ r l : ℝ} {g : Medium}
    {v : Traces} {u : Fields}

lemma Admissible.high_seed (hg : Admissible S g) :
    ∃ R > (0:ℝ), ∃ m > (0:ℝ), ∀ T w U, Parabolic S T g w U →
      ∀ t ∈ Icc 1 (S*T), ∀ x, 1/2 ≤ U t x → Seed U t x R m := by
  obtain ⟨M,hM,h₁⟩ := field_bound hg.react_cont
  obtain ⟨N,hN,h₂⟩ := field_bound hg.reactD_cont
  let A := |spaceBound (1/2) 1 M| + 1
  have hA : 0 < A := by unfold A; positivity
  let R := (1/4)/A
  have hR : 0 < R := by unfold R; positivity
  refine ⟨R,hR,2*R*(1/4),by positivity,fun T w U p t ht x hx =>
    (p.trace ⟨zero_le_one.trans ht.1,ht.2⟩).seed_of_lower hR ?_⟩
  intro y hy
  have h₃ := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => p.path.diff ⟨zero_lt_one.trans_le ht.1,ht.2⟩ z)
    (fun z _ => (Real.norm_eq_abs _).trans_le ((p.space_bounds h₁ h₂).1 _ ht z))
    (mem_univ x) (mem_univ y)
  simp only [Real.norm_eq_abs] at h₃
  have h₄ : |y-x| ≤ R := abs_le.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have h₅ := h₃.trans (mul_le_mul (show spaceBound (1/2) 1 M ≤ A from
    (le_abs_self _).trans (le_add_of_nonneg_right one_pos.le)) h₄ (abs_nonneg _) hA.le)
  have h₆ : A*R = 1/4 := mul_div_cancel₀ _ hA.ne'
  linarith [(abs_le.mp h₅).1]

namespace CommonPath
variable (h : CommonPath S g v u)
include h

lemma seed (hr : r ∈ Icc 0 S) :
    ∃ R > (0:ℝ), ∃ m > (0:ℝ), ∀ δ > (0:ℝ), ∀ᶠ T : ℝ in atTop,
      ∃ x, Seed (u T) (r*T) x R m ∧ |x/T - upperPath g v r| < δ := by
  rcases hr.1.eq_or_lt with h₁|h₁
  · subst r
    obtain ⟨R,hR,m,hm,hv⟩ := h.2.1
    refine ⟨R,hR,m,hm,fun δ hδ => ?_⟩
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
    exact ⟨0,by simpa [Seed,(h.pde hT).mild.1] using (hv _ hT).2,
      by simpa [upperPath,position,path_zero] using hδ⟩
  obtain ⟨R,hR,m,hm,h₂⟩ := h.1.high_seed
  have hr' : r ∈ Ioc 0 S := ⟨h₁,hr.2⟩
  refine ⟨R,hR,m,hm,fun δ hδ => ?_⟩
  have h₃ := h.locate hr' (show (1/2:ℝ) ∈ Ioo 0 1 by constructor <;> norm_num)
    (tendsto_id (x := atTop)) (t := fun T => r*T) (fixed_observation _ tendsto_id)
    (fixed_in_window hr' tendsto_id) hδ
  filter_upwards [h₃,eventually_gt_atTop (0:ℝ),
    (tendsto_id.const_mul_atTop h₁).eventually (eventually_ge_atTop 1)] with T he hT hT'
  exact ⟨_,h₂ _ _ _ (h.pde hT) _ ⟨hT',mul_le_mul_of_nonneg_right hr.2 hT.le⟩ _ he.1.2.ge,he.2⟩

lemma fill_at (hs : s ∈ Ioc 0 S) (hy : y ∈ Ico 0 (upperPath g v s))
    (hT : Tendsto T f atTop) (ht : Tendsto t f (𝓝 s))
    (hm : ∀ᶠ i in f, t i ∈ Icc 0 S) (hz : Tendsto z f (𝓝 y)) (he : 0 < ε) :
    ∀ᶠ i in f, |u (T i) (t i*T i) (z i*T i) - 1| < ε := by
  let X := upperPath g v
  obtain ⟨b,hb,hb'⟩ := position_before h.1 h.lower hs hy.2
  have h₁ : y ∈ Icc (X 0) (X b) :=
    ⟨by simpa [X,upperPath,position,path_zero] using hy.1,hb'.le⟩
  obtain ⟨r,hr,hr'⟩ := intermediate_value_Icc hb.1.le
    (h.cont.mono (Icc_subset_Icc_right (hb.2.le.trans hs.2))) h₁
  have hr₁ := hr.2.trans_lt hb.2
  have hr₂ : r ∈ Icc 0 S := ⟨hr.1,hr₁.le.trans hs.2⟩
  obtain ⟨R,hR,m,hM,hseed⟩ := h.seed hr₂
  obtain ⟨c,hc,hc'⟩ := h.1.cone_filling R hR m hM
  obtain ⟨L,hL,hL'⟩ := hc' ε he
  let D := (s-r)/2
  have hD : 0 < D := half_pos (sub_pos.mpr hr₁)
  have h₂ := hT.eventually (hseed _ (half_pos (mul_pos hc hD)))
  have h₃ := hz.eventually (Metric.ball_mem_nhds _ (half_pos (mul_pos hc hD)))
  have h₄ := ht.eventually (lt_mem_nhds (show r+D < s by unfold D; linarith))
  filter_upwards [hm,h₂,h₃,h₄,hT.eventually (eventually_gt_atTop (0:ℝ)),
    (hT.const_mul_atTop hD).eventually (eventually_ge_atTop L)] with i hi hi' hi'' ht' hp hL''
  obtain ⟨x,hx,hx'⟩ := hi'
  have h₅ : D*T i ≤ t i*T i-r*T i := by
    rw [← sub_mul]; exact mul_le_mul_of_nonneg_right (by linarith) hp.le
  refine hL' _ hp _ _ (h.trace _ hp) (h.flow _ hp) _
    ⟨mul_nonneg hr.1 hp.le,mul_le_mul_of_nonneg_right hr₂.2 hp.le⟩ _ hx _
    ⟨by linarith,mul_le_mul_of_nonneg_right hi.2 hp.le⟩ _ ?_
  rw [Real.dist_eq,← hr'] at hi''
  have h₆ : |z i-x/T i| ≤ c*D := (abs_sub_le _ (upperPath g v r) _).trans
    ((add_le_add hi''.le ((abs_sub_comm _ _).trans_le hx'.le)).trans_eq (add_halves _))
  rw [show z i*T i-x = (z i-x/T i)*T i by rw [sub_mul,div_mul_cancel₀ _ hp.ne'],
    abs_mul,abs_of_pos hp]
  exact (mul_le_mul_of_nonneg_right h₆ hp.le).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h₅ hc.le)

lemma filling (hw : SlowWindow S l r) (hδ : 0 < δ) (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ s ∈ Icc l r, ∀ x ∈ Icc 0 (T*(upperPath g v s-δ)),
      |u T (s*T) x - 1| < ε := by
  let X := upperPath g v
  let I := Icc l r
  let J := Icc 0 (X r)
  have hI : I ⊆ Icc 0 S := Icc_subset_Icc hw.1.le hw.2.2
  have h₁ : ∀ᶠ T : ℝ in atTop, ∀ s ∈ I, ∀ y ∈ J, y ≤ X s-δ →
      |u T (s*T) (y*T)-1| < ε := by
    apply compact_eventually isCompact_Icc
    intro s hs
    apply compact_eventually isCompact_Icc
    intro y hy
    let f := (atTop (α := ℝ) ×ˢ 𝓝[I] s) ×ˢ 𝓝[J] y
    have hT : Tendsto (fun z : (ℝ × ℝ) × ℝ => z.1.1) f atTop := tendsto_fst.comp tendsto_fst
    have ht : Tendsto (fun z : (ℝ × ℝ) × ℝ => z.1.2) f (𝓝[I] s) := tendsto_snd.comp tendsto_fst
    have hz : Tendsto (fun z : (ℝ × ℝ) × ℝ => z.2) f (𝓝 y) :=
      tendsto_snd.mono_right nhdsWithin_le_nhds
    by_cases h₂ : y ≤ X s-δ
    · have h₃ := h.fill_at ⟨hw.1.trans_le hs.1,hs.2.trans hw.2.2⟩
        ⟨hy.1,h₂.trans_lt (sub_lt_self _ hδ)⟩ hT (ht.mono_right nhdsWithin_le_nhds)
        (ht.eventually (eventually_mem_nhdsWithin.mono fun _ hi => hI hi)) hz he
      exact h₃.mono fun _ hp _ => hp
    have h₄ := (((h.cont.mono hI) _ hs).tendsto.comp ht).sub_const δ
    exact (h₄.eventually_lt hz (lt_of_not_ge h₂)).mono fun _ hh hy' => (hh.not_ge hy').elim
  filter_upwards [h₁,eventually_gt_atTop (0:ℝ)] with T hT hp s hs x hx
  have h₂ := (div_le_iff₀' hp).mpr hx.2
  have h₃ : x/T ∈ J := ⟨div_nonneg hx.1 hp.le,(h₂.trans (sub_le_self _ hδ.le)).trans
    (h.strict.monotoneOn (hI hs) (hI (right_mem_Icc.mpr hw.2.1)) hs.2)⟩
  simpa only [div_mul_cancel₀ _ hp.ne'] using hT _ hs _ h₃ h₂

end CommonPath

end FrontSelection
