module

public import Solutions.Support.CommonPosition

/-! # Uniform small-time barriers for monotone traces with a saturated left end -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {S T t H x a b θ R K ε δ : ℝ} {g : Medium} {v : Traces} {u : Fields}

lemma short_gaussian (hH : 0 < H) (hε : 0 < ε) :
    ∃ R > (0:ℝ), ∀ t ∈ Ioc 0 H, ∀ x ≥ R, Real.exp (-(x^2)/(4*t)) < ε := by
  have hf : Tendsto (fun x : ℝ => -(x^2)/(4*H)) atTop atBot := by
    simp_rw [neg_div]
    exact tendsto_neg_atTop_atBot.comp
      ((tendsto_pow_atTop (by decide : 2 ≠ 0)).atTop_div_const (by positivity : 0 < 4*H))
  obtain ⟨R,hR⟩ := ((eventually_gt_atTop 0).and
    ((Real.tendsto_exp_atBot.comp hf).eventually (gt_mem_nhds hε))).exists_forall_of_atTop
  refine ⟨R,(hR R le_rfl).1,fun t ht x hx => lt_of_le_of_lt ?_ (hR x hx).2⟩
  simp only [Function.comp_apply,Real.exp_le_exp,neg_div,neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos (by norm_num) ht.1)
    (mul_le_mul_of_nonneg_left ht.2 (by norm_num))

lemma Trace.heat_left {w : Scalar} (hw : Trace w) (ht : 0 < t) (hε : 0 < ε)
    (hx : x ≤ b) (hh : ∀ y ≤ b, 1-w y ≤ ε) :
    1-heat t w x ≤ Real.exp (-((x-b)^2)/(4*t))+ε := by
  have hd := (const_data 1).sub step_trace.bdd
  have he := (const_data 1).sub (hw.translate b).bdd
  have hi := he.heat_mono (hd.add (const_data ε)) ht (fun y => by
    unfold translateData step
    split
    · simpa using hh (y+b) (by linarith)
    linarith only [hε,(hw.2 (y+b)).1]) (x-b)
  rw [(const_data 1).heat_sub (hw.translate b).bdd ht,heat_const ht,heat_translate,
    sub_add_cancel,hd.heat_add (const_data ε) ht,heat_const ht] at hi
  exact hi.trans (add_le_add (heat_step_lower ht (sub_nonpos.mpr hx)) le_rfl)

lemma Trace.heat_tail {w : Scalar} (hw : Trace w) (ht : 0 < t) (hε : 0 < ε)
    (hx : b ≤ x) (hh : ∀ y ≥ b, w y ≤ ε) :
    heat t w x ≤ Real.exp (-((x-b)^2)/(4*t))+ε := by
  have hi := (hw.translate b).bdd.heat_mono (step_trace.bdd.add (const_data ε)) ht
    (fun y => by
      unfold translateData step
      split
      · linarith only [hε,(hw.2 (y+b)).2]
      simpa using hh (y+b) (by linarith)) (x-b)
  rw [heat_translate,sub_add_cancel,step_trace.bdd.heat_add (const_data ε) ht,heat_const ht] at hi
  exact hi.trans (add_le_add (heat_step_upper ht (sub_nonneg.mpr hx)) le_rfl)

namespace CommonPath
variable (h : CommonPath S g v u)
include h

lemma early_high (hw : UniformLeft v) (hH : 0 < H) (hθ : θ < 1) :
    ∃ x : ℝ, ∀ T > (0:ℝ), ∀ t ∈ Ioc 0 (S*T), t ≤ H → θ ≤ u T t x := by
  have he := half_pos (sub_pos.mpr hθ)
  obtain ⟨b,hb⟩ := (hw.2 _ he).exists
  obtain ⟨R,hR,hr⟩ := short_gaussian hH he
  refine ⟨b-R,fun T hT t ht ht' => ?_⟩
  have hp := h.pde hT
  have h₁ := hp.heat_le (left_mem_Icc.mpr (ht.1.le.trans ht.2)) ht (b-R)
  rw [sub_zero,hp.mild.1] at h₁
  have h₂ := hp.initial.heat_left ht.1 he (sub_le_self b hR.le)
    (fun y hy => by linarith only [(hw.1 _ hT hy),(abs_lt.mp (hb T hT)).1])
  rw [sub_right_comm,sub_self,zero_sub,neg_sq] at h₂
  linarith only [h₁,h₂,hr t ⟨ht.1,ht'⟩ R le_rfl]


lemma initial_tail (hw : UniformLeft v) (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ T in atTop, ∀ y ≥ T*δ+1, v T y ≤ ε := by
  obtain ⟨d,hd,h₁⟩ := h.lower.floor
  have hp := half_pos (mul_pos hd hδ)
  have h₂ := (EReal.coe_lt_coe_iff.mpr (half_lt_self (mul_pos hd hδ))).trans_le (h₁ δ hδ.le)
  have h₃ := mass_price (v := v) (H := lowerCost v) (tendsto_id (x := atTop))
    (fun _ hl => by simp [lowerCost,hl]) hδ h₂
  have h₄ := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hp)
  filter_upwards [h₃,h₄.eventually (gt_mem_nhds hε),eventually_gt_atTop (0:ℝ)] with T ht he hT y hy
  have ha := hw.1 _ hT
  exact (ha hy).trans (((h.trace T hT).antitone_bounds ha _).1.trans
    (ht.trans (by simpa [neg_mul] using he.le)))

lemma early_low (hw : UniformLeft v) (hH : 0 < H) (hδ : 0 < δ) (hθ : 0 < θ) :
    ∀ᶠ T in atTop, ∀ t ∈ Ioc 0 (S*T), t ≤ H → ∀ x, δ ≤ x/T → u T t x < θ := by
  obtain ⟨L,hF⟩ := h.1.extension
  let ε := θ / Real.exp (L*H) / 2
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨R,hR,hr⟩ := short_gaussian hH hε
  filter_upwards [h.initial_tail hw (half_pos hδ) hε,eventually_gt_atTop (0:ℝ),
    (tendsto_id.atTop_mul_const (half_pos hδ)).eventually (eventually_ge_atTop (R+1))]
      with T hi hT hT' t ht ht' x hx
  have hp := h.pde hT
  have hv := (hp.relative hF).upper le_rfl ht x
  rw [sub_zero,hp.mild.1] at hv
  have hx' := (le_div_iff₀ hT).mp hx
  change R+1 ≤ T*(δ/2) at hT'
  have h₁ : R ≤ x-(T*(δ/2)+1) := by linarith only [hx',hT']
  have h₂ := hp.initial.heat_tail ht.1 hε (sub_nonneg.mp (hR.le.trans h₁)) hi
  have h₃ := h₂.trans_lt (add_lt_add_left (hr t ⟨ht.1,ht'⟩ _ h₁) ε)
  have h₄ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht' hF.pos.le)
  refine hv.trans_lt ((mul_lt_mul_of_pos_left h₃ (Real.exp_pos _)).trans_le
    ((mul_le_mul_of_nonneg_right h₄ (add_pos hε hε).le).trans_eq ?_))
  unfold ε
  field_simp
  ring

end CommonPath

end FrontSelection
