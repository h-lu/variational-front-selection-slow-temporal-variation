module

public import Solutions.Support.InitialBudget
public import Solutions.Support.SmoothedPrice

/-! # Uniform decay of an interval of initial values including the far tail -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {ι : Type*} {f : Filter ι} {T : ι → ℝ} {V : ι → Scalar}
  {S d η σ r s l p : ℝ} {a c F : Scalar} {H : Cost}

structure PricedTrace (f : Filter ι) (T : ι → ℝ) (η : ℝ) (H : Cost) (V : ι → Scalar) : Prop where
  scales : Tendsto T f atTop
  trace : ∀ᶠ i in f, Trace (V i)
  price : ∀ l ≥ (0:ℝ), ∀ p : ℝ, (p:EReal) < H (l+η) →
    ∀ᶠ i in f, ∀ y ≥ T i*l, V i y ≤ Real.exp (-(T i)*p)

def aheadTrace (F : Scalar) (u : Fields) (T : ℝ) : Scalar :=
  fun y => u T 1 (y + T*F (1/T))

lemma exp_loss {δ : ℝ} (hδ : 0 < δ) (C : ℝ) :
    Tendsto (fun T : ℝ => Real.exp (C - T*δ)) atTop (𝓝 0) :=
  by
    apply Real.tendsto_exp_atBot.comp (f := fun T => C - T*δ)
    refine tendsto_atBot.mpr fun r => ?_
    filter_upwards [eventually_ge_atTop ((C-r)/δ)] with t ht
    linarith only [(div_le_iff₀ hδ).mp ht]

namespace MovingWall

variable (h : MovingWall S a c H d η σ F)
include h

lemma prepared [f.NeBot] {v : Traces} {u : Fields} {g : Medium}
    (hg : Admissible S g) (hv : ∀ t > (0:ℝ), Trace (v t)) (hu : Evolves S g v u)
    (hT : Tendsto T f atTop)
    (hh : ∀ l > (0:ℝ), H l ≤ liminf (fun i => scaleCost v (T i) l) f) :
    PricedTrace f T η H (aheadTrace F u ∘ T) := by
  have ht := (hT.const_mul_atTop hg.1).eventually (eventually_gt_atTop (1:ℝ))
  have hp := hT.eventually (eventually_gt_atTop (0:ℝ))
  refine ⟨hT,?_,?_⟩
  · filter_upwards [ht,hp] with i hi hi'
    have p := (hu _ hi').regular hg hi' (hv _ hi')
    exact ⟨((p.joint.slice ⟨one_pos,hi.le⟩).comp (continuous_id.add continuous_const)).aemeasurable,
      fun _ => p.range _ ⟨zero_le_one,hi.le⟩ _⟩
  intro x hx y hy
  filter_upwards [ht,hp,smoothed_price hg hv hu h.regular.general hT hh
    (add_pos_of_nonneg_of_pos hx h.margin) hy] with i hi hi' hi'' w hw
  have p := (hu _ hi').regular hg hi' (hv _ hi')
  have h₁ := h.start (Ioo_subset_Icc_self (start_slow hi' hi))
  exact ((p.far_lub ⟨zero_le_one,hi.le⟩ (T i*(x+η))).1
    ⟨w+T i*F (1/T i),by rw [mem_Ici,mul_add]; exact add_le_add hw (mul_le_mul_of_nonneg_left h₁ hi'.le),rfl⟩).trans hi''

lemma paid_vanish (hT : Tendsto T f atTop) (hp : 0 ≤ p)
    (hv : ∀ᶠ i in f, Trace (V i))
    (hi : ∀ᶠ i in f, ∀ y > 0, V i y ≤ Real.exp (-(T i)*(p+d*η/4)))
    (hz : p = primitive a S ∨ (0 < l ∧ H l = ↑p ∧ ∀ᶠ i in f, ∀ y > T i*l, V i y = 0)) :
    HeatVanishes f T S F a σ V 0 := by
  obtain ⟨L,hL⟩ := h.lip
  have hδ : 0 < d*η/8 := by have := h.cost.2.1; have := h.margin; positivity
  intro ε hε
  have hl := (exp_loss hδ ((L:ℝ)^2/4)).comp hT
  have hz' : ∀ᶠ i in f, p = primitive a S ∨ (0 < l ∧ H l = ↑p ∧ ∀ y > T i*l, V i y = 0) := by
    rcases hz with h|⟨h₁,h₂,h₃⟩
    · exact Eventually.of_forall fun _ => .inl h
    exact h₃.mono fun _ he => .inr ⟨h₁,h₂,he⟩
  filter_upwards [hv,hi,hz',hl.eventually (gt_mem_nhds hε),hT.eventually (eventually_gt_atTop 0),
    (hT.const_mul_atTop h.geo.1).eventually (eventually_gt_atTop 1)] with i hv' hi' hz' he ht ht'
  obtain ⟨K,hK⟩ := small_coeff ht ht' h.geo.2.1 h.lip σ
  refine small_of_bound ht hK hv'.bdd.half (source_zero _ _) ?_
  intro u hu t hti x hx
  refine lt_of_le_of_lt ?_ he
  rcases hti.1.eq_or_lt with h₀|h₀
  · rw [← h₀,hu.start,oddPart_pos _ hx]
    refine (hi' x hx).trans (Real.exp_le_exp.mpr ?_)
    nlinarith only [mul_nonneg ht.le hp,mul_nonneg ht.le hδ.le,sq_nonneg (L:ℝ)]
  let s := t/T i
  have hs : s ∈ Ioc 0 S := ⟨div_pos (one_pos.trans h₀) ht,(div_le_iff₀ ht).mpr hti.2⟩
  have hr : 1/T i < s := div_lt_div_of_pos_right h₀ ht
  have he' : s*T i = t := div_mul_cancel₀ _ ht.ne'
  have hu' := hu.restrict (he'.trans_le hti.2)
  rw [← he']
  rcases hz' with e|⟨h₁,h₂,h₃⟩
  · have hq := (h.geo.window.mono (Ioc_subset_Icc_self hs)
      (right_mem_Icc.mpr h.geo.1.le) hs.2).trans_eq e.symm
    exact h.initial_step ht hs hr hu' hv'.bdd.half (fun _ _ => (hv'.2 _).1)
      (constant_weight _ _ le_rfl) hL (budget_zero hq 0) hi' (.inl rfl) x hx
  obtain ⟨k,hk,hk'⟩ := h.budget hs h₁ h₂
  exact h.initial_step ht hs hr hu' hv'.bdd.half (fun _ _ => (hv'.2 _).1)
    hk hL hk' hi' (.inr h₃) x hx

end MovingWall

end FrontSelection
