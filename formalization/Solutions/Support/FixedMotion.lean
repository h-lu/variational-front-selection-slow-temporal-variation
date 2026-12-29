module

public import Solutions.Support.Axis
public import Solutions.Support.SelectionLaw
public import Solutions.Support.ZeroRate
public import Solutions.Support.RateCriterion
public import Solutions.Costs

/-! # The finite and infinite decay-rate alternatives on the whole axis -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {S s r : ℝ} {g : Medium} {v : Scalar} {u : Fields} {k j : EReal}

lemma rate_cost_regular (hk : 0 < k) : Regular (rateCost k) := by
  cases k using EReal.rec with
  | bot => exact (not_lt_bot hk).elim
  | top => rw [rate_top]; exact ⟨1,step_regular one_pos⟩
  | coe x => exact ⟨x,rate_regular (EReal.coe_pos.mp hk)⟩

lemma Trace.regular_tails (hv : Trace v) (hk : 0 < lowerRate v) : RegularTails (fixed v) := by
  obtain ⟨_,hj,h₁,h₂⟩ := fixed_costs v hv
  exact ⟨(rate_cost_regular hk).transfer h₁.symm,(rate_cost_regular (hk.trans_le hj)).transfer h₂.symm⟩

lemma Trace.upper_eq (hv : Trace v) (g : Medium) :
    upperPath g (fixed v) = ratePath g (lowerRate v) :=
  position_congr g ((fixed_costs v hv).2.2.1.mono Ioi_subset_Ici_self)

lemma Trace.lower_eq (hv : Trace v) (g : Medium) :
    lowerPath g (fixed v) = ratePath g (upperRate v) :=
  position_congr g ((fixed_costs v hv).2.2.2.mono Ioi_subset_Ici_self)

lemma GlobalMedium.accumulated (hg : GlobalMedium g) (hs : 0 ≤ s) (ha : growth g s ≠ 0) :
    0 < primitive (growth g) (s+1) := by
  have hS : 0 < s+1 := by linarith
  have h := (hg _ hS).geometry.window
  have ht := right_mem_Icc.mpr hS.le
  have hs' : s ∈ Icc 0 (s+1) := ⟨hs,(lt_add_one _).le⟩
  apply (h.prim_nonneg ht).lt_of_ne
  intro he
  have h₁ (x) (hx : x ∈ Icc 0 (s+1)) : primitive (growth g) x = 0 :=
    le_antisymm ((h.mono hx ht hx.2).trans_eq he.symm) (h.prim_nonneg hx)
  have hd := (hasDerivWithinAt_const s (Icc 0 (s+1)) (0:ℝ)).congr h₁ (h₁ _ hs')
  have hu := uniqueDiffOn_Icc hS s hs'
  exact ha (((primitive_deriv h.cont hs').derivWithin hu).symm.trans (hd.derivWithin hu))

namespace GlobalMedium

variable (hg : GlobalMedium g)
include hg

lemma rate_positive (h₀ : ∃ s ≥ (0:ℝ), growth g s ≠ 0) (hv : Seeded v)
    (hu : ∀ S > (0:ℝ), Evolves S g (fixed v) u) (h : OneHeight u (Ioi 0)) :
    0 < lowerRate v := by
  obtain ⟨s,hs,ha⟩ := h₀
  obtain ⟨θ,hθ,ht⟩ := h
  have hS : 0 < s+2 := by linarith
  obtain ⟨x,hx⟩ := ht (s+2) hS
  refine (fixed_costs v hv.1).1.lt_of_ne (fun he => ?_)
  have h₁ := hv.zero_rate (hg _ hS) (hu _ hS) he.symm (right_mem_Ioc.mpr hS)
    (show s+1 ∈ Ioo 0 (s+2) by constructor <;> linarith) (hg.accumulated hs ha) hθ
  exact EReal.coe_ne_top x (hx.limsup_eq.symm.trans h₁)

lemma rate_necessary (h₀ : ∃ s ≥ (0:ℝ), growth g s ≠ 0) (hv : Seeded v)
    (hu : ∀ S > (0:ℝ), Evolves S g (fixed v) u) (h : OneHeight u (Ioi 0)) :
    RateCriterion g v := by
  have hk := hg.rate_positive h₀ hv hu h
  refine ⟨hk,?_⟩
  rcases (fixed_costs v hv.1).2.1.eq_or_lt with he|he
  · exact .inl he
  right
  apply (hg.step_iff hk).mp
  apply hg.common hk he
  intro s hs
  have hS : 0 < s+1 := lt_add_of_le_of_pos hs one_pos
  have ht : OneHeight u (Ioc 0 (s+1)) := by
    obtain ⟨θ,hθ,ht⟩ := h
    exact ⟨θ,hθ,fun r hr => ht _ hr.1⟩
  have ha := ((hg _ hS).criterion hv.family (hv.1.regular_tails hk) (hu _ hS)).mp ht
  rw [← hv.1.upper_eq,← hv.1.lower_eq]
  exact (ha (show s ∈ Icc 0 (s+1) from ⟨hs,(lt_add_one _).le⟩)).symm

lemma fixed_agreement (hv : Trace v) (h : RateCriterion g v) (S : ℝ) :
    Agreement S g (fixed v) := by
  unfold Agreement
  rw [hv.lower_eq,hv.upper_eq]
  rcases h.2 with he|he
  · rw [he]; exact fun _ _ => rfl
  have hj := (fixed_costs v hv).2.1
  exact fun s hs => ((hg.step_iff (h.1.trans_le hj)).mpr (he.trans hj) hs.1).trans
    (((hg.step_iff h.1).mpr he) hs.1).symm

lemma fixed_flow (hv : Seeded v) (hu : ∀ S > (0:ℝ), Evolves S g (fixed v) u)
    (h : RateCriterion g v) (hS : 0 < S) : CommonPath S g (fixed v) u :=
  ⟨hg _ hS,hv.family,hv.1.regular_tails h.1,hu _ hS,hg.fixed_agreement hv.1 h S⟩

lemma fixed_heights (hv : Seeded v) (hu : ∀ S > (0:ℝ), Evolves S g (fixed v) u)
    (h : RateCriterion g v) : AllHeights u (Ioi 0) (ratePath g (lowerRate v)) := by
  rw [← hv.1.upper_eq]
  exact fun _ hθ _ hs => (hg.fixed_flow hv hu h hs).all_heights _ hθ _ (right_mem_Ioc.mpr hs)

end GlobalMedium

end FrontSelection
