module

public import Solutions.Support.EarlyLevels
public import Solutions.Support.InteriorFilling

/-! # Uniform finite positions through the initial physical time range -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {S T t a b θ ε L x y z : ℝ} {g : Medium} {v : Traces} {u : Fields}
local notation "X" => upperPath g v

lemma position_between {w : Field} (hc : Continuous (w t)) (hT : 0 < T)
    (hθ : θ ∈ Icc a b) (hl : ∃ z, b ≤ w t z ∧ x-ε < z/T)
    (hu : ∀ z, x+ε ≤ z/T → w t z < a) :
    ∃ r : ℝ, rightmost w θ t = ↑r ∧ |r/T-x| < ε := by
  obtain ⟨z,hz,hz'⟩ := hl
  have he := crosses_between hc ⟨_,hθ.2.trans hz⟩
    (x := (x+ε)*T) (fun w hw => (hu _ ((le_div_iff₀ hT).mpr hw)).trans_le hθ.1)
  refine ⟨_,he.1,abs_lt.mpr ⟨?_,?_⟩⟩
  · have h₁ := div_le_div_of_nonneg_right (he.le_level (hθ.2.trans hz)) hT.le
    linarith only [hz',h₁]
  have h₂ : level w θ t/T < x+ε :=
    lt_of_not_ge fun h => (hu _ h).not_ge (hθ.1.trans_eq he.2.symm)
  linarith only [h₂]

namespace CommonPath
variable (h : CommonPath S g v u)
include h

lemma near_zero (hε : 0 < ε) : ∃ r ∈ Ioc 0 S, X r < ε := by
  have hS := h.1.1
  have he : ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioc 0 S := Ioc_mem_nhdsGT hS
  have ht : Tendsto id (𝓝[>] (0:ℝ)) (𝓝[Icc 0 S] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_id.mono_left nhdsWithin_le_nhds,
      he.mono fun _ hr => Ioc_subset_Icc_self hr⟩
  have hh := (h.cont 0 (left_mem_Icc.mpr hS.le)).tendsto.comp ht
  have hz : X 0 = 0 := path_zero _ _ _
  rw [hz] at hh
  exact (he.and (hh.eventually (gt_mem_nhds hε))).exists

lemma origin (hb : b ∈ Ioo (0:ℝ) 1) :
    ∃ L ≥ (1:ℝ), ∀ T > (0:ℝ), ∀ t ∈ Icc L (S*T), b ≤ u T t 0 := by
  obtain ⟨R,hR,m,hm,h₁⟩ := h.2.1
  obtain ⟨c,hc,L,hL,h₂⟩ := h.1.seed_speed hR hm hb
  refine ⟨max 1 L,le_max_left _ _,fun T hT t ht => ?_⟩
  have h₃ := (le_max_right _ _).trans ht.1
  have ht' : t ∈ Icc (0+L) (S*T) := by rw [zero_add]; exact ⟨h₃,ht.2⟩
  have hp := h.pde hT
  have h₄ : Seed (u T) 0 0 R m := by simpa [Seed,hp.mild.1] using (h₁ _ hT).2
  exact h₂ _ _ _ hp _ (left_mem_Icc.mpr ((hL.le.trans h₃).trans ht.2)) _ h₄ _ ht' 0
    (by rw [sub_self,abs_zero,sub_zero]; exact mul_nonneg hc.le (hL.le.trans h₃))

lemma late_levels (hab : Heights a b) :
    ∃ L ≥ (1:ℝ), PositionOn u X a b (fun T => Icc L (S*T)) := by
  obtain ⟨L,hL,ho⟩ := h.origin (show b ∈ Ioo (0:ℝ) 1 from ⟨hab.1.trans_le hab.2.1,hab.2.2⟩)
  refine ⟨L,hL,fun ε hε => ?_⟩
  obtain ⟨r,hr,hr'⟩ := h.near_zero (half_pos hε)
  have hh := h.filling (show SlowWindow S r S from ⟨hr.1,hr.2,le_rfl⟩)
    (half_pos hε) (sub_pos.mpr hab.2.2)
  filter_upwards [hh,h.outside hε hab.1,eventually_gt_atTop (0:ℝ)]
    with T hi hu hT θ hθ t ht
  have ht₁ := Icc_subset_Icc_left hL ht
  have ht₂ : t ∈ Ioc 0 (S*T) := ⟨zero_lt_one.trans_le ht₁.1,ht.2⟩
  refine position_between ((h.pde hT).joint.slice ht₂) hT hθ ?_
    (fun _ hz => (le_abs_self _).trans_lt (hu t ht₁ _ hz))
  by_cases he : X (t/T) < ε
  · exact ⟨0,ho T hT t ht,by rw [zero_div]; linarith only [he]⟩
  have hs := div_mem_window hT (Ioc_subset_Icc_self ht₂)
  have hl : r ≤ t/T := le_of_not_gt fun h₀ => he
    (((h.strict hs (Ioc_subset_Icc_self hr) h₀).trans hr').trans (half_lt_self hε))
  let z := T*(X (t/T)-ε/2)
  have hz : 0 ≤ z := mul_nonneg hT.le (by linarith only [not_lt.mp he,hε])
  have h₁ := hi _ ⟨hl,hs.2⟩ z ⟨hz,le_rfl⟩
  rw [div_mul_cancel₀ _ hT.ne'] at h₁
  exact ⟨z,by linarith only [(abs_lt.mp h₁).1],by unfold z; rw [mul_div_cancel_left₀ _ hT.ne']; linarith⟩


lemma uniform : UniformPosition S v u X := by
  intro a b hab
  obtain ⟨L,hL,hp⟩ := h.late_levels hab
  have hL' := zero_lt_one.trans_le hL
  refine ⟨⟨_,hL',hp⟩,?_⟩
  intro hw
  obtain ⟨x,hx⟩ := h.early_high hw hL' hab.2.2
  intro ε hε
  obtain ⟨r,hr,hr'⟩ := h.near_zero (half_pos hε)
  filter_upwards [hp ε hε,h.early_low hw hL' hε hab.1,eventually_gt_atTop (0:ℝ),
    (tendsto_id.const_mul_atTop hr.1).eventually (eventually_ge_atTop L),
    (tendsto_id.const_mul_atTop (half_pos hε)).eventually (eventually_gt_atTop (-x))]
    with T hi hj hT h₁ h₂ θ hθ t ht
  rcases le_total L t with hl|hl
  · exact hi θ hθ t ⟨hl,ht.2⟩
  have hs := div_mem_window hT (Ioc_subset_Icc_self ht)
  have h₃ := h.strict.monotoneOn hs (Ioc_subset_Icc_self hr) ((div_le_iff₀ hT).mpr (hl.trans h₁))
  have h₄ : 0 < X (t/T) :=
    path_pos h.1.geometry h.lower.floor ⟨div_pos ht.1 hT,hs.2⟩
  refine position_between ((h.pde hT).joint.slice ht) hT hθ ⟨x,hx T hT t ht hl,?_⟩
    (fun y hy => hj t ht hl y (by linarith only [h₄,hy]))
  change -x < ε/2*T at h₂
  have h₅ : -(ε/2) < x/T := (lt_div_iff₀ hT).mpr (by linarith only [h₂])
  linarith only [h₃,hr',h₅]

end CommonPath

end FrontSelection
