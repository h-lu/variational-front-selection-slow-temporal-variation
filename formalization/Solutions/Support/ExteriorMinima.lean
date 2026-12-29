module

public import Solutions.Support.ExteriorCompact

/-! # Attainment and uniformly positive minimizing half-slopes -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {S s r l h ξ L R : ℝ} {g : Medium} {v : Traces} {u : Fields} {T : ℕ → ℝ}
local notation "X" => upperPath g v
local notation "A" => growth g
local notation "H₀" => subCost v T
local notation "I" => exteriorRate A X H₀
local notation "K" => halfSlopes A X H₀

namespace ExteriorWindow

variable (E : ExteriorWindow S g v u T L R)

lemma glb (hs : E.inside s ξ) :
    (exteriorCosts A X H₀ s ξ).Nonempty ∧ IsGLB (exteriorCosts A X H₀ s ξ) (I s ξ) := by
  obtain ⟨r,h₁,_⟩ := E.competitor hs
  have hn : (exteriorCosts A X H₀ s ξ).Nonempty := ⟨_,r,_,_,h₁,rfl⟩
  refine ⟨hn,isGLB_csInf hn ⟨0,?_⟩⟩
  rintro _ ⟨r,l,h,hv,rfl⟩
  exact (E.hc.action_pos E.ht (E.window hs.1).2 hv (E.top hs)).le

lemma le_action (hs : E.inside s ξ) (hv : Visible X H₀ s ξ r l h) :
    I s ξ ≤ action A s ξ r l h := (E.glb hs).2.1 ⟨r,l,h,hv,rfl⟩

lemma cost_upper (hs : E.inside s ξ) : I s ξ ≤ E.C*(ξ-X s) := by
  obtain ⟨_,hr,h⟩ := E.competitor hs
  exact (E.le_action hs hr).trans h

lemma cost_small (hs : E.inside s ξ) : I s ξ < 2*E.C*E.z := by
  have h := (E.cost_upper hs).trans (mul_le_mul_of_nonneg_left hs.2.2 E.pos.le)
  linarith only [h,mul_pos E.pos E.width]

lemma least (hs : E.inside s ξ) : IsLeast (exteriorCosts A X H₀ s ξ) (I s ξ) := by
  obtain ⟨hn,hi⟩ := E.glb hs
  obtain ⟨a,_,_,ha,h₁⟩ := hi.exists_seq_antitone_tendsto hn
  choose p w d hp hd using (show ∀ i, ∃ p w d,
    Visible X H₀ s ξ p w d ∧ a i = action A s ξ p w d from h₁)
  have hc : ∀ᶠ i in atTop, E.candidate s ξ (p i) (w i) (d i) := by
    filter_upwards [ha.eventually (gt_mem_nhds (E.cost_small hs))] with i he
    exact ⟨hs,hp _,(hd i).symm.trans_le he.le⟩
  obtain ⟨φ,hφ,r,l,h,V,hv,h₂,h₃,_⟩ := E.extract hs tendsto_const_nhds tendsto_const_nhds hc
  have h₄ : V = I s ξ := tendsto_nhds_unique h₃
    ((ha.comp hφ.tendsto_atTop).congr' (Eventually.of_forall fun _ => hd _))
  exact ⟨⟨r,l,h,hv,le_antisymm (E.le_action hs hv) (h₂.trans_eq h₄)⟩,hi.1⟩

lemma cost_pos (hs : E.inside s ξ) : 0 < I s ξ := by
  obtain ⟨r,l,h,e,he⟩ := (E.least hs).1
  exact (E.hc.action_pos E.ht (E.window hs.1).2 e (E.top hs)).trans_eq he.symm

lemma slopes_nonempty (hs : E.inside s ξ) : (K s ξ).Nonempty := by
  obtain ⟨r,l,h,e,he⟩ := (E.least hs).1
  exact ⟨_,r,l,h,e,he.symm,rfl⟩

lemma slopes_compact (hs : E.inside s ξ) : IsCompact (K s ξ) := by
  apply IsSeqCompact.isCompact
  intro k hk
  choose p w d hp ha he using (show ∀ i, ∃ p w d, Visible X H₀ s ξ p w d ∧
    action A s ξ p w d = I s ξ ∧ k i = lineRate s ξ p w from hk)
  have hc : ∀ᶠ i in atTop, E.candidate s ξ (p i) (w i) (d i) :=
    Eventually.of_forall fun _ => ⟨hs,hp _,(ha _).trans_le (E.cost_small hs).le⟩
  obtain ⟨φ,hφ,r,l,h,V,hv,h₂,h₃,h₄,_⟩ := E.extract hs tendsto_const_nhds tendsto_const_nhds hc
  have h₅ : V = I s ξ := tendsto_nhds_unique h₃
    (tendsto_const_nhds.congr' (Eventually.of_forall fun _ => (ha _).symm))
  exact ⟨_,⟨r,l,h,hv,le_antisymm (h₂.trans_eq h₅) (E.le_action hs hv),rfl⟩,
    φ,hφ,h₄.congr' (Eventually.of_forall fun _ => (he _).symm)⟩

lemma paid_start (hs : E.inside s ξ) (he : Emission X H₀ s 0 l h)
    (ha : action A s ξ 0 l h ≤ 2*E.C*E.z) : l < X s-E.ρ := by
  by_contra! hn
  have hl : H₀ l = ↑h := by
    rcases he.2.2 with ⟨hl,rfl⟩|⟨_,_,hj⟩
    · rw [hl,show X 0 = 0 from path_zero _ _ _,E.price.1.1,EReal.coe_zero]
    exact hj
  have hh := (E.gap _ hs.1 _ hn).trans_eq hl
  rw [action,primitive_zero] at ha
  have h₂ : 0 ≤ (ξ-l)^2/(4*(s-0)) := by have := (E.window hs.1).1; positivity
  linarith only [EReal.coe_le_coe_iff.mp hh,ha,h₂,mul_pos E.pos E.width]

def m := min (floorSpeed S (leastSpeed g)/2) (E.ρ/(2*S))

lemma m_pos : 0 < E.m := by
  have h₁ := E.hc.1.geometry.floor.1
  have h₂ := E.margin
  have h₃ := E.hc.1.1
  exact lt_min (by positivity) (by positivity)

lemma slope_lower (hs : E.inside s ξ) {k : ℝ} (hk : k ∈ K s ξ) : E.m ≤ k := by
  obtain ⟨r,l,h,hv,he,rfl⟩ := hk
  have hrs := hv.1.2.1
  have h₁ := E.window hs.1
  rcases hv.1.2.2 with ⟨hl,_⟩|⟨hr,_,_⟩
  · refine (min_le_left _ _).trans ((le_div_iff₀ (by have := sub_pos.mpr hrs; positivity)).mpr ?_)
    linarith only [hl,E.top hs,E.hc.wave_lower (show r ∈ Icc 0 s from ⟨hv.1.1,hrs.le⟩) h₁.2]
  subst r
  have h₂ := E.paid_start hs hv.1 (he.trans_le (E.cost_small hs).le)
  refine (min_le_right _ _).trans (div_le_div₀ (sub_nonneg.mpr hv.2.1)
    (by linarith only [E.top hs,h₂]) (by have := h₁.1; positivity) (by linarith [h₁.2]))

lemma minima : ExteriorMinima A X H₀ L R E.z := by
  refine ⟨E.C,E.pos,E.m,E.m_pos,fun s hs d hd => ?_⟩
  have h₁ : E.inside s (X s+d) := ⟨hs,by rwa [add_sub_cancel_left]⟩
  have hn := E.slopes_nonempty h₁
  have hc := E.slopes_compact h₁
  have h₂ := hc.isClosed.isLeast_csInf hn hc.bddBelow
  exact ⟨E.least h₁,E.cost_pos h₁,by simpa using E.cost_upper h₁,
    h₂,hc.isClosed.isGreatest_csSup hn hc.bddAbove,E.slope_lower h₁ h₂.1⟩

end ExteriorWindow

end FrontSelection
