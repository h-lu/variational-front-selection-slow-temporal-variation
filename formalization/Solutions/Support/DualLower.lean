module

public import Solutions.Support.JoinWeight
public import Solutions.Support.Terminal

/-! # A dual test for every emission, including those crossing the front -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {s r t ξ l h k S L R : ℝ} {g : Medium} {v : Traces} {u : Fields} {T : ℕ → ℝ}
local notation "X" => upperPath g v
local notation "A" => growth g
local notation "H₀" => subCost v T
local notation "I" => exteriorRate A X H₀

namespace ExteriorWindow

variable (E : ExteriorWindow S g v u T L R)
include E

lemma paid_below (e : Emission X H₀ s r l h) :
    ∃ h' ≤ h, Launch (lowerCost v) r (l-X r) h' := by
  have he := (e.shift (show X 0 = 0 from path_zero _ _ _)).2
  rcases he with ⟨hz,hh⟩|⟨hr,hl,hp⟩
  · exact ⟨h,le_rfl,.inl ⟨hz,hh⟩⟩
  have h₁ := (E.ht.lower_bound E.hc.lower hl).trans_eq hp
  have h₂ := cost_real E.hc.lower.general.1 hl.le (h₁.trans_lt (EReal.coe_lt_top _))
  exact ⟨_,EReal.coe_le_coe_iff.mp (h₂.symm.trans_le h₁),.inr ⟨hr,hl,h₂⟩⟩

lemma prefix_test (e : Emission X H₀ s r l h) (hs : s ≤ S)
    (ht : t ∈ Ioo r s) (hk : 0 ≤ k) (hl : l+2*k*(t-r) ≤ X t)
    (hline : ∀ y ∈ Icc r t, X y+2*k*(t-y) ≤ X t) :
    ∃ w, Weight r t w ∧ k ≤ w t ∧ 0 ≤ h + dualPayoff A X t (X t) r l w := by
  obtain ⟨h',hh',hL⟩ := E.paid_below e
  have ht' := ht.2.le.trans hs
  have h₁ : l ≤ X t := le_trans (le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg zero_le_two hk) (sub_nonneg.mpr ht.1.le))) hl
  let B := raisedGraph X r t l (X t)
  have he : PathObstacle S A (leastSpeed g) (lowerCost v) r t 0 (l-X r) h' B := by
    refine ⟨E.hc.1.geometry,E.hc.lower,e.1,ht.1,ht',le_rfl,hL,?_,?_,?_⟩
    · rw [show B r = l from raisedGraph_left _ _ _ _ _,shifted,zero_mul,add_zero]
      change l = X r+(l-X r)
      ring
    · intro y hy
      simp [B,raisedGraph,hy.1.ne',shifted,upperPath,position]
      rintro rfl; rfl
    change X r + (l-X r) ≤ X t
    rw [add_sub_cancel]
    exact h₁
  have h₂ := (e.shift (show X 0 = 0 from path_zero _ _ _)).1
  obtain ⟨_,hw,_,_,hp⟩ := terminal_pay ht.1 (E.hc.growth_on e.1 ht')
    (E.hc.strict.monotoneOn.mono (Icc_subset_Icc e.1 ht'))
    ⟨_,E.hc.lip.choose_spec.mono (Icc_subset_Icc e.1 ht')⟩ h₂ le_rfl h₁
  refine ⟨_,hw,?_,?_⟩
  · unfold halfSlope
    rw [he.data.hullD_right]
    apply (le_div_iff₀ zero_lt_two).mpr
    apply he.data.glb.2
    rintro _ ⟨y,hy,rfl⟩
    refine (le_div_iff₀ (sub_pos.mpr hy.2)).mpr ?_
    rw [show B t = X t from raisedGraph_right _ ht.1 _ _]
    rcases hy.1.eq_or_lt with rfl|hr
    · rw [show B r = l from raisedGraph_left _ _ _ _ _]
      linarith only [hl]
    rw [show B y = X y from raisedGraph_eq _ _ _ _ _ ⟨hr,hy.2⟩]
    linarith only [hline y (Ico_subset_Icc_self hy)]
  · have h₃ := he.energy
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_div,zero_mul] at h₃
    rw [hp]
    exact h₃.trans (add_le_add hh' le_rfl)

lemma dual_lower (hs : E.inside s ξ) (e : Emission X H₀ s r l h) :
    I s ξ ≤ dual A X s ξ r l h := by
  have h₀ := (E.window hs.1).2
  have h₁ := e.2.1
  have h₂ := (e.shift (show X 0 = 0 from path_zero _ _ _)).1
  rcases lt_or_ge l ξ with hl|hl
  · by_cases hv : Visible X H₀ s ξ r l h
    · rw [E.straight_dual h₀ hv]
      exact E.le_action hs hv
    have hi := Icc_subset_Icc e.1 h₀
    obtain ⟨t,ht,k,hk,he,hh,hh',hz⟩ := final_contact e (E.hc.cont.mono hi)
      (E.hc.strict.monotoneOn.mono hi) h₂ hl (E.top hs) hv
    obtain ⟨w,hw,hw',hp⟩ := E.prefix_test e h₀ ht hk.le hh hh'
    obtain ⟨q,hq,hq'⟩ := hw.append_payoff ht.1 ht.2 hk.le hw' (E.hc.growth_on e.1 h₀)
      (E.hc.ac e.1 h₁ h₀) l ξ
    refine (E.le_action hs hz).trans (le_trans ?_ (E.le_dual h₀ e hq ξ))
    have h₃ : lineRate s ξ t (X t) = k :=
      (div_eq_iff (mul_pos zero_lt_two (sub_pos.mpr ht.2)).ne').mpr (by linarith only [he])
    rw [hq',E.hc.pay_const hz.1.1 ht.2 h₀,action_eq ht.2,h₃]
    linarith only [hp,congrArg (k * ·) he]
  have h₃ : H₀ l = ↑h := by
    rcases e.2.2 with ⟨hr,_⟩|⟨_,_,he⟩
    · have h₃ := E.hc.strict ⟨e.1,h₁.le.trans h₀⟩
        (Ioc_subset_Icc_self (E.window hs.1)) h₁
      exact False.elim (by linarith [E.top hs])
    exact he
  have h₄ := EReal.coe_le_coe_iff.mp ((E.gap s hs.1 l
    (by linarith [E.top hs,E.margin])).trans_eq h₃)
  have h₅ := E.le_dual h₀ e (constant_weight r s le_rfl) ξ
  rw [E.hc.pay_const e.1 h₁ h₀] at h₅
  have h₆ := E.hc.1.geometry.window.mono (left_mem_Icc.mpr E.hc.1.1.le)
    ⟨e.1,h₁.le.trans h₀⟩ e.1
  rw [primitive_zero] at h₆
  linarith only [E.cost_small hs,mul_pos E.pos E.width,h₄,h₅,h₆]

lemma dual_glb (hs : E.inside s ξ) :
    IsGLB (dualCosts A X H₀ s ξ) (I s ξ) := by
  constructor
  · rintro _ ⟨r,l,h,e,rfl⟩
    exact E.dual_lower hs e
  obtain ⟨r,l,h,e,he⟩ := (E.least hs).1
  exact fun _ hy => hy ⟨r,l,h,e.1,he.trans (E.straight_dual (E.window hs.1).2 e).symm⟩

end ExteriorWindow

end FrontSelection
