module

public import Solutions.Support.RegularCost

/-! # A quantitative strict gain for slow paid chords -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {a c : Scalar} {S r s u t k h b d l y : ℝ} {H : Cost}

lemma Chord.reduced_cap (C : Chord a r s h k) (A : GrowthWindow S a)
    (hr : 0 ≤ r) (hs : s ≤ S) (hh : 0 < h) (hkd : k < d) :
    ∃ b ∈ Ico 0 h, cap a r s b ≤ d^2 ∧ (b = 0 ∨ cap a r s b = d^2) := by
  let F := fun v => primitive a v - primitive a r - d^2*(v-r)
  have hc : ContinuousOn F (Icc r s) :=
    (((primitive_continuous A.cont).mono (Icc_subset_Icc hr hs)).sub continuousOn_const).sub
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  obtain ⟨v,hv,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr C.1.le) hc
  have h0 : F r = 0 := by simp [F]
  have hb := h0.symm.trans_le (hm (left_mem_Icc.mpr C.1.le))
  have hlt : F v < h := by
    rcases hv.1.eq_or_lt with e|e
    · rwa [← e,h0]
    have hd := mul_lt_mul_of_pos_right (sq_lt_sq' (by linarith [C.2.1]) hkd)
      (sub_pos.mpr e)
    unfold F
    linarith only [C.prefix_bound hh.le hv,hd]
  have hle : cap a r s (F v) ≤ d^2 := by
    apply A.cap_le hr C.1 hs hb
    intro x hx
    have hx' : F x ≤ F v := hm (Ioc_subset_Icc_self hx)
    unfold F at *
    linarith only [hx']
  refine ⟨F v,⟨hb,hlt⟩,hle,?_⟩
  rcases hv.1.eq_or_lt with e|e
  · exact .inl (e ▸ h0)
  right
  have hv' : (primitive a v - primitive a r - F v) / (v-r) ≤ cap a r s (F v) :=
    (A.cap_lub hr C.1 hs hb).1 ⟨v,⟨e,hv.2⟩,rfl⟩
  apply le_antisymm hle
  apply le_trans _ hv'
  rw [le_div_iff₀ (sub_pos.mpr e)]
  unfold F
  exact (by ring : _ = _).le

lemma Chord.gain (C : Chord a r s h k) (A : GrowthWindow S a)
    (hr : 0 ≤ r) (hs : s ≤ S) (hkd : k < d) (hb : b ∈ Ico 0 h)
    (hc : cap a r s b ≤ d^2) (hl : d*(l-y) ≤ h-b) :
    l + 2*k*(s-r) < y + effective a r s b := by
  have hd := C.2.1.trans_lt hkd
  have ha : b ∈ Icc 0 (primitive a s - primitive a r) := ⟨hb.1,hb.2.le.trans C.affordable⟩
  let w := paidSlope a r s b
  have hi : IntervalIntegrable w volume r s := A.paid_int hr C.1 hs hb.1
  have hs' := A.sqrt_int hr C.1 hs ha
  have hw : ∀ᵐ v ∂volume.restrict (Icc r s), w v - k^2 ≤ (d+k)*(Real.sqrt (w v)-k) := by
    filter_upwards [C.slope_eq A hr hs (hb.1.trans hb.2.le),A.paid_anti hr C.1 hs hb.1 hb.2.le,
      A.paid_bounds hr C.1 hs ha] with v he hlo hhi
    have h₁ : k ≤ Real.sqrt (w v) := Real.le_sqrt_of_sq_le (he ▸ hlo)
    have h₂ : Real.sqrt (w v) ≤ d := Real.sqrt_le_iff.mpr ⟨hd.le,hhi.2.trans hc⟩
    have h₃ : 0 ≤ w v := hhi.1
    nlinarith only [Real.sq_sqrt h₃,mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr h₁)]
  have hI := intervalIntegral.integral_mono_ae_restrict C.1.le
    (hi.sub intervalIntegrable_const) ((hs'.sub intervalIntegrable_const).const_mul _) hw
  unfold w at hI
  rw [intervalIntegral.integral_sub (A.paid_int hr C.1 hs hb.1) intervalIntegrable_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_sub hs' intervalIntegrable_const,
    intervalIntegral.integral_const,intervalIntegral.integral_const,smul_eq_mul,smul_eq_mul,
    A.paid_mass hr C.1 hs hb.1] at hI
  have he : 2*(h-b) ≤ (d+k)*(effective a r s b - 2*k*(s-r)) := by
    unfold effective
    linarith only [hI,C.budget]
  have hpos := pos_of_mul_pos_right ((mul_pos (by norm_num) (sub_pos.mpr hb.2)).trans_le he)
    (add_nonneg hd.le C.2.1)
  have hx := mul_lt_mul_of_pos_right (show d+k < 2*d by linarith only [hkd]) hpos
  apply lt_of_mul_lt_mul_left _ hd.le
  linarith only [hx,hl,he]

lemma Chord.improve (C : Chord a 0 s h k) (A : GrowthWindow S a)
    (hs : s ≤ S) (hH : RegularWith H d) (hl : 0 < l) (he : H l = ↑h) (hkd : k < d) :
    ∃ y b, Launch H 0 y b ∧ b ∈ Icc 0 (primitive a s - primitive a 0) ∧
      (y ≠ 0 → d^2 ≤ cap a 0 s b) ∧ l + 2*k*(s-0) < y + effective a 0 s b := by
  have hle := regular_lower hH hl.le
  rw [he,EReal.coe_le_coe_iff] at hle
  have hh := (mul_pos hH.2.1 hl).trans_le hle
  obtain ⟨b,hb,hc,heq⟩ := C.reduced_cap A le_rfl hs hh hkd
  obtain ⟨y,hy,hly,hy'⟩ := hH.reduce_price hl he hb.2
  have hg := C.gain A le_rfl hs hkd hb hc hly
  have ha := hb.2.le.trans C.affordable
  rcases hy' with rfl|⟨hyp,hp⟩
  · have hh' := hb.1.trans ha
    exact ⟨0,0,.inl ⟨rfl,rfl⟩,⟨le_rfl,hh'⟩,fun h => (h rfl).elim,
      hg.trans_le (add_le_add le_rfl ((A.effective_strict le_rfl C.1 hs).antitoneOn
        ⟨le_rfl,hh'⟩ ⟨hb.1,ha⟩ hb.1))⟩
  have hby := regular_lower hH hyp.le
  rw [hp,EReal.coe_le_coe_iff] at hby
  have hb0 := (mul_pos hH.2.1 hyp).trans_le hby
  exact ⟨y,b,.inr ⟨rfl,hyp,hp⟩,⟨hb.1,ha⟩,fun _ =>
    (heq.resolve_left hb0.ne').ge,hg⟩

end FrontSelection
