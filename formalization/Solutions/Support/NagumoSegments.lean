module

public import Solutions.Support.SwitchComparison

/-! # Segment estimates and admissible paid launches in the Nagumo medium -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

namespace Nagumo

variable {s t B k d h l w : ℝ}

lemma regular (hB : 0 ≤ B) (hk : 0 < k) : Regular (affineCost B k) := by
  refine ⟨k,⟨by simp [affineCost],fun l hl => ?_⟩,hk,.inr ⟨fun l hl => ?_,?_,?_⟩⟩
  · rw [affineCost,ite_eq_left hl,EReal.coe_nonneg]; positivity
  · rw [affineCost,ite_eq_left hl]
    exact EReal.coe_lt_top _
  · apply ((continuous_const (y := B)).add ((continuous_const (y := k)).mul continuous_id)).continuousOn.congr
    intro l hl
    simp only [affineCost,ite_eq_left (show 0 < l from hl),EReal.toReal_coe,Pi.add_apply,Pi.mul_apply,id_eq]
  intro w v hw hwv
  rw [affineCost,affineCost,ite_eq_left (hw.trans_lt hwv)]
  rcases hw.eq_or_lt with he|hp
  · subst w
    rw [ite_eq_right (lt_irrefl _),zero_add,sub_zero,EReal.coe_le_coe_iff]
    exact le_add_of_nonneg_left hB
  rw [ite_eq_left hp,← EReal.coe_add,EReal.coe_le_coe_iff]
  linarith only

lemma linear_le (hs : 0 ≤ s) : 2*s*nagumoRoot s ≤ stepPath nagumo s := by
  have ha := medium (s+1) (by linarith)
  have h := path_linear ((branch _).geometry ha) (by rw [growth_eq]; exact monotoneOn_id) step_floor
    (left_mem_Icc.mpr hs) (by linarith)
  simpa only [stepPath,position,path_zero,zero_add,linear,sub_zero,root_eq] using h

lemma chord_start (hs : 0 < s) (hh : 0 ≤ h) (hw : 0 ≤ w) (he : w^2*s = s^2/2-h) :
    Chord (growth nagumo) 0 s h w := by
  rw [Chord,primitive_zero,primitive_eq,sub_zero,sub_zero]
  refine ⟨hs,hw,he ▸ mul_nonneg (sq_nonneg w) hs.le,he,fun v hv => ?_⟩
  rw [primitive_eq,sub_zero,sub_zero]
  apply le_of_mul_le_mul_left _ hs
  linarith only [congrArg (v * ·) he,
    mul_nonneg (mul_nonneg hs.le hv.1.le) (sub_nonneg.mpr hv.2.le),
    mul_nonneg (sub_nonneg.mpr hv.2.le) hh]

lemma chord_bound (hk : 0 < k) (B : ℝ) (hc : Chord (growth nagumo) t s 0 w) :
    affineEnd B k t + 2*w*(s-t) ≤ affineEnd B k s := by
  have he := hc.2.2.2.1
  rw [primitive_eq,primitive_eq] at he
  unfold affineEnd
  field_simp
  linarith only [he,mul_nonneg (sq_nonneg (k-w)) (sub_nonneg.mpr hc.1.le)]

lemma speed_bound (hk : 0 < k) (hs : 2*qN*k ≤ s) : leastSpeed nagumo s ≤ k+s/k := by
  have hq := pos
  have hp : 0 ≤ s := le_trans (by positivity) hs
  rw [(cubic hp).1.2.2,growth_eq]
  split
  · rename_i he
    have hl : k ≤ qN := by nlinarith
    field_simp
    linarith only [mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ s-qN*k by nlinarith)]
  exact speed_above hp hk

lemma wave_bound (hk : 0 < k) (B : ℝ) (ht : 2*qN*k ≤ t) (hts : t ≤ s) :
    affineEnd B k t + (∫ r in t..s, leastSpeed nagumo r) ≤ affineEnd B k s := by
  have hq := pos
  have hp : 0 < t := lt_of_lt_of_le (by positivity) ht
  have h := medium _ (hp.trans_le hts)
  have ha := h.growth_continuous
  have hc := ((branch _).geometry h).2.2.1
  have ht' : t ∈ Icc 0 s := ⟨hp.le,hts⟩
  have hs' := right_mem_Icc.mpr (hp.le.trans hts)
  have hi := window_integrable ha ht' hs'
  have hh := intervalIntegral.integral_mono_on hts (window_integrable hc ht' hs')
    ((intervalIntegrable_const (c := k)).add (hi.div_const k))
    (fun y hy => by rw [growth_eq]; exact speed_bound hk (ht.trans hy.1))
  rw [intervalIntegral.integral_add intervalIntegrable_const (hi.div_const k),
    intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_div,
    ← primitive_sub ha ht' hs',primitive_eq,primitive_eq] at hh
  unfold affineEnd
  field_simp at hh ⊢
  linarith only [hh]

lemma paid_bound (hB : 0 ≤ B) (hk : 0 < k) (hl : 0 < l)
    (hc : Chord (growth nagumo) 0 s (B+k*l) w) :
    l + 2*w*s ≤ affineEnd B k s ∧
    (s ≤ 2*k^2 → l+2*w*s ≤ stepPath nagumo s) := by
  have he := hc.2.2.2.1
  rw [primitive_zero,primitive_eq,sub_zero,sub_zero] at he
  constructor
  · unfold affineEnd
    field_simp
    linarith only [he,mul_nonneg (sq_nonneg (k-w)) hc.1.le]
  intro hs
  have hr : nagumoRoot s ≤ k := by nlinarith [root_sq hc.1.le]
  apply le_trans _ (linear_le hc.1.le)
  apply le_of_mul_le_mul_left _ (root_pos hc.1)
  linarith only [he,hB,mul_le_mul_of_nonneg_right hr hl.le,
    congrArg (s * ·) (root_sq hc.1.le),mul_nonneg (sq_nonneg (nagumoRoot s-w)) hc.1.le]

end Nagumo

end FrontSelection
