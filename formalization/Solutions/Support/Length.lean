module

public import Solutions.Support.Mass

/-! # Finite covers and comparison of logarithmic costs -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

/-- Mass on windows of length L. There is no regularity requirement at their endpoints. -/
def windowMass (v : Scalar) (L x : ℝ) : ℝ≥0∞ :=
  ⨆ w : ℝ, ⨆ _ : x ≤ w, mass v (Icc w (w+L))

lemma mass_le_windowMass (v : Scalar) {w x : ℝ} (L : ℝ) (h : x ≤ w) :
    mass v (Icc w (w+L)) ≤ windowMass v L x :=
  le_iSup₂ (f := fun w (_ : x ≤ w) => mass v (Icc w (w+L))) w h

lemma mass_cover (v : Scalar) {w L x : ℝ} (hL : 0 < L) (hw : x ≤ w) (n : ℕ) :
    mass v (Icc w (w+n*L)) ≤ n * windowMass v L x := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    have h : w ≤ w+n*L := le_add_of_nonneg_right (by positivity)
    rw [Nat.cast_succ, Nat.cast_succ, add_mul, one_mul, ← add_assoc, add_mul, one_mul,
      ← Icc_union_Icc_eq_Icc h (le_add_of_nonneg_right hL.le)]
    exact (lintegral_union_le _ _ _).trans
      (add_le_add ih (mass_le_windowMass v L (hw.trans h)))

lemma windowMass_cover {L K : ℝ} (hL : 0 < L) (hK : 0 < K) :
    ∃ C > (0 : ℝ), ∀ (v : Scalar) (x : ℝ),
      windowMass v K x ≤ ENNReal.ofReal C * windowMass v L x := by
  obtain ⟨n,hn⟩ := exists_nat_gt (K/L)
  refine ⟨n, (div_pos hK hL).trans hn, ?_⟩
  intro v x
  rw [ENNReal.ofReal_natCast]
  refine iSup_le fun w => iSup_le fun hw => le_trans ?_ (mass_cover v hL hw n)
  exact lintegral_mono_set (Icc_subset_Icc le_rfl
    (add_le_add_right ((div_lt_iff₀ hL).mp hn).le _))

lemma negLog_mul_ofReal {C T : ℝ} (hT : 0 < T) (hC : 0 < C) (m : ℝ≥0∞) :
    negLog T (ENNReal.ofReal C * m) = negLog T m + ↑(-Real.log C / T) := by
  unfold negLog
  rw [ENNReal.log_mul_add, ENNReal.log_ofReal_of_pos hC]
  cases ENNReal.log m with
  | top => simp [EReal.coe_mul_bot_of_pos (inv_pos.mpr hT)]
  | bot => simp [EReal.coe_mul_top_of_pos (inv_pos.mpr hT)]
  | coe a =>
    rw [← EReal.coe_add, ← EReal.coe_neg, ← EReal.coe_mul, ← EReal.coe_neg,
      ← EReal.coe_mul, ← EReal.coe_add]
    congr 1
    ring

/-- A multiplicative error with logarithm o(T) does not change either inequality.
This formulation also applies to costs along a selected sequence of real scales. -/
lemma envelope_le_of_error {ι : Type*} {f : Filter ι} [f.NeBot]
    {u v : ι → EReal} {e : ι → ℝ} (he : Tendsto e f (𝓝 0))
    (h : ∀ᶠ i in f, u i + ↑(e i) ≤ v i) :
    liminf u f ≤ liminf v f ∧ limsup u f ≤ limsup v f := by
  have hz : liminf (fun i => (↑(e i) : EReal)) f = 0 := by
    simpa using (EReal.tendsto_coe.mpr he).liminf_eq
  constructor
  · exact le_trans (by simpa [hz] using
      (EReal.le_liminf_add (f := f) (u := u) (v := fun i => ↑(e i))))
      (liminf_le_liminf (u := v) (v := u + (fun i => (↑(e i) : EReal))) h)
  · exact le_trans (by simpa [hz] using
      (EReal.le_limsup_add (f := f) (u := u) (v := fun i => ↑(e i))))
      (limsup_le_limsup (v := v) (u := u + (fun i => (↑(e i) : EReal))) h)

lemma window_envelopes (v : Traces) (l : ℝ) {L K : ℝ} (hL : 0 < L) (hK : 0 < K) :
    let u := fun L T => negLog T (windowMass (v T) L (T*l))
    liminf (u L) atTop ≤ liminf (u K) atTop ∧ limsup (u L) atTop ≤ limsup (u K) atTop := by
  obtain ⟨C,hC,h⟩ := windowMass_cover hL hK
  apply envelope_le_of_error (e := fun T => -Real.log C / T)
    (tendsto_const_nhds.div_atTop tendsto_id)
  filter_upwards [eventually_gt_atTop 0] with T hT
  rw [← negLog_mul_ofReal hT hC]
  exact negLog_antitone hT (h (v T) (T*l))

lemma fixed_cost_scaling (v : Scalar) {l : ℝ} (hl : 0 < l) :
    lowerCost (fixed v) l = lowerRate v * ↑l ∧
    upperCost (fixed v) l = upperRate v * ↑l := by
  let m := fun x => negLog x (unitMass v x)
  let e := OrderIso.mulRight₀ l hl
  have eq : (fun T => scaleCost (fixed v) T l) = fun T => (↑l : EReal) * (m ∘ e) T := by
    funext T
    change scaleCost (fixed v) T l = ↑l * negLog (T*l) (unitMass v (T*l))
    rw [scaleCost, ite_eq_left hl, fixed, negLog, negLog, ← mul_assoc, ← EReal.coe_mul,
      mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hl.ne', one_mul]
  rw [lowerCost, upperCost, ite_eq_left hl, ite_eq_left hl, eq,
    EReal.liminf_const_mul_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr hl.le) (EReal.coe_ne_top _),
    EReal.limsup_const_mul_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr hl.le) (EReal.coe_ne_top _),
    liminf_comp, limsup_comp, e.map_atTop]
  exact ⟨mul_comm _ _, mul_comm _ _⟩

end FrontSelection
