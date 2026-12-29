module

public import Solutions.Support.ReactionLaw

/-! # One-sided and two-sided bounds for Volterra integrals -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {M N D t L b : ℝ} {v z : Scalar} {w u : Field}

lemma BoundedData.heat_diff_le (hv : BoundedData M v) (hz : BoundedData N z)
    (ht : 0 < t) (hle : ∀ y, v y - z y ≤ D) (x : ℝ) :
    heat t v x - heat t z x ≤ D := by
  rw [← hv.heat_sub hz ht]
  exact ((hv.sub hz).heat_mono (const_data D) ht hle x).trans_eq (heat_const ht D x)

lemma exp_increment (ht : 0 < t) (hL : 0 < L) (hD : 0 ≤ D) :
    (∫ r in Ioo 0 t, L * (D * Real.exp (2*L*r))) ≤ D/2 * Real.exp (2*L*t) := by
  rw [open_integral ht.le,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left _
      (by positivity : 2*L ≠ 0),integral_exp,smul_eq_mul,mul_zero,Real.exp_zero]
  field_simp
  linarith

/-- Joint measurability is unnecessary for this estimate. -/
lemma potential_cmp (ht : 0 < t) (x : ℝ) (hL : 0 < L) (hD : 0 ≤ D)
    (hw : ∀ r ∈ Ioo 0 t, BoundedData M (w r)) (hu : ∀ r ∈ Ioo 0 t, BoundedData N (u r))
    (hi : IntegrableOn (fun r => heat (t-r) (w r) x) (Ioo 0 t))
    (hj : IntegrableOn (fun r => heat (t-r) (u r) x) (Ioo 0 t))
    (hle : ∀ r ∈ Ioo 0 t, ∀ y, w r y - u r y ≤ L * (D * Real.exp (2*L*r))) :
    potential kernel 0 w t x - potential kernel 0 u t x ≤ D/2 * Real.exp (2*L*t) := by
  change (∫ r in Ioo 0 t, heat (t-r) (w r) x) - (∫ r in Ioo 0 t, heat (t-r) (u r) x) ≤ _
  rw [← integral_sub hi hj]
  apply le_trans _ (exp_increment ht hL hD)
  refine setIntegral_mono_on (hi.sub hj)
    ((show Continuous (fun r => L * (D * Real.exp (2*L*r))) by fun_prop).continuousOn.integrableOn_Icc.mono_set
      Ioo_subset_Icc_self) measurableSet_Ioo ?_
  exact fun _ hr => (hw _ hr).heat_diff_le (hu _ hr) (sub_pos.mpr hr.2) (hle _ hr) _

lemma potential_dist (ht : 0 < t) (x : ℝ) (hL : 0 < L) (hD : 0 ≤ D)
    (hw : ∀ r ∈ Ioo 0 t, BoundedData M (w r)) (hu : ∀ r ∈ Ioo 0 t, BoundedData N (u r))
    (hi : IntegrableOn (fun r => heat (t-r) (w r) x) (Ioo 0 t))
    (hj : IntegrableOn (fun r => heat (t-r) (u r) x) (Ioo 0 t))
    (hle : ∀ r ∈ Ioo 0 t, ∀ y, |w r y - u r y| ≤ L * (D * Real.exp (2*L*r))) :
    |potential kernel 0 w t x - potential kernel 0 u t x| ≤ D/2 * Real.exp (2*L*t) := by
  rw [abs_le,neg_le,neg_sub]
  exact ⟨potential_cmp ht x hL hD hu hw hj hi (fun r hr y => by
    rw [← neg_sub]; exact (neg_le_abs _).trans (hle r hr y)),
    potential_cmp ht x hL hD hw hu hi hj (fun r hr y => (le_abs_self _).trans (hle r hr y))⟩

lemma volterra_zero (hL : 0 < L) (hM : 0 ≤ M)
    (hb : ∀ t ∈ Ioc 0 b, ∀ x, u t x ≤ M)
    (h : ∀ D ≥ (0:ℝ), (∀ t ∈ Ioc 0 b, ∀ x, u t x ≤ D * Real.exp (2*L*t)) →
      ∀ t ∈ Ioc 0 b, ∀ x, u t x ≤ D/2 * Real.exp (2*L*t)) :
    ∀ t ∈ Ioc 0 b, ∀ x, u t x ≤ 0 := by
  have h₁ (n : ℕ) : ∀ t ∈ Ioc 0 b, ∀ x, u t x ≤
      (M * ((1/2:ℝ)^n)) * Real.exp (2*L*t) := by
    induction n with
    | zero =>
      intro t ht x
      rw [pow_zero,mul_one]
      exact (hb t ht x).trans (le_mul_of_one_le_right hM (Real.one_le_exp_iff.mpr
        (mul_nonneg (by positivity) ht.1.le)))
    | succ n ih =>
      rw [pow_succ,← mul_assoc,mul_one_div]
      exact h _ (by positivity) ih
  intro t ht x
  have h₂ : Tendsto (fun n : ℕ => M * ((1/2:ℝ)^n) * Real.exp (2*L*t)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (1/2:ℝ) by norm_num)
      (by norm_num)).const_mul M).mul_const (Real.exp (2*L*t))
  exact ge_of_tendsto h₂ (Eventually.of_forall fun n => h₁ n _ ht x)

namespace Mild

variable {S T : ℝ} {F g : Medium}

lemma law (hu : Mild S T F v u) : HeatFlow 0 (S*T) v (forcing F T u) u := by
  intro t ht x
  rw [sub_zero]
  exact (hu.2.2.2 t ht x).2.2.2

lemma unique (hu : Mild S T F v u) (hw : Mild S T F z w)
    (hF : ReactionLaw S L F) (hT : 0 < T) (he : v =ᵐ[volume] z) :
    EqOn u w (Ioc 0 (S*T)) := by
  obtain ⟨A,ha⟩ := hu.2.1
  obtain ⟨B,hb⟩ := hw.2.1
  have hi : ∀ t ∈ Ioc 0 (S*T), ∀ x, |u t x - w t x| ≤ |A|+|B| :=
    fun t ht x => (abs_sub _ _).trans (add_le_add
      ((ha t (Ioc_subset_Icc_self ht) x).trans (le_abs_self _))
      ((hb t (Ioc_subset_Icc_self ht) x).trans (le_abs_self _)))
  have h₁ : ∀ t ∈ Ioc 0 (S*T), ∀ x, |u t x - w t x| ≤ 0 := by
    refine volterra_zero (u := fun t x => |u t x - w t x|) hF.pos (by positivity : 0 ≤ |A|+|B|) hi ?_
    intro D hD hd t ht x
    have hr : ∀ r ∈ Ioo 0 t, r ∈ Icc 0 (S*T) :=
      fun _ h => Ioc_subset_Icc_self (open_time ht h)
    rw [hu.law _ ht,hw.law _ ht,heat_congr he,add_sub_add_left_eq_sub]
    refine potential_dist ht.1 x hF.pos hD
      (fun r h => hF.data hT (hr _ h) (hu.2.2.1 _ (hr r h)))
      (fun r h => hF.data hT (hr _ h) (hw.2.2.1 _ (hr r h)))
      (hu.2.2.2 _ ht x).2.2.1 (hw.2.2.2 _ ht x).2.2.1 ?_
    exact fun r h y => (hF.lip _ (div_mem_window hT (hr _ h)) _ _).trans
      (mul_le_mul_of_nonneg_left (hd r (open_time ht h) y) hF.pos.le)
  exact fun t ht => funext fun x => sub_eq_zero.mp (abs_nonpos_iff.mp (h₁ t ht x))

lemma change_reaction (hu : Mild S T F v u)
    (he : ∀ r ∈ Ioc 0 (S*T), ∀ x, g (r/T) (u r x) = F (r/T) (u r x)) :
    Mild S T g v u := by
  refine ⟨hu.1,hu.2.1,hu.2.2.1,?_⟩
  intro t ht x
  obtain ⟨hi,hj,hk,hq⟩ := hu.2.2.2 t ht x
  have hh : EqOn (source g T u t x) (source F T u t x) (Ioo 0 t) := by
    intro r hr
    unfold source
    rw [show (fun y => g (r/T) (u r y)) = _ from funext (he r (open_time ht hr))]
  refine ⟨hi,fun r hr => ?_,hk.congr_fun hh.symm measurableSet_Ioo,?_⟩
  · rw [show (fun y => g (r/T) (u r y)) = _ from funext (he r (open_time ht hr))]
    exact hj r hr
  rwa [setIntegral_congr_fun measurableSet_Ioo hh]

lemma extended (hu : Mild S T (reaction g) v u) (hr : InRange S T u) :
    Mild S T (extendedReaction g) v u :=
  hu.change_reaction fun _ h _ => extended_eq _ _ (hr _ (Ioc_subset_Icc_self h) _)

lemma original (hu : Mild S T (extendedReaction g) v u) (hr : InRange S T u) :
    Mild S T (reaction g) v u :=
  hu.change_reaction fun _ h _ => (extended_eq _ _ (hr _ (Ioc_subset_Icc_self h) _)).symm

end Mild

end FrontSelection
