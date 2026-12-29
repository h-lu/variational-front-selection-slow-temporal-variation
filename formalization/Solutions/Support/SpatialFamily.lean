module

public import Solutions.Support.SlopeBlending
public import Solutions.Support.MovingLevel

/-! # Time differentiation and global inversion of the spatial coordinate -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

def coord (P : Field) : Field := fun t => spatial (P t)

def invCoord (P : Field) : Field := fun t => Function.invFun (coord P t)

def coordTerm (P : Field) (t y : ℝ) :=
  -deriv (fun r => P r y) t / (P t y)^2

variable {P : Field} {s x y m C : ℝ}

namespace SlopeFamily
variable (hp : SlopeFamily P)
include hp

lemma spatial_time (s y : ℝ) :
    HasDerivAt (fun r => coord P r y) (∫ z in (0:ℝ)..y, coordTerm P s z) s := by
  obtain ⟨m,hm,C,hC,h⟩ := hp.bounds
  have h₁ (t : ℝ) : Continuous (fun z => (P t z)⁻¹) :=
    (hp.space _).continuous.inv₀ fun _ => (hp.pos _ _).ne'
  have h₂ (t : ℝ) : Continuous (coordTerm P t) :=
    (hp.partial_cont _).neg.div ((hp.space _).continuous.pow 2)
      (fun _ => pow_ne_zero _ (hp.pos _ _).ne')
  have h₃ (t z : ℝ) : ‖coordTerm P t z‖ ≤ C/m^2 := by
    rw [Real.norm_eq_abs,coordTerm,abs_div,abs_neg,abs_of_pos (sq_pos_of_pos (hp.pos t z))]
    exact div_le_div₀ hC.le (h t z).2.2 (sq_pos_of_pos hm)
      (pow_le_pow_left₀ hm.le (h _ _).1.1 _)
  have hd (a b : ℝ) :
      HasDerivAt (fun r => ∫ z in Ioc a b, (P r z)⁻¹) (∫ z in Ioc a b, coordTerm P s z) s := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun r z => (P r z)⁻¹) (F' := coordTerm P) univ_mem
      (Eventually.of_forall fun r => (h₁ r).aestronglyMeasurable)
      ((h₁ s).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (h₂ s).aestronglyMeasurable
      (Eventually.of_forall fun z r _ => h₃ r z) (integrableOn_const (by simp))
      (Eventually.of_forall fun z r _ => ?_)).2
    simpa only [coordTerm,neg_div] using! (hp.time z r).hasDerivAt.inv (hp.pos _ _).ne'
  exact (hd 0 y).sub (hd y 0)

lemma spatial_dx (s y : ℝ) : HasDerivAt (coord P s) (P s y)⁻¹ y :=
  spatial_deriv (hp.space s).continuous (hp.pos s) _

lemma increasing (s : ℝ) : StrictMono (coord P s) :=
  spatial_mono (hp.space s).continuous (hp.pos s)

lemma onto (s : ℝ) : Function.Surjective (coord P s) := by
  obtain ⟨m,hm,C,hC,h⟩ := hp.bounds
  exact spatial_surj (hp.space s).continuous ⟨C,fun y => ⟨hp.pos _ _,(h s y).1.2⟩⟩

lemma inverse_left (s y : ℝ) : invCoord P s (coord P s y) = y :=
  Function.leftInverse_invFun (hp.increasing s).injective y

lemma inverse_right (s x : ℝ) : coord P s (invCoord P s x) = x :=
  Function.rightInverse_invFun (hp.onto s) x

lemma inverse_zero (s : ℝ) : invCoord P s 0 = 0 := by
  simpa [coord] using hp.inverse_left s 0

lemma inverse_cont : Continuous (Function.uncurry (invCoord P)) := by
  refine continuous_iff_continuousAt.mpr fun p => tendsto_order.mpr ⟨?_,?_⟩
  · intro y hy
    have h := (hp.increasing p.1 hy).trans_eq (hp.inverse_right _ _)
    have h' := (((hp.spatial_time p.1 y).continuousAt.tendsto.comp
      (continuous_fst.tendsto p)).eventually_lt (continuous_snd.tendsto p) h)
    filter_upwards [h'] with q hq
    exact (hp.increasing q.1).lt_iff_lt.mp ((show coord P q.1 y < q.2 from hq).trans_eq
      (hp.inverse_right _ _).symm)
  intro y hy
  have h := (hp.inverse_right _ _).symm.trans_lt (hp.increasing p.1 hy)
  have h' := (continuous_snd.tendsto p).eventually_lt
    ((hp.spatial_time p.1 y).continuousAt.tendsto.comp (continuous_fst.tendsto p)) h
  filter_upwards [h'] with q hq
  exact (hp.increasing q.1).lt_iff_lt.mp ((hp.inverse_right _ _).trans_lt hq)

lemma inv_dx (s x : ℝ) : HasDerivAt (invCoord P s) (P s (invCoord P s x)) x := by
  have hc : Continuous (invCoord P s) :=
    hp.inverse_cont.comp (continuous_const.prodMk continuous_id)
  have hd := HasDerivAt.of_local_left_inverse (hc.continuousAt (x := x))
    (hp.spatial_dx s (invCoord P s x)) (inv_ne_zero (hp.pos _ _).ne')
    (Eventually.of_forall (hp.inverse_right s))
  rwa [inv_inv] at hd

lemma inv_dt (s x : ℝ) :
    HasDerivAt (fun r => invCoord P r x)
      ((∫ z in (0:ℝ)..invCoord P s x, coordTerm P s z) / (-(P s (invCoord P s x))⁻¹)) s := by
  let X := fun r => invCoord P r x
  have hc : Continuous X := hp.inverse_cont.comp (continuous_id.prodMk continuous_const)
  have hd (r : ℝ) : Differentiable ℝ (coord P r) :=
    fun z => (hp.spatial_dx _ _).differentiableAt
  choose z hz he using fun r => spaceQuot_mvt (hd r) (X s) (X r)
  have hl : Tendsto z (𝓝 s) (𝓝 (X s)) := by
    have h₁ := tendsto_const_nhds.min (hc.tendsto s) (a₁ := X s)
    have h₂ := tendsto_const_nhds.max (hc.tendsto s) (a₁ := X s)
    simp only [min_self,max_self] at h₁ h₂
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h₁ h₂ (fun r => (hz r).1) (fun r => (hz r).2)
  have h₃ : Tendsto (fun r => spaceQuot (coord P) r (X s) (X r)) (𝓝 s)
      (𝓝 (P s (X s))⁻¹) := by
    have h₄ := (hp.cont.tendsto (s,X s)).comp (tendsto_id.prodMk_nhds hl)
    refine (h₄.inv₀ (hp.pos _ _).ne').congr' (Eventually.of_forall fun r => ?_)
    exact ((he r).trans (hp.spatial_dx r (z r)).deriv).symm
  have hn := inv_ne_zero (hp.pos s (X s)).ne'
  apply hasDerivAt_iff_tendsto_slope.mpr
  refine ((hp.spatial_time s (X s)).tendsto_slope.div
    (h₃.neg.mono_left nhdsWithin_le_nhds) (neg_ne_zero.mpr hn)).congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (h₃.eventually_ne hn)] with r hr
  change slope (fun r => coord P r (X s)) s r / -spaceQuot (coord P) r (X s) (X r) = slope X s r
  rw [slope_def_field,slope_def_field,div_right_comm]
  congr 1
  rw [div_eq_iff (neg_ne_zero.mpr hr),mul_neg,mul_comm,spaceQuot_mul]
  simp [X,hp.inverse_right]

lemma inv_secant {C m : ℝ} (hb : ∀ s y, P s y ∈ Icc m C)
    (s : ℝ) {x y : ℝ} (h : x ≤ y) :
    invCoord P s y - invCoord P s x ∈ Icc (m*(y-x)) (C*(y-x)) := by
  rcases h.eq_or_lt with e|e
  · simp [e]
  have hd (x : ℝ) := hp.inv_dx s x
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope _ _ e
    (fun _ _ => (hd _).continuousAt.continuousWithinAt)
    (fun _ _ => hd _)
  rw [eq_div_iff (sub_pos.mpr e).ne'] at he
  rw [← he]
  exact ⟨mul_le_mul_of_nonneg_right (hb _ _).1 (sub_nonneg.mpr h),
    mul_le_mul_of_nonneg_right (hb _ _).2 (sub_nonneg.mpr h)⟩

lemma inv_abs {C m : ℝ} (hb : ∀ s y, P s y ∈ Icc m C) (s x : ℝ) :
    |invCoord P s x| ≤ C*|x| := by
  obtain ⟨z,_,he⟩ := spaceQuot_mvt (fun y => (hp.inv_dx s y).differentiableAt) 0 x
  have h₁ := spaceQuot_mul (invCoord P) s 0 x
  rw [he,dx,(hp.inv_dx _ _).deriv,hp.inverse_zero,sub_zero,sub_zero] at h₁
  rw [← h₁,abs_mul,abs_of_pos (hp.pos _ _)]
  exact mul_le_mul_of_nonneg_right (hb _ _).2 (abs_nonneg _)

lemma inv_dt_bound (hm : 0 < m) (hC : 0 < C)
    (hb : ∀ s y, P s y ∈ Icc m C ∧ |dx P s y| ≤ C ∧ |deriv (fun r => P r y) s| ≤ C)
    (s x : ℝ) :
    |deriv (fun r => invCoord P r x) s| ≤ C/m^2 * C * C * |x| := by
  have hi : ∀ y, ‖coordTerm P s y‖ ≤ C/m^2 := by
    intro y
    rw [Real.norm_eq_abs,coordTerm,abs_div,abs_neg,abs_of_pos (sq_pos_of_pos (hp.pos s y))]
    exact div_le_div₀ hC.le (hb _ _).2.2 (sq_pos_of_pos hm) (pow_le_pow_left₀ hm.le (hb _ _).1.1 _)
  rw [(hp.inv_dt s x).deriv,abs_div,abs_neg,abs_inv,abs_of_pos (hp.pos _ _),div_inv_eq_mul]
  have h₁ := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := invCoord P s x)
    (fun y _ => hi y)
  rw [Real.norm_eq_abs,sub_zero] at h₁
  rw [show C/m^2*C*C*|x| = C/m^2*(C*|x|)*C by ring]
  exact mul_le_mul (h₁.trans (mul_le_mul_of_nonneg_left
    (hp.inv_abs (fun _ _ => (hb _ _).1) s x) (by positivity))) (hb _ _).1.2
      (hp.pos _ _).le (by positivity)

end SlopeFamily

end FrontSelection
