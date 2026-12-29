module

public import Solutions.Support.ExteriorTrial
public import Solutions.Support.MaximumPrinciple

/-! # Comparison with finite sums of exponentially tilted heat solutions -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {S T σ t x a b L : ℝ} {A v : Scalar} {u : Field} {g : Medium} {ι : Type*}

def expPlane (A : Scalar) (T σ p c : ℝ) : Field :=
  fun t x => Real.exp (T*(c+(p^2+σ)*(t/T)+primitive A (t/T))-p*x)

lemma plane_cont (ha : ContinuousOn A (Icc 0 S)) (hT : 0 < T) (σ p c : ℝ) :
    ContinuousOn (Function.uncurry (expPlane A T σ p c)) (Icc 0 (S*T) ×ˢ univ) := by
  have hd := continuous_fst.continuousOn (s := Icc 0 (S*T) ×ˢ (univ : Set ℝ)) |>.div_const T
  have hi := (primitive_continuous ha).comp hd (fun _ h => div_mem_window hT h.1)
  exact ((continuousOn_const.mul ((continuousOn_const.add (continuousOn_const.mul hd)).add hi)).sub
    (continuousOn_const.mul continuous_snd.continuousOn)).rexp

lemma plane_smooth (A : Scalar) (T σ p c t x : ℝ) : ContDiffAt ℝ 2 (expPlane A T σ p c t) x := by
  unfold expPlane
  fun_prop

lemma plane_second (A : Scalar) (T σ p c t x : ℝ) :
    dxx (expPlane A T σ p c) t x = p^2 * expPlane A T σ p c t x := by
  let z := T*(c+(p^2+σ)*(t/T)+primitive A (t/T))
  have hd (y : ℝ) : HasDerivAt (expPlane A T σ p c t) (expPlane A T σ p c t y * (-p)) y := by
    simpa only [mul_one] using! (((hasDerivAt_id' y).const_mul p).const_sub z).exp
  have he : dx (expPlane A T σ p c) t = fun y => expPlane A T σ p c t y * (-p) :=
    funext fun y => (hd y).deriv
  rw [dxx,he,((hd x).mul_const _).deriv]
  ring

lemma plane_time (ha : ContinuousOn A (Icc 0 S)) (hT : 0 < T)
    (ht : t/T ∈ Ioo 0 S) (σ p c x : ℝ) :
    HasDerivAt (fun z => expPlane A T σ p c z x)
      (dxx (expPlane A T σ p c) t x + (A (t/T)+σ)*expPlane A T σ p c t x) t := by
  have hd := (hasDerivAt_id' t).div_const T
  have hi := (primitive_deriv_interior ha ht).comp t hd
  rw [plane_second]
  convert! ((((((hd.const_mul (p^2+σ)).const_add c).add hi).const_mul T).sub_const (p*x)).exp) using 1
  simp only [Function.comp_apply,Pi.add_apply,expPlane]
  field_simp
  ring

def expSum (A : Scalar) (T σ : ℝ) (F : Finset ι) (p c : ι → ℝ) : Field :=
  fun t x => ∑ i ∈ F, expPlane A T σ (p i) (c i) t x

lemma sum_second (A : Scalar) (T σ : ℝ) (F : Finset ι) (p c : ι → ℝ) (t x : ℝ) :
    dxx (expSum A T σ F p c) t x = ∑ i ∈ F, dxx (expPlane A T σ (p i) (c i)) t x := by
  have he : dx (expSum A T σ F p c) t =
      fun y => ∑ i ∈ F, dx (expPlane A T σ (p i) (c i)) t y :=
    funext fun y => deriv_fun_sum (fun _ _ => (has_first (plane_smooth _ _ _ _ _ _ y)).differentiableAt)
  rw [dxx,he]
  exact deriv_fun_sum (fun _ _ => (has_second (plane_smooth _ _ _ _ _ _ x)).differentiableAt)

lemma sum_time (ha : ContinuousOn A (Icc 0 S)) (hT : 0 < T)
    (ht : t/T ∈ Ioo 0 S) (σ : ℝ) (F : Finset ι) (p c : ι → ℝ) (x : ℝ) :
    HasDerivAt (fun z => expSum A T σ F p c z x)
      (dxx (expSum A T σ F p c) t x + (A (t/T)+σ)*expSum A T σ F p c t x) t := by
  rw [sum_second,expSum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum (fun _ _ => plane_time ha hT ht _ _ _ _)

lemma LinearRemainder.upper (hc : LinearRemainder S g L) (hL : 0 < L)
    {s z : ℝ} (hs : s ∈ Icc 0 S) (hz : z ∈ unitI) (he : z ≤ σ/L) :
    reaction g s z ≤ (growth g s+σ)*z := by
  have h := (abs_le.mp (hc s hs z hz)).2
  linarith only [h,mul_le_mul_of_nonneg_right ((le_div_iff₀ hL).mp he) hz.1]

lemma Parabolic.exp_compare (q : Parabolic S T g v u) (F : Finset ι) (p c : ι → ℝ)
    (ha : 0 < a) (hb : b ≤ S*T) (hσ : 0 ≤ σ)
    (h₀ : ∀ x, u a x ≤ expSum (growth g) T σ F p c a x)
    (h : ∀ t ∈ Ioo a b, ∀ x, expSum (growth g) T σ F p c t x < u t x →
      reaction g (t/T) (u t x) ≤ (growth g (t/T)+σ)*u t x)
    (hab : a ≤ b) (x : ℝ) : u b x ≤ expSum (growth g) T σ F p c b x := by
  let W := expSum (growth g) T σ F p c
  obtain ⟨M,hM,hM'⟩ := field_bound q.adm.continuous
  have hg := q.adm.growth_continuous
  have hs : SubHeat a b (M+σ) (fun t x => u t x-W t x) := by
    intro t ht y hy
    have ht' := Ioo_subset_Ioo ha.le hb ht
    have ht'' : t/T ∈ Ioo 0 S :=
      ⟨div_pos ht'.1 q.scale,(div_lt_iff₀ q.scale).mpr ht'.2⟩
    have h₁ := ((q.classical.2 _ (Ioo_subset_Ioc_self ht')).1.contDiffAt (x := y))
    have h₂ : ContDiffAt ℝ 2 (W t) y := ContDiffAt.sum (fun _ _ => plane_smooth _ _ _ _ _ _ _)
    refine ⟨h₁.sub h₂,_,(q.time ht' y).sub (sum_time hg q.scale ht'' σ F p c y),?_⟩
    have h₃ : growth g (t/T)+σ ≤ M+σ := add_le_add_left
      ((le_abs_self _).trans (hM' _ (Ioo_subset_Icc_self ht'') 0 (left_mem_Icc.mpr zero_le_one))) _
    have h₄ := h _ ht _ (sub_pos.mp hy)
    change dxx u t y + _ - (dxx W t y + _*W t y) ≤ deriv (deriv (fun z => u t z-W t z)) y + _
    rw [second_sub h₁ h₂]
    unfold dxx dx W at *
    linarith only [h₄,mul_le_mul_of_nonneg_right h₃ hy.le]
  have hw : ContinuousOn (Function.uncurry W) (Icc 0 (S*T) ×ˢ univ) :=
    continuousOn_finsetSum F (fun _ _ => plane_cont hg q.scale _ _ _)
  have hsub : Icc a b ⊆ Ioc 0 (S*T) := fun _ ht => ⟨ha.trans_le ht.1,ht.2.trans hb⟩
  have hu := ContinuousOn.mono q.joint (prod_mono hsub Subset.rfl)
  apply sub_nonpos.mp
  exact hs.compare ha.le (by positivity) (hu.sub (hw.mono
    (prod_mono (Icc_subset_Icc ha.le hb) Subset.rfl))) (M := 1)
    (fun t ht y => (sub_le_self _ (Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le))).trans
      (q.range _ (Icc_subset_Icc ha.le hb ht) y).2)
    (fun y => sub_nonpos.mpr (h₀ y)) (right_mem_Icc.mpr hab) x

end FrontSelection
