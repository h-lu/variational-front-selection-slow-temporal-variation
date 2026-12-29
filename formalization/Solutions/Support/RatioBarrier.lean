module

public import Solutions.Support.RatioWeight
public import Solutions.Support.BoxComparison

/-! # A moving lower solution on fixed space-time rectangles -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {S T t x a b l r m d k : ℝ} {g : Medium} {u : Field} {v F : Scalar}

lemma spatial_contact {f g : Scalar} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    (hm : IsLocalMax (fun y => f y - g y) x) :
    deriv f x = deriv g x ∧ deriv (deriv f) x ≤ deriv (deriv g) x := by
  have h := local_max_second hm (hf.sub hg).continuousAt
  rw [second_sub hf hg] at h
  exact ⟨sub_eq_zero.mp (hm.hasDerivAt_eq_zero ((has_first hf).sub (has_first hg))),sub_nonpos.mp h⟩

def ratioBarrier (k m a l t x : ℝ) :=
  m*(1-Real.exp (-k*(x-l-2*k*(t-a))))

lemma ratioBarrier_time (k m a l t x : ℝ) :
    HasDerivAt (fun s => ratioBarrier k m a l s x)
      (-2*k*(m*k*Real.exp (-k*(x-l-2*k*(t-a))))) t := by
  convert! (((((((hasDerivAt_id' t).sub_const a).const_mul (2*k)).const_sub
    (x-l)).const_mul (-k)).exp).const_sub 1).const_mul m using 1
  ring

lemma ratioBarrier_dx (k m a l t x : ℝ) :
    dx (ratioBarrier k m a l) t x = m*k*Real.exp (-k*(x-l-2*k*(t-a))) := by
  unfold dx
  refine HasDerivAt.deriv ?_
  convert! ((((((hasDerivAt_id' x).sub_const l).sub_const
    (2*k*(t-a))).const_mul (-k)).exp).const_sub 1).const_mul m using 1
  ring

lemma ratioBarrier_dxx (k m a l t x : ℝ) :
    dxx (ratioBarrier k m a l) t x = -k*dx (ratioBarrier k m a l) t x := by
  rw [dxx,show dx (ratioBarrier k m a l) t =
    (fun y => m*k*Real.exp (-k*(y-l-2*k*(t-a)))) from funext (ratioBarrier_dx k m a l t)]
  refine HasDerivAt.deriv ?_
  convert! (((((hasDerivAt_id' x).sub_const l).sub_const
    (2*k*(t-a))).const_mul (-k)).exp).const_mul (m*k) using 1
  ring

lemma ratioBarrier_le (hm : 0 < m) (k a l t x : ℝ) :
    ratioBarrier k m a l t x ≤ m :=
  mul_le_of_le_one_right hm.le (sub_le_self _ (Real.exp_pos _).le)

namespace RatioWeight

variable (w : RatioWeight S g F k d m)
include w

lemma test (p : Parabolic S T g v u) (ha : 0 < a) (hb : b ≤ S*T)
    (hu : ∀ t ∈ Ioc 0 (S*T), ∀ x, u t x ∈ Ioo (0:ℝ) 1)
    (hn : ∀ t ∈ Icc a b, ∀ x ∈ Icc l r, dx u t x ≤ 0) :
    BoxTest a b l r 0 (fun t x => ratioBarrier k m a l t x - slopeRatio u F t x) := by
  intro t ht x hx hp hm
  have ht' := Ioo_subset_Ioo ha.le hb ht
  have hz := hu _ (Ioo_subset_Ioc_self ht') x
  have hF := w.pos hz
  have hr : slopeRatio u F t x ∈ Icc 0 m :=
    ⟨div_nonneg (neg_nonneg.mpr (hn t (Ioo_subset_Icc_self ht) x (Ioo_subset_Icc_self hx))) hF.le,
      (sub_pos.mp hp).le.trans (ratioBarrier_le w.height _ _ _ _ _)⟩
  have h₁ := p.identities w.smooth ht' hz hF.ne'
  have h₂ : ContDiffAt ℝ 2 (ratioBarrier k m a l t) x := by unfold ratioBarrier; fun_prop
  obtain ⟨hd,he⟩ := spatial_contact h₂ h₁.2.1 hm
  change dx (ratioBarrier k m a l) t x = dx (slopeRatio u F) t x at hd
  change dxx (ratioBarrier k m a l) t x ≤ dxx (slopeRatio u F) t x at he
  rw [ratioBarrier_dxx,hd] at he
  have h₃ : 0 ≤ dx (slopeRatio u F) t x := by
    rw [← hd,ratioBarrier_dx]
    exact (mul_pos (mul_pos w.height w.rate) (Real.exp_pos _)).le
  have h₄ := mul_nonneg (mul_nonneg hr.1 hF.le)
    (w.source _ (div_mem_window p.scale (Ioo_subset_Icc_self ht')) _ hz _ hr)
  have h₅ := mul_le_mul_of_nonneg_right (w.drift _ hz _ hr) h₃
  have h₆ := ratioBarrier_time k m a l t x
  rw [← ratioBarrier_dx,hd] at h₆
  refine ⟨_,h₆.fun_sub h₁.2.2.2,?_⟩
  rw [zero_mul]
  linarith only [h₄,h₅,he]


lemma compare (p : Parabolic S T g v u) (ha : 0 < a) (hb : b ≤ S*T)
    (hu : ∀ t ∈ Ioc 0 (S*T), ∀ x, u t x ∈ Ioo (0:ℝ) 1)
    (hn : ∀ t ∈ Icc a b, ∀ x ∈ Icc l r, dx u t x ≤ 0)
    (hi : ∀ x ∈ Icc l r, m ≤ logSlope u a x)
    (hr : ∀ t ∈ Icc a b, m ≤ logSlope u t r)
    (ht : t ∈ Icc a b) (hx : x ∈ Icc l r) :
    ratioBarrier k m a l t x ≤ slopeRatio u F t x := by
  have hs : Icc a b ⊆ Ioc 0 (S*T) := fun _ h => ⟨ha.trans_le h.1,h.2.trans hb⟩
  have hm : Icc a b ×ˢ Icc l r ⊆ Ioc 0 (S*T) ×ˢ (univ : Set ℝ) :=
    prod_mono hs (subset_univ _)
  have hc : ContinuousOn (Function.uncurry (slopeRatio u F)) (Icc a b ×ˢ Icc l r) :=
    (ContinuousOn.mono p.first.data.cont hm).neg.div
      (w.smooth.continuous.comp_continuousOn (ContinuousOn.mono p.joint hm))
      (fun _ h => (w.pos (hu _ (hs h.1) _)).ne')
  have hf : Continuous (Function.uncurry (ratioBarrier k m a l)) := by
    unfold Function.uncurry ratioBarrier
    fun_prop
  have he (s : ℝ) (h : s ∈ Icc a b) (y : ℝ) (hy : y ∈ Icc l r) (hj : m ≤ logSlope u s y) :
      ratioBarrier k m a l s y - slopeRatio u F s y ≤ 0 := by
    have hz := hu s (hs h) y
    exact sub_nonpos.mpr ((ratioBarrier_le w.height _ _ _ _ _).trans
      (hj.trans (div_le_div_of_nonneg_left (neg_nonneg.mpr (hn _ h _ hy)) (w.pos hz)
        (w.upper _ hz))))
  have hab := ht.1.trans ht.2
  have hlr := hx.1.trans hx.2
  refine sub_nonpos.mp ((w.test p ha hb hu hn).compare (hf.continuousOn.sub hc)
    (fun y hy => he _ (left_mem_Icc.mpr hab) _ hy (hi _ hy)) ?_
    (fun s h => he _ h _ (right_mem_Icc.mpr hlr) (hr _ h)) ht hx)
  intro s h
  apply sub_nonpos.mpr
  refine le_trans ?_ (div_nonneg (neg_nonneg.mpr
    (hn _ h _ (left_mem_Icc.mpr hlr))) (w.pos (hu _ (hs h) _)).le)
  apply mul_nonpos_of_nonneg_of_nonpos w.height.le
  rw [sub_nonpos,Real.one_le_exp_iff,sub_self,zero_sub,neg_mul_neg]
  exact mul_nonneg w.rate.le (mul_nonneg (by have := w.rate; positivity) (sub_nonneg.mpr h.1))

lemma invade (p : Parabolic S T g v u) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ S*T)
    (hu : ∀ t ∈ Ioc 0 (S*T), ∀ x, u t x ∈ Ioo (0:ℝ) 1)
    (hn : ∀ t ∈ Icc a b, ∀ x ∈ Icc l r, dx u t x ≤ 0)
    (hi : ∀ x ∈ Icc l r, m ≤ logSlope u a x)
    (hr : ∀ t ∈ Icc a b, m ≤ logSlope u t r)
    (hx : x ∈ Icc l r) (hf : 1 ≤ k*(x-l-2*k*(b-a))) :
    (m/2*d)*(u b x*(1-u b x)) ≤ -dx u b x := by
  have hz := hu b ⟨ha.trans_le hab,hb⟩ x
  have he : Real.exp (-k*(x-l-2*k*(b-a))) ≤ 1/2 := by
    rw [neg_mul,Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      (show 2 ≤ Real.exp (k*(x-l-2*k*(b-a))) by linarith only [hf,Real.add_one_le_exp (k*(x-l-2*k*(b-a)))])
  have h₁ : m/2 ≤ ratioBarrier k m a l b x := by
    unfold ratioBarrier
    linarith only [mul_le_mul_of_nonneg_left he w.height.le]
  have h₂ := h₁.trans (w.compare p ha hb hu hn hi hr (right_mem_Icc.mpr hab) hx)
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (w.lower _ hz) (half_pos w.height).le).trans
    ((le_div_iff₀ (w.pos hz)).mp h₂)

end RatioWeight

end FrontSelection
