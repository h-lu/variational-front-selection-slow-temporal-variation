module

public import Solutions.Support.UpperRegion
public import Solutions.Support.ClosedBranch

/-! # A height supersolution for the nonlinear slope equation -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {S T B α k Y M N a b t y p : ℝ} {g : Medium} {v : Scalar} {u X : Field}

def slopeBarrier (B α k Y M N a t y : ℝ) :=
  B + α*(1-Real.exp (-(y-Y)/2)) +
    M*(Real.exp (k*(y-Y-k*B^2*(t-a))) + Real.exp (k*(y-N)))

def barrierMoving (B k Y M a t y : ℝ) := M*Real.exp (k*(y-Y-k*B^2*(t-a)))

def barrierRight (k M N y : ℝ) := M*Real.exp (k*(y-N))

lemma barrier_time (B α k Y M N a t y : ℝ) :
    HasDerivAt (fun r => slopeBarrier B α k Y M N a r y)
      (-k^2*B^2*barrierMoving B k Y M a t y) t := by
  have he := (((((hasDerivAt_id' t).sub_const a).const_mul (k*B^2)).const_sub
    (y-Y)).const_mul k).exp
  convert! ((he.add_const (Real.exp (k*(y-N)))).const_mul M).const_add
    (B + α*(1-Real.exp (-(y-Y)/2))) using 1
  unfold barrierMoving
  ring

lemma barrier_first (B α k Y M N a t y : ℝ) :
    HasDerivAt (slopeBarrier B α k Y M N a t)
      (α/2*Real.exp (-(y-Y)/2) + k*(barrierMoving B k Y M a t y + barrierRight k M N y)) y := by
  have he := ((((hasDerivAt_id' y).sub_const Y).neg.div_const 2).exp.const_sub 1).const_mul α
  have h₁ := ((((hasDerivAt_id' y).sub_const Y).sub_const (k*B^2*(t-a))).const_mul k).exp
  have h₂ := (((hasDerivAt_id' y).sub_const N).const_mul k).exp
  convert! (he.const_add B).fun_add ((h₁.fun_add h₂).const_mul M) using 1
  unfold barrierMoving barrierRight
  simp only [Pi.neg_apply]
  ring

lemma barrier_second (B α k Y M N a t y : ℝ) :
    deriv (deriv (slopeBarrier B α k Y M N a t)) y =
      -(α/4*Real.exp (-(y-Y)/2)) + k^2*(barrierMoving B k Y M a t y + barrierRight k M N y) := by
  have h : deriv (slopeBarrier B α k Y M N a t) = fun z =>
      α/2*Real.exp (-(z-Y)/2) + k*(barrierMoving B k Y M a t z + barrierRight k M N z) :=
    funext fun _ => (barrier_first _ _ _ _ _ _ _ _ _).deriv
  rw [h]
  have he := (((hasDerivAt_id' y).sub_const Y).neg.div_const 2).exp.const_mul (α/2)
  have h₁ := ((((hasDerivAt_id' y).sub_const Y).sub_const (k*B^2*(t-a))).const_mul k).exp.const_mul M
  have h₂ := (((hasDerivAt_id' y).sub_const N).const_mul k).exp.const_mul M
  refine HasDerivAt.deriv ?_
  convert! he.fun_add ((h₁.fun_add h₂).const_mul k) using 1
  unfold barrierMoving barrierRight
  simp only [Pi.neg_apply]
  ring

lemma barrier_algebra {A e f d q r : ℝ} (hk : 0 < k) (hB : 0 < B) (hp : B ≤ p)
    (hA : 0 ≤ A) (he : 0 ≤ e) (hf : 0 ≤ f)
    (hd : d ≤ -2*k*p^2) (hq : q ≤ -A + k^2*(e+f)) (hr : r ≤ p^2*A) :
    p^2*q + d*(2*A+k*(e+f)) + r ≤ -k^2*B^2*e := by
  have h₁ := mul_le_mul_of_nonneg_right hd (show 0 ≤ 2*A+k*(e+f) by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hq (sq_nonneg p)
  have h₃ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hB.le hp 2) (sq_nonneg k)) he
  linarith only [h₁,h₂,h₃,hr,show 0 ≤ k*p^2*A by positivity,show 0 ≤ k^2*p^2*f by positivity]

lemma barrier_base (hα : 0 < α) (hy : Y ≤ y) (B k M N a t : ℝ) :
    B + (barrierMoving B k Y M a t y + barrierRight k M N y) ≤
      slopeBarrier B α k Y M N a t y := by
  unfold slopeBarrier barrierMoving barrierRight
  rw [mul_add,add_assoc B]
  have h : Real.exp (-(y-Y)/2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  linarith only [mul_nonneg hα.le (sub_nonneg.mpr h)]


namespace UpperRegion

variable {l r : ℝ} (h : UpperRegion g l r B α k Y)
    (c : ClosedBranch S T g v u X a b Y N)
    (hw : ∀ t ∈ Icc a b, t/T ∈ Icc l r)
include h c hw

lemma test (hM : 0 < M) :
    BoxTest a b Y N 0 (fun t y => branchSlope u X t y - slopeBarrier B α k Y M N a t y) := by
  intro t ht y hy hp hm
  have hz : (t,y) ∈ Ioo a b ×ˢ Ioo Y N := ⟨ht,hy⟩
  have h₁ := c.interior.slope_time hz
  have h₂ := barrier_time B α k Y M N a t y
  have h₃ : ContDiffAt ℝ 2 (slopeBarrier B α k Y M N a t) y := by unfold slopeBarrier; fun_prop
  obtain ⟨hd,he⟩ := spatial_contact (c.interior.smooth hz) h₃ hm
  rw [barrier_second] at he
  rw [(barrier_first _ _ _ _ _ _ _ _ _).deriv] at hd
  have h₄ := hw t (Ioo_subset_Icc_self ht)
  have h₅ : 0 ≤ barrierMoving B k Y M a t y := (mul_pos hM (Real.exp_pos _)).le
  have h₆ : 0 ≤ barrierRight k M N y := (mul_pos hM (Real.exp_pos _)).le
  have h₇ : B ≤ branchSlope u X t y :=
    ((le_add_of_nonneg_right (add_nonneg h₅ h₆)).trans
      (barrier_base h.size hy.1.le _ _ _ _ _ _)).trans (sub_pos.mp hp).le
  refine ⟨_,h₁.fun_sub h₂,?_⟩
  rw [zero_mul,sub_nonpos,slopeRHS,dx,hd,
    show α/2*Real.exp (-(y-Y)/2) = 2*(α/4*Real.exp (-(y-Y)/2)) by ring]
  exact barrier_algebra h.rate h.base h₇
    (mul_nonneg (by have := h.size; positivity) (Real.exp_pos _).le) h₅ h₆
    (h.drift _ h₄ _ hy.1.le _ h₇) he (h.source _ h₄ _ hy.1.le _ h₇)

lemma compare (hM : 0 < M) (hm : ∀ t ∈ Icc a b, ∀ y ∈ Icc Y N, branchSlope u X t y ≤ M)
    (hl : ∀ t ∈ Icc a b, branchSlope u X t Y ≤ B)
    (ht : t ∈ Icc a b) (hy : y ∈ Icc Y N) :
    branchSlope u X t y ≤ slopeBarrier B α k Y M N a t y := by
  have hf : Continuous (Function.uncurry (slopeBarrier B α k Y M N a)) := by
    unfold Function.uncurry slopeBarrier
    fun_prop
  have he := h.base
  have hk := h.rate
  have h₁ (t y) : 0 < barrierMoving B k Y M a t y := mul_pos hM (Real.exp_pos _)
  have h₂ (y) : 0 < barrierRight k M N y := mul_pos hM (Real.exp_pos _)
  have hab := ht.1.trans ht.2
  have hYN := hy.1.trans hy.2
  apply sub_nonpos.mp
  refine (h.test c hw hM).compare (c.cont.sub hf.continuousOn) ?_ ?_ ?_ ht hy
  · intro z hz
    have ha : M ≤ barrierMoving B k Y M a a z := by
      apply le_mul_of_one_le_right hM.le
      rw [Real.one_le_exp_iff,sub_self,mul_zero,sub_zero]
      exact mul_nonneg hk.le (sub_nonneg.mpr hz.1)
    exact sub_nonpos.mpr ((hm _ (left_mem_Icc.mpr hab) _ hz).trans
      (ha.trans ((le_add_of_nonneg_right (h₂ z).le).trans
        ((le_add_of_nonneg_left he.le).trans (barrier_base h.size hz.1 _ _ _ _ _ _)))))
  · intro s hs
    exact sub_nonpos.mpr ((hl _ hs).trans ((le_add_of_nonneg_right
      (add_nonneg (h₁ s Y).le (h₂ Y).le)).trans (barrier_base h.size le_rfl _ _ _ _ _ _)))
  intro s hs
  have hr : M = barrierRight k M N N := by simp [barrierRight]
  exact sub_nonpos.mpr ((hm _ hs _ (right_mem_Icc.mpr hYN)).trans (hr.le.trans
    ((le_add_of_nonneg_left (h₁ _ _).le).trans
      ((le_add_of_nonneg_left he.le).trans (barrier_base h.size hYN _ _ _ _ _ _)))))

end UpperRegion


lemma barrier_small {C : ℝ} (hα : 0 < α) (hC : 0 < C) (hk : 0 < k) :
    ∀ᶠ D in atTop, 1 ≤ D ∧ ∀ B Y a t y : ℝ, 0 ≤ Y → y ≤ D → 2*D ≤ k*B^2*(t-a) →
      slopeBarrier B α k Y (3*C*D) (2*D) a t y ≤ B+α+α := by
  filter_upwards [eventually_ge_atTop 1,linear_le_exp hk (6*C/α)] with D hD h₁
  refine ⟨hD,?_⟩
  intro B Y a t y hY hy ht
  have h₂ : 0 ≤ D := zero_le_one.trans hD
  have h₃ : Real.exp (k*(y-Y-k*B^2*(t-a))) ≤ Real.exp (-(k*D)) := by
    rw [Real.exp_le_exp,← mul_neg]
    exact mul_le_mul_of_nonneg_left (by linarith only [hY,hy,ht]) hk.le
  have h₄ : Real.exp (k*(y-2*D)) ≤ Real.exp (-(k*D)) := by
    rw [Real.exp_le_exp,← mul_neg]
    exact mul_le_mul_of_nonneg_left (by linarith only [hy]) hk.le
  have h₅ : 6*C*D*Real.exp (-(k*D)) ≤ α := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    rw [div_mul_eq_mul_div,div_le_iff₀' hα] at h₁
    exact h₁
  unfold slopeBarrier
  exact add_le_add (add_le_add le_rfl (mul_le_of_le_one_right hα.le
    (sub_le_self _ (Real.exp_pos _).le))) ((mul_le_mul_of_nonneg_left
      (add_le_add h₃ h₄) (by positivity : 0 ≤ 3*C*D)).trans (by linarith only [h₅]))

lemma barrier_pad {C D : ℝ} (hC : 0 < C) (hD : 1 ≤ D) (hY : 0 < Y)
    (hy : y ∈ Icc Y (2*D)) : C * Real.sqrt (1+|y|) ≤ 3*C*D := by
  have hy' := hY.trans_le hy.1
  rw [abs_of_pos hy',mul_comm (3:ℝ) C,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC.le
  rw [Real.sqrt_le_iff]
  constructor
  · linarith
  nlinarith only [hy.2,hD,sq_nonneg (D-1)]

end FrontSelection
