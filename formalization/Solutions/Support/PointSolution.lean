module

public import Solutions.Support.KernelCalculus
public import Solutions.Support.Primitive

/-! # Physical-time propagation and ray cost of a point mass -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {S r h T t : ℝ} {a : Scalar}

def pointWeight (a : Scalar) (T r h t : ℝ) :=
  Real.exp (T * (primitive a (t/T) - primitive a r - h))

lemma point_time (ha : ContinuousOn a (Icc 0 S)) (hr : 0 ≤ r) (hT : 0 < T)
    (ht : t ∈ Icc (T*r) (S*T)) (h : ℝ) :
    HasDerivWithinAt (pointWeight a T r h) (a (t/T) * pointWeight a T r h t)
      (Icc (T*r) (S*T)) t := by
  have hm : MapsTo (fun t => t/T) (Icc (T*r) (S*T)) (Icc 0 S) :=
    fun _ hx => div_mem_window hT ⟨(mul_nonneg hT.le hr).trans hx.1,hx.2⟩
  have hd := (primitive_deriv ha (hm ht)).comp t
    ((hasDerivAt_id' t).div_const T).hasDerivWithinAt hm
  convert! (((hd.sub_const (primitive a r)).sub_const h).const_mul T).exp using 1
  simp only [pointWeight,Function.comp_apply]
  field_simp

lemma point_initial (ha : ContinuousOn a (Icc 0 S)) (hr : r ∈ Ico 0 S) (hT : 0 < T)
    (h : ℝ) {v : Scalar} {C : ℝ} (hc : Continuous v) (hb : ∀ x, |v x| ≤ C) :
    Tendsto (fun t => ∫ x, pointSolution a T r h t x * v x) (𝓝[>] (T*r))
      (𝓝 (Real.exp (-T*h) * v 0)) := by
  have hlt : T*r < S*T := by rw [mul_comm T]; exact mul_lt_mul_of_pos_right hr.2 hT
  have hw := (point_time ha hr.1 hT (left_mem_Icc.mpr hlt.le) h).continuousWithinAt
  have ht : Tendsto (fun t => t-T*r) (𝓝[>] (T*r)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa using (show Tendsto (fun x => x) (𝓝[>] (T*r)) (𝓝 (T*r)) from
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).sub_const (T*r),
      eventually_mem_nhdsWithin.mono fun _ ht => sub_pos.mpr ht⟩
  have hw' := (hw.mono Ioc_subset_Icc_self).tendsto
  rw [nhdsWithin_Ioc_eq_nhdsGT hlt] at hw'
  have he : pointWeight a T r h (T*r) = Real.exp (-T*h) := by
    rw [pointWeight,mul_div_cancel_left₀ _ hT.ne',sub_self,zero_sub,mul_neg,neg_mul]
  rw [← he]
  simp_rw [pointSolution,mul_assoc,integral_const_mul]
  exact hw'.mul ((kernel_initial hc hb).comp ht)

lemma point_space (a : Scalar) (T r h t : ℝ) : ContDiff ℝ 2 (pointSolution a T r h t) :=
  contDiff_const.mul (kernel_space _ _)

lemma point_equation (ha : ContinuousOn a (Icc 0 S)) (hr : 0 ≤ r) (hT : 0 < T)
    (ht : t ∈ Ioc (T*r) (S*T)) (h x : ℝ) :
    let w := pointSolution a T r h
    HasDerivWithinAt (fun τ => w τ x) (dxx w t x + a (t/T)*w t x) (Ioc (T*r) (S*T)) t := by
  have he : dx (pointSolution a T r h) t =
      fun y => pointWeight a T r h t * deriv (kernel (t-T*r)) y := by
    funext y
    exact deriv_const_mul _ (kernel_deriv _ y).differentiableAt
  have hk := (kernel_time (sub_pos.mpr ht.1) x).comp t ((hasDerivAt_id' t).sub_const (T*r))
  have hw := (point_time ha hr hT (Ioc_subset_Icc_self ht) h).mono Ioc_subset_Icc_self
  dsimp only [dxx]
  rw [he,deriv_const_mul _ (kernel_deriv2 _ x).differentiableAt]
  convert! hw.mul hk.hasDerivWithinAt using 1
  change _ + _ * (pointWeight a T r h t * kernel (t-T*r) x) =
    _ * kernel (t-T*r) x + _
  ring

lemma point_ray (a : Scalar) (hT : 0 < T) {v : ℝ} (hv : r < v) (h lam : ℝ) :
    Real.log (pointSolution a T r h (v*T) (2*lam*T*(v-r))) / T =
      primitive a v - primitive a r - h - lam^2*(v-r) -
      Real.log (4*Real.pi*T*(v-r)) / (2*T) := by
  have hp := sub_pos.mpr hv
  rw [pointSolution,mul_div_cancel_right₀ _ hT.ne',show v*T-T*r=T*(v-r) by ring,
    Real.log_mul (Real.exp_pos _).ne' (kernel_pos (by positivity) _).ne',
    Real.log_exp,kernel,Real.log_div (by positivity) (by positivity),
    Real.log_exp,Real.log_sqrt (by positivity),← mul_assoc (4*Real.pi)]
  field_simp
  ring

end FrontSelection
