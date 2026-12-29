module

public import Solutions.Support.ExponentialSum
public import Solutions.Support.WeightedPropagation
public import Solutions.Support.PayoffLines

/-! # Integrated phases for a decreasing family of exponential tilts -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

/-- A nonincreasing tilt with a freely chosen initial log amplitude. -/
structure PlaneWeight (S : ℝ) where
  k : Scalar
  weight : Weight 0 S k
  offset : ℝ

variable {S r s x t T σ δ M α : ℝ} {X A : Scalar} {g : Medium} {v : Traces} {u : Fields}

lemma CommonPath.drift (hc : CommonPath S g v u) :
    ∃ M, DriftBounds 0 S M (deriv (upperPath g v)) (growth g) := by
  obtain ⟨M,hM⟩ := drift_bounds zero_lt_one hc.1.1 hc.1.growth_continuous hc.lip 0
  rw [show graphDrift (upperPath g v) 1 = deriv (upperPath g v) by funext; simp [graphDrift],
    show graphRate (growth g) 1 0 = growth g by funext; simp [graphRate]] at hM
  exact ⟨M,by simpa using hM⟩

namespace PlaneWeight
variable (w : PlaneWeight S)

def rate (X A : Scalar) (t : ℝ) := ∫ y in (0:ℝ)..t, weightedRate (deriv X) A w.k y

def phase (X A : Scalar) (t : ℝ) := w.offset + w.rate X A t

def loss (M δ t : ℝ) := δ*(2*w.k 0+M)*(w.k 0-w.k t)

def bound (X A : Scalar) (T σ M δ t x : ℝ) :=
  Real.exp (T*(w.phase X A t + σ*t + w.loss M δ t) - w.k t*(x-T*X t))

def intercept (X A : Scalar) (σ M δ r : ℝ) :=
  w.phase X A r + σ*r + w.loss M δ r + w.k r*X r -
    ((w.k r)^2+σ)*r - primitive A r

lemma phase_zero (X A : Scalar) : w.phase X A 0 = w.offset := by simp [phase,rate]

lemma rate_cont (hd : DriftBounds 0 S M (deriv X) A) :
    ContinuousOn (w.rate X A) (Icc 0 S) := by
  simpa only [uIcc_of_le hd.lt.le] using! intervalIntegral.continuousOn_primitive_interval'
    (w.weight.weighted_int hd) (left_mem_uIcc (a := (0:ℝ)) (b := S))

lemma phase_cont (hd : DriftBounds 0 S M (deriv X) A) :
    ContinuousOn (w.phase X A) (Icc 0 S) := continuousOn_const.add (w.rate_cont hd)

lemma change (hd : DriftBounds 0 S M (deriv X) A) (hr : r ∈ Icc 0 S) (hs : s ∈ Icc 0 S) :
    w.phase X A s - w.phase X A r = ∫ y in r..s, weightedRate (deriv X) A w.k y := by
  have hi := w.weight.weighted_int hd
  rw [phase,phase,add_sub_add_left_eq_sub,rate,rate]
  exact sub_eq_iff_eq_add.mpr (by
    rw [add_comm]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hi.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le hr.1 hr.2)))
      (hi.mono_set (uIcc_subset_uIcc (mem_uIcc_of_le hr.1 hr.2) (mem_uIcc_of_le hs.1 hs.2)))).symm)

lemma loss_nonneg (hr : r ∈ Icc 0 S) (hM : 0 ≤ M) (hδ : 0 ≤ δ) : 0 ≤ w.loss M δ r := by
  have h₀ := left_mem_Icc.mpr (hr.1.trans hr.2)
  have h₁ := w.weight.2 _ h₀
  have h₂ := sub_nonneg.mpr (w.weight.1 h₀ hr hr.1)
  unfold loss
  positivity

lemma loss_mono (hr : r ∈ Icc 0 S) (hM : 0 ≤ M) (he : δ ≤ α) :
    w.loss M δ r ≤ w.loss M α r := by
  have h₀ := left_mem_Icc.mpr (hr.1.trans hr.2)
  have h₁ := w.weight.2 _ h₀
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (by positivity))
    (sub_nonneg.mpr (w.weight.1 h₀ hr hr.1))

lemma initial (X A : Scalar) (hT : 0 < T) (σ M δ r x : ℝ) :
    expPlane A T σ (w.k r) (w.intercept X A σ M δ r) (r*T) x = w.bound X A T σ M δ r x := by
  rw [expPlane,bound,intercept,mul_div_cancel_right₀ _ hT.ne']
  congr 1
  ring

lemma next (hd : DriftBounds 0 S M (deriv X) A) (ha : ContinuousOn A (Icc 0 S))
    (hr : r ∈ Icc 0 S) (hs : s ∈ Ioc r S) (hac : AbsolutelyContinuousOnInterval X r s)
    (hδ : s-r ≤ δ) (hT : 0 < T) (hx : T*X s ≤ x) (σ : ℝ) :
    expPlane A T σ (w.k r) (w.intercept X A σ M δ r) (s*T) x ≤ w.bound X A T σ M δ s x := by
  have hs' : s ∈ Icc 0 S := ⟨hr.1.trans hs.1.le,hs.2⟩
  have he := w.weight.step_error hd hr hs hδ
  have hi := hac.intervalIntegrable_deriv
  have hj := window_integrable ha hr hs'
  rw [← w.change hd hr hs',show tiltRate (deriv X) A (w.k r) =
    (fun y => (w.k r)^2-w.k r*deriv X y+A y) from rfl,
    intervalIntegral.integral_add (intervalIntegrable_const.sub (hi.const_mul _)) hj,
    intervalIntegral.integral_sub intervalIntegrable_const (hi.const_mul _),
    intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul,
    hac.integral_deriv_eq_sub,← primitive_sub ha hr hs'] at he
  rw [expPlane,bound,intercept,mul_div_cancel_right₀ _ hT.ne',Real.exp_le_exp,loss,loss]
  linarith only [mul_le_mul_of_nonneg_left he hT.le,
    mul_le_mul_of_nonneg_right (w.weight.1 hr hs' hs.1.le) (sub_nonneg.mpr hx)]

end PlaneWeight

end FrontSelection
