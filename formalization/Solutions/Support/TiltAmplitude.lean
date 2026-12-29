module

public import Solutions.Support.TiltComparison

/-! # Integrated constant-weight law and a short-time source envelope -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {a b L k m t D C : ℝ} {B Q f g : Scalar}

lemma TimeProbe.Slope.comp {p : TimeProbe a b B Q t} (hf : p.Slope f m)
    (hc : ContinuousOn f (Icc a b)) {d : ℝ} (hg : HasDerivAt g d (f t)) :
    p.Slope (fun r => g (f r)) (m*d) := by
  have ht : Tendsto (fun n => f (p.prev n)) atTop (𝓝 (f t)) :=
    (hc _ (Ioc_subset_Icc_self p.time)).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨p.tend,Eventually.of_forall fun n => Ioc_subset_Icc_self (p.mem n)⟩)
  have hu := (continuousAt_dslope_same.mpr hg.differentiableAt).tendsto.comp ht
  rw [dslope_same,hg.deriv] at hu
  refine (Tendsto.mul hf hu).congr' (Eventually.of_forall fun n => ?_)
  have he := sub_smul_dslope g (f t) (f (p.prev n))
  rw [smul_eq_mul] at he
  dsimp only [Function.comp_apply]
  rw [div_mul_eq_mul_div,← neg_sub (f (p.prev n)),neg_mul,he,neg_sub]

def tiltRate (B Q : Scalar) (k t : ℝ) := k^2-k*B t+Q t

def tiltAmp (a : ℝ) (B Q : Scalar) (k C t : ℝ) :=
  C * Real.exp (∫ r in a..t, tiltRate B Q k r)

namespace DriftBounds
variable (hb : DriftBounds a b L B Q)
include hb

lemma rate_int (k : ℝ) {r t : ℝ} (hr : a ≤ r) (ht : t ∈ Icc r b) :
    IntervalIntegrable (tiltRate B Q k) volume r t :=
  (intervalIntegrable_const.sub ((hb.drift.time_int hr ht 0).const_mul k)).add
    (hb.rate.time_int hr ht 0)

lemma rate_cont (k : ℝ) : ContinuousOn (fun t => ∫ r in a..t, tiltRate B Q k r) (Icc a b) := by
  simpa only [uIcc_of_le hb.lt.le] using intervalIntegral.continuousOn_primitive_interval'
    (hb.rate_int k le_rfl (right_mem_Icc.mpr hb.lt.le)) (left_mem_uIcc (a := a) (b := b))

lemma primitive_slope (p : TimeProbe a b B Q t) (k : ℝ) :
    p.Slope (fun y => ∫ r in a..y, tiltRate B Q k r) (k^2-k*p.β+p.q) := by
  refine (((p.drift.const_mul k).const_sub (k^2)).add p.rate).congr'
    (Eventually.of_forall fun n => ?_)
  have h₁ := (p.mem n).1.le
  have h₂ : t ∈ Icc (p.prev n) b := ⟨(p.inside n).2.le,p.time.2⟩
  have h₃ : IntervalIntegrable B volume (p.prev n) t := hb.drift.time_int h₁ h₂ 0
  have h₄ : IntervalIntegrable Q volume (p.prev n) t := hb.rate.time_int h₁ h₂ 0
  dsimp only
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hb.rate_int k le_rfl (Ioc_subset_Icc_self (p.mem n))) (hb.rate_int k h₁ h₂),
    add_sub_cancel_left]
  unfold tiltRate meanOn
  rw [intervalIntegral.integral_add (intervalIntegrable_const.sub (h₃.const_mul _)) h₄,
    intervalIntegral.integral_sub intervalIntegrable_const (h₃.const_mul _),
    intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul]
  have := p.lag n
  field_simp

lemma homogeneous (k : ℝ) (hc : 0 ≤ C) :
    ExpEnvelope a b B Q (tiltAmp a B Q k C) k 0 := by
  refine ⟨continuousOn_const.mul (hb.rate_cont k).rexp,fun _ _ => mul_nonneg hc (Real.exp_pos _).le,?_⟩
  intro t p
  have he := (hb.primitive_slope p k).comp (hb.rate_cont k) (Real.hasDerivAt_exp _)
  refine ⟨(k^2-k*p.β+p.q)*tiltAmp a B Q k C t,?_,by simp⟩
  unfold TimeProbe.Slope at he
  unfold tiltAmp
  rw [mul_left_comm _ C]
  refine (he.const_mul C).congr' (Eventually.of_forall fun _ => ?_)
  dsimp only
  ring

lemma rate_upper (p : TimeProbe a b B Q t) (hk : 0 ≤ k) :
    k^2-k*p.β+p.q ≤ k^2 + k*L + L := by
  have h₁ := (neg_le_abs p.β).trans (p.beta_bound hb)
  have h₂ := (le_abs_self p.q).trans (p.rate_bound hb)
  nlinarith

lemma forced (hk : 0 ≤ k) (hd : 0 ≤ D) :
    ExpEnvelope a b B Q (fun t => D*(t-a)*Real.exp ((k^2 + k*L + L)*(t-a))) k D := by
  let R := k^2+k*L+L
  have hL := hb.nonneg
  have hR : 0 ≤ R := by unfold R; positivity
  refine ⟨by fun_prop,fun r hr => mul_nonneg (mul_nonneg hd (sub_nonneg.mpr hr.1))
    (Real.exp_pos _).le,?_⟩
  intro t p
  have h₁ := (hasDerivAt_id' t).sub_const a
  have h₂ := (h₁.const_mul D).mul (h₁.const_mul R).exp
  refine ⟨_,p.deriv h₂.hasDerivWithinAt,?_⟩
  have h₃ := sub_nonneg.mpr p.time.1.le
  have h₄ := le_mul_of_one_le_right hd (Real.one_le_exp_iff.mpr (mul_nonneg hR h₃))
  have h₅ := mul_le_mul_of_nonneg_right (hb.rate_upper p hk)
    (show 0 ≤ D*(t-a)*Real.exp (R*(t-a)) by positivity)
  unfold R at *
  linarith only [h₄,h₅]

end DriftBounds

end FrontSelection
