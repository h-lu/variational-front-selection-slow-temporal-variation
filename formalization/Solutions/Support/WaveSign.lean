module

public import Solutions.Support.UpperSlope

/-! # Strict monotonicity and speed of normalized connections -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {g : Medium} {s x y c : ℝ} {W : Scalar}

lemma exp_weight_anti {f : Scalar} {k : ℝ} (hd : Differentiable ℝ f)
    (hle : ∀ x, deriv f x + k * f x ≤ 0) : Antitone (fun x => Real.exp (k*x)*f x) := by
  have h (x : ℝ) := (((hasDerivAt_id' x).const_mul k).exp).mul (hd x).hasDerivAt
  apply antitone_of_deriv_nonpos (fun x => (h x).differentiableAt)
  intro x
  rw [(h x).deriv]
  linarith only [mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (k*x)).le (hle x)]

namespace WaveEquation

variable (hw : WaveEquation g s c W)
include hw

lemma diff : Differentiable ℝ W := hw.1.differentiable (by norm_num)

lemma diff' : Differentiable ℝ (deriv W) := by
  have hd : ContDiff ℝ (1+1) W := hw.1
  exact hd.deriv'.differentiable one_ne_zero

lemma ode (x : ℝ) : HasDerivAt (deriv W) (-c*deriv W x - reaction g s (W x)) x := by
  rw [show -c*deriv W x - reaction g s (W x) = deriv (deriv W) x by
    linarith only [hw.2.2.2.2 x]]
  exact (hw.diff' x).hasDerivAt

variable (hm : Antitone W)
include hm

lemma range (x : ℝ) : W x ∈ unitI :=
  ⟨hm.le_of_tendsto hw.2.2.2.1 x,hm.ge_of_tendsto hw.2.2.1 x⟩

variable (h : Frozen g s)
include h

lemma reaction_nonneg (x : ℝ) : 0 ≤ reaction g s (W x) :=
  mul_nonneg (mul_nonneg (hw.range hm x).1 (sub_nonneg.mpr (hw.range hm x).2))
    (h.nonneg (hw.range hm x))

lemma interior_neg (hx : W x ∈ Ioo (0:ℝ) 1) : deriv W x < 0 := by
  obtain ⟨S,hg,hs⟩ := h
  apply hm.deriv_nonpos.lt_of_ne
  intro he
  have hmax : IsLocalMax (deriv W) x :=
    Eventually.of_forall fun _ => hm.deriv_nonpos.trans_eq he.symm
  have he' := hmax.hasDerivAt_eq_zero (hw.ode x)
  rw [he,mul_zero,zero_sub,neg_eq_zero] at he'
  exact (hg.reaction_pos hs hx).ne' he'

lemma neg_zero : deriv W 0 < 0 := hw.interior_neg hm h (by rw [hw.2.1]; constructor <;> norm_num)

lemma neg_right (hx : 0 ≤ x) : deriv W x < 0 := by
  have hle := exp_weight_anti (k := c) hw.diff' (fun z => by
    linarith only [hw.2.2.2.2 z,hw.reaction_nonneg hm h z]) hx
  have hlt := hle.trans_lt (mul_neg_of_pos_of_neg (Real.exp_pos _) (hw.neg_zero hm h))
  exact neg_of_mul_neg_right hlt (Real.exp_pos _).le

lemma neg_left (hx : x ≤ 0) : deriv W x < 0 := by
  obtain ⟨M,hM,hb⟩ := h.bound
  let f := fun z => 1 - W z - deriv W z
  let k := -(1+|c|+M)
  have hdf (z : ℝ) := (((hw.diff z).hasDerivAt).const_sub 1).sub (hw.ode z)
  have hd : Differentiable ℝ f := fun z => (hdf z).differentiableAt
  have hle : ∀ z, deriv f z + k * f z ≤ 0 := by
    intro z
    have hu := hw.range hm z
    have hj := sub_nonneg.mpr hu.2
    have hd' : deriv W z ≤ 0 := hm.deriv_nonpos
    have hq : reaction g s (W z) ≤ M * (1-W z) := by
      rw [reaction,mul_right_comm]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_left (h.nonneg hu) hu.2).trans (hb _ hu)) hj
    rw [show deriv f z = _ from (hdf z).deriv]
    unfold f k
    linarith only [hq,hj,mul_nonneg (abs_nonneg c) hj,
      mul_nonpos_of_nonneg_of_nonpos hM.le hd',
      mul_nonpos_of_nonneg_of_nonpos (neg_le_abs c |> neg_le.mp |> sub_nonneg.mpr) hd']
  have hp : 0 < f 0 := by
    unfold f
    rw [hw.2.1]
    linarith only [hw.neg_zero hm h]
  have hx' := pos_of_mul_pos_right ((mul_pos (Real.exp_pos _) hp).trans_le
    (exp_weight_anti hd hle hx)) (Real.exp_pos _).le
  rcases (hw.range hm x).2.eq_or_lt with e|e
  · unfold f at hx'
    linarith only [hx',e]
  apply hw.interior_neg hm h
  exact ⟨(show 0 < W 0 by rw [hw.2.1]; norm_num).trans_le (hm hx),e⟩

lemma neg (x : ℝ) : deriv W x < 0 := (le_total x 0).elim
  (hw.neg_left hm h) (hw.neg_right hm h)

lemma strict : Wave g s c W := ⟨strictAnti_of_deriv_neg (hw.neg hm h),hw⟩

end WaveEquation

namespace Wave

variable (hw : Wave g s c W)
include hw

lemma range (x : ℝ) : W x ∈ Ioo (0:ℝ) 1 :=
  ⟨((hw.2.range hw.1.antitone (x+1)).1).trans_lt (hw.1 (by linarith)),
    (hw.1 (show x-1 < x by linarith)).trans_le (hw.2.range hw.1.antitone _).2⟩

lemma neg (h : Frozen g s) (x : ℝ) : deriv W x < 0 := hw.2.neg hw.1.antitone h x

lemma small_left (t : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ x ≤ t, -deriv W x ≤ δ := by
  obtain ⟨a,ha,ha'⟩ := ((eventually_le_atBot t).and
    (hw.2.2.2.1.eventually (lt_mem_nhds (show 1-δ < 1 by linarith)))).exists
  obtain ⟨x,hx,he⟩ := exists_deriv_eq_slope W (show a-1 < a by linarith)
    hw.2.diff.continuous.continuousOn hw.2.diff.differentiableOn
  rw [show a-(a-1) = 1 by ring,div_one] at he
  change 1-δ < W a at ha'
  exact ⟨x,hx.2.le.trans ha,by linarith only [he,ha',(hw.range (a-1)).2]⟩

lemma small_right (t : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ x ≥ t, -deriv W x ≤ δ := by
  obtain ⟨a,ha,ha'⟩ := ((eventually_ge_atTop t).and
    (hw.2.2.2.2.1.eventually (gt_mem_nhds hδ))).exists
  obtain ⟨x,hx,he⟩ := exists_deriv_eq_slope W (show a < a+1 by linarith)
    hw.2.diff.continuous.continuousOn hw.2.diff.differentiableOn
  rw [show a+1-a = 1 by ring,div_one] at he
  change W a < δ at ha'
  exact ⟨x,ha.trans hx.1.le,by linarith only [he,ha',(hw.range (a+1)).1]⟩

lemma speed_pos (h : Frozen g s) : 0 < c := by
  by_contra! hc
  have ha : Antitone (deriv W) := by
    apply antitone_of_deriv_nonpos hw.2.diff'
    intro x
    rw [(hw.2.ode x).deriv]
    exact sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.mpr hc)
      (hw.neg h x).le).trans (hw.2.reaction_nonneg hw.1.antitone h x))
  obtain ⟨x,hx,hd⟩ := hw.small_right 0 (half_pos (neg_pos.mpr (hw.neg h 0)))
  linarith only [ha hx,hd,hw.neg h 0]

lemma inverse_exists (y : ℝ) : ∃! x, W x = logistic y := by
  obtain ⟨a,ha⟩ := (hw.2.2.2.2.1.eventually (gt_mem_nhds (logistic_pos y))).exists
  obtain ⟨b,hb⟩ := (hw.2.2.2.1.eventually (lt_mem_nhds (logistic_lt y))).exists
  obtain ⟨x,hx⟩ := intermediate_value_univ a b hw.2.diff.continuous
    (show logistic y ∈ Icc (W a) (W b) from ⟨ha.le,hb.le⟩)
  exact ⟨x,hx,fun _ h' => hw.1.injective (h'.trans hx.symm)⟩

lemma inverse (y : ℝ) : W (waveInverse W y) = logistic y :=
  Classical.epsilon_spec (hw.inverse_exists y).exists

end Wave

end FrontSelection
