module

public import Solutions.Support.BlendedProfile
public import Solutions.Support.ShortWall
public import Solutions.Support.SlopeEnds

/-! # Interpolated profiles and their drift residual -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {S η κ m γ C Y β s z B R T : ℝ} {P Φ : Field} {g : Medium}

lemma SlopeFamily.interpolated (hp : SlopeFamily P)
    (h : ∀ s ∈ Icc 0 S, FitsSlope g η κ Y s (P s)) :
    Interpolated S g η κ P (blendProfile P) := by
  obtain ⟨m,hm,C,hC,hb⟩ := hp.bounds
  let A := C/m^2*C*C
  let D := (1+C+2*C^2)*Real.exp (C*(max Y 0/m))
  refine ⟨m,hm,max C (max A D),lt_max_of_lt_left hC,Y,fun s hs =>
    ⟨hp.space s,hp.profile_smooth s,fun y =>
      ⟨⟨(hb _ _).1.1,(hb _ _).1.2.trans (le_max_left _ _)⟩,hp.profile_normal _ _,h s hs y⟩,
      fun x => ⟨logistic_mem _,⟨_,(hp.profile_time s x).differentiableAt.hasDerivAt.hasDerivWithinAt,?_⟩,
        fun hx => ?_⟩⟩⟩
  · rw [mul_assoc _ (blendProfile P s x)]
    refine (hp.profile_time_bound hm hC hb s x).trans
      (mul_le_mul_of_nonneg_right ?_ (jac_pos _).le)
    exact mul_le_mul ((le_max_left A D).trans (le_max_right _ _)) (le_add_of_nonneg_left one_pos.le)
      (abs_nonneg _) ((le_max_left C _).trans' hC.le)
  exact (hp.profile_right hm hC hb (fun y hy => (h s hs y).2 hy) hx).trans
    (mul_le_mul_of_nonneg_right ((le_max_right A D).trans (le_max_right _ _)) (Real.exp_pos _).le)

lemma SlopeFamily.profile_residual (hp : SlopeFamily P) (g : Medium) (β s z : ℝ) :
    let y := invCoord P s z
    let φ := blendProfile P;
    - dxx φ s z - β * dx φ s z - reaction g s (φ s z) =
      (β - heightSpeedAt g s (P s) y)*P s y*jac y := by
  intro y φ
  unfold φ dxx
  rw [show dx (blendProfile P) s z = _ from (hp.profile_dx s z).deriv,(hp.profile_dxx s z).deriv]
  change - (jac y * (skew y * P s y - deriv (P s) y) * P s y) - β*(-jac y * P s y) -
    jac y * g s (logistic y) = _
  unfold heightSpeedAt
  have := (hp.pos s y).ne'
  field_simp
  ring

lemma SlopeFamily.left (hp : SlopeFamily P) (hγ : 0 < γ) :
    ∀ᶠ B : ℝ in atTop, ∀ s z, z ≤ -B → coreProfile (blendProfile P) γ s z = 1 := by
  obtain ⟨m,hm,C,hC,hb⟩ := hp.bounds
  have h : Tendsto (fun B : ℝ => (1+γ)*logistic (m*(-B))) atTop (𝓝 ((1+γ)*1)) :=
    (logistic_bot.comp (tendsto_neg_atTop_atBot.const_mul_atBot hm)).const_mul _
  filter_upwards [eventually_ge_atTop 0,h.eventually (lt_mem_nhds (by linarith : (1:ℝ) < (1+γ)*1))]
    with B hB he
  intro s z hz
  have h₁ := (hp.inv_secant (fun s y => (hb s y).1) s (hz.trans (neg_nonpos.mpr hB))).1
  rw [hp.inverse_zero] at h₁
  refine min_eq_left (le_trans (le_of_lt he) (mul_le_mul_of_nonneg_left
    (logistic_anti.antitone ?_) (by positivity)))
  linarith only [h₁,mul_le_mul_of_nonneg_left hz hm.le]

lemma Admissible.scaling (hg : Admissible S g) (hs : s ∈ Icc 0 S)
    {L u : ℝ} (hl : ∀ y ∈ unitI, ∀ z ∈ unitI, |g s y - g s z| ≤ L * |y-z|)
    (hu : u ∈ unitI) (hγ : 0 < γ) (hL : 0 < L) (ha : (1+γ)*u ≤ 1) :
    reaction g s ((1+γ)*u) ≤ (1+γ) * (reaction g s u + L*γ*(u*(1-u))) := by
  have hn := hu.1
  have hp : (1+γ)*u ∈ unitI := ⟨by positivity,ha⟩
  have h := (le_abs_self _).trans (hl _ hp _ hu)
  rw [show (1+γ)*u-u = γ*u by ring,abs_of_nonneg (by positivity)] at h
  have h₁ := h.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hγ.le hu.2) hL.le)
  unfold reaction
  nlinarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (1+γ)*u*(1-u) from
    mul_nonneg hp.1 (sub_nonneg.mpr hu.2)),
    mul_nonneg (show 0 ≤ (1+γ)*u*(γ*u) by positivity) (hg.nonneg hs hp)]

lemma strict_core (hp : SlopeFamily P) (ha : coreProfile (blendProfile P) γ s z < 1)
    (hT : 0 < T) :
    let Φ := blendProfile P
    let Ψ := coreProfile Φ γ
    let d := deriv (fun r => Φ r z) s
    Ψ s z = (1+γ)*Φ s z ∧ ContDiffAt ℝ 2 (Ψ s) z ∧
    dx Ψ s z = (1+γ)*dx Φ s z ∧ dxx Ψ s z = (1+γ)*dxx Φ s z ∧
    HasDerivAt (fun t => Ψ (t/T) z) ((1+γ)*(d/T)) (s*T) := by
  intro Φ Ψ d
  have h : (1+γ)*Φ s z < 1 := (min_lt_iff.mp ha).resolve_left (lt_irrefl _)
  have hd : ContDiff ℝ 2 (Φ s) := hp.profile_smooth _
  have he : Ψ s =ᶠ[𝓝 z] (fun w => (1+γ)*Φ s w) :=
    ((continuous_const.mul hd.continuous).continuousAt.eventually (gt_mem_nhds h)).mono
      fun _ hl => min_eq_right (le_of_lt hl)
  refine ⟨he.eq_of_nhds, (contDiffAt_const.mul hd.contDiffAt).congr_of_eventuallyEq he,
    he.deriv_eq.trans ((has_first hd.contDiffAt).const_mul _).deriv,?_,?_⟩
  · refine he.deriv.deriv_eq.trans ?_
    rw [show deriv (fun w => (1+γ)*Φ s w) =
      (fun w => (1+γ)*deriv (Φ s) w) from
        funext fun w => ((has_first hd.contDiffAt).const_mul _).deriv]
    exact ((has_second hd.contDiffAt).const_mul _).deriv
  have hd' : HasDerivAt (fun r => Φ r z) d (s*T/T) := by
    rw [mul_div_cancel_right₀ _ hT.ne']
    exact (hp.profile_time s z).differentiableAt.hasDerivAt
  have hj := (hd'.comp (s*T) (h := fun t => t/T) ((hasDerivAt_id' (s*T)).div_const T)).const_mul (1+γ)
  rw [← mul_div_assoc,mul_one] at hj
  apply hj.congr_of_eventuallyEq
  have hi : (1+γ)*Φ (s*T/T) z < 1 := by rwa [mul_div_cancel_right₀ _ hT.ne']
  exact (hj.continuousAt.eventually (gt_mem_nhds hi)).mono fun _ hl => min_eq_right (le_of_lt hl)

def CoreTest (S : ℝ) (g : Medium) (η γ c : ℝ) (Φ : Field) (B R T : ℝ) : Prop :=
  let Ψ := coreProfile Φ γ
  ∀ s ∈ Icc 0 S, ∀ z ∈ Icc (-B) R, Ψ s z < 1 →
    ContDiffAt ℝ 2 (Ψ s) z ∧
    ∃ d, HasDerivAt (fun t => Ψ (t/T) z) d (s*T) ∧
      ∀ β ≥ leastSpeed g s + η,
        c * Φ s z * (1 - Φ s z) ≤ d - dxx Ψ s z - β * dx Ψ s z - reaction g s (Ψ s z)

lemma SlopeFamily.core_test (hp : SlopeFamily P) (hg : Admissible S g) (he : 0 < η)
    (h : ∀ s ∈ Icc 0 S, FitsSlope g η κ Y s (P s)) :
    ∀ᶠ γ : ℝ in 𝓝[>] 0, ∃ c > (0:ℝ), ∀ B R,
      ∀ᶠ T : ℝ in atTop, CoreTest S g η γ c (blendProfile P) B R T := by
  obtain ⟨m,hm,C,hC,hb⟩ := hp.bounds
  obtain ⟨L,hL,hl⟩ := hg.amp_lip
  let c := η*m/4
  have hc : 0 < c := by unfold c; positivity
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (show 0 < c/L by positivity))] with γ hγ hγ'
  have h₀ : 0 < γ := hγ
  have h₁ : L*γ ≤ c := by rw [mul_comm]; exact ((lt_div_iff₀ hL).mp hγ').le
  refine ⟨c,hc,fun B R => ?_⟩
  let A := C/m^2*C*C
  have hA : 0 < A := by unfold A; positivity
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (A*(|B|+|R|)/c)] with T hT hT'
  intro s hs z hz ha
  obtain ⟨hv,hd,hx,hxx,ht⟩ := strict_core hp ha hT
  refine ⟨hd,_,ht,fun β hβ => ?_⟩
  let φ := blendProfile P
  let y := invCoord P s z
  let d := deriv (fun r => φ r z) s
  have hj := jac_pos y
  have hl₁ : 3*c ≤ (β-heightSpeedAt g s (P s) y)*P s y := by
    have h₂ : 3*η/4 ≤ β-heightSpeedAt g s (P s) y := by linarith only [hβ,(h s hs y).1]
    linarith only [mul_le_mul h₂ (hb s y).1.1 hm.le (by linarith : 0 ≤ β-heightSpeedAt g s (P s) y),
      show c = η*m/4 from rfl]
  have hk : |z| ≤ |B|+|R| := abs_le.mpr
    ⟨by linarith [le_abs_self B,abs_nonneg R,hz.1],by linarith [abs_nonneg B,le_abs_self R,hz.2]⟩
  have hm₁ : -(c*jac y) ≤ d/T := by
    have h₃ := (mul_le_mul_of_nonneg_left hk hA.le).trans ((div_le_iff₀ hc).mp hT')
    rw [le_div_iff₀ hT]
    linarith only [neg_le_abs d, show |d| ≤ A*|z| *jac y from hp.profile_time_bound hm hC hb s z,
      mul_le_mul_of_nonneg_right h₃ hj.le]
  have hn : (1+γ)*φ s z ≤ 1 := hv.symm.trans_le ha.le
  have h₄ : reaction g s ((1+γ)*φ s z) ≤ (1+γ)*(reaction g s (φ s z) + c*jac y) :=
    (hg.scaling hs (hl s hs) (logistic_unit y) h₀ hL hn).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right h₁ hj.le))
        (by positivity))
  have h₅ : 2*c*jac y ≤ d/T - dxx φ s z - β * dx φ s z - reaction g s (φ s z) := by
    rw [show d/T - dxx φ s z - β * dx φ s z - reaction g s (φ s z) = d/T + (-dxx φ s z - β * dx φ s z - reaction g s (φ s z)) by ring]
    linarith only [hm₁,hp.profile_residual g β s z,mul_le_mul_of_nonneg_right hl₁ hj.le]
  rw [hxx,hx,hv,mul_assoc c]
  change c*jac y ≤ (1+γ)*(d/T) - (1+γ)*dxx φ s z -
    β*((1+γ)*dx φ s z) - reaction g s ((1+γ)*φ s z)
  linarith only [mul_le_mul_of_nonneg_left h₅ (by positivity : 0 ≤ 1+γ),h₄,
    mul_nonneg h₀.le (mul_nonneg hc.le hj.le)]

end FrontSelection
