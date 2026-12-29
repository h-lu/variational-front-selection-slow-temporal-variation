module

public import Solutions.Support.BoundaryLayer
public import Solutions.Support.MaximumPrinciple

/-! # A comparison test on compact rectangles using one-sided time increments -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {a b d e t x L A ε C : ℝ} {B Q : Scalar} {z : Field}

def ProbeSubsolution (a b : ℝ) (B Q : Scalar) (d A ε : ℝ) (z : Field) : Prop :=
  ∀ t ∈ Ioc a b, ∀ x ≥ d, 0 < z t x → ContDiffAt ℝ 2 (z t) x ∧
    ∀ (p : TimeProbe a b B Q t) (m : ℝ) (g : ℕ → ℝ), Tendsto g atTop (𝓝 m) →
      (∀ᶠ n in atTop, g n ≤ p.delta (fun r => z r x) n) →
      m ≤ dxx z t x + p.β*dx z t x + A*z t x + ε

def probeBarrier (a C : ℝ) (t x : ℝ) := Real.exp (C*(t-a)) * (x^2+1)

lemma probeBarrier_pos (a C t x : ℝ) : 0 < probeBarrier a C t x := by
  unfold probeBarrier; positivity

lemma probeBarrier_le (ht : a ≤ t) (hc : 0 ≤ C) (x : ℝ) : x^2+1 ≤ probeBarrier a C t x :=
  le_mul_of_one_le_left (by positivity)
    (Real.one_le_exp_iff.mpr (mul_nonneg hc (sub_nonneg.mpr ht)))

lemma probe_strict {c β : ℝ} (hc : 0 < c) (ht : a ≤ t) (hβ : |β| ≤ L)
    (hA : 0 ≤ A) (he : ε ≤ c) (hx : 0 ≤ x) :
    let C := A+L+4
    let v := fun y => c*probeBarrier a C t y
    deriv (deriv v) x + β*deriv v x + A*v x + ε < C*v x := by
  intro C v
  let k := c*Real.exp (C*(t-a))
  have hv : v = fun y => k*(y^2+1) := funext fun _ => (mul_assoc _ _ _).symm
  have hl := (abs_nonneg _).trans hβ
  have hk : 0 < k := by unfold k; positivity
  have hk' : c ≤ k := le_mul_of_one_le_right hc.le
    (Real.one_le_exp_iff.mpr (mul_nonneg (by unfold C; positivity) (sub_nonneg.mpr ht)))
  have hb : β*(k*(2*x)) ≤ L*(k*(x^2+1)) := by
    refine (mul_le_mul_of_nonneg_right ((le_abs_self β).trans hβ) (by positivity : 0 ≤ k*(2*x))).trans ?_
    gcongr
    nlinarith [sq_nonneg (x-1)]
  rw [hv,penalty_second,show deriv (fun y => k*(y^2+1)) x = k*(2*x) by simp]
  unfold C
  linarith only [hb,hk,hk',he,mul_nonneg hk.le (sq_nonneg x)]

lemma ProbeSubsolution.no_contact (hs : ProbeSubsolution a b B Q d A ε z)
    (hb : DriftBounds a b L B Q) (hA : 0 ≤ A) (he : 0 < ε) (ht : t ∈ Ioc a b)
    (hd : d ≤ x) (hx : 0 ≤ x) {c : ℝ} (hc : ε ≤ c)
    (hval : z t x = c*probeBarrier a (A+L+4) t x)
    (hmax : IsLocalMax (fun y => z t y - c*probeBarrier a (A+L+4) t y) x)
    (hprev : ∀ᶠ r in 𝓝[<] t, z r x ≤ c*probeBarrier a (A+L+4) r x) : False := by
  let C := A+L+4
  let v := fun y => c*probeBarrier a C t y
  obtain ⟨p⟩ := hb.probe ht
  obtain ⟨hz,hu⟩ := hs t ht x hd (hval.trans_gt (mul_pos (he.trans_le hc) (probeBarrier_pos _ _ _ _)))
  have hv : ContDiffAt ℝ 2 v x := by unfold v probeBarrier; fun_prop
  have hxx := local_max_second hmax (hz.sub hv).continuousAt
  have hdx := ((has_first hz).sub (has_first hv)).deriv.symm.trans hmax.deriv_eq_zero
  rw [second_sub hz hv] at hxx
  have hc' : HasDerivAt (fun r => c*probeBarrier a C r x) (C*v x) t := by
    convert! (((((hasDerivAt_id' t).sub_const a).const_mul C).exp.mul_const
      (x^2+1)).const_mul c) using 1
    unfold v probeBarrier
    ring
  have hq := hu p (C*v x) (p.delta (fun r => c*probeBarrier a C r x))
    (p.deriv hc'.hasDerivWithinAt) (by
      filter_upwards [p.left.eventually hprev] with n hn
      dsimp only [TimeProbe.delta]
      rw [hval]
      exact div_le_div_of_nonneg_right (sub_le_sub_left hn _) (p.lag n).le)
  change C*v x ≤ deriv (deriv (z t)) x + p.β * deriv (z t) x + A*z t x + ε at hq
  rw [sub_eq_zero.mp hdx,hval] at hq
  have hi := probe_strict (he.trans_le hc) ht.1.le (p.beta_bound hb) hA hc hx
  exact hi.not_ge (hq.trans (by
    gcongr
    exact sub_nonpos.mp hxx))

lemma ProbeSubsolution.rectangle (hs : ProbeSubsolution a b B Q d A ε z)
    (hb : DriftBounds a b L B Q) (hA : 0 ≤ A) (he : 0 < ε)
    {τ R : ℝ} (ha : a < τ) (hd : 0 ≤ d)
    (hc : ContinuousOn (Function.uncurry z) (Icc τ b ×ˢ Icc d R))
    (hi : ∀ y ∈ Icc d R, z τ y < ε)
    (hl : ∀ r ∈ Icc τ b, z r d < ε)
    (hr : ∀ r ∈ Icc τ b, z r R < ε*(R^2+1))
    (ht : t ∈ Icc τ b) (hx : x ∈ Icc d R) :
    z t x < ε*probeBarrier a (A+L+4) t x := by
  let C := A+L+4
  let f := fun p : ℝ × ℝ => z p.1 p.2 / probeBarrier a C p.1 p.2
  have hf : ContinuousOn f (Icc τ b ×ˢ Icc d R) :=
    hc.div (by unfold probeBarrier; fun_prop) (fun _ _ => (probeBarrier_pos _ _ _ _).ne')
  have hp : (t,x) ∈ Icc τ b ×ˢ Icc d R := ⟨ht,hx⟩
  obtain ⟨⟨s,y⟩,⟨hs',hy⟩,hm⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn ⟨_,hp⟩ hf
  change s ∈ Icc τ b at hs'
  change y ∈ Icc d R at hy
  let c := f (s,y)
  have hc' : z s y = c*probeBarrier a C s y :=
    (div_mul_cancel₀ _ (probeBarrier_pos _ _ _ _).ne').symm
  have hm' (r : ℝ) (h₁ : r ∈ Icc τ b) (v : ℝ) (h₂ : v ∈ Icc d R) :
      z r v ≤ c*probeBarrier a C r v :=
    (div_le_iff₀ (probeBarrier_pos _ _ _ _)).mp (hm (a := (r,v)) ⟨h₁,h₂⟩)
  by_contra! hn
  have hex := hb.nonneg
  have hh : ε ≤ c :=
    le_of_mul_le_mul_right (hn.trans (hm' t ht x hx)) (probeBarrier_pos _ _ _ _)
  have h₀ : ε*(y^2+1) ≤ z s y := hc'.symm ▸
    mul_le_mul hh (probeBarrier_le (ha.le.trans hs'.1) (by unfold C; positivity) y)
      (by positivity) (he.le.trans hh)
  have h₁ : ε ≤ z s y := (le_mul_of_one_le_right he.le
    (by linarith [sq_nonneg y] : 1 ≤ y^2+1)).trans h₀
  have h₂ : τ < s := hs'.1.lt_of_ne (by rintro rfl; exact h₁.not_gt (hi y hy))
  have h₃ : d < y := hy.1.lt_of_ne (by rintro rfl; exact h₁.not_gt (hl s hs'))
  have h₄ : y < R := hy.2.lt_of_ne (by rintro rfl; exact h₀.not_gt (hr s hs'))
  refine hs.no_contact hb hA he ⟨ha.trans h₂,hs'.2⟩ hy.1 (hd.trans hy.1) hh hc' ?_ ?_
  · filter_upwards [Icc_mem_nhds h₃ h₄] with v hv
    change z s v - c*probeBarrier a C s v ≤ z s y - c*probeBarrier a C s y
    rw [hc',sub_self]
    exact sub_nonpos.mpr (hm' s hs' v hv)
  filter_upwards [Ico_mem_nhdsLT h₂] with r hr'
  exact hm' _ ⟨hr'.1,hr'.2.le.trans hs'.2⟩ _ hy

end FrontSelection
