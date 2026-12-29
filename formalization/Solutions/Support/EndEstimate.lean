module

public import Solutions.Support.SlopeConvergence

/-! # Exponential estimates for a scalar equation with a negative limiting coefficient -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {f A B : Scalar} {l : Filter ℝ} {a r σ C K ρ : ℝ}

def DirectedEnd (l : Filter ℝ) (σ : ℝ) :=
  (l = atBot ∧ σ = 1) ∨ (l = atTop ∧ σ = -1)

lemma DirectedEnd.sign (hd : DirectedEnd l σ) : ∀ᶠ y in l, σ*y ≤ 0 := by
  rcases hd with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simpa using eventually_le_atBot (0:ℝ)
  simpa using eventually_ge_atTop (0:ℝ)

lemma DirectedEnd.lower (hd : DirectedEnd l σ) : -1 ≤ σ := by
  rcases hd with ⟨_,rfl⟩|⟨_,rfl⟩ <;> norm_num

def envelopeExp (σ K ρ : ℝ) (y : ℝ) := K*Real.exp (ρ*(σ*y))

lemma envelopeExp_deriv (σ K ρ y : ℝ) :
    HasDerivAt (envelopeExp σ K ρ) ((ρ*σ) * envelopeExp σ K ρ y) y := by
  convert! (((((hasDerivAt_id' y).const_mul σ).const_mul ρ).exp).const_mul K) using 1
  unfold envelopeExp
  ring

lemma envelopeExp_mono {y : ℝ} (hK : 0 ≤ K) (hs : σ*y ≤ 0) {v : ℝ} (h : v ≤ ρ) :
    envelopeExp σ K ρ y ≤ envelopeExp σ K v y :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp_of_le (mul_le_mul_of_nonpos_right h hs)) hK

lemma DirectedEnd.exp_upper (hd : DirectedEnd l σ) (hc : Continuous f)
    (ht : Tendsto f l (𝓝 0)) (ha : 0 < a) (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hρa : ρ ≤ a)
    (hC : 0 < C) (hf : ∀ᶠ y in l, 0 < f y → ∃ p, HasDerivAt f p y ∧ p ≤
      -2*a*f y + C*Real.exp (σ*y)) :
    ∃ K > (0:ℝ), ∀ᶠ y in l, f y ≤ envelopeExp σ K ρ y := by
  have step (K : ℝ) (hk : 0 < K) (hb : C ≤ a*K) (y : ℝ) (hs : σ*y ≤ 0)
      (hy : 0 < f y → ∃ p, HasDerivAt f p y ∧ p ≤ -2*a*f y + C*Real.exp (σ*y)) : envelopeExp σ K ρ y < f y →
        ∃ p q, HasDerivAt f p y ∧ HasDerivAt (envelopeExp σ K ρ) q y ∧ p ≤ q := by
    intro he
    obtain ⟨p,hp,hp'⟩ := hy ((mul_pos hk (Real.exp_pos _)).trans he)
    refine ⟨p,_,hp,envelopeExp_deriv _ _ _ _,?_⟩
    have h₁ : C*Real.exp (σ*y) ≤ a*envelopeExp σ K ρ y := by
      rw [envelopeExp,← mul_assoc]
      exact mul_le_mul hb (Real.exp_le_exp_of_le (le_mul_of_le_one_left hs hρ'))
        (Real.exp_pos _).le (by positivity)
    have h₂ : -a ≤ ρ*σ := by
      linarith only [mul_le_mul_of_nonneg_left hd.lower hρ.le,hρa]
    have hE : 0 < envelopeExp σ K ρ y := mul_pos hk (Real.exp_pos _)
    linarith only [hp',h₁,mul_le_mul_of_nonneg_right h₂ hE.le,
      mul_le_mul_of_nonneg_left he.le ha.le]
  have hEc (K : ℝ) : Continuous (envelopeExp σ K ρ) :=
    continuous_iff_continuousAt.mpr fun _ => (envelopeExp_deriv _ _ _ _).continuousAt
  have hK := div_pos hC ha
  have hb := (div_le_iff₀' ha).mp (le_refl (C/a))
  have hf' := hf.and hd.sign
  rcases hd with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨t,ht'⟩ := hf'.exists_forall_of_atBot
    refine ⟨_,hK,?_⟩
    filter_upwards [eventually_le_atBot t] with y hy
    apply le_of_forall_pos_le_add
    intro δ hδ
    obtain ⟨x,hx,hx'⟩ := ((eventually_le_atBot y).and (ht.eventually (gt_mem_nhds hδ))).exists
    have h₀ : f x ≤ envelopeExp 1 (C/a) ρ x + δ :=
      hx'.le.trans (le_add_of_nonneg_left (mul_pos hK (Real.exp_pos _)).le)
    refine scalar_compare hc.continuousOn ((hEc _).add continuous_const).continuousOn h₀
      ?_ (right_mem_Icc.mpr hx)
    intro z hz he
    obtain ⟨hfz,hsz⟩ := ht' z (hz.2.le.trans hy)
    obtain ⟨p,q,hp,hq,hpq⟩ := step _ hK hb z hsz hfz
      (lt_of_le_of_lt (le_add_of_nonneg_right hδ.le) he)
    exact ⟨p,q,hp,hq.add_const _,hpq⟩
  obtain ⟨t,ht'⟩ := hf'.exists_forall_of_atTop
  let K := max (C/a) (f t/Real.exp (ρ*(-1*t)))
  have hk : 0 < K := hK.trans_le (le_max_left _ _)
  have h₀ : f t ≤ envelopeExp (-1) K ρ t := (div_le_iff₀ (Real.exp_pos _)).mp (le_max_right _ _)
  refine ⟨K,hk,?_⟩
  filter_upwards [eventually_ge_atTop t] with y hy
  refine scalar_compare hc.continuousOn (hEc _).continuousOn h₀ ?_ (right_mem_Icc.mpr hy)
  intro z hz he
  obtain ⟨hfz,hsz⟩ := ht' z hz.1.le
  exact step K hk ((div_le_iff₀' ha).mp (le_max_left _ _)) z hsz hfz he

lemma DirectedEnd.linear_estimate (hd : DirectedEnd l σ) (ht : Tendsto f l (𝓝 r))
    (hf : ∀ y, HasDerivAt f (A y*(f y - r) + B y) y)
    (ha : a < 0) (hA : Tendsto A l (𝓝 a)) (hC : 0 < C)
    (hB : ∀ᶠ y in l, |B y| ≤ C*Real.exp (σ*y)) :
    ∃ K > (0:ℝ), ∃ ρ > (0:ℝ), ∀ᶠ y in l,
      |f y - r| + |deriv f y| ≤ envelopeExp σ K ρ y := by
  let b := -a/4
  have hb : 0 < b := div_pos (neg_pos.mpr ha) (by norm_num)
  let ρ := min 1 b
  have hr : 0 < ρ := lt_min one_pos hb
  have hr' : ρ ≤ 1 := min_le_left _ _
  have hrb : ρ ≤ b := min_le_right _ _
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun _ => (hf _).continuousAt
  have ha' := hA.eventually (gt_mem_nhds (show a < -2*b by unfold b; linarith))
  obtain ⟨U,hu,hu'⟩ := hd.exp_upper (f := fun y => f y - r) (hc.sub continuous_const)
    (show Tendsto (fun x => f x - r) l (𝓝 0) by simpa using ht.sub_const r)
    hb hr hr' hrb hC (by
      filter_upwards [ha',hB] with y hy hy' hp
      exact ⟨_,(hf y).sub_const _,add_le_add (mul_le_mul_of_nonneg_right hy.le hp.le)
        ((le_abs_self _).trans hy')⟩)
  obtain ⟨V,hv,hv'⟩ := hd.exp_upper (f := fun y => r - f y) (continuous_const.sub hc)
    (show Tendsto (fun x => r - f x) l (𝓝 0) by simpa using ht.const_sub r)
    hb hr hr' hrb hC (by
      filter_upwards [ha',hB] with y hy hy' hp
      refine ⟨_,(hf y).const_sub _,?_⟩
      linarith only [mul_le_mul_of_nonneg_right hy.le hp.le,(abs_le.mp hy').1])
  refine ⟨(1+(|a|+1))*(U+V)+C,by positivity,ρ,hr,?_⟩
  filter_upwards [hu',hv',hB,hd.sign,hA.abs.eventually (gt_mem_nhds
    (lt_add_one |a|))] with y hy hy' hyB hσ hyA
  have h₁ : |f y-r| ≤ (U+V)*Real.exp (ρ*(σ*y)) := by
    rw [abs_le,add_mul]
    unfold envelopeExp at hy hy'
    constructor <;> linarith only [hy,hy',mul_pos hu (Real.exp_pos (ρ*(σ*y))),
      mul_pos hv (Real.exp_pos (ρ*(σ*y)))]
  have h₂ := (abs_add_le (A y*(f y-r)) (B y)).trans (add_le_add
    (show |A y*(f y-r)| ≤ (|a|+1)*((U+V)*Real.exp (ρ*(σ*y))) by
      rw [abs_mul]
      exact mul_le_mul hyA.le h₁ (abs_nonneg _) (by positivity))
    (hyB.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp_of_le (le_mul_of_le_one_left hσ hr')) hC.le)))
  rw [(hf y).deriv,envelopeExp]
  linarith only [h₁,h₂]

end FrontSelection
