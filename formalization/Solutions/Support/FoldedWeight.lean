module

public import Solutions.Support.OneWeight

/-! # A smooth adjoint weight decaying at both ends -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

namespace FoldedWeight

variable {K H ρ Y γ x r : ℝ}

def rise (K Y x : ℝ) := logistic (K*(Y-x))

def bias (K Y x : ℝ) := rise K Y x - rise K Y (-x)

def shoulder (K Y x : ℝ) := Real.log (Real.exp (K*Y) + Real.exp (K*x))/K

def spread (K Y x : ℝ) := shoulder K Y x + shoulder K Y (-x)

def weight (K Y γ x : ℝ) := Real.exp (-γ*spread K Y x)

lemma rise_deriv (K Y x : ℝ) :
    HasDerivAt (rise K Y) (K*(rise K Y x*(1-rise K Y x))) x := by
  refine ((logistic_deriv _).comp x (((hasDerivAt_id' x).const_sub Y).const_mul K)).congr_deriv ?_
  unfold jac rise
  ring

lemma bias_deriv (K Y x : ℝ) : HasDerivAt (bias K Y)
    (K*(rise K Y x*(1-rise K Y x)) + K*(rise K Y (-x)*(1-rise K Y (-x)))) x := by
  refine ((rise_deriv K Y x).fun_sub
    ((rise_deriv K Y (-x)).comp x (hasDerivAt_id' x).neg)).congr_deriv ?_
  simp

lemma shoulder_deriv (hk : 0 < K) (Y x : ℝ) :
    HasDerivAt (shoulder K Y) (rise K Y x) x := by
  have he := (((hasDerivAt_id' x).const_mul K).exp.const_add (Real.exp (K*Y))).log
    (by positivity)
  refine (he.div_const K).congr_deriv ?_
  rw [rise,logistic,mul_sub,Real.exp_sub]
  have := Real.exp_pos (K*x)
  have := Real.exp_pos (K*Y)
  field_simp
  ring

lemma spread_deriv (hk : 0 < K) (Y x : ℝ) :
    HasDerivAt (spread K Y) (bias K Y x) x := by
  refine ((shoulder_deriv hk Y x).fun_add
    ((shoulder_deriv hk Y (-x)).comp x (hasDerivAt_id' x).neg)).congr_deriv ?_
  simp [bias,sub_eq_add_neg]

lemma first (hk : 0 < K) (Y γ x : ℝ) :
    HasDerivAt (weight K Y γ) (weight K Y γ x*(-γ*bias K Y x)) x :=
  ((spread_deriv hk Y x).const_mul (-γ)).exp

lemma second (hk : 0 < K) (Y γ x : ℝ) :
    deriv (deriv (weight K Y γ)) x = γ*weight K Y γ x*(γ*bias K Y x^2-deriv (bias K Y) x) := by
  have hd := (bias_deriv K Y x).differentiableAt.hasDerivAt
  rw [show deriv (weight K Y γ) = fun y => weight K Y γ y*(-γ*bias K Y y)
    from funext fun y => (first hk _ _ _).deriv]
  rw [((first hk Y γ x).fun_mul (hd.const_mul (-γ))).deriv]
  ring

lemma smooth (hk : 0 < K) (Y γ : ℝ) : ContDiff ℝ 2 (weight K Y γ) := by
  have h₁ : ContDiff ℝ 1 (weight K Y γ) := by
    have h₀ : Continuous (weight K Y γ) :=
      continuous_iff_continuousAt.mpr fun x => (first hk _ _ _).continuousAt
    refine contDiff_one_iff_deriv.mpr ⟨fun x => (first hk _ _ _).differentiableAt,?_⟩
    rw [show deriv (weight K Y γ) = fun y => weight K Y γ y*(-γ*bias K Y y)
      from funext fun y => (first hk _ _ _).deriv]
    exact h₀.mul (continuous_const.mul (continuous_iff_continuousAt.mpr
      fun x => (bias_deriv K Y x).continuousAt))
  have h₂ : ContDiff ℝ 1 (bias K Y) := by
    unfold bias rise
    have := logistic_smooth 1
    fun_prop
  refine (contDiff_succ_iff_deriv (n := 1)).mpr
    ⟨fun x => (first hk _ _ _).differentiableAt,by simp,?_⟩
  rw [show deriv (weight K Y γ) = fun y => weight K Y γ y*(-γ*bias K Y y)
    from funext fun y => (first hk _ _ _).deriv]
  exact h₁.mul (contDiff_const.mul h₂)


lemma shoulder_bound (hk : 0 < K) (hy : 0 < Y) (x : ℝ) :
    max x 0 ≤ shoulder K Y x ∧ shoulder K Y x ≤ max x 0 + shoulder K Y 0 := by
  have hp : 0 < Real.exp (K*Y)+Real.exp (K*x) := by positivity
  have h₀ := Real.exp_pos (K*Y)
  have h₁ := Real.one_le_exp_iff.mpr (mul_pos hk hy).le
  unfold shoulder
  constructor
  · rw [le_div_iff₀' hk,← Real.exp_le_exp,Real.exp_log hp,mul_max_of_nonneg _ _ hk.le,mul_zero]
    rcases le_total x 0 with hx|hx
    · rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos hk.le hx),Real.exp_zero]
      exact h₁.trans (le_add_of_nonneg_right (Real.exp_pos _).le)
    rw [max_eq_left (mul_nonneg hk.le hx)]
    exact le_add_of_nonneg_left h₀.le
  rw [div_le_iff₀' hk,mul_add,mul_div_cancel₀ _ hk.ne',mul_zero,Real.exp_zero,
    ← Real.exp_le_exp,Real.exp_log hp,Real.exp_add,Real.exp_log (by positivity)]
  rw [mul_add,mul_one]
  exact add_le_add (le_mul_of_one_le_left h₀.le
    (Real.one_le_exp_iff.mpr (mul_nonneg hk.le (le_max_right _ _))))
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_max_left _ _) hk.le))

lemma spread_bound (hk : 0 < K) (hy : 0 < Y) (x : ℝ) :
    |x| ≤ spread K Y x ∧ spread K Y x ≤ |x|+2*shoulder K Y 0 := by
  have hx : |x| = max x 0 + max (-x) 0 := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h,max_eq_left h,max_eq_right (neg_nonpos.mpr h),add_zero]
    rw [abs_of_nonpos h,max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_add]
  unfold spread
  rw [hx]
  obtain ⟨h₁,h₂⟩ := shoulder_bound hk hy x
  obtain ⟨h₃,h₄⟩ := shoulder_bound hk hy (-x)
  exact ⟨add_le_add h₁ h₃,by linarith only [h₂,h₄]⟩

lemma bias_bound (K Y x : ℝ) : |bias K Y x| ≤ 1 := by
  have h₁ : rise K Y x ∈ Ioo (0:ℝ) 1 := logistic_mem _
  have h₂ : rise K Y (-x) ∈ Ioo (0:ℝ) 1 := logistic_mem _
  rw [bias,abs_le]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

lemma bias_pos (hk : 0 < K) (hy : 0 < Y) : 0 < bias K Y Y := by
  rw [bias,sub_pos]
  exact logistic_anti (mul_lt_mul_of_pos_left (by linarith) hk)

lemma increasing (hk : 0 < K) (Y x : ℝ) : 0 < deriv (bias K Y) x := by
  rw [(bias_deriv ..).deriv]
  exact add_pos (mul_pos hk (mul_pos (logistic_pos _) (sub_pos.mpr (logistic_lt _))))
    (mul_pos hk (mul_pos (logistic_pos _) (sub_pos.mpr (logistic_lt _))))


lemma center (hh : 0 < H) (hx : x ∈ Icc (-Y) Y) :
    let K := 2*(H+1)
    H*|bias K Y x| < deriv (bias K Y) x := by
  intro K
  have hk : 0 < K := by unfold K; positivity
  have hc (z : ℝ) (hz : z ≤ Y) : H*rise K Y z < K*(rise K Y z*(1-rise K Y z)) := by
    have hp : 0 < rise K Y z := logistic_pos _
    have hq : rise K Y z ≤ 1/2 :=
      (logistic_anti.antitone (mul_nonneg hk.le (sub_nonneg.mpr hz))).trans_eq logistic_zero
    have h₀ : H < K*(1-rise K Y z) := by
      have h₁ := mul_le_mul_of_nonneg_left hq hk.le
      unfold K at *
      linarith only [h₁]
    linarith only [mul_lt_mul_of_pos_right h₀ hp]
  have he : |bias K Y x| ≤ rise K Y x + rise K Y (-x) := by
    unfold bias
    have ha : 0 < rise K Y x := logistic_pos _
    have hb : 0 < rise K Y (-x) := logistic_pos _
    rw [abs_le]
    constructor <;> linarith
  rw [(bias_deriv ..).deriv]
  apply (mul_le_mul_of_nonneg_left he hh.le).trans_lt
  rw [mul_add]
  exact add_lt_add (hc _ hx.2) (hc _ (neg_le.mp hx.1))

lemma gap (hh : 0 < H) (hρ : 0 < ρ) (hy : 0 < Y) :
    let K := 2*(H+1)
    ∃ d > (0:ℝ), ∀ x r, TailDrift false H ρ Y x r → d ≤ deriv (bias K Y) x - bias K Y x*r := by
  intro K
  have hk : 0 < K := by unfold K; positivity
  have h₀ : Continuous (bias K Y) := continuous_iff_continuousAt.mpr
    fun z => (bias_deriv K Y z).continuousAt
  have h₁ : Continuous (deriv (bias K Y)) := by
    rw [show deriv (bias K Y) = _ from funext (fun z => (bias_deriv K Y z).deriv)]
    unfold rise
    fun_prop
  have h₂ := h₁.fun_sub (continuous_const (y := H) |>.fun_mul h₀.abs)
  obtain ⟨z,hz,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (neg_le_self hy.le))
    h₂.continuousOn
  have hp := bias_pos hk hy
  have hf := strictMono_of_deriv_pos (increasing hk Y)
  refine ⟨_,lt_min (sub_pos.mpr (center hh hz)) (mul_pos hp hρ),fun x r h => ?_⟩
  have hx := increasing hk Y x
  rcases lt_or_ge x (-Y) with h₃|h₃
  · have h₄ := hf h₃
    rw [show bias K Y (-Y) = -bias K Y Y by simp [bias]] at h₄
    have h₅ := mul_le_mul (le_neg.mp h₄.le) (h.left h₃) hρ.le (by linarith)
    exact (min_le_right _ _).trans (by linarith only [h₅,hx])
  rcases le_or_gt x Y with h₄|h₄
  · have h₅ := (le_abs_self (bias K Y x*r)).trans_eq (abs_mul _ _)
    have h₆ := h₅.trans (mul_le_mul_of_nonneg_left h.bound (abs_nonneg _))
    exact (min_le_left _ _).trans ((hm (show x ∈ Icc (-Y) Y from ⟨h₃,h₄⟩)).trans
      (sub_le_sub_left (by rw [mul_comm H]; exact h₆) _))
  have h₅ := hf h₄
  have h₆ := mul_le_mul h₅.le (le_neg.mp (show r ≤ -ρ from h.right h₄)) hρ.le (hp.trans h₅).le
  exact (min_le_right _ _).trans (by linarith only [h₆,hx])


lemma exists_weight (hh : 0 < H) (hρ : 0 < ρ) (hy : 0 < Y) :
    ∀ᶠ γ in 𝓝[>] (0:ℝ), ∃ κ A φ, AdjointWeight false H ρ Y γ κ A φ := by
  let K := 2*(H+1)
  have hk : 0 < K := by unfold K; positivity
  obtain ⟨d,hd,h⟩ := gap hh hρ hy
  filter_upwards [Ioo_mem_nhdsGT (lt_min one_pos (half_pos hd))] with γ hγ
  have hg := hγ.1
  obtain ⟨hg₁,hg₂⟩ := lt_min_iff.mp hγ.2
  let A := Real.exp (γ*(2*shoulder K Y 0))
  have ha : 1 ≤ A := Real.one_le_exp_iff.mpr (mul_nonneg hg.le (mul_nonneg zero_le_two
    ((le_max_right _ _).trans (shoulder_bound hk hy 0).1)))
  have h₁ (x : ℝ) : weight K Y γ x ≤ A*Real.exp (-γ*|x|) :=
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (spread_bound hk hy x).1
      (neg_nonpos.mpr hg.le))).trans (le_mul_of_one_le_left (Real.exp_pos _).le ha)
  refine ⟨γ*(d/2),A,weight K Y γ,
    ⟨by positivity,one_pos.trans_le ha,smooth hk _ _,fun _ => Real.exp_pos _,?_,h₁,?_,?_⟩⟩
  · intro y
    change Real.exp (-γ*|y|) / Real.exp _ ≤ Real.exp _
    rw [← Real.exp_sub,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left (spread_bound hk hy y).2 hg.le]
  · intro y
    rw [(first hk Y γ y).deriv,abs_mul,abs_of_pos (by unfold weight; positivity :
      0 < weight K Y γ y),abs_mul,abs_neg,abs_of_pos hg]
    exact (mul_le_of_le_one_right (Real.exp_pos _).le
      ((mul_le_of_le_one_right hg.le (bias_bound _ _ _)).trans hg₁.le)).trans (h₁ y)
  intro y r hr
  rw [second hk,(first hk _ _ _).deriv]
  have hb : bias K Y y^2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) (bias_bound K Y y) 2
  have he : γ*bias K Y y^2 - deriv (bias K Y) y + bias K Y y*r ≤ -(d/2) := by
    linarith only [h y r hr,mul_le_mul_of_nonneg_left hb hg.le,hg₂]
  linarith only [mul_le_mul_of_nonneg_left he (mul_pos hg (show 0 < weight K Y γ y
    from Real.exp_pos _)).le]

end FoldedWeight

end FrontSelection
