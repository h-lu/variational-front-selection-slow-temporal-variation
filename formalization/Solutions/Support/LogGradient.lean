module

public import Solutions.Support.HeatOrder

/-! # The small-amplitude gradient estimate from heat propagation -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

def logFactor (z : ℝ) := z * Real.sqrt (1+|Real.log z|)

variable {v f : Scalar} {u w : Field} {b L t r h z : ℝ}

lemma logFactor_nonneg (hz : 0 ≤ z) : 0 ≤ logFactor z :=
  mul_nonneg hz (Real.sqrt_nonneg _)

lemma logFactor_mul (hz : 0 < z) (hL : 0 ≤ L) :
    logFactor (Real.exp L*z) ≤ (Real.exp L*Real.sqrt (1+L)) * logFactor z := by
  unfold logFactor
  rw [Real.log_mul (Real.exp_pos _).ne' hz.ne',Real.log_exp,
    show Real.exp L * Real.sqrt (1+L) * (z*Real.sqrt (1+|Real.log z|)) =
      Real.exp L*z*(Real.sqrt (1+L)*Real.sqrt (1+|Real.log z|)) by ring,
    ← Real.sqrt_mul (by positivity)]
  apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt _) (by positivity)
  have h := abs_add_le L (Real.log z)
  rw [abs_of_nonneg hL] at h
  nlinarith [mul_nonneg hL (abs_nonneg (Real.log z))]

lemma Trace.conv_gradient (hv : Trace v) {M : ℝ} (hf : BoundedData M f)
    (ht : 0 < t) (x : ℝ) (hb : 0 < b) (h : heat t v x ≤ b)
    (hl : ∀ y, |f y| ≤ L*v y) (hL : 0 ≤ L) :
    |convolve (dx kernel) t f x| ≤ L*(10/Real.sqrt t)*logFactor b := by
  obtain ⟨hk,hk'⟩ := hv.kernel_gradient ht x hb h
  rw [convolve,← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  apply le_trans (integral_mono (dx_gaussian.conv_int hf ht x).norm (hk.const_mul L) _)
  · rw [integral_const_mul,mul_assoc L,logFactor]
    exact mul_le_mul_of_nonneg_left (by rw [← mul_assoc]; exact hk') hL
  intro y
  dsimp only
  rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,mul_left_comm L]
  exact mul_le_mul_of_nonneg_left (hl _) (abs_nonneg _)

namespace RelativeFlow

variable (hp : RelativeFlow b L w u)
include hp

lemma heat_le (hr : 0 ≤ r) (ht : t ∈ Ioc r b) (hl : t-r ≤ 1) (x : ℝ) :
    heat (t-r) (u r) x ≤ Real.exp L * u t x := by
  refine (hp.lower hr ht x).trans (mul_le_mul_of_nonneg_right ?_
    ((hp.trace t ⟨hr.trans ht.1.le,ht.2⟩).2 _).1)
  exact Real.exp_le_exp.mpr (mul_le_of_le_one_right hp.pos.le hl)

lemma derivative_bound (ht : t ∈ Icc 1 b) (x : ℝ) (hz : 0 < u t x) :
    |dx u t x| ≤ (10 + L * (∫ r in Ioo 0 1, 10/Real.sqrt r)) *
      logFactor (Real.exp L*u t x) := by
  let a := t-1
  have ha : 0 ≤ a := sub_nonneg.mpr ht.1
  have ht' : t ∈ Ioc a b := ⟨sub_lt_self _ one_pos,ht.2⟩
  have ha' : a ∈ Icc 0 b := ⟨ha,ht'.1.le.trans ht.2⟩
  have he : t-a = 1 := sub_sub_cancel _ _
  have hi := hp.trace _ ha'
  have hb := mul_pos (Real.exp_pos L) hz
  have h₁ := hi.conv_gradient hi.bdd (sub_pos.mpr ht'.1) x hb
    (hp.heat_le ha ht' he.le x) (L := 1)
    (fun y => by rw [abs_of_nonneg (hi.2 y).1,one_mul]) zero_le_one
  rw [dx,((hp.start ha').space hi.bdd (hp.force.mono ha) ht' x).deriv,add_mul]
  apply (abs_add_le _ _).trans
  refine add_le_add (by simpa [he] using h₁) ?_
  rw [potential_lag _ _ _ ht'.1.le,← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  have hgrad : IntegrableOn (fun r => 10/Real.sqrt r) (Ioo 0 (t-a)) := by
    have hgi := (intervalIntegrable_iff_integrableOn_Ioo_of_le
      (sub_nonneg.mpr ht'.1.le)).mp (gradNorm_int _ (sub_nonneg.mpr ht'.1.le))
    rw [show (fun r => 10/Real.sqrt r) = fun r => (10/4:ℝ)*gradNorm r from
      funext fun r => by unfold gradNorm; ring]
    exact hgi.const_mul _
  let Z := logFactor (Real.exp L*u t x)
  refine (setIntegral_mono_on
    (dx_gaussian.lag_int gradNorm_int (hp.force.mono ha) ht' x).norm
    ((hgrad.const_mul L).mul_const Z) measurableSet_Ioo ?_).trans_eq ?_
  · intro r hr
    have hm : t-r ∈ Ioc 0 b := ⟨by linarith [hr.2],by linarith [hr.1,ht.2]⟩
    have hl := hp.heat_le hm.1.le (show t ∈ Ioc (t-r) b from
      ⟨sub_lt_self _ hr.1,ht.2⟩) (by linarith [hr.2]) x
    rw [sub_sub_cancel] at hl
    rw [Real.norm_eq_abs]
    exact (hp.trace _ (Ioc_subset_Icc_self hm)).conv_gradient (hp.force.data hm) hr.1 x hb hl
      (hp.rel _ hm) hp.pos.le
  rw [integral_mul_const,integral_const_mul,he]

end RelativeFlow

def gradientConstant (L : ℝ) :=
  (|10 + L * (∫ r in Ioo 0 1, 10/Real.sqrt r)| + 1) * (Real.exp L*Real.sqrt (1+L))

lemma gradientConstant_pos (hL : 0 < L) : 0 < gradientConstant L := by
  unfold gradientConstant
  positivity

lemma RelativeFlow.log_bound (hp : RelativeFlow b L w u) (ht : t ∈ Icc 1 b) (x : ℝ)
    (hz : 0 < u t x) : |dx u t x| ≤ gradientConstant L * logFactor (u t x) := by
  apply (hp.derivative_bound ht x hz).trans
  rw [gradientConstant,mul_assoc]
  exact mul_le_mul ((le_abs_self _).trans (le_add_of_nonneg_right one_pos.le))
    (logFactor_mul hz hp.pos.le) (logFactor_nonneg (mul_pos (Real.exp_pos _) hz).le)
    (by positivity)

lemma logistic_log {y : ℝ} (hy : 0 ≤ y) :
    Real.sqrt (1+|Real.log (logistic y)|) ≤ 2*Real.sqrt (1+y) := by
  have h₀ := Real.exp_pos y
  have h₁ := Real.one_le_exp_iff.mpr hy
  have h : Real.log (1+Real.exp y) ≤ 1+y := by
    apply (Real.log_le_iff_le_exp (by positivity)).mpr
    rw [Real.exp_add]
    nlinarith [Real.add_one_le_exp 1]
  rw [abs_of_nonpos (Real.log_nonpos (logistic_pos y).le (logistic_lt y).le),
    logistic,one_div,Real.log_inv,neg_neg,Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  linarith

lemma logFactor_jac (y : ℝ) :
    logFactor (logistic |y|) ≤ 4*Real.sqrt (1+|y|)*jac y := by
  have hy := abs_nonneg y
  have he : jac y = jac |y| := by
    rcases le_total 0 y with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h,jac,jac,logistic_neg]
    ring
  have hl : logistic |y| ≤ 1/2 := (logistic_anti.antitone hy).trans_eq logistic_zero
  rw [he,jac,logFactor]
  refine (mul_le_mul_of_nonneg_left (logistic_log hy) (logistic_pos _).le).trans ?_
  have h := mul_le_mul_of_nonneg_left (show 2 ≤ 4*(1-logistic |y|) by linarith)
    (mul_nonneg (logistic_pos |y|).le (Real.sqrt_nonneg (1+|y|)))
  linarith

lemma Parabolic.gradient_estimate {S T : ℝ} {g : Medium}
    (p : Parabolic S T g v u) (hF : ReactionLaw S L (extendedReaction g))
    (ht : t ∈ Icc 1 (S*T)) (x : ℝ) :
    (∀ z ∈ ({u t x, 1-u t x} : Set ℝ), z ∈ Ioo (0:ℝ) 1 →
      |dx u t x| ≤ 4*gradientConstant L*z*Real.sqrt (1+|Real.log z|)) ∧
    ∀ y, u t x = logistic y → |slopeAt u t x y| ≤ 4*gradientConstant L*Real.sqrt (1+|y|) := by
  have hC := gradientConstant_pos hF.pos
  have he : ∀ z ∈ ({u t x, 1-u t x} : Set ℝ), 0 < z →
      |dx u t x| ≤ gradientConstant L * logFactor z := by
    intro z hz h
    rcases mem_insert_iff.mp hz with rfl|hz
    · exact (p.relative hF).log_bound ht x h
    rw [mem_singleton_iff] at hz
    subst z
    have hi := (p.complement hF).log_bound ht x h
    have hj := ((p.path.diff ⟨zero_lt_one.trans_le ht.1,ht.2⟩ x).hasDerivAt.const_sub 1).deriv
    change |deriv (fun y => 1-u t y) x| ≤ _ at hi
    rwa [hj,abs_neg] at hi
  refine ⟨fun z hz h => ?_,fun y h => ?_⟩
  · rw [mul_assoc (4*_),← logFactor]
    exact (he _ hz h.1).trans (mul_le_mul_of_nonneg_right (by linarith) (logFactor_nonneg h.1.le))
  have hm : logistic |y| ∈ ({u t x, 1-u t x} : Set ℝ) := by
    rw [h]
    rcases le_total 0 y with h|h
    · simp [abs_of_nonneg h]
    simp [abs_of_nonpos h,logistic_neg]
  rw [slopeAt,abs_div,abs_neg,abs_of_pos (jac_pos y),div_le_iff₀ (jac_pos y)]
  refine (he _ hm (logistic_pos _)).trans ?_
  exact (mul_le_mul_of_nonneg_left (logFactor_jac y) hC.le).trans_eq (by ring)

end FrontSelection
