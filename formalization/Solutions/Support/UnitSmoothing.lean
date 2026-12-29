module

public import Solutions.Support.SeedHeat

/-! # Unit-interval mass controls the full right supremum at time one -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {g : Medium} {u : Field} {v : Scalar} {S T x a b y z L d : ℝ}

def heatCover := 2*Real.exp 1

lemma heatCover_lower : 2 ≤ heatCover :=
  le_mul_of_one_le_right zero_le_two (Real.one_le_exp_iff.mpr zero_le_one)

lemma kernel_near (h : |y-z| ≤ 1) :
    kernel 1 (x-y) ≤ heatCover * kernel 2 (x-z) := by
  have hs : (y-z)^2 ≤ (1:ℝ)^2 := sq_le_sq.mpr (by simpa using h)
  have he : -((x-y)^2)/(4*1) ≤ 1 + -((x-z)^2)/(4*2) := by
    nlinarith only [hs,sq_nonneg ((x-y)-(y-z))]
  have hr : Real.sqrt (4*Real.pi*2) ≤ 2*Real.sqrt (4*Real.pi*1) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    nlinarith [Real.pi_pos]
  rw [kernel,kernel,heatCover,mul_div_assoc',mul_assoc 2 (Real.exp 1),← Real.exp_add,
    div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul (Real.exp_le_exp.mpr he) hr (by positivity) (by positivity)).trans_eq
    (by ring)

lemma Trace.heat_cell (hv : Trace v) (x : ℝ) (ha : a ≤ b) :
    (∫ z in b..b+1, heatTerm 1 v x z) ≤
      ∫ z in b..b+1, heatCover * (unitMass v a).toReal * kernel 2 (x-z) := by
  have hb : b ≤ b+1 := le_add_of_nonneg_right zero_le_one
  let I := ∫ z in b..b+1, heatTerm 1 v x z
  have hi := ((kernel_int (by norm_num : (0:ℝ) < 2)).comp_sub_left x).const_mul
    (heatCover * (unitMass v a).toReal)
  have hu := (hv.unitMass_lub a).1 ⟨b,ha,rfl⟩
  have hle : I ≤ ∫ _z in b..b+1, I := by simp
  refine hle.trans (intervalIntegral.integral_mono_on hb intervalIntegrable_const
    hi.intervalIntegrable ?_)
  intro z hz
  have hh : 0 ≤ heatCover * kernel 2 (x-z) := mul_nonneg
    (zero_le_two.trans heatCover_lower) (kernel_nonneg _ _)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hu hh).trans_eq (by ring))
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hb (hv.bdd.heat_int zero_lt_one x).intervalIntegrable
    ((hv.intervalIntegrable _ _).const_mul _)
  intro w hw
  exact mul_le_mul_of_nonneg_right (kernel_near (abs_le.mpr
    ⟨by linarith only [hw.1,hz.2],by linarith only [hw.2,hz.1]⟩)) (hv.2 w).1

lemma Trace.heat_right (hv : Trace v) (x a : ℝ) :
    (∫ z in Ioi a, heatTerm 1 v x z) ≤ heatCover * (unitMass v a).toReal := by
  let D := heatCover * (unitMass v a).toReal
  have hD : 0 ≤ D := mul_nonneg (zero_le_two.trans heatCover_lower) ENNReal.toReal_nonneg
  let f := fun z => D * kernel 2 (x-z)
  have hi : Integrable f := ((kernel_int (by norm_num : (0:ℝ) < 2)).comp_sub_left x).const_mul D
  have hj := hv.bdd.heat_int zero_lt_one x
  have he (n : ℕ) : (∫ z in a..a+n, heatTerm 1 v x z) ≤ ∫ z in a..a+n, f z := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,← add_assoc,← intervalIntegral.integral_add_adjacent_intervals
        (b := a+n) hj.intervalIntegrable hj.intervalIntegrable,
        ← intervalIntegral.integral_add_adjacent_intervals (b := a+n) hi.intervalIntegrable hi.intervalIntegrable]
      exact add_le_add ih (hv.heat_cell _ (le_add_of_nonneg_right (by positivity)))
  have ht : Tendsto (fun n : ℕ => a+n) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  apply (le_of_tendsto_of_tendsto
    (intervalIntegral_tendsto_integral_Ioi a hj.integrableOn ht)
    (intervalIntegral_tendsto_integral_Ioi a hi.integrableOn ht)
    (Eventually.of_forall he)).trans
  refine (setIntegral_le_integral hi (Eventually.of_forall fun _ =>
    mul_nonneg hD (kernel_nonneg _ _))).trans_eq ?_
  unfold f
  rw [integral_const_mul,
    kernel_translate_mass (by norm_num : (0:ℝ) < 2),mul_one]

lemma Trace.heat_far (hv : Trace v) (hd : 0 ≤ d) (h : a ≤ x) :
    heat 1 v x ≤ heatCover * ((unitMass v (a-d)).toReal + Real.exp (-(d^2)/8)) := by
  let E := Real.exp (-(d^2)/8)
  have hj := hv.bdd.heat_int zero_lt_one x
  have hi := ((kernel_int (by norm_num : (0:ℝ) < 2)).comp_sub_left x).const_mul (heatCover * E)
  rw [heat,← integral_add_compl (measurableSet_Ioi (a := a-d)) hj,mul_add]
  apply add_le_add (hv.heat_right x (a-d))
  refine le_trans (setIntegral_mono_on hj.integrableOn hi.integrableOn
    measurableSet_Ioi.compl ?_) ((setIntegral_le_integral hi (Eventually.of_forall fun z =>
      mul_nonneg (mul_nonneg (zero_le_two.trans heatCover_lower) (Real.exp_pos _).le)
        (kernel_nonneg _ _))).trans_eq ?_)
  · intro z hz
    have hle : z ≤ a-d := le_of_not_gt hz
    have hdist : d ≤ |x-z| := (show d ≤ x-z by linarith).trans (le_abs_self _)
    apply (mul_le_of_le_one_right (kernel_nonneg _ _) (hv.2 z).2).trans
    have he := kernel_tail zero_lt_one hdist hd
    rw [mul_one,mul_one] at he
    exact he.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right heatCover_lower (Real.exp_pos _).le) (kernel_nonneg _ _))
  rw [integral_const_mul,kernel_translate_mass (by norm_num : (0:ℝ) < 2),mul_one]

lemma Parabolic.unit_upper (p : Parabolic S T g v u)
    (hF : ReactionLaw S L (extendedReaction g)) (h : 1 ≤ S*T) (x : ℝ) (hd : 0 ≤ d) :
    farValue u 1 x ≤ Real.exp L * heatCover *
      ((unitMass v (x-d)).toReal + Real.exp (-(d^2)/8)) := by
  apply (p.far_lub ⟨zero_le_one,h⟩ x).2
  rintro _ ⟨y,hy,rfl⟩
  have hu := (p.relative hF).upper le_rfl ⟨zero_lt_one,h⟩ y
  rw [sub_zero,mul_one,p.mild.1] at hu
  rw [mul_assoc]
  exact hu.trans (mul_le_mul_of_nonneg_left (p.initial.heat_far hd hy) (Real.exp_pos _).le)

end FrontSelection
