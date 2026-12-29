module

public import Solutions.Support.TimeSlide
public import Solutions.Support.Mass

/-! # Heat lower bounds from a seed at any physical starting time -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {g : Medium} {u : Field} {v : Scalar} {S T a b t r x R y m D : ℝ}

lemma kernel_mono (ht : 0 < t) (h : |x| ≤ |y|) : kernel t y ≤ kernel t x := by
  have hs : x^2 ≤ y^2 := sq_le_sq.mpr h
  unfold kernel
  exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (neg_le_neg hs) (by positivity))) (Real.sqrt_nonneg _)

lemma Trace.heat_seed (hv : Trace v) (ht : 0 < t) (hab : a ≤ b)
    (hd : ∀ z ∈ Icc a b, |x-z| ≤ D) :
    kernel t D * (∫ z in a..b, v z) ≤ heat t v x := by
  have hi := hv.bdd.heat_int ht x
  rw [intervalIntegral.integral_of_le hab,← integral_Icc_eq_integral_Ioc,← integral_const_mul]
  refine le_trans ?_ (setIntegral_le_integral hi
    (s := Icc a b) (Eventually.of_forall fun z => mul_nonneg (kernel_nonneg _ _) (hv.2 z).1))
  exact setIntegral_mono_on ((hv.integrableOn _ _).const_mul _) hi.integrableOn
    measurableSet_Icc (fun z hz => mul_le_mul_of_nonneg_right
      (kernel_mono ht ((hd _ hz).trans (le_abs_self _))) (hv.2 z).1)

namespace Parabolic
variable (p : Parabolic S T g v u)
include p

lemma heat_le (hr : r ∈ Icc 0 (S*T)) (ht : t ∈ Ioc r (S*T)) (x : ℝ) :
    heat (t-r) (u r) x ≤ u t x := by
  rw [p.restart hr _ ht]
  exact le_add_of_nonneg_right (potential_nonneg _ _ _ _ (fun _ _ _ => kernel_nonneg _ _)
    (fun z hz y => by
      have ha : z ∈ Icc 0 (S*T) := ⟨hr.1.trans hz.1.le,hz.2.le.trans ht.2⟩
      exact p.adm.react_nonneg (div_mem_window p.scale ha) (p.range _ ha y)))

lemma seed_le (hr : r ∈ Icc 0 (S*T)) (ht : t ∈ Ioc r (S*T))
    (hab : a ≤ b) (h : m ≤ ∫ z in a..b, u r z)
    (hd : ∀ z ∈ Icc a b, |x-z| ≤ D) :
    kernel (t-r) D * m ≤ u t x :=
  (mul_le_mul_of_nonneg_left h (kernel_nonneg _ _)).trans
    (((p.trace hr).heat_seed (sub_pos.mpr ht.1) hab hd).trans (p.heat_le hr ht x))

lemma seed_ball (hr : r ∈ Icc 0 (S*T)) (ht : t ∈ Ioc r (S*T))
    (hR : 0 < R) (h : Seed u r y R m) (hx : |x-y| ≤ D) :
    kernel (t-r) (D+R) * m ≤ u t x := by
  refine p.seed_le hr ht (by linarith) h ?_
  intro z hz
  have he : |y-z| ≤ R := abs_le.mpr ⟨by linarith [hz.2],by linarith [hz.1]⟩
  exact (abs_sub_le x y z).trans (add_le_add hx he)

lemma far_lub (ht : t ∈ Icc 0 (S*T)) (x : ℝ) :
    IsLUB (u t '' Ici x) (farValue u t x) := by
  refine isLUB_csSup (nonempty_Ici.image _) ⟨1,?_⟩
  rintro _ ⟨z,_,rfl⟩
  exact (p.range _ ht z).2

lemma unit_lower (h : 1 ≤ S*T) (x : ℝ) :
    kernel 1 1 * (unitMass v x).toReal ≤ farValue u 1 x := by
  have ht : (1:ℝ) ∈ Ioc 0 (S*T) := ⟨zero_lt_one,h⟩
  rw [← le_div_iff₀' (kernel_pos zero_lt_one _)]
  apply (p.initial.unitMass_lub x).2
  rintro _ ⟨z,hz,rfl⟩
  have he := p.heat_le (left_mem_Icc.mpr (zero_le_one.trans h)) ht z
  rw [sub_zero,p.mild.1] at he
  rw [le_div_iff₀' (kernel_pos zero_lt_one _)]
  refine (p.initial.heat_seed zero_lt_one (le_add_of_nonneg_right zero_le_one)
    (x := z) ?_).trans (he.trans ((p.far_lub (Ioc_subset_Icc_self ht) x).1 ⟨z,hz,rfl⟩))
  intro w hw
  rw [abs_of_nonpos (sub_nonpos.mpr hw.1)]
  linarith only [hw.2]

end Parabolic

end FrontSelection
