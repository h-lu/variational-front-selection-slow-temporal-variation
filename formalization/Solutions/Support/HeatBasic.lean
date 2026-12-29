module

public import Statement
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Heat kernel normalization and bounded measurable data -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {t x y M N : ℝ} {u v : Scalar}

lemma kernel_pos (ht : 0 < t) (x : ℝ) : 0 < kernel t x := by
  unfold kernel
  positivity

lemma kernel_nonneg (t x : ℝ) : 0 ≤ kernel t x := by unfold kernel; positivity

lemma kernel_upper (ht : 0 < t) (x : ℝ) : kernel t x ≤ 1 / Real.sqrt (4*Real.pi*t) := by
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (sq_nonneg _)) (by positivity))

@[simp] lemma kernel_neg (t x : ℝ) : kernel t (-x) = kernel t x := by simp [kernel]

lemma kernel_gauss (t x : ℝ) : kernel t x =
    Real.exp (-(1/(4*t))*x^2)/Real.sqrt (4*Real.pi*t) := by
  rw [kernel,neg_div,neg_mul,div_mul_eq_mul_div,one_mul]

lemma kernel_int (ht : 0 < t) : Integrable (kernel t) := by
  simp_rw [show kernel t = _ from funext (kernel_gauss t)]
  exact (integrable_exp_neg_mul_sq (by positivity : 0 < 1/(4*t))).div_const _

lemma kernel_mass (ht : 0 < t) : (∫ x, kernel t x) = 1 := by
  simp_rw [kernel_gauss]
  rw [integral_div,integral_gaussian,
    show Real.pi/(1/(4*t)) = 4*Real.pi*t by rw [one_div,div_inv_eq_mul]; ring,
    div_self (by positivity : Real.sqrt (4*Real.pi*t) ≠ 0)]

lemma kernel_translate_mass (ht : 0 < t) (x : ℝ) : (∫ y, kernel t (x-y)) = 1 := by
  rw [integral_sub_left_eq_self,kernel_mass ht]

lemma kernel_space (t : ℝ) (n : ℕ∞ω) : ContDiff ℝ n (kernel t) := by
  unfold kernel
  fun_prop

@[fun_prop] lemma kernel_cont (t : ℝ) : Continuous (kernel t) := (kernel_space t 1).continuous

lemma kernel_joint {X : Type*} [TopologicalSpace X] {l : Filter X} {f g : X → ℝ}
    (ht : 0 < t) (hf : Tendsto f l (𝓝 t)) (hg : Tendsto g l (𝓝 x)) :
    Tendsto (fun i => kernel (f i) (g i)) l (𝓝 (kernel t x)) := by
  unfold kernel
  exact (((hg.pow 2).neg.div (hf.const_mul 4) (by positivity)).rexp).div
    (hf.const_mul _).sqrt (by positivity)

lemma heat_reflect (t : ℝ) (v : Scalar) (x : ℝ) :
    heat t v x = ∫ y, kernel t y * v (x-y) := by
  rw [heat,← integral_sub_left_eq_self (heatTerm t v x) volume x]
  simp only [heatTerm,sub_sub_cancel]

lemma heat_const (ht : 0 < t) (M x : ℝ) : heat t (fun _ => M) x = M := by
  rw [heat_reflect,integral_mul_const,kernel_mass ht,one_mul]

lemma heat_congr (h : u =ᵐ[volume] v) (t x : ℝ) : heat t u x = heat t v x :=
  integral_congr_ae (h.mono fun _ he => congrArg (_ * ·) he)

/-- Bounded representatives, with measurability only up to null sets. -/
structure BoundedData (M : ℝ) (v : Scalar) : Prop where
  meas : AEMeasurable v volume
  bound : ∀ x, |v x| ≤ M

lemma Trace.bdd (h : Trace v) : BoundedData 1 v :=
  ⟨h.1,fun x => (abs_of_nonneg (h.2 x).1).trans_le (h.2 x).2⟩

namespace BoundedData

variable (hv : BoundedData M v)
include hv

lemma nonneg : 0 ≤ M := (abs_nonneg _).trans (hv.bound 0)

lemma norm (x : ℝ) : ‖v x‖ ≤ M := by rw [Real.norm_eq_abs]; exact hv.bound _

lemma product {f : Scalar} (hf : Integrable f) : Integrable (fun y => f y * v y) :=
  hf.mul_bdd hv.meas.aestronglyMeasurable (Eventually.of_forall hv.norm)

lemma heat_int (ht : 0 < t) (x : ℝ) : Integrable (heatTerm t v x) :=
  hv.product ((kernel_int ht).comp_sub_left x)

lemma abs_heat (ht : 0 < t) (x : ℝ) : |heat t v x| ≤ M := by
  simp only [heat,← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  have h := ((kernel_int ht).comp_sub_left x).mul_const M
  convert integral_mono (hv.heat_int ht x).norm h (fun y => by
    rw [heatTerm,norm_mul,Real.norm_eq_abs,abs_of_nonneg (kernel_nonneg _ _)]
    exact mul_le_mul_of_nonneg_left (hv.norm _) (kernel_nonneg _ _)) using 1
  rw [integral_mul_const,kernel_translate_mass ht,one_mul]

lemma add (hu : BoundedData N u) : BoundedData (M+N) (fun x => v x + u x) :=
  ⟨hv.meas.add hu.meas,fun x => (abs_add_le _ _).trans (add_le_add (hv.bound x) (hu.bound x))⟩

lemma sub (hu : BoundedData N u) : BoundedData (M+N) (fun x => v x - u x) :=
  ⟨hv.meas.sub hu.meas,fun x => (abs_sub _ _).trans (add_le_add (hv.bound x) (hu.bound x))⟩

lemma smul (d : ℝ) : BoundedData (|d| * M) (fun x => d*v x) :=
  ⟨hv.meas.const_mul _,fun x => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hv.bound x) (abs_nonneg d)⟩

lemma mono (h : M ≤ N) : BoundedData N v := ⟨hv.meas,fun x => (hv.bound x).trans h⟩

lemma heat_mono (hu : BoundedData N u) (ht : 0 < t) (hle : ∀ x, v x ≤ u x) (x : ℝ) :
    heat t v x ≤ heat t u x :=
  integral_mono (hv.heat_int ht x) (hu.heat_int ht x)
    (fun y => mul_le_mul_of_nonneg_left (hle y) (kernel_nonneg _ _))

end BoundedData

lemma const_data (M : ℝ) : BoundedData |M| (fun _ => M) :=
  ⟨aemeasurable_const,fun _ => le_rfl⟩

end FrontSelection
