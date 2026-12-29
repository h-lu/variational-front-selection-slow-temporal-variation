module

public import Solutions.Support.KatoBridge

/-! # A growing adjoint weight for drift of one sign at both ends -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

/-- The drift divided by the diffusion at a single height. -/
structure TailDrift (oneEnd : Bool) (H ρ Y y r : ℝ) : Prop where
  bound : |r| ≤ H
  left : y < -Y → ρ ≤ r
  right : Y < y → if oneEnd then ρ ≤ r else r ≤ -ρ

structure AdjointWeight (oneEnd : Bool) (H ρ Y γ κ A : ℝ) (φ : Scalar) : Prop where
  decay : 0 < κ
  factor : 0 < A
  smooth : ContDiff ℝ 2 φ
  pos : ∀ y, 0 < φ y
  lower : ∀ y, referenceWeight oneEnd γ y / A ≤ φ y
  upper : ∀ y, φ y ≤ A * referenceWeight oneEnd γ y
  slope : ∀ y, |deriv φ y| ≤ A * referenceWeight oneEnd γ y
  bound : ∀ y r, TailDrift oneEnd H ρ Y y r →
    deriv (deriv φ) y - deriv φ y*r ≤ -κ*φ y

variable {γ C H ρ Y y r : ℝ} {F : Scalar}

lemma left_integral_deriv (hc : Continuous F) (hi : ∀ x : ℝ, IntegrableOn F (Iic x)) (x : ℝ) :
    HasDerivAt (fun z => ∫ y in Iic z, F y) (F x) x := by
  have hd := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable (x-1) x)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_add (∫ y in Iic (x-1), F y)
  apply hd.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds (sub_one_lt x)] with z hz
  rw [← Iic_union_Ioc_eq_Iic (le_of_lt hz),
    setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc (hi _) (hc.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self),intervalIntegral.integral_of_le (le_of_lt hz)]

namespace OneWeight

/-- A bounded smooth tilt whose derivative is positive on every finite interval. -/
def density (γ C x : ℝ) := Real.exp (γ*x - C*(1-logistic x))
def weight (γ C x : ℝ) := ∫ y in Iic x, density γ C y

lemma smooth (γ C : ℝ) : ContDiff ℝ 1 (density γ C) := by
  have h := logistic_smooth 1
  unfold density
  fun_prop

lemma density_bound (hC : 0 < C) (γ y : ℝ) :
    Real.exp (-C)*Real.exp (γ*y) ≤ density γ C y ∧ density γ C y ≤ Real.exp (γ*y) := by
  rw [density,← Real.exp_add,Real.exp_le_exp,Real.exp_le_exp]
  constructor
  · linarith only [mul_pos hC (logistic_pos y)]
  exact sub_le_self _ (mul_pos hC (sub_pos.mpr (logistic_lt y))).le

lemma integrable (hg : 0 < γ) (hC : 0 < C) (y : ℝ) : IntegrableOn (density γ C) (Iic y) := by
  refine (integrableOn_exp_mul_Iic hg y).mono'
    (smooth γ C).continuous.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs,abs_of_pos (by unfold density; positivity : 0 < density γ C z)]
  exact (density_bound hC _ _).2

lemma first (hg : 0 < γ) (hC : 0 < C) (y : ℝ) :
    HasDerivAt (weight γ C) (density γ C y) y :=
  left_integral_deriv (smooth γ C).continuous (integrable hg hC) y

lemma second (hg : 0 < γ) (hC : 0 < C) (y : ℝ) :
    deriv (deriv (weight γ C)) y = density γ C y*(γ-C*jac y) := by
  rw [show deriv (weight γ C) = density γ C from funext fun z => (first hg hC z).deriv]
  refine HasDerivAt.deriv ?_
  convert! (((hasDerivAt_id' y).const_mul γ).fun_sub
    (((logistic_deriv y).const_sub 1).const_mul C)).exp using 1
  simp [density]

lemma comparison (hg : 0 < γ) (hC : 0 < C) (y : ℝ) :
    Real.exp (-C)*(Real.exp (γ*y)/γ) ≤ weight γ C y ∧ weight γ C y ≤ Real.exp (γ*y)/γ := by
  have h₁ := integrableOn_exp_mul_Iic hg y
  have h₂ := integrable hg hC y
  rw [← integral_exp_mul_Iic hg,← integral_const_mul]
  exact ⟨setIntegral_mono_on (h₁.const_mul _) h₂ measurableSet_Iic (fun _ _ =>
    (density_bound hC _ _).1),setIntegral_mono_on h₂ h₁ measurableSet_Iic (fun _ _ =>
    (density_bound hC _ _).2)⟩


lemma choose_tilt (hH : 0 < H) (hρ : 0 < ρ) (hY : 0 < Y) :
    ∃ C > (0:ℝ), ∀ y r, TailDrift true H ρ Y y r → ρ ≤ C*jac y + r := by
  obtain ⟨z,_,hz⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (neg_le_self hY.le)) jac_continuous.continuousOn
  let C := (H+ρ)/jac z
  have hC : 0 < C := div_pos (add_pos hH hρ) (jac_pos _)
  refine ⟨C,hC,fun y r h => ?_⟩
  have he := mul_pos hC (jac_pos y)
  rcases lt_or_ge y (-Y) with h₁|h₁
  · exact (h.left h₁).trans (le_add_of_nonneg_left he.le)
  rcases le_or_gt y Y with h₂|h₂
  · have h₃ := mul_le_mul_of_nonneg_left (hz (show y ∈ Icc (-Y) Y from ⟨h₁,h₂⟩)) hC.le
    have h₄ : C*jac z = H+ρ := div_mul_cancel₀ _ (jac_pos z).ne'
    linarith only [h₃,h₄,(abs_le.mp h.bound).1]
  exact (show ρ ≤ r from h.right h₂).trans (le_add_of_nonneg_left he.le)

lemma exists_weight (hH : 0 < H) (hρ : 0 < ρ) (hY : 0 < Y) :
    ∀ᶠ γ in 𝓝[>] (0:ℝ), ∃ κ A φ, AdjointWeight true H ρ Y γ κ A φ := by
  obtain ⟨C,hC,hd⟩ := choose_tilt hH hρ hY
  filter_upwards [Ioo_mem_nhdsGT (half_pos hρ)] with γ hγ
  have hg := hγ.1
  let A := max 1 (max (1/γ) (γ/Real.exp (-C)))
  have ha : 1 ≤ A := le_max_left _ _
  have ha' : 0 < A := one_pos.trans_le ha
  have h₁ : 1/γ ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : γ/Real.exp (-C) ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  have h₃ : ContDiff ℝ 2 (weight γ C) := by
    refine (contDiff_succ_iff_deriv (n := 1)).mpr
      ⟨fun y => (first hg hC y).differentiableAt,by simp,?_⟩
    rw [show deriv (weight γ C) = density γ C from funext fun z => (first hg hC z).deriv]
    exact smooth _ _
  refine ⟨ρ/2*Real.exp (-C)*γ,A,weight γ C,
    ⟨by positivity,ha',h₃,fun y => lt_of_lt_of_le (by positivity) (comparison hg hC y).1,?_,?_,?_,?_⟩⟩
  · intro y
    apply le_trans _ (comparison hg hC y).1
    change Real.exp (γ*y) / A ≤ _
    have hj := (div_le_iff₀ (Real.exp_pos _)).mp h₂
    field_simp
    linarith only [hj]
  · intro y
    apply (comparison hg hC y).2.trans
    change _ ≤ A*Real.exp (γ*y)
    rw [← mul_one_div,mul_comm]
    exact mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le
  · intro y
    rw [(first hg hC y).deriv,abs_of_pos (by unfold density; positivity : 0 < density γ C y)]
    exact (density_bound hC _ _).2.trans (le_mul_of_one_le_left (Real.exp_pos _).le ha)
  intro y r h
  have h₄ := density_bound hC γ y
  have hp : 0 < density γ C y := Real.exp_pos _
  have h₅ : Real.exp (-C)*γ*weight γ C y ≤ density γ C y := by
    apply le_trans _ h₄.1
    refine (mul_le_mul_of_nonneg_left (comparison hg hC y).2 (by positivity :
      0 ≤ Real.exp (-C)*γ)).trans_eq ?_
    field_simp
  rw [second hg hC,(first hg hC y).deriv]
  linarith only [mul_le_mul_of_nonneg_left (hd _ _ h) hp.le,
    mul_le_mul_of_nonneg_left h₅ (half_pos hρ).le,mul_lt_mul_of_pos_left hγ.2 hp]

end OneWeight

end FrontSelection
