module

public import Solutions.Support.ShootingRecovery

/-! # Linear extension of the amplitude quotient to the full jet space -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

namespace Shooting

variable {a b : ℝ} {h : Scalar} {J : JetSpace}

lemma represent (hh : ContDiffOn ℝ 2 h unitI) : ∃ J : JetSpace, Represents J h := by
  let H (j : Fin 3) : C(↥(Icc (0:ℝ) 1),ℝ) :=
    ⟨fun u => jet j.val h u.val,continuousOn_iff_continuous_domRestrict.mp
      (hh.continuousOn_iteratedDerivWithin (show (j.val : WithTop ℕ∞) ≤ 2 by
        exact_mod_cast (show j.val ≤ 2 by omega)) (uniqueDiffOn_Icc zero_lt_one))⟩
  exact ⟨H,fun _ _ => rfl⟩

def jetD (J : JetSpace) (t : ℝ) := J 1 (projIcc 0 1 zero_le_one t)

lemma jetD_cont (J : JetSpace) : Continuous (jetD J) :=
  (J 1).continuous.comp (by fun_prop)

def averageJet (J : JetSpace) (y : ℝ) := (∫ x in (0:ℝ)..logistic y, jetD J x) / logistic y

lemma average_cont (J : JetSpace) : Continuous (averageJet J) := by
  have hc := jetD_cont J
  have hp : Continuous (fun u => ∫ x in (0:ℝ)..u, jetD J x) :=
    continuous_iff_continuousAt.mpr fun u =>
      (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 u)
        (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).continuousAt
  exact (hp.comp logistic_continuous).div logistic_continuous (fun y => (logistic_pos y).ne')

lemma average_bound (J : JetSpace) (y : ℝ) : ‖averageJet J y‖ ≤ ‖J‖ := by
  rw [averageJet,norm_div,Real.norm_eq_abs (logistic y),abs_of_pos (logistic_pos y),
    div_le_iff₀ (logistic_pos y)]
  simpa only [sub_zero,abs_of_pos (logistic_pos y)] using
    intervalIntegral.norm_integral_le_of_norm_le_const (f := jetD J) (a := 0) (b := logistic y)
      (C := ‖J‖) (fun _ _ => ((J 1).norm_coe_le_norm _).trans (norm_le_pi_norm J 1))

def quotientLinear : JetSpace →ₗ[ℝ] (ℝ →ᵇ ℝ) where
  toFun J := BoundedContinuousFunction.ofNormedAddCommGroup
    (averageJet J) (average_cont J) ‖J‖ (average_bound J)
  map_add' J K := by
    ext y
    change averageJet (J+K) y = averageJet J y + averageJet K y
    have he : jetD (J+K) = fun x => jetD J x + jetD K x := rfl
    rw [averageJet,he,intervalIntegral.integral_add
      ((jetD_cont J).intervalIntegrable _ _) ((jetD_cont K).intervalIntegrable _ _),add_div]
    rfl
  map_smul' c J := by
    ext y
    change averageJet (c • J) y = c * averageJet J y
    have he : jetD (c • J) = fun x => c * jetD J x := rfl
    rw [averageJet,he,intervalIntegral.integral_const_mul,averageJet,mul_div_assoc]

def quotientMap : JetSpace →L[ℝ] (ℝ →ᵇ ℝ) :=
  quotientLinear.mkContinuous 1 fun J => by
    rw [one_mul,BoundedContinuousFunction.norm_le (norm_nonneg _)]
    exact average_bound J

lemma quotient_eval (H : Perturbation a b h) (hj : Represents J h) (y : ℝ) :
    quotientMap J y = h (logistic y) / logistic y := by
  have hp := logistic_pos y
  have hl := logistic_lt y
  have he : (∫ x in (0:ℝ)..logistic y, jetD J x) = h (logistic y)-h 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hp.le
      (H.2.2.1.continuousOn.mono (Icc_subset_Icc_right hl.le)) _
      ((jetD_cont J).intervalIntegrable _ _)
    intro x hx
    have hx' := Ioo_subset_Ioo_right hl.le hx
    have hx'' := Ioo_subset_Icc_self hx'
    rw [jetD,projIcc_of_mem _ hx'',hj]
    change HasDerivAt h (iteratedDerivWithin 1 h unitI x) x
    rw [iteratedDerivWithin_one]
    exact ((H.2.2.1.differentiableOn (by norm_num) _ hx'').hasDerivWithinAt).hasDerivAt
      (Icc_mem_nhds hx'.1 hx'.2)
  change averageJet J y = _
  rw [averageJet,he,H.2.2.2.1,sub_zero]

end Shooting

end FrontSelection
