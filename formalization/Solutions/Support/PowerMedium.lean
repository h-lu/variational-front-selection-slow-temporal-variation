module

public import Solutions.Support.AffineMedium
public import Solutions.Support.Ramp
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Power-law growth including sublinear Hölder regularity at time zero -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

namespace Power

variable {α S x y s : ℝ}

@[simp] lemma growth_eq (α : ℝ) : growth (powerG α) = powerGrowth α := by
  ext s
  simp [growth,powerG]

lemma increasing (hα : 0 < α) :
    StrictMonoOn (powerGrowth α) (Ici 0) :=
  fun _ hx _ _ h => Real.rpow_lt_rpow hx h hα

lemma continuous (hα : 0 < α) : Continuous (powerGrowth α) :=
  Real.continuous_rpow_const hα.le

lemma nonneg (α : ℝ) (hx : 0 ≤ x) : 0 ≤ powerGrowth α x :=
  Real.rpow_nonneg hx _

lemma square (α : ℝ) (hx : 0 ≤ x) :
    powerExponent α x ^ 2 = (1 + powerGrowth α x)/2 :=
  Real.sq_sqrt (by have := nonneg α hx; positivity)

lemma sublinear (hα : 0 < α) (h : α ≤ 1) (hx : 0 ≤ x) (hxy : x ≤ y) :
    powerGrowth α y - powerGrowth α x ≤ (y-x)^α := by
  rw [powerGrowth,powerGrowth,sub_le_iff_le_add]
  simpa only [sub_add_cancel] using
    Real.rpow_add_le_add_rpow (sub_nonneg.mpr hxy) hx hα.le h

lemma superlinear (hα : 1 ≤ α) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ S) :
    powerGrowth α y - powerGrowth α x ≤ (α*S^(α-1))*(y-x) := by
  rcases hxy.eq_or_lt with rfl|hlt
  · simp
  have hp := one_pos.trans_le hα
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope (powerGrowth α)
    (fun v => α*v^(α-1)) hlt (continuous hp).continuousOn
    (fun _ _ => Real.hasDerivAt_rpow_const (Or.inr hα))
  rw [← div_le_iff₀ (sub_pos.mpr hlt),← he]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (hx.trans hz.1.le) (hz.2.le.trans hy) (sub_nonneg.mpr hα)) hp.le

lemma holder (hα : 0 < α) (hS : 0 < S) :
    ∃ ζ ∈ Ioc (0:ℝ) 1, ∃ L > (0:ℝ), ∀ x ∈ Icc 0 S, ∀ y ∈ Icc 0 S,
      |powerGrowth α x-powerGrowth α y| ≤ L*|x-y|^ζ := by
  have h : ∃ ζ ∈ Ioc (0:ℝ) 1, ∃ L > (0:ℝ), ∀ x y, 0 ≤ x → x ≤ y → y ≤ S →
      powerGrowth α y-powerGrowth α x ≤ L*(y-x)^ζ := by
    rcases le_total α 1 with ha|ha
    · exact ⟨α,⟨hα,ha⟩,1,one_pos,fun _ _ hx hxy _ => by
        simpa using sublinear hα ha hx hxy⟩
    exact ⟨1,right_mem_Ioc.mpr zero_lt_one,α*S^(α-1),by positivity,
      fun _ _ hx hxy hy => by simpa using superlinear ha hx hxy hy⟩
  obtain ⟨ζ,hζ,L,hL,he⟩ := h
  refine ⟨ζ,hζ,L,hL,fun x hx y hy => ?_⟩
  have hm := (increasing hα).monotoneOn
  rcases le_total x y with hxy|hxy
  · rw [abs_sub_comm,abs_sub_comm x,abs_of_nonneg (sub_nonneg.mpr hxy),
      abs_of_nonneg (sub_nonneg.mpr (hm hx.1 hy.1 hxy))]
    exact he _ _ hx.1 hxy hy.2
  rw [abs_of_nonneg (sub_nonneg.mpr hxy),
      abs_of_nonneg (sub_nonneg.mpr (hm hy.1 hx.1 hxy))]
  exact he _ _ hy.1 hxy hx.2

lemma medium (hα : 0 < α) : GlobalMedium (powerG α) := by
  intro S hS
  obtain ⟨ζ,hζ,L,hL,he⟩ := holder hα hS
  apply affine_admissible (a := powerGrowth α) (b := fun s => 1 + powerGrowth α s)
    hS (fun _ hs => nonneg α hs.1)
    (fun _ hs => add_pos_of_pos_of_nonneg one_pos (nonneg α hs.1)) hζ
    (show 0 < 2*L by positivity)
  intro s hs r hr
  rw [add_sub_add_left_eq_sub]
  linarith only [he _ hs _ hr]

lemma branch (hα : 0 < α) (S : ℝ) : Branch S (powerG α) (powerExponent α) := by
  refine ⟨((continuous_const.add (continuous hα)).div_const _).sqrt.continuousOn,?_⟩
  intro s hs
  have hp : 0 < powerExponent α s := by
    unfold powerExponent
    have := nonneg α hs.1
    positivity
  exact (((medium hα).frozen_at hs.1).cubic hp (a := powerGrowth α s) fun _ _ => by
    rw [powerG,square α hs.1]; ring).1

lemma crossing (hα : 0 < α) (hS : 1 < S) :
    FrozenCrossing S (powerGrowth α) (powerExponent α) 1 := by
  refine ⟨⟨one_pos,hS⟩,?_,fun s hs => ?_,fun s hs => ?_⟩
  · rw [square α zero_le_one,powerGrowth,Real.one_rpow]; norm_num
  · rw [square α hs.1,powerGrowth]
    linarith [Real.rpow_lt_one hs.1 hs.2 hα]
  rw [square α (zero_le_one.trans hs.1.le),powerGrowth]
  linarith [Real.one_lt_rpow hs.1 hα]

lemma ramp (hα : 0 < α) (hS : 1 < S) :
    Ramp S 1 (powerG α) (powerExponent α) :=
  ⟨medium hα _ (one_pos.trans hS),branch hα _,
    by rw [growth_eq]; exact (increasing hα).mono Icc_subset_Ici_self,
    by rw [growth_eq]; exact crossing hα hS⟩

lemma average_zero (hα : 0 < α) (hs : 0 < s) :
    average (powerGrowth α) 0 s = powerGrowth α s/(α+1) := by
  rw [average,ite_eq_right hs.ne,primitive_zero,sub_zero,sub_zero]
  unfold primitive powerGrowth
  rw [integral_rpow (Or.inl (by linarith)),Real.zero_rpow (by linarith : α+1 ≠ 0),
    sub_zero,Real.rpow_add_one hs.ne']
  field_simp

end Power

end FrontSelection
