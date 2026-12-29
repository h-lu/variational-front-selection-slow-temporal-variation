/- SPDX-License-Identifier: Apache-2.0
Mathematics adapted from Haibo Lu, A variational law for front selection under
slow temporal variation, 27 December 2026, 37-page edition (CC BY 4.0). -/
module

public import Statement
public import Solutions.Support.PathLaw
public import Solutions.Support.CompactStarts

/-! # Trimming and one-sided velocities
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

/-- Lemma 3.2 and (3.9). Both restrictions keep all wave segments. -/
theorem lemma_3_2 :
  ∀ (S : ℝ) (a c : Scalar) (H : Cost) (d : ℝ), Geometry S a c → RegularWith H d →
    let Y := path a c H
    let D := ordinary a c
    let c₀ := floorSpeed S c
    0 < c₀ ∧ IsLeast (c '' Icc 0 S) c₀ ∧
    (∃ L : ℝ≥0, LipschitzOnWith L Y (Icc 0 S)) ∧
    (∃ L : ℝ≥0, LipschitzOnWith L (Function.uncurry D)
      {p : ℝ × ℝ | p.1 ∈ Icc 0 S ∧ p.2 ∈ Icc p.1 S}) ∧
    ∀ s ∈ Icc 0 S,
      IsLUB (sums a c H (c₀/2) d 0 s) (Y s) ∧
      IsGreatest (starts a c H s) (Y s) ∧
      (0 < s → ↑(primitive a s) < H (Y s)) ∧
      (∀ r ∈ Icc 0 s, IsLUB (sums a c stepCost (c₀/2) d r s) (D r s) ∧
        c₀*(s-r) ≤ Y s - Y r ∧ Y r + D r s ≤ Y s ∧
        ∀ v ∈ Icc r s, D r v + D v s ≤ D r s) ∧
      ∀ r l h lam, Active a c H s r l h lam →
        (if l = 0 then c₀/2 else d) ≤ lam ∧ lam^2 ≤ a s ∧
        ∀ v ∈ Icc r s, Y v ≤ launchPoint Y r l + 2*lam*(v-r) := by
  intro S a c H d hg hH Y D m
  obtain ⟨L,B⟩ := motion_bound hg hH.2.1
  have hf := (general_of_regular hH).floor
  refine ⟨hg.floor.1,hg.floor.2,⟨_,B.path_lipschitz hg hH⟩,
    ⟨_,B.ordinary_lipschitz hg hH.2.1⟩,?_⟩
  intro s hs
  exact ⟨trim_eq hg hH le_rfl hs.1 hs.2,starts_greatest hg (general_of_regular hH) hs,
    fun hp => cost_strict hg hH ⟨hp,hs.2⟩,
    fun _ hr => ⟨trim_eq hg (step_regular hH.2.1) hr.1 hr.2 hs.2,
      path_wave_lower hg hf hr hs.2,path_concat hg hf hr hs.2,
      fun _ hv => ordinary_concat hg hr.1 hv hs.2⟩,
    fun _ _ _ _ ac => ⟨ac.exponent_lower hg hH hs.2,ac.endpoint hg hf hs.2,
      fun _ hv => ac.support hg hf hs.2 hv⟩⟩

/-- Proposition 3.3, including the strict difference quotient (3.11). -/
theorem proposition_3_3 :
  ∀ (S : ℝ) (a c : Scalar) (H : Cost), Geometry S a c → Regular H →
    let Y := path a c H
    PathLaw S a c H ∧
    ∀ s ∈ Ioo 0 S, DifferentiableAt ℝ Y s →
      (∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ u v : ℝ,
        u < v → |u-s| < δ → |v-s| < δ → |(Y v - Y u) / (v-u) - deriv Y s| < ε) ∧
      ∀ lam ∈ exponents a c H s, arrival a s lam = deriv Y s ∧ lam ≤ Real.sqrt (a s) := by
  intro S a c H hg hH Y
  refine ⟨path_law hg hH,?_⟩
  obtain ⟨d,h⟩ := hH
  intro s hs hd
  refine ⟨path_strict_deriv hg h hs hd,?_⟩
  rintro k ⟨r,l,hp,ac⟩
  exact ⟨ac.derivative hg h hs hd,Real.le_sqrt_of_sq_le
    (ac.endpoint hg (general_of_regular h).floor hs.2.le)⟩

end FrontSelection
