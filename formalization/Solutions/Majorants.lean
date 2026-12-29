/- SPDX-License-Identifier: Apache-2.0
Mathematics adapted from Haibo Lu, A variational law for front selection under
slow temporal variation, 27 December 2026, 37-page edition (CC BY 4.0). -/
module

public import Statement
public import Solutions.Support.StartValue
public import Solutions.Support.EffectiveContinuity
public import Solutions.Support.HullContacts

/-! # Least concave majorants and effective displacement
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

/-- (3.1), contact derivatives and the chords of the least concave majorant. -/
theorem majorant_contacts :
  ∀ r s : ℝ, r < s → ∀ B, RaisedEndpoints r s B →
    let G := hull r s B
    let l := (fun v => (B v - B r) / (v-r)) '' Ioc r s
    let h := (fun v => (B s - B v) / (s-v)) '' Ico r s
    LeastHull r s B ∧ G r = B r ∧ G s = B s ∧
    (∃ L, LipschitzOnWith L G (Icc r s)) ∧
    IsLUB l (sSup l) ∧ IsGLB h (sInf h) ∧
    HasDerivWithinAt G (sSup l) (Ioi r) r ∧ HasDerivWithinAt G (sInf h) (Iio s) s ∧
    (∀ᵐ v ∂volume.restrict (Ioo r s),
      DifferentiableAt ℝ B v ∧ DifferentiableAt ℝ G v ∧ (G v = B v → deriv G v = deriv B v)) ∧
    ∀ x ∈ Ioo r s, B x < G x →
      ∃ u ∈ Ico r x, ∃ v ∈ Ioc x s, G u = B u ∧ G v = B v ∧
        ∀ y ∈ Ioo u v, B y < G y ∧ G y = B u + (B v - B u) * (y-u)/(v-u) := by
  intro r s hrs B h
  have D := h.data hrs
  exact ⟨D.least,D.left,D.right,D.lip,D.lub,D.glb,D.right_deriv,D.left_deriv,
    D.ae_contact h,fun _ hx hlt => D.chords h hx hlt⟩

/-- Lemma 3.1 and the well-definedness of the majorants in (3.2)–(3.4).
The derivative identity concerns almost every point, including on contact sets. -/
theorem lemma_3_1 :
  ∀ (S : ℝ) (a : Scalar), 0 < S → ContinuousOn a (Icc 0 S) →
    (∀ s ∈ Icc 0 S, 0 ≤ a s) →
    ContinuousOn (fun p : ℝ × ℝ × ℝ => effective a p.1 p.2.1 p.2.2) (budget S a) ∧
    ∀ r ∈ Icc 0 S, ∀ s ∈ Ioc r S,
      let Δ := primitive a s - primitive a r
      let w := hullSlope a r s
      LeastHull r s (primitive a) ∧
      (0 < Δ → StrictAntiOn (effective a r s) (Icc 0 Δ)) ∧
      ∀ h ∈ Icc 0 Δ,
        let B := paidGrowth a r h
        let p := paidSlope a r s h
        LeastHull r s B ∧
        IsLUB ((fun v => (primitive a v - primitive a r - h) / (v-r)) '' Ioc r s)
          (cap a r s h) ∧
        IntervalIntegrable w volume r s ∧ IntervalIntegrable p volume r s ∧
        IntervalIntegrable (fun v => Real.sqrt (p v)) volume r s ∧
        (∀ᵐ v ∂volume.restrict (Icc r s),
          DifferentiableAt ℝ (hull r s (primitive a)) v ∧
          DifferentiableAt ℝ (hull r s B) v ∧ p v = min (w v) (cap a r s h) ∧
          0 ≤ p v ∧ p v ≤ sSup (a '' Icc r s)) ∧
        (∫ v in r..s, w v - p v) = h := by
  intro S a _ ha hn
  have A : GrowthWindow S a := ⟨ha,hn⟩
  exact ⟨A.effective_continuous,fun r hr s hs =>
    ⟨(A.ordinary_data hr.1 hs.1 hs.2).least,fun _ => A.effective_strict hr.1 hs.1 hs.2,
      fun h hh => A.cap_facts hr.1 hs.1 hs.2 hh⟩⟩

/-- (3.3), (3.5), (3.6), cost comparison and (3.10). The start formula
at this level is a supremum. The hypothesis on cost is only lower semicontinuity,
monotonicity and a positive linear lower bound. -/
theorem start_formula :
  ∀ (S : ℝ) (a c : Scalar) (H : Cost), Geometry S a c → GeneralCost H →
    let Y := path a c H
    ∀ s ∈ Icc 0 S,
      IsLUB (sums a c H 0 0 0 s) (Y s) ∧ IsLUB (starts a c H s) (Y s) ∧
      ordinary a c s s = 0 ∧
      (∀ r ∈ Icc 0 s, IsLUB (sums a c stepCost 0 0 r s) (ordinary a c r s)) ∧
      (∀ K : Cost, GeneralCost K → (∀ l ≥ (0 : ℝ), K l ≤ H l) → Y s ≤ path a c K s) ∧
      ((∀ v ∈ Icc 0 S, c v = 2 * Real.sqrt (a v)) →
        ordinary a c 0 s = 2 * ∫ v in (0 : ℝ)..s, Real.sqrt (hullSlope a 0 s v)) ∧
      ∀ r ∈ Icc 0 s, ∀ l h, Launch H r l h →
        let z := launchPoint Y r l
        (h ≤ primitive a s - primitive a r → z + effective a r s h ≤ Y s) ∧
        ∀ k ≥ (0 : ℝ), (∀ v ∈ Icc r s, Y v ≤ z + 2*k*(v-r)) →
          ∀ v ∈ Icc r s, primitive a v - primitive a r - h ≤ k^2*(v-r) := by
  intro S a c H hg hH Y s hs
  refine ⟨path_lub hg hH.floor hs,starts_lub hg hH hs,ordinary_diag a c s,
    fun _ hr => ordinary_lub hg hr hs.2,fun _ hK h => path_cost_anti hg hH hK h hs,
    fun hc => linear_ordinary_eq hg le_rfl hs.1 hs.2
      (fun _ hv => hc _ (Icc_subset_Icc_right hs.2 hv)),?_⟩
  intro r hr l h hl z
  exact ⟨path_effective hg hH.floor hr hs.2 hl,fun _ hk hline _ hv =>
    path_line hg hH.floor hr hs.2 hl hk hline hv⟩

end FrontSelection
