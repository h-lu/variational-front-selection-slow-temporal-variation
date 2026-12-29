/- SPDX-License-Identifier: Apache-2.0
Mathematics adapted from Haibo Lu, A variational law for front selection under
slow temporal variation, 27 December 2026, 37-page edition (CC BY 4.0). -/
module

public import Statement
public import Solutions.Support.WeightedPropagation
public import Solutions.Support.Terminal
public import Solutions.Support.ShiftBudget

/-! # Decreasing weights and terminal duality -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

/-- The decreasing-weight estimate (5.7). The initial values may be rough
and the boundary any Lipschitz graph. -/
theorem tilt_estimate :
  ∀ (F a : Scalar) (T σ r s : ℝ), 0 < T → 0 < σ → 0 ≤ r → r < s →
    ContinuousOn a (Icc r s) → (∃ L, LipschitzOnWith L F (Icc r s)) →
    ∀ v : Scalar, AEMeasurable v (volume.restrict (Ioi 0)) →
    (∃ M, ∀ w > (0 : ℝ), v w ∈ Icc 0 M) →
    let sol := HalfHeat F a T σ r s v (fun _ _ => 0)
    (∃ D, sol D) ∧ ∀ D, sol D → ∀ k, Weight r s k →
      let f := fun z => (k z)^2 - k z * deriv F z + a z + σ
      IntervalIntegrable f volume r s ∧
      weightedNorm (finalWeight k s) (D (s*T)) ≤
        weightedNorm (initialWeight k r) v * ENNReal.ofReal (Real.exp (T * ∫ z in r..s, f z)) := by
  intro F a T σ r s hT _ _ hrs ha hF v hv hM sol
  obtain ⟨M,hm⟩ := hM
  have hd : HalfData M v := ⟨hv,fun y hy => (abs_of_nonneg (hm _ hy).1).trans_le (hm _ hy).2⟩
  have hp : ∀ y > 0, 0 ≤ v y := fun _ hy => (hm _ hy).1
  refine ⟨half_exists hT hrs ha hF hd hp (source_zero _ _) (positive_zero _ _),?_⟩
  intro D hD k hk f
  exact ⟨hk.slow_int hrs ha hF σ, HalfHeat.weighted_norm hD hT hrs ha hF hd hp hk⟩

/-- (5.8), at every possible emission time, using half the majorant slope. -/
theorem tilt_gap :
  ∀ (S : ℝ) (a c : Scalar) (H : Cost), Geometry S a c → Regular H →
    ∀ η ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Ioc 0 S, ∀ r ∈ Ico 0 s,
      let F := shifted (path a c H) η
      LeastHull r s F ∧ ∃ k, Weight r s k ∧
        (∀ᵐ z ∂volume.restrict (Icc r s), HasDerivAt (hull r s F) (2 * k z) z) ∧
        (∫ z in r..s, (k z)^2 - k z * deriv F z + a z) ≤ -(η^2)*(s-r)/4 := by
  intro S a c H hg hH η hη s hs r hr F
  have P : PathObstacle S a c H r s η 0 0 F := by
    refine ⟨hg,hH,hr.1,hr.2,hs.2,hη.1.le,.inl ⟨rfl,rfl⟩,by simp [F],fun _ _ => rfl,?_⟩
    rw [add_zero]
    exact (path_mono hg hH.floor ⟨hr.1,hr.2.le.trans hs.2⟩ (Ioc_subset_Icc_self hs) hr.2).le
  refine ⟨P.data.least,halfSlope r s F,P.weight,P.data.half_ae,?_⟩
  simpa [F,neg_div,neg_mul] using P.tilt

/-- (7.7). This computation concerns a fixed source with l < ξ.
It does not require its straight line to stay above the obstacle. -/
theorem terminal_weight :
  ∀ (r s : ℝ) (a X : Scalar) (l ξ h : ℝ), r < s →
    ContinuousOn a (Icc r s) → MonotoneOn X (Icc r s) →
    (∃ L, LipschitzOnWith L X (Icc r s)) → X r ≤ l → X s < ξ → l < ξ →
      let B := raisedGraph X r s l ξ
      let G := hull r s B
      let R := (fun v => (ξ - X v)/(s-v)) '' Ioo r s
      let D := dualPayoff a X s ξ r l
      LeastHull r s B ∧ IsGLB R (sInf R) ∧
      IntervalIntegrable (fun v => (deriv G v)^2 / 4 - a v) volume r s ∧
      dual a X s ξ r l h = h + (∫ v in r..s, (deriv G v)^2 / 4 - a v) ∧
      ∃ k, Weight r s k ∧
        (∀ᵐ v ∂volume.restrict (Ioo r s), HasDerivAt G (2*k v) v) ∧
        IsGreatest (D '' {w | Weight r s w}) (D k) ∧
        finalWeight k s = min ((ξ-l)/(s-r)) (sInf R) / 2 := by
  intro r s a X l ξ h hrs ha hm hL hr hx hl B G R D
  obtain ⟨H,hw,hi,hmax,hval⟩ := terminal_pay hrs ha hm hL hr hx.le hl.le
  obtain ⟨hR,_,he⟩ := terminal_slopes hrs hm hx.le hl.le
  refine ⟨H.least,hR,hi,?_,halfSlope r s B,hw,?_,hmax,?_⟩
  · exact congrArg (h + ·) (hmax.csSup_eq.trans hval)
  · rw [restrict_Ioo_eq_restrict_Icc]
    exact H.half_ae
  rw [H.half_last,he]

end FrontSelection
