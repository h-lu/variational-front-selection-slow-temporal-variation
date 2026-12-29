/- SPDX-License-Identifier: Apache-2.0
Mathematics adapted from Haibo Lu, A variational law for front selection under
slow temporal variation, 27 December 2026, 37-page edition (CC BY 4.0). -/
module

public import Statement
public import Solutions.Support.ZeroRate
public import Solutions.Support.IncreasingRate

/-! # Fixed traces and optimized exponential rates -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

/-- The zero-rate case in the proof of Theorem 6.2. Some accumulated
growth must precede the observation. No regularity of either cost is assumed. -/
theorem zero_rate :
  ∀ (S : ℝ) (g : Medium) (v : Scalar) (u : Fields),
    Admissible S g → Seeded v → Evolves S g (fixed v) u → lowerRate v = 0 →
    ∀ s ∈ Ioc 0 S, (∃ r ∈ Ioo 0 s, 0 < primitive (growth g) r) →
      ∀ θ ∈ Ioo (0 : ℝ) 1, limsup (observed u θ s) atTop = ⊤ := by
  rintro S g v u hg hv hu h s hs ⟨r,hr,ha⟩ θ hθ
  exact hv.zero_rate hg hu h hs hr ha hθ

/-- (6.4), including attainment, and the step-motion threshold for every
positive extended rate, whether or not a is positive somewhere. -/
theorem gain_formula :
  ∀ g : Medium, GlobalMedium g →
    let a := growth g
    let c := leastSpeed g
    (∀ s > (0 : ℝ), (sufficientRates g s).Nonempty ∧ LeastHull 0 s (primitive a)) ∧
    (∀ k > (0 : ℝ), ∀ s ≥ (0 : ℝ),
      IntervalIntegrable (rateIntegrand a k s) volume 0 s ∧
      IsGreatest ((fun h => h / k + effective a 0 s h) '' Icc 0 (primitive a s))
        (gain a k s) ∧
      IsGreatest ((fun r => gain a k r + ordinary a c r s) '' Icc 0 s)
        (ratePath g (↑k) s)) ∧
    (∀ k : EReal, 0 < k → (EqOn (ratePath g k) (stepPath g) (Ici 0) ↔ criticalRate g ≤ k)) ∧
    (∀ k j : EReal, 0 < k → k < j → EqOn (ratePath g k) (ratePath g j) (Ici 0) →
      EqOn (ratePath g k) (stepPath g) (Ici 0)) := by
  intro g hg a c
  refine ⟨fun s hs => hg.sufficient hs,?_,fun _ hk => hg.step_iff hk,
    fun _ _ hk hkj => hg.common hk hkj⟩
  intro k hk s hs
  obtain ⟨hi,hm⟩ := hg.gain_max hs hk
  exact ⟨hi,hm,hg.rate_max hs hk⟩

/-- (6.5) applies only to nondecreasing linear growth. -/
theorem increasing_threshold :
  ∀ g : Medium, GlobalMedium g → MonotoneOn (growth g) (Ici 0) →
    let W := stepPath g
    let A := primitive (growth g)
    criticalRate g = sSup ((fun s : ℝ =>
      (↑((W s - Real.sqrt ((W s)^2 - 4*s*A s)) / (2*s)) : EReal)) '' Ioi 0) := by
  intro g hg hm W A
  unfold criticalRate
  exact congrArg sSup (EqOn.image_eq fun s hs => hg.rate_inf hm hs)

end FrontSelection
