/- SPDX-License-Identifier: Apache-2.0
Mathematics adapted from Haibo Lu, A variational law for front selection under
slow temporal variation, 27 December 2026, 37-page edition (CC BY 4.0). -/
module

public import Statement
public import Solutions.Support.WaveLaw
public import Solutions.Support.EmissionLimit
public import Solutions.Support.SmoothedPrice

/-! # Smoothing of initial costs and the cutoff error
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

/-- (5.9), from all unit intervals to the smoothed supremum at time one. -/
theorem cost_at_one :
  ∀ (S : ℝ) (g : Medium) (v : Traces) (u : Fields) (H : Cost),
    Admissible S g → (∀ T > (0 : ℝ), Trace (v T)) → Evolves S g v u → Regular H →
    (∀ l > (0 : ℝ), H l ≤ lowerCost v l) →
    ∀ l > (0 : ℝ), H l ≤ liminf
      (fun T => negLog T (ENNReal.ofReal (farValue (u T) 1 (T*l)))) atTop := by
  intro S g v u H hg hv hu hH hh l hl
  refine cost_after_one hg hv hu hH.general (tendsto_id (x := atTop)) ?_ hl
  intro b hb
  simpa [lowerCost,hb] using hh b hb

/-- (5.10) and (5.13). Fix the comparison margin first. The terminal
uniform bound uses the limit in T before the limit in R. -/
theorem cutoff_decay :
  ∀ (S : ℝ) (g : Medium) (v : Traces) (u : Fields) (H : Cost),
    Admissible S g → (∀ T > (0 : ℝ), Trace (v T)) → Evolves S g v u → Regular H →
    (∀ l > (0 : ℝ), H l ≤ lowerCost v l) →
    ∀ η ∈ Ioo (0 : ℝ) 1,
      let F := shifted (position g H) η
      let a := growth g
      ∃ κ ∈ Ioo 0 (floorSpeed S (leastSpeed g) / 2),
      ∃ σ ∈ Ioo 0 (η^2/8), ∃ ρ > (0 : ℝ),
        let k := fun r => leastSpeed g r / 2 - κ
        (∀ r ∈ Icc 0 S, 0 < k r ∧
          ∀ᵐ z ∂volume.restrict (Icc r (min S (r+ρ))),
            (k r)^2 - k r * deriv F z + a z + σ ≤ -σ) ∧
        ∀ B > (0 : ℝ), ∀ C > (0 : ℝ), ∀ ε > (0 : ℝ),
          ∀ᶠ R : ℝ in atTop, ∀ᶠ T : ℝ in atTop,
            let init := fun w => u T 1 (w + T * F (1/T))
            let sol := HalfHeat F a T σ (1/T) S init (cutoffSource k κ T R B C)
            (∃ D, sol D) ∧ ∀ D, sol D → ∀ t ∈ Icc 1 (S*T), ∀ w > (0 : ℝ), D t w < ε := by
  intro S g v u H hg hv hu hH hh η hη F a
  obtain ⟨d,hd⟩ := hH
  obtain ⟨κ,σ,ρ,h⟩ := short_wall hg.geometry hd hη.1
  refine ⟨κ,h.weight,σ,⟨h.positive,h.short⟩,ρ,h.radius,?_⟩
  intro k
  refine ⟨fun _ hr => ⟨h.pos _ hr,h.gap _ hr⟩,?_⟩
  intro B _ C hC ε he
  have hp := h.prepared hg hv hu (tendsto_id (x := atTop)) (fun l hl => by
    simpa [lowerCost,hl] using hh l hl)
  filter_upwards [h.vanish hC hp B _ he] with R hR
  filter_upwards [hR,hp.trace] with T hT hT'
  exact hT.half (fun _ _ => (hT'.2 _).1) (cutoff_positive _ _ _ _ _ hC)

end FrontSelection
