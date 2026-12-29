/- SPDX-License-Identifier: Apache-2.0
Mathematics adapted from Haibo Lu, A variational law for front selection under
slow temporal variation, 27 December 2026, 37-page edition (CC BY 4.0). -/
module

public import Statement
public import Solutions.Support.TimeChange

/-! # Physical velocity and Duhamel evolution in the original clock
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

/-- §2.1 after (2.2). The kernel lag uses the integrated diffusivity.
This is a change of time for genuine solutions, including the chain rule
for physical velocities whenever the level derivative exists. -/
theorem diffusion_clock :
  ∀ (U T : ℝ) (D : Scalar) (g : Medium), 0 < U → 0 < T →
    ContinuousOn D (Icc 0 U) → (∀ s ∈ Icc 0 U, 0 < D s) →
    let S := primitive D U
    let t := diffusionTime D T
    let J := Ioc 0 (U*T)
    let f := originalReaction D g
    0 < S ∧ StrictMonoOn t (Icc 0 (U*T)) ∧ t '' Icc 0 (U*T) = Icc 0 (S*T) ∧
    (∀ τ ∈ Icc 0 (U*T), t τ = T*primitive D (τ/T) ∧
      HasDerivWithinAt t (D (τ/T)) (Icc 0 (U*T)) τ) ∧
    (Admissible S g → ∀ (v : Scalar) (u : Field), Trace v → Solves S T g v u →
      let w := inPhysicalClock D T u
      w 0 = v ∧ InRange U T w ∧
      ∀ τ ∈ J, ContDiff ℝ 2 (w τ) ∧
        (∀ x : ℝ,
          let q := fun r => heat (t τ - t r) (fun y => f (r/T) (w r y)) x
          IntegrableOn q (Ioo 0 τ) ∧
          w τ x = heat (t τ) v x + (∫ r in Ioo 0 τ, q r) ∧
          HasDerivWithinAt (fun r => w r x)
            (D (τ/T) * dxx w τ x + f (τ/T) (w τ x)) J τ) ∧
        (τ < U*T → ∀ θ ∈ Ioo (0 : ℝ) 1, ∀ c, LevelSpeed u θ (t τ) c →
          LevelSpeed w θ τ (D (τ/T) * c))) := by
  intro U T D g hU hT hD hp S t J f
  have hm := clock_mono hT hD hp
  have he := clock_image hU hT hD hp
  have h0 : t 0 = 0 := diffusionTime_zero D T
  have hpos : 0 < S := intervalIntegral.integral_pos hU hD
    (fun s hs => (hp s (Ioc_subset_Icc_self hs)).le)
    ⟨U, right_mem_Icc.mpr hU.le, hp U (right_mem_Icc.mpr hU.le)⟩
  have hmap : MapsTo t (Icc 0 (U*T)) (Icc 0 (S*T)) := by
    rw [show Icc 0 (S*T) = _ from he.symm]
    exact mapsTo_image _ _
  have hmap' : MapsTo t J (Ioc 0 (S*T)) := by
    intro τ hτ
    have h := Ioc_subset_Icc_self hτ
    refine ⟨?_, (hmap h).2⟩
    rw [← h0]
    exact hm (left_mem_Icc.mpr (mul_pos hU hT).le) h hτ.1
  refine ⟨hpos, hm, he, fun τ hτ => ⟨diffusionTime_eq D hT τ, clock_deriv hT hD hτ⟩, ?_⟩
  intro _ v u _ hu w
  refine ⟨show u (t 0) = v by rw [h0, hu.1.1],
    fun τ hτ => hu.2.1 (t τ) (hmap hτ), ?_⟩
  intro τ hτ
  have hs := hmap' hτ
  have hd := clock_deriv hT hD (Ioc_subset_Icc_self hτ)
  have ht : t τ / T = primitive D (τ/T) := by
    rw [show t τ = _ from diffusionTime_eq D hT τ, mul_div_cancel_left₀ _ hT.ne']
  obtain ⟨hspace, hpde⟩ := hu.2.2.2 (t τ) hs
  refine ⟨hspace, ?_, ?_⟩
  · intro x q
    obtain ⟨_, _, hi, hsol⟩ := hu.1.2.2.2 (t τ) hs x
    obtain ⟨hq, eq⟩ := clock_duhamel hT hD hp g u hτ x hi
    refine ⟨hq, hsol.trans (congrArg (heat (t τ) v x + ·) eq), ?_⟩
    have hc := (hpde x).comp τ (hd.mono Ioc_subset_Icc_self) hmap'
    change HasDerivWithinAt (fun r => u (t r) x)
      ((dxx u (t τ) x + reaction g (t τ/T) (u (t τ) x)) * D (τ/T)) J τ at hc
    rw [ht, mul_comm, mul_add] at hc
    exact hc
  · intro hτ' θ _ c hc
    have hd' := hd.hasDerivAt (Icc_mem_nhds hτ.1 hτ')
    refine ⟨hd'.continuousAt.eventually hc.1, ?_⟩
    rw [mul_comm]
    exact hc.2.comp τ hd'

end FrontSelection
