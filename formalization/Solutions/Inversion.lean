/- SPDX-License-Identifier: Apache-2.0
Mathematics adapted from Haibo Lu, A variational law for front selection under
slow temporal variation, 27 December 2026, 37-page edition (CC BY 4.0). -/
module

public import Statement
public import Solutions.Support.InteriorBounds
public import Solutions.Support.BranchEquations

/-! # Velocity and regularity of inverse branches
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

/-- (4.1)–(4.2) and the inverse identities in (4.6) throughout any open branch. -/
theorem inverse_equations :
  ∀ (S T : ℝ) (g : Medium) (v : Scalar) (u x : Field) (D : Set (ℝ × ℝ)),
    Admissible S g → 0 < T → Trace v → Solves S T g v u →
    IsOpen D → D ⊆ Ioo 0 (S*T) ×ˢ univ → InverseOn u x D →
    let p := branchSlope u x
    ∀ t y, (t,y) ∈ D →
      HasDerivAt (x t) (p t y)⁻¹ y ∧ ContDiffAt ℝ 2 (p t) y ∧
      HasDerivAt (fun τ => x τ y) (heightSpeed g T p t y) t ∧
      HasDerivAt (fun τ => p τ y) (slopeRHS g T p t y) t ∧
      heightSpeed g T p t y =
        (dxx u t (x t y) + reaction g (t/T) (logistic y)) / (-dx u t (x t y)) ∧
      dx p t y = skew y * p t y - dxx u t (x t y) / (p t y * jac y) := by
  intro S T g v u x D hg hT hv hu ho hs hi
  have h : OpenBranch S T g v u x D := ⟨hu.regular hg hT hv,ho,hs,hi⟩
  exact fun _ _ hd => ⟨h.derivative hd,h.smooth hd,h.x_time hd,h.slope_time hd,
    h.speed_eq hd,h.slope_space hd⟩

/-- Uniform bound in (4.6) at an arbitrary decreasing crossing. -/
theorem inverse_bound :
  ∀ (S : ℝ) (g : Medium), Admissible S g →
    ∀ K > (0 : ℝ), ∀ m > (0 : ℝ), ∃ C > (0 : ℝ),
    ∀ T > (0 : ℝ), ∀ (v : Scalar) (u : Field), Trace v → Solves S T g v u →
      ∀ t ∈ Icc 2 (S*T), ∀ y ∈ Icc (-K) K, ∀ x, u t x = logistic y →
        let p := slopeAt u t x y
        m ≤ p →
        |(dxx u t x + reaction g (t/T) (logistic y)) / (-dx u t x)| +
          |skew y * p - dxx u t x / (p * jac y)| ≤ C := by
  intro S g hg K hK m hm
  obtain ⟨C,hC,h⟩ := hg.inverse_bound hK hm
  exact ⟨C,hC,fun T hT v u hv hu t ht y hy x _ => h T hT v u hv hu t ht y hy x⟩

end FrontSelection
