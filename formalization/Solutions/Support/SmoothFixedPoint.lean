module

public import Statement
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Normed.Operator.Banach

/-! # Implicit dependence when the derivative in the unknown is contractive -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

namespace SmoothFixedPoint

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Invertibility of the triangular derivative of (p,x) ↦ (p,x-f(p,x)). -/
lemma block (A : E × F →L[ℝ] F)
    (hA : ‖A.comp (ContinuousLinearMap.inr ℝ E F)‖ < 1) :
    ∃ e : (E × F) ≃L[ℝ] (E × F), e.toContinuousLinearMap =
      (ContinuousLinearMap.fst ℝ E F).prod (ContinuousLinearMap.snd ℝ E F - A) := by
  let L := (ContinuousLinearMap.fst ℝ E F).prod (ContinuousLinearMap.snd ℝ E F - A)
  let B := ContinuousLinearEquiv.ofUnit (Units.oneSub _ hA)
  have hb (x) : L (0,x) = (0,B x) := rfl
  have hi : L.toLinearMap.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨p,x⟩ he
    change L (p,x) = 0 at he
    have hp : p = 0 := congrArg Prod.fst he
    subst p
    rw [hb] at he
    have hx : x = 0 := B.injective ((congrArg Prod.snd he).trans (map_zero B).symm)
    rw [hx]; rfl
  have hs : L.toLinearMap.range = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨p,x⟩
    let w := L (p,0)
    refine ⟨(p,0)+(0,B.symm (x-w.2)),?_⟩
    change L _ = _
    rw [map_add,hb,B.apply_symm_apply]
    exact Prod.ext (add_zero p) (add_sub_cancel _ _)
  exact ⟨ContinuousLinearEquiv.ofBijective L hi hs,rfl⟩

lemma exists_solution {p : E} {x : F} {f : E × F → F} {K : ℝ≥0} {U : Set F}
    (hf : ContDiffAt ℝ ω f (p,x)) (hx : f (p,x) = x) (hK : K < 1)
    (hU : U ∈ 𝓝 x) (hl : LipschitzOnWith K (fun y => f (p,y)) U) :
    ∃ w : E → F, w p = x ∧ ContDiffAt ℝ ω w p ∧ ∀ᶠ v in 𝓝 p, f (v,w v) = w v := by
  have hd := (hf.differentiableAt (by simp)).hasFDerivAt
  have hp : HasFDerivAt (fun y : F => (p,y)) (ContinuousLinearMap.inr ℝ E F) x := by
    exact (hasFDerivAt_const p x).prodMk (hasFDerivAt_id _)
  have hn := norm_fderiv_le_of_lipschitzOn ℝ hU hl
  have he : fderiv ℝ (fun y => f (p,y)) x =
      (fderiv ℝ f (p,x)).comp (ContinuousLinearMap.inr ℝ E F) :=
    (hd.comp x hp).fderiv
  rw [he] at hn
  obtain ⟨e,he'⟩ := block _ (hn.trans_lt (by exact_mod_cast hK))
  let Φ := fun z : E × F => (z.1,z.2-f z)
  have hd' : HasFDerivAt Φ e.toContinuousLinearMap (p,x) := by
    rw [he']
    exact hasFDerivAt_fst.prodMk (hasFDerivAt_snd.sub hd)
  have hc : ContDiffAt ℝ ω Φ (p,x) := contDiffAt_fst.prodMk (contDiffAt_snd.sub hf)
  have h₀ : (ω : WithTop ℕ∞) ≠ 0 := by simp
  let Ψ := hc.localInverse hd' h₀
  have hφ : Φ (p,x) = (p,0) := by simp [Φ,hx]
  have hi : Ψ (p,0) = (p,x) := hφ ▸ hc.localInverse_apply_image hd' h₀
  have hc' : ContDiffAt ℝ ω Ψ (p,0) := hφ ▸ hc.to_localInverse hd' h₀
  have hv : ∀ᶠ z in 𝓝 (p,(0:F)), Φ (Ψ z) = z :=
    hφ ▸ (hc.hasStrictFDerivAt hd' h₀).eventually_right_inverse
  refine ⟨fun v => (Ψ (v,0)).2,congrArg Prod.snd hi,
    (hc'.comp p (contDiffAt_id.prodMk contDiffAt_const)).snd,?_⟩
  have ht : Tendsto (fun v : E => (v,(0:F))) (𝓝 p) (𝓝 (p,0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [ht.eventually hv] with v he
  have h₁ : (Ψ (v,0)).1 = v := congrArg Prod.fst he
  have h₂ : (Ψ (v,0)).2 - f (Ψ (v,0)) = 0 := congrArg Prod.snd he
  exact (congrArg f (show (v,(Ψ (v,0)).2) = Ψ (v,0) from
    Prod.ext h₁.symm rfl)).trans (sub_eq_zero.mp h₂).symm

end SmoothFixedPoint

end FrontSelection
