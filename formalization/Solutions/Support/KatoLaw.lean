module

public import Solutions.Support.KatoRun

/-! # Uniform reciprocal comparison with both derivative and time-integrated forms -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

/-- A single weight and constants valid for every sufficiently wide strip. -/
structure KatoLaw (S : ℝ) (g : Medium) (χ : Scalar) (one : Bool)
    (m B ρ Y γ κ C A : ℝ) (φ : Scalar) : Prop where
  rate : 0 < γ
  decay : 0 < κ
  error : 0 < C
  factor : 0 < A
  cutoff : Cutoff χ
  smooth : ContDiff ℝ 2 φ
  weights : ∀ y, 0 < φ y ∧ referenceWeight one γ y/A ≤ φ y ∧
    φ y ≤ A * referenceWeight one γ y
  bound : ∀ {T a b N v u X Q plus}, KatoRun S T g v u X Q a b N m B ρ Y one plus →
    let p := branchSlope u X
    let H := positivePart plus (reciprocal p Q)
    let M := weightedMass χ φ one N H
    ∀ t ∈ Ioo a b, ∃ d, LowerTouch M t d ∧
      d ≤ -κ*M t + (∫ y in -N..N, φ y*|slopeSource g T Q t y|) +
        C*Real.sqrt (1+N)*Real.exp (-γ*N)

variable {S T a b t N m B ρ Y κ A γ C : ℝ}
    {g : Medium} {v Q χ φ : Scalar} {u X : Field} {one plus : Bool}

lemma Admissible.kato_law (hg : Admissible S g) (hc : Cutoff χ) (one : Bool)
    (hm : 0 < m) (hB : 0 < B) (hr : 0 < ρ) (hy : 0 < Y) :
    ∀ᶠ γ in 𝓝[>] (0:ℝ), ∃ κ C A φ, KatoLaw S g χ one m B ρ Y γ κ C A φ := by
  obtain ⟨D,hD,hd⟩ := field_bound hg.continuous
  obtain ⟨L,hl,hL⟩ := hc.strip_bounds
  have h₁ : 0 < D/m^2+1 := by positivity
  have h₂ : ∀ᶠ γ in 𝓝[>] (0:ℝ), ∃ κ A φ, AdjointWeight one (D/m^2+1) ρ Y γ κ A φ := by
    cases one
    · exact FoldedWeight.exists_weight h₁ hr hy
    exact OneWeight.exists_weight h₁ hr hy
  filter_upwards [h₂,eventually_mem_nhdsWithin] with γ hγ hγ'
  obtain ⟨κ,A,φ,w⟩ := hγ
  have ha := w.factor
  refine ⟨κ*m^2,2*endCoeff L A (D/m^2+1) γ B,A,φ,hγ',mul_pos w.decay (sq_pos_of_pos hm),
    by unfold endCoeff; positivity,ha,hc,w.smooth,fun y => ⟨w.pos y,w.lower y,w.upper y⟩,?_⟩
  intro T a b N v u X Q plus h p H M t ht
  exact h.touch hd hc hl hL hγ' w ht

namespace KatoLaw
variable (w : KatoLaw S g χ one m B ρ Y γ κ C A φ)
    (h : KatoRun S T g v u X Q a b N m B ρ Y one plus)
include w h

lemma ae :
    let p := branchSlope u X
    let H := positivePart plus (reciprocal p Q)
    let M := weightedMass χ φ one N H
    ∀ᵐ t ∂volume.restrict (Ioo a b), ∃ d, HasDerivAt M d t ∧
      d ≤ -κ*M t + (∫ y in -N..N, φ y*|slopeSource g T Q t y|) +
        C*Real.sqrt (1+N)*Real.exp (-γ*N) := by
  intro p H M
  have hc := h.mass_cont w.cutoff w.smooth
  have hi := rect_cont (W := fun t y => φ y*|slopeSource g T Q t y|)
    ((w.smooth.continuous.comp continuous_snd).continuousOn.mul h.source_cont.abs) h.order
  have hb : ContinuousOn (fun t => -κ*M t + (∫ y in -N..N, φ y*|slopeSource g T Q t y|) +
      C*Real.sqrt (1+N)*Real.exp (-γ*N)) (Icc a b) :=
    ((continuousOn_const.mul hc).add hi).add continuousOn_const
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hb
  have hd : ∀ᵐ t ∂volume.restrict (Ioo a b), DifferentiableAt ℝ M t := by
    apply LowerTouch.ae (C := D) hc
    intro t ht
    obtain ⟨d,h₀,h₁⟩ := w.bound h t ht
    have h₂ := hD t (Ioo_subset_Icc_self ht)
    rw [Real.norm_eq_abs] at h₂
    exact ⟨d,h₁.trans ((le_abs_self _).trans h₂),h₀⟩
  filter_upwards [hd,ae_restrict_mem measurableSet_Ioo] with t ht ht'
  obtain ⟨d,h₀,h₁⟩ := w.bound h t ht'
  exact ⟨d,h₀.deriv ht,h₁⟩

end KatoLaw

end FrontSelection
