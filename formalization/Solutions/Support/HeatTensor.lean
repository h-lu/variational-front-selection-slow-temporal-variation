module

public import Solutions.Support.KernelDeterminant
public import Solutions.Support.HeatRegularity

/-! # Two-variable heat averages of products and alternating sums -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

def detPair (v w : Scalar) (x y : ℝ) := v x*w y - w x*v y

lemma detPair_swap (v w : Scalar) (x y : ℝ) : detPair v w x y = -detPair v w y x := by
  unfold detPair; ring

/-- Two successive one-dimensional integrals, with each intermediate
function bounded and measurable. -/
structure HeatTensor (t : ℝ) (W U : Field) : Prop where
  row : ∀ r, ∃ M, BoundedData M (W r)
  inner : ∀ y, ∃ M, BoundedData M (fun r => heat t (W r) y)
  eval : ∀ x y, heat t (fun r => heat t (W r) y) x = U x y

namespace HeatTensor

variable {M N t A x y : ℝ} {v w : Scalar} {W U W' U' : Field}

lemma product (_ht : 0 < t) (hv : BoundedData M v) (hw : BoundedData N w) :
    HeatTensor t (fun r s => v r * w s) (fun x y => heat t v x * heat t w y) := by
  refine ⟨fun r => ⟨_,hw.smul (v r)⟩,fun y => ?_,fun x y => ?_⟩
  · simp only [heat_smul]
    simp_rw [mul_comm _ (heat t w y)]
    exact ⟨_,hv.smul _⟩
  simp only [heat_smul]
  simp_rw [mul_comm _ (heat t w y),heat_smul]

lemma sub (ht : 0 < t) (h : HeatTensor t W U) (h' : HeatTensor t W' U') :
    HeatTensor t (fun r s => W r s - W' r s) (fun x y => U x y - U' x y) := by
  have hi (r y : ℝ) : heat t (fun s => W r s-W' r s) y = heat t (W r) y - heat t (W' r) y :=
    (h.row r).choose_spec.heat_sub (h'.row r).choose_spec ht y
  refine ⟨fun r => ⟨_,(h.row r).choose_spec.sub (h'.row r).choose_spec⟩,fun y => ?_,fun x y => ?_⟩
  · simp only [hi]
    exact ⟨_,(h.inner y).choose_spec.sub (h'.inner y).choose_spec⟩
  simp only [hi]
  rw [(h.inner y).choose_spec.heat_sub (h'.inner y).choose_spec ht,h.eval,h'.eval]

lemma add (ht : 0 < t) (h : HeatTensor t W U) (h' : HeatTensor t W' U') :
    HeatTensor t (fun r s => W r s + W' r s) (fun x y => U x y + U' x y) := by
  have hi (r y : ℝ) : heat t (fun s => W r s+W' r s) y = heat t (W r) y + heat t (W' r) y :=
    (h.row r).choose_spec.heat_add (h'.row r).choose_spec ht y
  refine ⟨fun r => ⟨_,(h.row r).choose_spec.add (h'.row r).choose_spec⟩,fun y => ?_,fun x y => ?_⟩
  · simp only [hi]
    exact ⟨_,(h.inner y).choose_spec.add (h'.inner y).choose_spec⟩
  simp only [hi]
  rw [(h.inner y).choose_spec.heat_add (h'.inner y).choose_spec ht,h.eval,h'.eval]

lemma det (ht : 0 < t) (hv : BoundedData M v) (hw : BoundedData N w) :
    HeatTensor t (detPair v w) (detPair (heat t v) (heat t w)) :=
  sub ht (product ht hv hw) (product ht hw hv)

lemma order (h : HeatTensor t W U) (ht : 0 < t) (hxy : x ≤ y) (hA : 0 ≤ A)
    (ha : ∀ r s, W r s = -W s r) (hu : U x y = -U y x)
    (hh : ∀ r s, r ≤ s → -A ≤ W r s) : -A ≤ U x y := by
  have hi := heat_wedge ht hxy hA ha hh h.row (h.inner x).choose_spec (h.inner y).choose_spec
  rw [h.eval,h.eval] at hi
  linarith

end HeatTensor

end FrontSelection
