module

public import Solutions.Support.RapidComparison

/-! # Upper functions at the critical exponent and the exact least speed -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

namespace RapidPair

variable {a b : ℝ} {h : Scalar} {p : ℝ × Scalar}

lemma critical_data (H : Perturbation a b h) (hp : RapidPair a b h p) (hlt : b^2 < a) :
    Perturbation a (Real.sqrt a) h ∧ ∃ q : ℝ × Scalar,
      RapidPair a (Real.sqrt a) h q ∧ p.1 < q.1 ∧
      SlopeODE (perturbed a q.1 h) 0 (2*Real.sqrt a) q.2 := by
  have hbc := (Real.lt_sqrt H.1.le).mpr hlt
  have hc := H.1.trans hbc
  have H' := H.larger hbc.le
  obtain ⟨q,hq,_⟩ := Shooting.rapid H'
  refine ⟨H',q,hq,increasing H hp hq hbc,?_⟩
  have hd := hq.2.1
  rwa [show Real.sqrt a + a/Real.sqrt a = 2*Real.sqrt a by
    rw [show a/Real.sqrt a = Real.sqrt a from
      (div_eq_iff hc.ne').mpr (by rw [← sq,Real.sq_sqrt H.nonneg])]; ring] at hd

lemma branch_at (H : Perturbation a b h) (hp : RapidPair a b h p)
    {g : Medium} {s : ℝ} (hg : Frozen g s) (he : g s = perturbed a p.1 h 0) :
    BranchAt g s b := by
  have ha : growth g s = a := by rw [FrontSelection.growth,he]; exact H.growth _ _
  have hd : SlopeODE g s (b+growth g s/b) p.2 := by
    rw [ha]
    exact ⟨hp.2.1.1,fun y => by rw [he]; exact hp.2.1.2 y⟩
  apply hg.rapid_branch hd H.1 (hp.limit H.1)
  rw [ha]
  intro hlt
  obtain ⟨_,q,hq,hinc,hq'⟩ := critical_data H hp hlt
  apply hg.upper_test (Q := q.2) (fun y => (hq'.2 y).differentiableAt) hq'.1
  intro y
  rw [(hq'.2 y).deriv,he]
  refine sub_le_sub (add_le_add le_rfl (div_le_div_of_nonneg_right ?_ (hq.slope_pos y).le)) le_rfl
  unfold perturbed
  have := hp.1
  have := logistic_pos y
  gcongr

lemma branch (H : Perturbation a b h) (hp : RapidPair a b h p) :
    BranchAt (perturbed a p.1 h) 0 b :=
  branch_at H hp (hp.frozen H) rfl

end RapidPair

end FrontSelection
