module

public import Solutions.Support.BranchEquations

/-! # Inverse branches on closed rectangles and their open restrictions -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {S T a b l r t y : ℝ} {u X : Field} {D E : Set (ℝ × ℝ)} {g : Medium} {v : Scalar}

lemma InverseOn.mono (h : InverseOn u X D) (he : E ⊆ D) : InverseOn u X E :=
  ⟨h.1.mono he,fun _ hz => h.2 _ (he hz)⟩

lemma InverseOn.slope_cont (h : InverseOn u X D) (p : Parabolic S T g v u)
    (ht : ∀ z ∈ D, z.1 ∈ Ioc 0 (S*T)) :
    ContinuousOn (Function.uncurry (branchSlope u X)) D :=
  (p.first.data.cont.comp (continuous_fst.continuousOn.prodMk h.1)
    (fun z hz => ⟨ht z hz,mem_univ _⟩)).neg.div
    ((jac_continuous.comp continuous_snd).continuousOn) (fun _ _ => (jac_pos _).ne')

structure ClosedBranch (S T : ℝ) (g : Medium) (v : Scalar) (u X : Field) (a b l r : ℝ) : Prop where
  pde : Parabolic S T g v u
  start : 0 < a
  stop : b ≤ S*T
  inv : InverseOn u X (Icc a b ×ˢ Icc l r)

namespace ClosedBranch

variable (h : ClosedBranch S T g v u X a b l r)
include h

lemma time (ht : t ∈ Icc a b) : t ∈ Ioc 0 (S*T) := ⟨h.start.trans_le ht.1,ht.2.trans h.stop⟩

lemma interior : OpenBranch S T g v u X (Ioo a b ×ˢ Ioo l r) :=
  ⟨h.pde,isOpen_Ioo.prod isOpen_Ioo,prod_mono (Ioo_subset_Ioo h.start.le h.stop) (subset_univ _),
    h.inv.mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)⟩

lemma cont : ContinuousOn (Function.uncurry (branchSlope u X)) (Icc a b ×ˢ Icc l r) :=
  h.inv.slope_cont h.pde (fun _ hz => h.time hz.1)

lemma pos (ht : t ∈ Icc a b) (hy : y ∈ Icc l r) : 0 < branchSlope u X t y :=
  div_pos (neg_pos.mpr (h.inv.2 (t,y) ⟨ht,hy⟩).2) (jac_pos _)

lemma sub {a' b' l' r' : ℝ} (ha : a ≤ a') (hb : b' ≤ b) (hl : l ≤ l') (hr : r' ≤ r) :
    ClosedBranch S T g v u X a' b' l' r' :=
  ⟨h.pde,h.start.trans_le ha,hb.trans h.stop,
    h.inv.mono (prod_mono (Icc_subset_Icc ha hb) (Icc_subset_Icc hl hr))⟩

end ClosedBranch

end FrontSelection
