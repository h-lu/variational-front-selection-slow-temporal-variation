module

public import Solutions.Support.HeatEquation

/-! # Differentiating the original reaction inside its invariant range -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

/-- The data required to bootstrap the mild solution. -/
structure Parabolic (S T : ℝ) (g : Medium) (v : Scalar) (u : Field) : Prop where
  adm : Admissible S g
  scale : 0 < T
  initial : Trace v
  mild : Mild S T (reaction g) v u
  range : InRange S T u
  joint : JointOn 0 (S*T) u

variable {S T t : ℝ} {g F : Medium} {v : Scalar} {u : Field}

namespace Parabolic

variable (p : Parabolic S T g v u)
include p

lemma data (hc : ContinuousOn (Function.uncurry F) (Icc 0 S ×ˢ unitI)) :
    RegularStrip (S*T) (forcing F T u) := by
  obtain ⟨M,hm⟩ := forcing_strip hc p.scale le_rfl p.joint p.range
  exact RegularStrip.of_strip hm

lemma path : HeatPath (S*T) (forcing (reaction g) T u) u := by
  obtain ⟨M,hm⟩ := forcing_strip p.adm.react_cont p.scale le_rfl p.joint p.range
  exact p.mild.path p.joint p.initial hm

lemma force_deriv (ht : t ∈ Ioc 0 (S*T)) (x : ℝ) :
    HasDerivAt (forcing (reaction g) T u t)
      (forcing (reactionD g) T u t x * dx u t x) x :=
  (p.adm.react_deriv (div_mem_window p.scale (Ioc_subset_Icc_self ht))
    (p.range t (Ioc_subset_Icc_self ht) x)).comp_hasDerivAt x
    ((p.path.diff ht) x).hasDerivAt (Eventually.of_forall (p.range _ (Ioc_subset_Icc_self ht)))

lemma first : HeatPath (S*T) (dx (forcing (reaction g) T u)) (dx u) :=
  p.path.derive (fun _ ht x => (p.force_deriv ht x).differentiableAt)
    (((p.data p.adm.reactD_cont).mul p.path.gradient).congr
      (fun _ ht x => (p.force_deriv ht x).deriv))

lemma force_second (ht : t ∈ Ioc 0 (S*T)) (x : ℝ) :
    HasDerivAt (dx (forcing (reaction g) T u) t)
      (forcing (reactionDD g) T u t x * dx u t x * dx u t x +
        forcing (reactionD g) T u t x * dxx u t x) x := by
  have h : HasDerivAt (forcing (reactionD g) T u t)
      (forcing (reactionDD g) T u t x * dx u t x) x :=
    (p.adm.react_second (div_mem_window p.scale (Ioc_subset_Icc_self ht))
      (p.range t (Ioc_subset_Icc_self ht) x)).comp_hasDerivAt x
      ((p.path.diff ht) x).hasDerivAt (Eventually.of_forall (p.range _ (Ioc_subset_Icc_self ht)))
  rw [show dx (forcing (reaction g) T u) t = _ from funext fun y => (p.force_deriv ht y).deriv]
  exact h.mul ((p.first.diff ht) x).hasDerivAt

lemma second : HeatPath (S*T) (dxx (forcing (reaction g) T u)) (dxx u) :=
  p.first.derive (fun _ ht x => (p.force_second ht x).differentiableAt)
    (((((p.data p.adm.reactDD_cont).mul p.first.data).mul p.first.data).add
      ((p.data p.adm.reactD_cont).mul p.first.gradient)).congr
      (fun _ ht x => (p.force_second ht x).deriv))

lemma classical : ClassicalPDE S T g u := by
  refine ⟨?_,fun _ ht => ⟨p.path.c2 p.first ht,p.path.time p.first ht⟩⟩
  intro w hw
  simp only [mem_insert_iff,mem_singleton_iff] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact p.joint
  · exact p.first.data.cont
  · exact p.first.gradient.cont
  exact (p.first.gradient.add p.path.force).cont

lemma solves : Solves S T g v u := ⟨p.mild,p.range,p.classical⟩

end Parabolic

lemma Solves.joint (hu : Solves S T g v u) : JointOn 0 (S*T) u :=
  hu.2.2.1 _ (by simp)

lemma Solves.regular (hu : Solves S T g v u) (hg : Admissible S g)
    (hT : 0 < T) (hv : Trace v) : Parabolic S T g v u :=
  ⟨hg,hT,hv,hu.1,hu.2.1,hu.joint⟩

lemma Admissible.well_posed (hg : Admissible S g) (hT : 0 < T) (hv : Trace v) :
    WellPosed S T g v := by
  obtain ⟨u,hu,hr,hc⟩ := hg.mild hT hv
  obtain ⟨L,hF⟩ := hg.extension
  have hp : Parabolic S T g v u := ⟨hg,hT,hv,hu,hr,hc⟩
  refine ⟨u,hp.solves,?_⟩
  intro w hw
  have hw' : Mild S T (extendedReaction g) v w := hw.elim id fun h => h.1.extended h.2
  intro t ht
  rcases ht.1.eq_or_lt with h|h
  · subst t; rw [hw'.1,hu.1]
  exact hw'.unique (hu.extended hr) hF hT (EventuallyEq.rfl) ⟨h,ht.2⟩

end FrontSelection
