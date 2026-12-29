module

public import Solutions.Support.ExampleJets
public import Solutions.Support.Ramp

/-! # Construction and uniqueness of the three smooth noncubic media -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

namespace Three

variable {κ s : ℝ} {B B' : Scalar} (hκ : κ ∈ indices)
include hκ

lemma coefficient : ∃ B, ExampleCoefficient κ B := by
  have h (s : ℝ) (hs : s ∈ unitI) := (Shooting.rapid (perturbation hκ hs)).exists
  choose! p hp using h
  exact ⟨fun s => (p s).1,fun s hs => ⟨(p s).2,hp s hs⟩⟩

lemma unique (hB : ExampleCoefficient κ B) (hB' : ExampleCoefficient κ B') :
    EqOn B' B unitI := by
  intro s hs
  obtain ⟨P,hp⟩ := hB s hs
  obtain ⟨Q,hq⟩ := hB' s hs
  exact congrArg Prod.fst ((Shooting.rapid (perturbation hκ hs)).unique hq hp)

lemma smooth (hB : ExampleCoefficient κ B) : ContDiffOn ℝ ∞ B unitI := by
  obtain ⟨J,hj,hr⟩ := h_jets
  let p := fun t => (exampleGrowth t,exampleExponent κ t,J t)
  intro s hs
  have hc : ContDiffAt ℝ ∞ p s :=
    (contDiffAt_const.add contDiffAt_id).prodMk ((exponent_smooth hκ hs).prodMk hj.contDiffAt)
  obtain ⟨V,F,ho,hp,hd,hf⟩ := Shooting.local_output (perturbation hκ hs) (hr s)
  have he (t : ℝ) (ht : t ∈ unitI) (hv : p t ∈ V) : B t = (F (p t)).1 := by
    obtain ⟨P,hP⟩ := hB t ht
    exact congrArg Prod.fst ((Shooting.rapid (perturbation hκ ht)).unique hP
      (hf (p t) hv (exampleH t) (hr t) (perturbation hκ ht)).1)
  have hd' := ((hd.contDiffAt (ho.mem_nhds hp)).comp s hc).fst.contDiffWithinAt (s := unitI)
  apply hd'.congr_of_eventuallyEq _ (he s hs hp)
  filter_upwards [self_mem_nhdsWithin,hc.continuousAt.continuousWithinAt.eventually
    (ho.mem_nhds hp)] with t ht hv
  exact he t ht hv

omit hκ in
@[simp] lemma growth_eq (B : Scalar) : growth (exampleG B) = exampleGrowth := by
  ext s
  simp [growth,exampleG,perturbed,exampleH]

lemma medium (hB : ExampleCoefficient κ B) : Admissible 1 (exampleG B) := by
  obtain ⟨C,hC,he⟩ := jet_bound (smooth hκ hB)
  refine ⟨zero_lt_one,?_,1,right_mem_Ioc.mpr zero_lt_one,C,hC,?_⟩
  · intro s hs
    obtain ⟨P,hP⟩ := hB s hs
    obtain ⟨S,hg,h₀⟩ := hP.frozen (perturbation hκ hs)
    exact hg.2.1 0 h₀
  intro s hs r hr j hj u hu
  rw [Real.rpow_one]
  exact he s hs r hr j hj u hu

lemma branch (hB : ExampleCoefficient κ B) : Branch 1 (exampleG B) (exampleExponent κ) := by
  refine ⟨fun s hs => (exponent_smooth hκ hs).continuousAt.continuousWithinAt,?_⟩
  intro s hs
  obtain ⟨P,hP⟩ := hB s hs
  exact hP.branch_at (perturbation hκ hs) ((medium hκ hB).frozen hs) rfl

lemma crossing : FrozenCrossing 1 exampleGrowth (exampleExponent κ) (2/5) := by
  refine ⟨by norm_num,?_,?_,?_⟩
  · rw [exponent_sq hκ (by norm_num [unitI]),exampleGrowth]
    ring
  · intro s hs
    rw [exampleGrowth,exponent_sq hκ ⟨hs.1,hs.2.le.trans (by norm_num)⟩]
    simp only [indices,mem_insert_iff,mem_singleton_iff] at hκ
    rcases hκ with rfl|rfl|rfl <;> linarith only [hs.2]
  intro s hs
  rw [exampleGrowth,exponent_sq hκ ⟨le_trans (by norm_num) hs.1.le,hs.2⟩]
  simp only [indices,mem_insert_iff,mem_singleton_iff] at hκ
  rcases hκ with rfl|rfl|rfl <;> linarith only [hs.1]

lemma ramp (hB : ExampleCoefficient κ B) :
    Ramp 1 (2/5) (exampleG B) (exampleExponent κ) := by
  refine ⟨medium hκ hB,branch hκ hB,?_,?_⟩
  · rw [growth_eq]
    exact fun _ _ _ _ h => add_lt_add_right h _
  rw [growth_eq]
  exact crossing hκ

end Three

end FrontSelection
