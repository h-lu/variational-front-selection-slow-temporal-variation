module

public import Solutions.Support.ShootingBounds
public import Mathlib.Topology.MetricSpace.Contracting

/-! # The contraction on the closed ball of bounded continuous corrections -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

namespace Shooting

abbrev Space := ℝ × (ℝ →ᵇ ℝ)
def raw (x : Space) : ℝ × Scalar := (x.1,x.2)

lemma raw_injective : Function.Injective raw := by
  intro x y he
  exact Prod.ext (congrArg (fun x : ℝ × Scalar => x.1) he)
    (BoundedContinuousFunction.ext fun t => congrFun (congrArg Prod.snd he) t)

lemma norm_iff {x : Space} {d : ℝ} (hd : 0 ≤ d) :
    ‖x‖ ≤ d ↔ raw x ∈ correctionBall d := by
  rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,BoundedContinuousFunction.norm_le hd]
  simp only [correctionBall,mem_ofPred,raw,x.2.continuous,true_and,Real.norm_eq_abs]

lemma dist_iff {x y : Space} {d : ℝ} (hd : 0 ≤ d) :
    dist x y ≤ d ↔ ApartAtMost (raw x) (raw y) d := by
  rw [Prod.dist_eq,max_le_iff,BoundedContinuousFunction.dist_le hd]
  simp only [Real.dist_eq,ApartAtMost,raw]

def bundle {p : ℝ × Scalar} {d : ℝ} (hp : p ∈ correctionBall d) : Space :=
  (p.1,BoundedContinuousFunction.ofNormedAddCommGroup p.2 hp.2.1 d
    (fun t => by rw [Real.norm_eq_abs]; exact hp.2.2 t))

@[simp] lemma raw_bundle {p : ℝ × Scalar} {d : ℝ} (hp : p ∈ correctionBall d) :
    raw (bundle hp) = p := rfl

def disk : Set Space := Metric.closedBall 0 (3/100)

lemma disk_iff {x : Space} : x ∈ disk ↔ raw x ∈ correctionBall (3/100) := by
  rw [disk,Metric.mem_closedBall,dist_zero_right,norm_iff (by norm_num)]

instance disk_complete : CompleteSpace (↥disk) := Metric.isClosed_closedBall.completeSpace_coe
instance disk_inhabited : Nonempty (↥disk) :=
  ⟨⟨0,Metric.mem_closedBall_self (by norm_num : (0:ℝ) ≤ 3/100)⟩⟩

variable {a b : ℝ} {h : Scalar} (H : Perturbation a b h)

def transform (x : ↥disk) : ↥disk :=
  let h' := self H (disk_iff.mp x.property)
  ⟨bundle h',disk_iff.mpr h'⟩

@[simp] lemma transform_eq (x : ↥disk) :
    raw (transform H x).val = shootingMap a b h (raw x.val) := rfl

include H

lemma transform_contracts : ContractingWith (369/500) (transform H) := by
  refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  simp only [NNReal.coe_div,NNReal.coe_ofNat,Subtype.dist_eq]
  exact (dist_iff (by positivity)).mpr (contracts H (disk_iff.mp x.property)
    (disk_iff.mp y.property) dist_nonneg ((dist_iff dist_nonneg).mp le_rfl))

lemma fixedPoint : ∃! p, p ∈ correctionBall (3/100) ∧ shootingMap a b h p = p := by
  let x := ContractingWith.fixedPoint (transform H) (transform_contracts H)
  have hx : transform H x = x := (transform_contracts H).fixedPoint_isFixedPt
  refine ⟨raw x.val,⟨disk_iff.mp x.property,by rw [← transform_eq H x,hx]⟩,?_⟩
  rintro p ⟨hp,he⟩
  let y : ↥disk := ⟨bundle hp,disk_iff.mpr hp⟩
  have hy : transform H y = y := Subtype.ext (raw_injective he)
  exact congrArg (fun z : ↥disk => raw z.val) ((transform_contracts H).fixedPoint_unique' hy hx)

end Shooting

end FrontSelection
