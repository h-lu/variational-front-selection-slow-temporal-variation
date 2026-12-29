module

public import Solutions.Support.HalfOperator
public import Mathlib.Topology.MetricSpace.Contracting

/-! # Fixed points of the reflected mild equation -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

namespace HalfPicard

def domain (a b : ℝ) : Set (ℝ × ℝ) := Ioc a b ×ˢ univ

abbrev Space (a b : ℝ) := BoundedContinuousFunction (domain a b) ℝ

variable {a b P t M : ℝ} {v : Scalar} {u : Field}

def lift (P : ℝ) (v : Scalar) (f : Space a b) : Field :=
  fun t x => if ht : t ∈ Ioc a b then
    Real.exp (P*(t-a)) * f ⟨(t,x),ht,mem_univ _⟩ else oddPart v x

lemma lift_eq (P : ℝ) (v : Scalar) (f : Space a b) (ht : t ∈ Ioc a b) (x : ℝ) :
    lift P v f t x = Real.exp (P*(t-a)) * f ⟨(t,x),ht,mem_univ _⟩ := dite_eq_left ht

lemma lift_bdd (hp : 0 < P) (v : Scalar) (f : Space a b) :
    StripData a b (Real.exp (P*(b-a))*‖f‖) (lift P v f) := by
  refine ⟨?_,fun t ht x => ?_⟩
  · apply continuousOn_iff_continuous_domRestrict.mpr
    change Continuous (fun p : domain a b => lift P v f p.val.1 p.val.2)
    have he : (fun p : domain a b => lift P v f p.val.1 p.val.2) =
        fun p => Real.exp (P*(p.val.1-a))*f p := funext fun p => lift_eq _ _ _ p.property.1 _
    rw [he]
    exact (continuous_const.mul
      ((continuous_fst.comp continuous_subtype_val).sub continuous_const)).rexp.mul f.continuous
  rw [lift_eq _ _ _ ht,abs_mul,abs_of_pos (Real.exp_pos _),← Real.norm_eq_abs]
  exact mul_le_mul (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 _) hp.le))
    (f.norm_coe_le_norm _) (norm_nonneg _) (Real.exp_pos _).le

lemma lift_dist (P : ℝ) (v : Scalar) (f g : Space a b) (ht : t ∈ Ioc a b) (x : ℝ) :
    |lift P v f t x - lift P v g t x| ≤ Dist.dist f g * Real.exp (P*(t-a)) := by
  rw [lift_eq _ _ _ ht,lift_eq _ _ _ ht,← mul_sub,abs_mul,abs_of_pos (Real.exp_pos _),
    ← Real.dist_eq,mul_comm]
  exact mul_le_mul_of_nonneg_right (BoundedContinuousFunction.dist_coe_le_dist _)
    (Real.exp_pos _).le

def lower (hp : 0 < P) (hu : StripData a b M u) : Space a b :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun p => u p.val.1 p.val.2 / Real.exp (P*(p.val.1-a)))
    ((continuousOn_iff_continuous_domRestrict.mp hu.cont).div
      (continuous_const.mul ((continuous_fst.comp continuous_subtype_val).sub continuous_const)).rexp
      (fun _ => (Real.exp_pos _).ne')) M (fun p => by
        rw [Real.norm_eq_abs,abs_div,abs_of_pos (Real.exp_pos _)]
        exact (div_le_self (abs_nonneg _) (Real.one_le_exp_iff.mpr
          (mul_nonneg hp.le (sub_nonneg.mpr p.property.1.1.le)))).trans (hu.bound _ p.property.1 _))

lemma lower_eq (hp : 0 < P) (hu : StripData a b M u) (p : domain a b) :
    lower hp hu p = u p.val.1 p.val.2 / Real.exp (P*(p.val.1-a)) := rfl

end HalfPicard

namespace DriftBounds
open HalfPicard

variable {a b L P K N : ℝ} {B Q v : Scalar} {w u z : Field}
    (h : DriftBounds a b L B Q) (hv : HalfData N v) (hw : MeasStrip a b K w)
include h hv hw

lemma contraction (hp : 0 < P) (hd : factor a b L P ≤ 1/2) :
    ContractingWith (1/2) (fun f : Space a b => lower hp (h.step hv hw (lift_bdd hp v f))) := by
  refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun f g => ?_⟩
  simp only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
  apply (BoundedContinuousFunction.dist_le (by positivity)).mpr
  rintro ⟨⟨t,x⟩,ht,hx⟩
  rw [Real.dist_eq,lower_eq,lower_eq,← sub_div,abs_div,abs_of_pos (Real.exp_pos _),
    div_le_iff₀ (Real.exp_pos _)]
  exact h.dist v hw (lift_bdd hp v f) (lift_bdd hp v g) hd dist_nonneg
    (fun _ hr => lift_dist P v f g hr) ht x

lemma exists_reflected : ∃ u, Reflected a b B Q v w u := by
  obtain ⟨P,hp,hd⟩ := h.discount
  let A := fun f : Space a b => lower hp (h.step hv hw (lift_bdd hp v f))
  let f := ContractingWith.fixedPoint A (h.contraction hv hw hp hd)
  have he : A f = f := (h.contraction hv hw hp hd).fixedPoint_isFixedPt
  refine ⟨lift P v f,by funext x; simp [lift],⟨_,lift_bdd hp v f⟩,?_⟩
  intro t ht x
  have hi := congrArg (fun q : Space a b => q ⟨(t,x),ht,mem_univ _⟩) he
  change halfStep a B Q v w (lift P v f) t x / Real.exp (P*(t-a)) = f _ at hi
  rw [lift_eq _ _ _ ht,← hi,mul_div_cancel₀ _ (Real.exp_pos _).ne']

omit hv in
lemma unique (hu : Reflected a b B Q v w u) (hz : Reflected a b B Q v w z) :
    EqOn u z (Icc a b) := by
  obtain ⟨P,hp,hd⟩ := h.discount
  obtain ⟨M,hm⟩ := hu.strip
  obtain ⟨D,hd'⟩ := hz.strip
  let U := lower hp hm
  let Z := lower hp hd'
  have he : ∀ r ∈ Ioc a b, ∀ y, |u r y - z r y| ≤ Dist.dist U Z * Real.exp (P*(r-a)) := by
    intro r hr y
    have hl : Dist.dist (U ⟨(r,y),hr,mem_univ _⟩) (Z ⟨(r,y),hr,mem_univ _⟩) ≤ Dist.dist U Z :=
      BoundedContinuousFunction.dist_coe_le_dist _
    rw [Real.dist_eq,lower_eq,lower_eq,← sub_div,abs_div,abs_of_pos (Real.exp_pos _),
      div_le_iff₀ (Real.exp_pos _)] at hl
    exact hl
  have hi : Dist.dist U Z ≤ 1/2 * Dist.dist U Z := by
    apply (BoundedContinuousFunction.dist_le (by positivity)).mpr
    rintro ⟨⟨t,x⟩,ht,hx⟩
    rw [Real.dist_eq,lower_eq,lower_eq,← sub_div,abs_div,abs_of_pos (Real.exp_pos _),
      div_le_iff₀ (Real.exp_pos _)]
    change |u t x - z t x| ≤ _
    rw [hu.eq t ht,hz.eq t ht]
    exact h.dist v hw hm hd' hd dist_nonneg he ht x
  intro r hr
  rcases hr.1.eq_or_lt with e|e
  · rw [← e,hu.start,hz.start]
  funext y
  have hj := he r ⟨e,hr.2⟩ y
  rw [show Dist.dist U Z = 0 by linarith [dist_nonneg (x := U) (y := Z)],zero_mul] at hj
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hj)

end DriftBounds

end FrontSelection
