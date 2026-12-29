module

public import Solutions.Support.DuhamelComparison
public import Mathlib.Topology.MetricSpace.Contracting

/-! # Weighted sup norm for the mild fixed point -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

namespace Picard

def domain (b : ℝ) : Set (ℝ × ℝ) := Ioc 0 b ×ˢ univ

abbrev Space (b : ℝ) := BoundedContinuousFunction (domain b) ℝ

variable {b t L M N S T : ℝ} {F : Medium} {v : Scalar} {u : Field}

def lift (L : ℝ) (v : Scalar) (f : Space b) : Field :=
  fun t x => if ht : t ∈ Ioc 0 b then
    Real.exp (2*L*t) * f ⟨(t,x),ht,mem_univ _⟩ else v x

lemma lift_eq (L : ℝ) (v : Scalar) (f : Space b) (ht : t ∈ Ioc 0 b) (x : ℝ) :
    lift L v f t x = Real.exp (2*L*t) * f ⟨(t,x),ht,mem_univ _⟩ := dite_eq_left ht

@[simp] lemma lift_zero (L : ℝ) (v : Scalar) (f : Space b) : lift L v f 0 = v := by
  funext x; simp [lift]

lemma lift_cont (L : ℝ) (v : Scalar) (f : Space b) : JointOn 0 b (lift L v f) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  change Continuous (fun p : domain b => lift L v f p.val.1 p.val.2)
  have he : (fun p : domain b => lift L v f p.val.1 p.val.2) =
      fun p => Real.exp (2*L*p.val.1)*f p := funext fun p => lift_eq _ _ _ p.property.1 _
  rw [he]
  exact (continuous_const.mul (continuous_fst.comp continuous_subtype_val)).rexp.mul f.continuous

lemma lift_bdd (hL : 0 < L) (v : Scalar) (f : Space b) :
    StripData 0 b (Real.exp (2*L*b)*‖f‖) (lift L v f) := by
  refine ⟨lift_cont _ _ _,fun t ht x => ?_⟩
  rw [lift_eq _ _ _ ht,abs_mul,abs_of_pos (Real.exp_pos _),← Real.norm_eq_abs]
  exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (by positivity)))
    (f.norm_coe_le_norm _) (norm_nonneg _) (Real.exp_pos _).le

lemma lift_dist (L : ℝ) (v : Scalar) (f g : Space b) (ht : t ∈ Ioc 0 b) (x : ℝ) :
    |lift L v f t x - lift L v g t x| ≤ dist f g * Real.exp (2*L*t) := by
  rw [lift_eq _ _ _ ht,lift_eq _ _ _ ht,← mul_sub,abs_mul,abs_of_pos (Real.exp_pos _),
    ← Real.dist_eq,mul_comm]
  exact mul_le_mul_of_nonneg_right (BoundedContinuousFunction.dist_coe_le_dist _)
    (Real.exp_pos _).le

def lower (hL : 0 < L) (hu : StripData 0 b M u) : Space b :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun p => u p.val.1 p.val.2 / Real.exp (2*L*p.val.1))
    ((continuousOn_iff_continuous_domRestrict.mp hu.cont).div
      (continuous_const.mul (continuous_fst.comp continuous_subtype_val)).rexp
      (fun _ => (Real.exp_pos _).ne')) M (fun p => by
        rw [Real.norm_eq_abs,abs_div,abs_of_pos (Real.exp_pos _)]
        exact (div_le_self (abs_nonneg _) (Real.one_le_exp_iff.mpr
          (mul_nonneg (by positivity) p.property.1.1.le))).trans (hu.bound _ p.property.1 _))

lemma lower_eq (hL : 0 < L) (hu : StripData 0 b M u) (p : domain b) :
    lower hL hu p = u p.val.1 p.val.2 / Real.exp (2*L*p.val.1) := rfl

def step (L T : ℝ) (F : Medium) (v : Scalar) (f : Space (S*T)) : Field :=
  fun t x => heat t v x + potential kernel 0 (forcing F T (lift L v f)) t x

lemma step_data (hv : Trace v) (hF : ReactionLaw S L F) (hT : 0 < T)
    (f : Space (S*T)) : StripData 0 (S*T) (1 + S*T*L) (step L T F v f) := by
  have hi : StripData 0 (S*T) 1 (fun t => heat t v) :=
    ⟨fun _ h => gaussian_bound.fixed hv.bdd h.1.1 continuous_fst.continuousWithinAt
      continuous_snd.continuousWithinAt,fun _ ht => hv.bdd.abs_heat ht.1⟩
  have hw := gaussian_bound.potential_data constant_lag
    (hF.strip hT (lift_cont L v f))
  by_cases hs : 0 < S*T
  · simpa [Real.volume_real_Ioo,max_eq_left hs.le] using! hi.add hw
  constructor
  · exact (hi.add hw).cont
  exact fun _ ht => (hs (ht.1.trans_le ht.2)).elim

lemma contraction (hv : Trace v) (hF : ReactionLaw S L F) (hT : 0 < T) :
    ContractingWith (1/2) (fun f => lower hF.pos (step_data hv hF hT f)) := by
  refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun f g => ?_⟩
  simp only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
  apply (BoundedContinuousFunction.dist_le (by positivity)).mpr
  rintro ⟨⟨t,x⟩,ht,hx⟩
  have ht' : t ∈ Ioc 0 (S*T) := ht
  rw [Real.dist_eq,lower_eq,lower_eq,← sub_div,abs_div,abs_of_pos (Real.exp_pos _),
    div_le_iff₀ (Real.exp_pos _)]
  dsimp only [step]
  rw [add_sub_add_left_eq_sub,one_div,inv_mul_eq_div]
  have hf := hF.strip hT (lift_cont L v f)
  have hg := hF.strip hT (lift_cont L v g)
  refine potential_dist ht'.1 x hF.pos dist_nonneg
    (fun _ hr => hf.data (open_time ht' hr)) (fun _ hr => hg.data (open_time ht' hr))
    (gaussian_bound.time_int constant_lag hf ht' x) (gaussian_bound.time_int constant_lag hg ht' x) ?_
  intro r hr y
  have hr' := open_time ht' hr
  exact (hF.lip _ (div_mem_window hT (Ioc_subset_Icc_self hr')) _ _).trans
    (mul_le_mul_of_nonneg_left (lift_dist L v f g hr' y) hF.pos.le)

lemma exists_mild (hv : Trace v) (hF : ReactionLaw S L F) (hT : 0 < T) :
    ∃ u, Mild S T F v u ∧ JointOn 0 (S*T) u := by
  let P := fun f => lower hF.pos (step_data hv hF hT f)
  let f := ContractingWith.fixedPoint P (contraction hv hF hT)
  have he : P f = f := (contraction hv hF hT).fixedPoint_isFixedPt
  let u := lift L v f
  have hu := lift_bdd hF.pos v f
  have hw := hF.strip hT hu.cont
  refine ⟨u,⟨lift_zero _ _ _,⟨1 + Real.exp (2*L*(S*T))*‖f‖,?_⟩,?_,?_⟩,hu.cont⟩
  · intro t ht x
    rcases ht.1.eq_or_lt with h|h
    · subst t
      rw [show u 0 = v from lift_zero _ _ _]
      exact (hv.bdd.bound _).trans (le_add_of_nonneg_right (by positivity))
    exact (hu.bound _ ⟨h,ht.2⟩ _).trans (le_add_of_nonneg_left zero_le_one)
  · intro t ht
    rcases ht.1.eq_or_lt with h|h
    · subst t
      rw [show u 0 = v from lift_zero _ _ _]
      exact hv.1
    exact (hu.data ⟨h,ht.2⟩).meas
  intro t ht x
  refine ⟨hv.bdd.heat_int ht.1 _,fun r hr =>
    (hw.data (open_time ht hr)).heat_int (sub_pos.mpr hr.2) x,
    gaussian_bound.time_int constant_lag hw ht x,?_⟩
  change lift L v f t x = step L T F v f t x
  have hi := congrArg (fun q : Space (S*T) => q ⟨(t,x),ht,mem_univ _⟩) he
  change step L T F v f t x / Real.exp (2*L*t) = f _ at hi
  rw [lift_eq _ _ _ ht,← hi,mul_div_cancel₀ _ (Real.exp_pos _).ne']

end Picard

end FrontSelection
