module

public import Solutions.Support.DeterminantOrder
public import Solutions.Support.HeatTrace
public import Solutions.Support.StepSlope

/-! # Single-crossing comparison and steepness of the step solution -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {S T t x y : ℝ} {v V : Scalar} {g : Medium} {u w : Field}

def SingleCross (v V : Scalar) :=
  ∀ x y, x ≤ y → v x < V x → v y ≤ V y

lemma SingleCross.det (h : SingleCross v V) (x y : ℝ) (hxy : x ≤ y) :
    0 ≤ detPair (fun x => v x-V x) (fun x => |v x-V x|) x y := by
  simp only [detPair]
  rcases le_or_gt (V x) (v x) with hx|hx
  · rw [abs_of_nonneg (sub_nonneg.mpr hx)]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (le_abs_self _) (sub_nonneg.mpr hx))
  rw [abs_of_nonpos (sub_nonpos.mpr hx.le),abs_of_nonpos (sub_nonpos.mpr (h x y hxy hx))]
  exact le_of_eq (by ring)

lemma Trace.step_change (hv : Trace v) : SingleCross step v := by
  intro x y hxy hx
  have h : ¬ x ≤ 0 := fun h => by
    rw [step,ite_eq_left h] at hx
    exact hx.not_ge (hv.2 x).2
  rw [step,ite_eq_right (show ¬ y ≤ 0 from fun hy => h (hxy.trans hy))]
  exact (hv.2 y).1

lemma heat_dist_pos (hv : Trace v) (hV : Trace V) (he : ¬ v =ᵐ[volume] V)
    (ht : 0 < t) (x : ℝ) : 0 < heat t (fun y => |v y-V y|) x := by
  have hi : BoundedData 1 (fun y => |v y-V y|) :=
    ⟨(hv.1.sub hV.1).norm,fun y => by rw [abs_abs]; exact unit_dist (hv.2 y) (hV.2 y)⟩
  have hn : 0 ≤ heatTerm t (fun y => |v y-V y|) x :=
    fun _ => mul_nonneg (kernel_nonneg _ _) (abs_nonneg _)
  refine lt_of_le_of_ne (integral_nonneg hn) (fun h => he ?_)
  have hh := (integral_eq_zero_iff_of_nonneg hn (hi.heat_int ht x)).mp h.symm
  filter_upwards [hh] with y hy
  exact sub_eq_zero.mp (abs_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left (kernel_pos ht _).ne'))

namespace Parabolic

variable (p : Parabolic S T g v u) (q : Parabolic S T g V w)
include p q

lemma crossing (h : SingleCross v V) (ht : t ∈ Ioc 0 (S*T))
    (hxy : x ≤ y) (hx : u t x ≤ w t x) : u t y ≤ w t y := by
  by_cases he : v =ᵐ[volume] V
  · obtain ⟨L,hF⟩ := p.adm.extension
    rw [(p.mild.extended p.range).unique (q.mild.extended q.range) hF p.scale he ht]
  obtain ⟨L,hL,hL'⟩ := field_bound p.adm.reactD_cont
  let k := diffPotential g T L u w
  let Z := weighted L (fun r x => u r x - w r x)
  let f := fun x => v x-V x
  let a := fun x => |f x|
  obtain ⟨hk,hk'⟩ := diffPotential_data p q hL'
  have h₀ : BoundedData 1 a :=
    ⟨(p.initial.1.sub q.initial.1).norm,fun y => by
      simp only [a,f,abs_abs]; exact unit_dist (p.initial.2 y) (q.initial.2 y)⟩
  obtain ⟨H,N,hN,hH⟩ := Picard.linear_solution h₀ (by positivity : 0 < 2*L) hk
  obtain ⟨A,hA⟩ := p.mild.strip p.joint
  obtain ⟨B,hB⟩ := q.mild.strip q.joint
  have pair : LinearPair (S*T) (2*L) k f a Z H :=
    ⟨by positivity,hk,hk',⟨_,p.initial.bdd.sub q.initial.bdd⟩,⟨_,h₀⟩,
      ⟨_,(hA.sub hB).weighted hL⟩,⟨_,hN⟩,p.linear_difference q L,hH,h.det⟩
  have hpos (z : ℝ) : 0 < H t z :=
    (heat_dist_pos p.initial q.initial he ht.1 z).trans_le
      (linear_positive (fun _ => abs_nonneg _) (by positivity : 0 < 2*L) hk hk' hN hH ht z)
  have hd := sub_nonneg.mp (pair.order _ ht _ _ hxy)
  have hz : Z t x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr hx)
  have hz' : Z t y ≤ 0 := nonpos_of_mul_nonpos_right
    (hd.trans (mul_nonpos_of_nonpos_of_nonneg hz (hpos _).le)) (hpos _)
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hz' (Real.exp_pos _))

lemma steeper (h : SingleCross v V) (ht : t ∈ Ioc 0 (S*T))
    (hx : u t x = w t x) : -dx w t x ≤ -dx u t x := by
  have hd := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl x)).mp
    (((p.path.diff ht x).hasDerivAt.sub (q.path.diff ht x).hasDerivAt).hasDerivWithinAt
      (s := Ioi x))
  apply neg_le_neg
  apply sub_nonpos.mp
  refine le_of_tendsto hd ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [slope_def_field,Pi.sub_apply,Pi.sub_apply,hx,sub_self,sub_zero]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
    (p.crossing q h ht (le_of_lt hy) hx.le)) (sub_nonneg.mpr (le_of_lt hy))

omit p q in
lemma step_steepest (p : Parabolic S T g step u) (q : Parabolic S T g V w)
    (ht : t ∈ Ioc 0 (S*T)) (hx : w t y = u t x) : -dx w t y ≤ -dx u t x := by
  have he : translated (y-x) w t x = u t x := by rw [translated,add_sub_cancel,hx]
  have h := p.steeper (q.translate (y-x)) (q.initial.translate _).step_change ht he.symm
  have hd : dx (translated (y-x) w) t x = dx w t y := by
    have h₁ := ((q.path.diff ht (x+(y-x))).hasDerivAt.comp_add_const x (y-x)).deriv
    rw [add_sub_cancel] at h₁
    exact h₁
  rwa [hd] at h

end Parabolic

end FrontSelection
