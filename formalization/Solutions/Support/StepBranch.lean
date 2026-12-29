module

public import Solutions.Support.TimeSlide
public import Solutions.Support.BranchEquations

/-! # Actual rightmost levels of the step solution -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {S T s H t r x y θ : ℝ} {g : Medium} {u : Field}

lemma le_rightmost (h : θ ≤ u t x) : (x : EReal) ≤ rightmost u θ t :=
  le_sSup ⟨x,h,rfl⟩

lemma rightmost_le (h : ∀ z, θ ≤ u t z → z ≤ x) : rightmost u θ t ≤ (x : EReal) := by
  apply sSup_le
  rintro _ ⟨z,hz,rfl⟩
  exact EReal.coe_le_coe_iff.mpr (h _ hz)

lemma level_eq (h : u t x = θ) (hb : ∀ z, θ ≤ u t z → z ≤ x) :
    level u θ t = x ∧ Crosses u θ t := by
  have he := le_antisymm (rightmost_le hb) (le_rightmost h.ge)
  have hl : level u θ t = x := by rw [level,he,EReal.toReal_coe]
  refine ⟨hl,?_⟩
  rw [Crosses,hl]
  exact ⟨he,h⟩

namespace Parabolic
variable (p : Parabolic S T g step u)
include p

lemma step_inverse (ht : t ∈ Ioc 0 (S*T)) (y : ℝ) : InvertibleAt u t y := by
  obtain ⟨x,hx,_⟩ := p.step_height ht y
  exact ⟨(level_eq hx (fun _ hz => (p.step_strict ht).le_iff_ge.mp (hx.trans_le hz))).2,
    p.step_neg ht _⟩

lemma step_level (ht : t ∈ Ioc 0 (S*T)) (y : ℝ) : u t (rightInverse u t y) = logistic y :=
  (p.step_inverse ht y).1.2

lemma step_tendsto {ι : Type*} {l : Filter ι} {r z : ι → ℝ} (ht : t ∈ Ioc 0 (S*T))
    (hf : Tendsto r l (𝓝 t)) (hz : Tendsto z l (𝓝 y))
    (hm : ∀ᶠ i in l, r i ∈ Ioc 0 (S*T)) :
    Tendsto (fun i => rightInverse u (r i) (z i)) l (𝓝 (rightInverse u t y)) := by
  have hg : Tendsto (fun i => logistic (z i)) l (𝓝 (logistic y)) :=
    logistic_continuous.continuousAt.tendsto.comp hz
  have hh (x : ℝ) := p.joint.tendsto ht hf (tendsto_const_nhds (x := x)) hm
  rw [tendsto_order]
  constructor
  · intro x hx
    have he := (p.step_level ht y).symm.trans_lt (p.step_strict ht hx)
    filter_upwards [hm,hg.eventually_lt (hh x) he] with i hi hi'
    exact (p.step_strict hi).lt_iff_gt.mp ((p.step_level hi (z i)).trans_lt hi')
  intro x hx
  have he := (p.step_strict ht hx).trans_eq (p.step_level ht y)
  filter_upwards [hm,(hh x).eventually_lt hg he] with i hi hi'
  exact (p.step_strict hi).lt_iff_gt.mp (hi'.trans_eq (p.step_level hi (z i)).symm)

lemma step_cont : JointOn 0 (S*T) (rightInverse u) := by
  intro z hz
  exact p.step_tendsto hz.1 (r := Prod.fst) (z := Prod.snd) continuous_fst.continuousWithinAt
    continuous_snd.continuousWithinAt (eventually_mem_nhdsWithin.mono fun _ h => h.1)

lemma step_branch : OpenBranch S T g step u (rightInverse u) (Ioo 0 (S*T) ×ˢ univ) :=
  ⟨p,isOpen_Ioo.prod isOpen_univ,Subset.rfl,ContinuousOn.mono p.step_cont
    (prod_mono Ioo_subset_Ioc_self Subset.rfl),fun _ hz =>
    ⟨p.step_level (Ioo_subset_Ioc_self hz.1) _,p.step_neg (Ioo_subset_Ioc_self hz.1) _⟩⟩

end Parabolic

namespace Autonomous

variable (p : Parabolic H 1 (freeze g s) step u)
include p

lemma restrict_time (ht : t ∈ Ioc 0 (H*1)) :
    Parabolic t 1 (freeze g s) step u := by
  have h := p.slide (a := 0) le_rfl (show t+0 ≤ H*1 by simpa using ht.2)
    (show Admissible t (freeze g s) from ⟨ht.1,fun _ _ =>
      p.adm.2.1 0 (left_mem_Icc.mpr p.adm.1.le),1,right_mem_Ioc.mpr zero_lt_one,1,zero_lt_one,
      fun _ _ _ _ _ _ _ _ => by simp [freeze,abs_nonneg]⟩) (fun _ => rfl)
  rwa [p.mild.1,show timeSlide 0 u = u by ext; simp [timeSlide]] at h

lemma slope_anti (y : ℝ) : AntitoneOn (fun r => rightSlope u r y) (Ioc 0 (H*1)) := by
  intro t ht r hr htr
  have hp := restrict_time p ht
  have hq := p.slide (sub_nonneg.mpr htr) (show t+(r-t) ≤ H*1 by simpa using hr.2)
    hp.adm (fun _ => rfl)
  have h₀ : t ∈ Ioc 0 (t*1) := by simpa using ht.1
  have he : timeSlide (r-t) u t (rightInverse u r y) = u t (rightInverse u t y) := by
    rw [timeSlide,add_sub_cancel,p.step_level hr,p.step_level ht]
  have hd := hp.step_steepest hq h₀ he
  rw [dx,timeSlide,add_sub_cancel] at hd
  exact div_le_div_of_nonneg_right hd (jac_pos y).le

lemma speed_mono (ht : t ∈ Ioo 0 (H*1)) :
    Monotone (heightSpeed (freeze g s) 1 (rightSlope u) t) := by
  have D (y : ℝ) : (t,y) ∈ Ioo 0 (H*1) ×ˢ (univ : Set ℝ) := ⟨ht,mem_univ _⟩
  have hd (y : ℝ) := derivative_speed p.adm p.scale (Ioo_subset_Ioc_self ht)
    (p.step_branch.smooth (D y)) (p.step_branch.pos (D y))
  apply monotone_of_deriv_nonneg (fun y => (hd y).differentiableAt)
  intro y
  have he := (slope_anti p y).derivWithin_nonpos (x := t)
  rw [derivWithin_of_mem_nhds (Ioc_mem_nhds ht.1 ht.2),rightSlope,
    (p.step_branch.slope_time (D y)).deriv] at he
  exact (div_nonneg (neg_nonneg.mpr he) (sq_nonneg _)).trans_eq (hd y).deriv.symm

end Autonomous

end FrontSelection
