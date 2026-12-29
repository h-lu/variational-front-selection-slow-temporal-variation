module

public import Solutions.Support.Admissible
public import Solutions.Support.StripData

/-! # Reaction jets on the amplitude interval -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

def reactionD (g : Medium) (s u : ℝ) :=
  (1-2*u)*g s u + u*(1-u)*derivWithin (g s) unitI u

def reactionDD (g : Medium) (s u : ℝ) :=
  -2*g s u + 2*(1-2*u)*derivWithin (g s) unitI u +
    u*(1-u)*jet 2 (g s) u

variable {S s T u : ℝ} {g : Medium}

@[simp] lemma reaction_zero (g : Medium) (s : ℝ) : reaction g s 0 = 0 := by simp [reaction]
@[simp] lemma reaction_one (g : Medium) (s : ℝ) : reaction g s 1 = 0 := by simp [reaction]

namespace Admissible
variable (hg : Admissible S g)
include hg

lemma amp_deriv (hs : s ∈ Icc 0 S) (hu : u ∈ unitI) :
    HasDerivWithinAt (g s) (derivWithin (g s) unitI u) unitI u :=
  ((hg.2.1 _ hs).1.differentiableOn (by norm_num) u hu).hasDerivWithinAt

lemma amp_second (hs : s ∈ Icc 0 S) (hu : u ∈ unitI) :
    HasDerivWithinAt (derivWithin (g s) unitI) (jet 2 (g s) u) unitI u := by
  rw [jet,iteratedDerivWithin_succ,iteratedDerivWithin_one]
  exact (((hg.2.1 _ hs).1.derivWithin (m := 1) (uniqueDiffOn_Icc zero_lt_one)
    (by norm_num)).differentiableOn one_ne_zero u hu).hasDerivWithinAt

lemma react_deriv (hs : s ∈ Icc 0 S) (hu : u ∈ unitI) :
    HasDerivWithinAt (reaction g s) (reactionD g s u) unitI u := by
  have hi := hasDerivAt_id' u
  convert! (hi.mul (hi.const_sub 1)).hasDerivWithinAt.mul (hg.amp_deriv hs hu) using 1
  simp only [reactionD,Pi.mul_apply]
  ring

lemma react_second (hs : s ∈ Icc 0 S) (hu : u ∈ unitI) :
    HasDerivWithinAt (reactionD g s) (reactionDD g s u) unitI u := by
  have hi := hasDerivAt_id' u
  convert! (((hi.const_mul 2).const_sub 1).hasDerivWithinAt.mul (hg.amp_deriv hs hu)).add
    ((hi.mul (hi.const_sub 1)).hasDerivWithinAt.mul (hg.amp_second hs hu)) using 1
  simp only [reactionDD,Pi.mul_apply]
  ring

lemma react_cont : ContinuousOn (Function.uncurry (reaction g)) (Icc 0 S ×ˢ unitI) :=
  (continuous_snd.continuousOn.mul (continuousOn_const.sub continuous_snd.continuousOn)).mul
    hg.continuous

lemma reactD_cont : ContinuousOn (Function.uncurry (reactionD g)) (Icc 0 S ×ˢ unitI) :=
  ((continuousOn_const.sub (continuousOn_const.mul continuous_snd.continuousOn)).mul
    hg.continuous).add
    ((continuous_snd.continuousOn.mul (continuousOn_const.sub continuous_snd.continuousOn)).mul
      hg.deriv_continuous)

lemma reactDD_cont : ContinuousOn (Function.uncurry (reactionDD g)) (Icc 0 S ×ˢ unitI) :=
  ((continuousOn_const.mul hg.continuous).add
    ((continuousOn_const.mul (continuousOn_const.sub
      (continuousOn_const.mul continuous_snd.continuousOn))).mul hg.deriv_continuous)).add
    ((continuous_snd.continuousOn.mul (continuousOn_const.sub continuous_snd.continuousOn)).mul
      (hg.jet_continuous le_rfl))

lemma react_nonneg (hs : s ∈ Icc 0 S) (hu : u ∈ unitI) : 0 ≤ reaction g s u :=
  mul_nonneg (mul_nonneg hu.1 (sub_nonneg.mpr hu.2)) (hg.nonneg hs hu)

lemma lipschitz_reaction : ∃ L > (0:ℝ), ∀ s ∈ Icc 0 S, ∀ y ∈ unitI, ∀ z ∈ unitI,
    |reaction g s y - reaction g s z| ≤ L * |y-z| := by
  obtain ⟨L,hL⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hg.reactD_cont
  refine ⟨|L|+1,by positivity,fun s hs y hy z hz => ?_⟩
  have h := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := reaction g s) (f' := reactionD g s) (fun _ => hg.react_deriv hs) (C := |L|+1) (fun z hz => (hL (s,z) ⟨hs,hz⟩).trans
      ((le_abs_self _).trans (le_add_of_nonneg_right one_pos.le))) hz hy
  simpa only [Real.norm_eq_abs] using h

end Admissible

def clip (z : ℝ) := max 0 (min 1 z)

lemma clip_mem (z : ℝ) : clip z ∈ unitI :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

lemma clip_eq {z : ℝ} (hz : z ∈ unitI) : clip z = z := by
  rw [clip,min_eq_right hz.2,max_eq_right hz.1]

lemma clip_dist (y z : ℝ) : |clip y - clip z| ≤ |y-z| := by
  rw [clip,clip,max_comm 0,max_comm 0]
  apply (abs_max_sub_max_le_abs _ _ _).trans
  rcases le_total y 1 with hy|hy <;> rcases le_total z 1 with hz|hz
  · rw [min_eq_right hy,min_eq_right hz]
  · rw [min_eq_right hy,min_eq_left hz,abs_of_nonpos (sub_nonpos.mpr hy),
      abs_of_nonpos (sub_nonpos.mpr (hy.trans hz))]
    linarith
  · rw [min_eq_left hy,min_eq_right hz,abs_of_nonneg (sub_nonneg.mpr hz),
      abs_of_nonneg (sub_nonneg.mpr (hz.trans hy))]
    linarith
  · simp [min_eq_left hy,min_eq_left hz]

lemma extended_eq (g : Medium) (s : ℝ) (hu : u ∈ unitI) :
    extendedReaction g s u = reaction g s u := congrArg (reaction g s) (clip_eq hu)

end FrontSelection
