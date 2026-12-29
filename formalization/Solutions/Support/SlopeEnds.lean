module

public import Solutions.Support.EndEstimate
public import Solutions.Support.ReactionJets

/-! # Rates of convergence to the two characteristic roots -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {g : Medium} {S s c r σ t : ℝ} {P : Scalar} {l : Filter ℝ}

lemma Admissible.amp_lip (hg : Admissible S g) : ∃ L > (0:ℝ), ∀ s ∈ Icc 0 S,
    ∀ y ∈ unitI, ∀ z ∈ unitI, |g s y - g s z| ≤ L * |y-z| := by
  obtain ⟨L,hL⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    hg.deriv_continuous
  refine ⟨|L|+1,by positivity,fun s hs y hy z hz => ?_⟩
  have h := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := g s) (f' := derivWithin (g s) unitI) (fun _ => hg.amp_deriv hs) (C := |L|+1)
    (fun z hz => (hL (s,z) ⟨hs,hz⟩).trans ((le_abs_self _).trans
      (le_add_of_nonneg_right one_pos.le))) hz hy
  simpa only [Real.norm_eq_abs] using h

lemma SlopeODE.end_rate (hp : SlopeODE g s c P) (h : Frozen g s)
    (hd : DirectedEnd l σ) (hu : t ∈ unitI) (ht : Tendsto logistic l (𝓝[unitI] t))
    (he : ∀ y, |logistic y - t| ≤ Real.exp (σ*y)) (hr : 0 < r) (hf : Tendsto P l (𝓝 r))
    (heq : (1-2*t)*r^2 - c*r + g s t = 0) (ha : (1-2*t)*r^2 < g s t) :
    ∃ K > (0:ℝ), ∃ ρ > (0:ℝ), ∀ᶠ y in l,
      |P y - r| + |deriv P y| ≤ envelopeExp σ K ρ y := by
  let A := fun y => skew y - g s (logistic y)/(P y*r)
  let B := fun y => skew y*r + g s (logistic y)/r - c
  have hA : Tendsto A l (𝓝 ((1-2*t)-g s t/(r*r))) :=
    (((ht.mono_right nhdsWithin_le_nhds).const_mul 2).const_sub 1).sub
      (((h.cont t hu).tendsto.comp ht).div (hf.mul_const r) (by positivity))
  have ha' : (1-2*t)-g s t/(r*r) < 0 := sub_neg.mpr ((lt_div_iff₀ (by positivity)).mpr
    (by simpa only [sq] using ha))
  obtain ⟨S,hg,hs⟩ := h
  obtain ⟨L,hL,hL'⟩ := hg.amp_lip
  refine hd.linear_estimate hf (A := A) (B := B) ?_ ha' hA
    (show 0 < 2*r+L/r by positivity) (Eventually.of_forall fun y => ?_)
  · intro y
    convert! hp.2 y using 1
    have hy := hp.pos y
    unfold A B
    field_simp
    ring
  have heq' : B y = -2*r*(logistic y-t)+(g s (logistic y)-g s t)/r := by
    unfold B skew
    field_simp
    linarith only [heq]
  rw [heq']
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_neg,abs_of_pos zero_lt_two,abs_of_pos hr,abs_div,abs_of_pos hr,
    add_mul,div_mul_eq_mul_div]
  exact add_le_add (mul_le_mul_of_nonneg_left (he _) (by positivity))
    (div_le_div_of_nonneg_right ((hL' _ hs _ (logistic_unit _) _ hu).trans
      (mul_le_mul_of_nonneg_left (he _) hL.le)) hr.le)

lemma Frozen.faster_ends (h : Frozen g s) (ha : 0 < growth g s) (hc : leastSpeed g s < c) :
    ExponentialEnds (frozenSlope g s c) (leftRoot g s c) (rightRoot g s c) := by
  have hp := h.slope hc.le
  obtain ⟨u,_,hu,hu'⟩ := (hp.ends h).1
  have hue := tendsto_nhds_unique hu (hp.left_limit h)
  subst u
  obtain ⟨v,_,hv,hv'⟩ := (hp.ends h).2
  have hve := tendsto_nhds_unique hv (h.faster_top hc)
  subst v
  have hvp := nuMinus_pos ha (h.least_lower.trans hc.le)
  have hq : nuMinus (growth g) s c ≤ betaStar g s :=
    le_of_tendsto_of_tendsto (h.faster_top hc) h.star_top
      (Eventually.of_forall fun y => (h.decreasing le_rfl hc y).le)
  obtain ⟨A,hA,p,hp',hl⟩ := hp.end_rate h (Or.inl ⟨rfl,rfl⟩)
    (right_mem_Icc.mpr zero_le_one) logistic_bot_within (fun y => by
      rw [abs_of_nonpos (sub_nonpos.mpr (logistic_lt y).le),neg_sub,← logistic_neg,one_mul]
      simpa using logi_bound (-y)) (h.left_pos _) hu
    (by linarith only [hu']) (by
      nlinarith only [h.pos (right_mem_Ioc.mpr zero_lt_one),sq_nonneg (leftRoot g s c)])
  obtain ⟨B,hB,q,hq',hr⟩ := hp.end_rate h (Or.inr ⟨rfl,rfl⟩)
    (left_mem_Icc.mpr zero_le_one) logistic_top_within (fun y => by
      simpa [abs_of_pos (logistic_pos y)] using logi_bound y) hvp hv
    (by simpa [growth] using hv') (by
      simpa [sq,growth] using (mul_le_mul_of_nonneg_right hq hvp.le).trans_lt (h.root_gap ha hc))
  rw [rightRoot,ite_eq_right hc.ne']
  refine ⟨A+B,by positivity,min p q,lt_min hp' hq',?_,?_⟩
  · filter_upwards [hl,eventually_le_atBot (0:ℝ)] with y hy hy'
    have he := hy.trans (envelopeExp_mono hA.le (by simpa using hy') (min_le_left p q))
    simpa [envelopeExp] using he.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hB.le) (Real.exp_pos _).le)
  filter_upwards [hr,eventually_ge_atTop (0:ℝ)] with y hy hy'
  have he := hy.trans (envelopeExp_mono hB.le (by simpa using hy') (min_le_right p q))
  simpa [envelopeExp] using he.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left hA.le) (Real.exp_pos _).le)

end FrontSelection
