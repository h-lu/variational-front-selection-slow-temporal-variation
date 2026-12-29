module

public import Solutions.Support.SpatialRoot
public import Solutions.Support.SlopeConvergence
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # A smooth subtractive tail for a faster-than-linear least wave -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {S s c b δ v : ℝ} {g : Medium} {W : Scalar}

lemma global_eventually {ι : Type*} {l : Filter ι} {p : ι → ℝ → Prop}
    (hl : ∀ᶠ z in l ×ˢ (atBot : Filter ℝ), p z.1 z.2)
    (hr : ∀ᶠ z in l ×ˢ (atTop : Filter ℝ), p z.1 z.2)
    (hm : ∀ x : ℝ, ∀ᶠ z in l ×ˢ 𝓝 x, p z.1 z.2) :
    ∀ᶠ i in l, ∀ x, p i x := by
  obtain ⟨A,hA,U,hU,hu⟩ := mem_prod_iff.mp hl
  obtain ⟨B,hB,V,hV,hv⟩ := mem_prod_iff.mp hr
  obtain ⟨a,ha⟩ := mem_atBot_sets.mp hU
  obtain ⟨b,hb⟩ := mem_atTop_sets.mp hV
  have hc : ∀ᶠ i in l, ∀ x ∈ Icc a b, p i x :=
    compact_eventually isCompact_Icc (fun x _ => (hm x).filter_mono
      (prod_mono (le_refl _) nhdsWithin_le_nhds))
  filter_upwards [hA,hB,hc] with i hi hi' hc' x
  rcases le_total x a with h|h
  · exact hu (show (i,x) ∈ A ×ˢ U from ⟨hi,ha _ h⟩)
  rcases le_total x b with h'|h'
  · exact hc' x ⟨h,h'⟩
  exact hv (show (i,x) ∈ B ×ˢ V from ⟨hi',hb _ h'⟩)

def tailWeight (c x : ℝ) := Real.exp ((-c*x/2)*Real.smoothTransition x)

lemma tail_smooth (c : ℝ) : ContDiff ℝ ∞ (tailWeight c) :=
  ((((contDiff_const.mul contDiff_id).div_const _).mul
    Real.smoothTransition.contDiff)).exp

lemma tail_pos (c x : ℝ) : 0 < tailWeight c x := Real.exp_pos _

lemma tail_left (c : ℝ) : ∀ᶠ x in atBot, tailWeight c x = 1 := by
  filter_upwards [eventually_le_atBot (0:ℝ)] with x hx
  simp [tailWeight,Real.smoothTransition.zero_of_nonpos hx]

lemma tail_right (c : ℝ) : ∀ᶠ x in atTop, tailWeight c x = Real.exp (-c*x/2) := by
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  simp [tailWeight,Real.smoothTransition.one_of_one_le hx]

lemma tail_limit (hc : 0 < c) : Tendsto (tailWeight c) atTop (𝓝 0) := by
  refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop (half_pos hc))).congr' ?_
  filter_upwards [tail_right c] with x hx
  simp only [hx,Function.comp_apply,id_eq]
  congr 1
  ring

def tailJet (c v x : ℝ) := deriv (deriv (tailWeight c)) x + v*deriv (tailWeight c) x

lemma tailJet_cont (c v : ℝ) : Continuous (tailJet c v) := by
  have h : ContDiff ℝ (1+1) (tailWeight c) := (tail_smooth c).of_le (by norm_num)
  exact (h.deriv'.continuous_deriv le_rfl).add
    (continuous_const.mul (h.continuous_deriv (by norm_num)))

lemma tailJet_left (c v : ℝ) : ∀ᶠ x in atBot, tailJet c v x = 0 := by
  filter_upwards [eventually_lt_atBot (0:ℝ)] with x hx
  have he : tailWeight c =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [gt_mem_nhds hx] with y hy
    simp [tailWeight,Real.smoothTransition.zero_of_nonpos (le_of_lt hy)]
  simp [tailJet,he.deriv.deriv_eq,he.deriv_eq]

lemma tailJet_right (c v : ℝ) :
    ∀ᶠ x in atTop, tailJet c v x = (c^2/4-v*c/2)*tailWeight c x := by
  let f := fun x => Real.exp (-c*x/2)
  have hd : deriv f = fun x => f x*(-c/2) := by
    funext x
    simpa only [mul_one] using! ((((hasDerivAt_id' x).const_mul (-c)).div_const 2).exp).deriv
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  have he : tailWeight c =ᶠ[𝓝 x] f := by
    filter_upwards [lt_mem_nhds hx] with y hy
    simp [tailWeight,f,Real.smoothTransition.one_of_one_le (le_of_lt hy)]
  rw [tailJet,he.deriv.deriv_eq,he.deriv_eq,he.eq_of_nhds,hd,deriv_mul_const_field,hd]
  ring

lemma Wave.tail_cut (hw : Wave g s c W) (ht : RightExponent W b)
    (hb : c/2 < b) (hδ : 0 < δ) :
    ∀ᶠ x in atTop, W x < δ*tailWeight c x := by
  obtain ⟨k,hk,hk'⟩ := exists_between hb
  obtain ⟨a,ha⟩ := (ht.eventually_const_lt hk').exists_forall_of_atTop
  let F := fun x => Real.exp (k*x)*W x
  have hd (x : ℝ) := (((hasDerivAt_id' x).const_mul k).exp).mul
    (hw.2.diff x).hasDerivAt
  have hc : Differentiable ℝ F := fun x => (hd x).differentiableAt
  have hm : AntitoneOn F (Ici a) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) hc.continuous.continuousOn hc.differentiableOn
    intro x hx
    have he := (lt_div_iff₀ (hw.range x).1).mp (ha x (interior_subset hx))
    erw [(hd x).deriv]
    linarith only [mul_lt_mul_of_pos_left he (Real.exp_pos (k*x))]
  have hlim := Real.tendsto_exp_atTop.comp
    (tendsto_id.const_mul_atTop (sub_pos.mpr hk))
  filter_upwards [hlim.eventually (eventually_gt_atTop (F a/δ)),tail_right c,eventually_ge_atTop a]
    with x hx hx' hax
  have he := (hm self_mem_Ici (mem_Ici.mpr hax) hax).trans_lt ((div_lt_iff₀' hδ).mp hx)
  apply lt_of_mul_lt_mul_left _ (Real.exp_pos (k*x)).le
  rw [hx',mul_left_comm,← Real.exp_add,show k*x+-c*x/2 = (k-c/2)*x by ring]
  exact he

end FrontSelection
