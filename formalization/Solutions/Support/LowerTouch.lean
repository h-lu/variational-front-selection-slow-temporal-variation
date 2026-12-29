module

public import Solutions.Support.MaximumPrinciple
public import Mathlib.Analysis.Calculus.Monotone

/-! # Time comparison using differentiable lower supports -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

/-- A differentiable function at t touching M from below near t. -/
def LowerTouch (M : Scalar) (t d : ℝ) : Prop :=
  ∃ f : Scalar, HasDerivAt f d t ∧ f t = M t ∧ ∀ᶠ s in 𝓝 t, f s ≤ M s

variable {a b t d C κ : ℝ} {M : Scalar}

lemma LowerTouch.deriv (h : LowerTouch M t d) (hm : DifferentiableAt ℝ M t) :
    HasDerivAt M d t := by
  obtain ⟨f,hf,he,hl⟩ := h
  have hmax : IsLocalMax (fun s => f s-M s) t := by
    filter_upwards [hl] with s hs
    rw [he,sub_self]
    exact sub_nonpos.mpr hs
  have h₁ := hmax.hasDerivAt_eq_zero (hf.fun_sub hm.hasDerivAt)
  rw [sub_eq_zero.mp h₁]
  exact hm.hasDerivAt

lemma LowerTouch.antitone (hc : ContinuousOn M (Icc a b))
    (h : ∀ t ∈ Ioo a b, ∃ d ≤ (0:ℝ), LowerTouch M t d) : AntitoneOn M (Icc a b) := by
  intro u hu v hv huv
  rcases huv.eq_or_lt with e|e
  · rw [e]
  let f (ε t : ℝ) := M t - ε*t
  have h₀ (ε : ℝ) (he : 0 < ε) (z : ℝ) (hz : z ∈ Ioo u v) : f ε z ≤ f ε u := by
    have hi := Icc_subset_Icc hu.1 (hz.2.le.trans hv.2)
    have hf : ContinuousOn (f ε) (Icc u z) :=
      (hc.mono hi).sub (continuousOn_const.mul continuousOn_id)
    obtain ⟨s,hs,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hz.1.le) hf
    rcases hs.1.eq_or_lt with hs'|hs'
    · exact (hm (right_mem_Icc.mpr hz.1.le)).trans_eq (congrArg _ hs'.symm)
    obtain ⟨d,hd,g,hg,hg',hl⟩ := h s ⟨hu.1.trans_lt hs',hs.2.trans_lt (hz.2.trans_le hv.2)⟩
    have hmax : ∀ᶠ w in 𝓝[<] s, g w-ε*w ≤ g s-ε*s := by
      filter_upwards [hl.filter_mono nhdsWithin_le_nhds,Ico_mem_nhdsLT hs'] with w hw hw'
      rw [hg']
      exact (sub_le_sub hw (le_refl (ε*w))).trans (hm ⟨hw'.1,hw'.2.le.trans hs.2⟩)
    have h₁ := ((hg.fun_sub ((hasDerivAt_id' s).const_mul ε)).hasDerivWithinAt (s := Iio s))
    have h₂ := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl s)).mp h₁
    have h₃ : 0 ≤ d-ε*1 := by
      apply ge_of_tendsto h₂
      filter_upwards [hmax,eventually_mem_nhdsWithin] with w hw hw'
      rw [slope_def_field]
      exact div_nonneg_of_nonpos (sub_nonpos.mpr hw) (sub_nonpos.mpr (le_of_lt hw'))
    linarith
  have h₁ (ε : ℝ) (he : 0 < ε) : M v-ε*v ≤ M u-ε*u := by
    apply le_on_closure (f := f ε) (s := Ioo u v) (h₀ ε he)
    · rw [closure_Ioo e.ne]
      exact (hc.mono (Icc_subset_Icc hu.1 hv.2)).sub (continuousOn_const.mul continuousOn_id)
    · exact continuousOn_const
    rw [closure_Ioo e.ne]
    exact right_mem_Icc.mpr e.le
  have h₂ (x : ℝ) : Tendsto (fun ε => M x-ε*x) (𝓝[>] (0:ℝ)) (𝓝 (M x)) := by
    simpa using! (((tendsto_id (x := 𝓝 (0:ℝ))).mul_const x).const_sub (M x)).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  exact le_of_tendsto_of_tendsto (h₂ v) (h₂ u) (eventually_mem_nhdsWithin.mono h₁)


lemma LowerTouch.ae (hc : ContinuousOn M (Icc a b))
    (h : ∀ t ∈ Ioo a b, ∃ d ≤ C, LowerTouch M t d) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), DifferentiableAt ℝ M t := by
  let w := fun r => M r-C*r
  have hw : AntitoneOn w (Icc a b) := by
    apply LowerTouch.antitone (hc.sub (continuousOn_const.mul continuousOn_id))
    intro r hr
    obtain ⟨d,hd,f,hf,hf',hl⟩ := h r hr
    refine ⟨d-C*1,by simpa using sub_nonpos.mpr hd,
      fun s => f s-C*s,hf.fun_sub ((hasDerivAt_id' r).const_mul C),congrArg (fun x => x-C*r) hf',?_⟩
    exact hl.mono fun _ h => sub_le_sub h le_rfl
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hw.neg.ae_differentiableWithinAt_of_mem] with t ht h₀
  have h₁ := (ht (Ioo_subset_Icc_self h₀)).differentiableAt (Icc_mem_nhds h₀.1 h₀.2)
  have h₂ : DifferentiableAt ℝ (fun r => C*r) t := by fun_prop
  simpa [w] using! h₁.neg.fun_add h₂

lemma LowerTouch.decay (hc : ContinuousOn M (Icc a b))
    (h : ∀ t ∈ Ioo a b, ∃ d, LowerTouch M t d ∧ d ≤ -κ*M t+C)
    (hk : 0 < κ) (hC : 0 ≤ C) (ht : t ∈ Icc a b) :
    M t ≤ Real.exp (-κ*(t-a))*M a + C/κ := by
  let w := fun s => Real.exp (κ*(s-a))*(M s-C/κ)
  have hw : AntitoneOn w (Icc a b) := by
    apply LowerTouch.antitone
    · exact (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).rexp.mul
        (hc.sub continuousOn_const)
    intro s hs
    obtain ⟨d,⟨f,hf,he,hl⟩,hd⟩ := h s hs
    have hd' := ((((hasDerivAt_id' s).sub_const a).const_mul κ).exp).fun_mul (hf.sub_const (C/κ))
    refine ⟨_,?_,_,hd',by unfold w; rw [he],?_⟩
    · rw [he,mul_one]
      linarith only [mul_le_mul_of_nonneg_left hd (Real.exp_pos (κ*(s-a))).le,
        congrArg (fun x => Real.exp (κ*(s-a))*x) (mul_div_cancel₀ C hk.ne')]
    exact hl.mono fun _ h => mul_le_mul_of_nonneg_left (sub_le_sub h le_rfl) (Real.exp_pos _).le
  have h₁ := hw (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
  unfold w at h₁
  rw [sub_self,mul_zero,Real.exp_zero,one_mul] at h₁
  rw [← sub_le_iff_le_add,neg_mul,Real.exp_neg,inv_mul_eq_div,le_div_iff₀ (Real.exp_pos _),mul_comm]
  exact h₁.trans (sub_le_self _ (div_nonneg hC hk.le))

end FrontSelection
