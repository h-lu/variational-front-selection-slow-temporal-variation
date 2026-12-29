module

public import Solutions.Support.ShortEnvelope

/-! # Bounds and measurability of the cutoff source on a time interval -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {S T d η σ κ ρ r s t B C R : ℝ} {a c F k : Scalar} {H : Cost} {w : Field}

def timeBin (T r s : ℝ) (w : Field) : Field := (Ioc (r*T) (s*T)).indicator w

lemma MeasStrip.timeBin {p q K : ℝ} (hw : MeasStrip p q K w) (T r s : ℝ) :
    MeasStrip p q K (timeBin T r s w) := by
  obtain ⟨u,hu,he⟩ := hw.meas
  refine ⟨⟨fun t x => if t ∈ Ioc (r*T) (s*T) then u t x else 0,
    hu.ite (measurable_fst measurableSet_Ioc) measurable_const,?_⟩,?_⟩
  · intro t ht
    funext x
    simp only [FrontSelection.timeBin,indicator,he ht]
    split <;> rfl
  intro t ht x
  unfold FrontSelection.timeBin
  by_cases hj : t ∈ Ioc (r*T) (s*T)
  · rw [indicator_of_mem hj]
    exact hw.bound _ ht _
  rw [indicator_of_notMem hj]
  simpa using (hw.data ht).nonneg

lemma PositiveSource.timeBin {p q : ℝ} (hw : PositiveSource p q w) (T r s : ℝ) :
    PositiveSource p q (timeBin T r s w) := by
  intro t ht x hx
  unfold FrontSelection.timeBin
  by_cases hj : t ∈ Ioc (r*T) (s*T)
  · rw [indicator_of_mem hj]
    exact hw _ ht _ hx
  rw [indicator_of_notMem hj]
  exact le_rfl

lemma cutoff_nonneg (k : Scalar) (κ T R B : ℝ) (hc : 0 < C) (t x : ℝ) :
    0 ≤ cutoffSource k κ T R B C t x := by
  unfold cutoffSource
  split <;> positivity

lemma cutoff_positive (k : Scalar) (κ T R B : ℝ) (hc : 0 < C) :
    PositiveSource 1 (S*T) (cutoffSource k κ T R B C) :=
  fun t _ x _ => cutoff_nonneg _ _ _ _ _ hc t x

lemma cutoff_measured (hk : ContinuousOn k (Icc 0 S)) (hp : ∀ z ∈ Icc 0 S, 0 ≤ k z)
    (hT : 0 < T) (hκ : 0 < κ) (hR : 0 ≤ R) (B : ℝ) (hc : 0 < C) :
    MeasStrip 1 (S*T) C (cutoffSource k κ T R B C) := by
  let V := fun p : ℝ × ℝ => C*Real.exp (-(k (p.1/T)+κ/2)*R)
  let I := Ioc 1 (S*T) ×ˢ (univ : Set ℝ)
  have ht : ContinuousOn (fun p : ℝ × ℝ => k (p.1/T)) I :=
    hk.comp (continuous_fst.continuousOn.div_const T)
      (fun _ h => div_mem_window hT ⟨zero_le_one.trans h.1.1.le,h.1.2⟩)
  have hv : ContinuousOn V I :=
    continuousOn_const.mul (((ht.add continuousOn_const).neg.mul continuousOn_const).rexp)
  obtain ⟨U,hU,hU'⟩ := JointOn.borel (u := Function.curry V) hv
  refine ⟨⟨fun t x => if x-B ∈ Icc R (R+1) then U t x else 0,
    hU.ite ((measurable_snd.sub_const B) measurableSet_Icc) measurable_const,?_⟩,?_⟩
  · intro t ht
    funext x
    simp only [cutoffSource,hU' ht,Function.curry,V]
  intro t ht x
  rw [abs_of_nonneg (cutoff_nonneg _ _ _ _ _ hc _ _),cutoffSource]
  split
  · have hh := hp _ (div_mem_window hT ⟨zero_le_one.trans ht.1.le,ht.2⟩)
    exact mul_le_of_le_one_right hc.le (exp_unit (by positivity) hR)
  exact hc.le

lemma cutoff_tilt {m x : ℝ} (hC : 0 < C) (hk : 0 ≤ m) {D : ℝ}
    (he : -(k (t/T)+κ/2)*R + m*(R+1+B) ≤ D) :
    cutoffSource k κ T R B C t x ≤ C*Real.exp D * Real.exp (-m*x) := by
  unfold cutoffSource
  split
  next hx =>
    rw [mul_assoc,← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by linarith only [he,mul_le_mul_of_nonneg_left (show x ≤ R+1+B by linarith [hx.2]) hk])) hC.le
  positivity

namespace ShortWall

variable (h : ShortWall S a c H d η σ κ ρ F)
include h

lemma measured (hT : 0 < T) (hR : 0 ≤ R) (B : ℝ) (hc : 0 < C) :
    MeasStrip 1 (S*T) C (cutoffSource (localWeight c κ) κ T R B C) :=
  cutoff_measured (localWeight_cont h.geo κ) (fun _ hr => (h.pos _ hr).le) hT h.weight.1 hR B hc

lemma short_emission (hT : 0 < T) (hR : 0 ≤ R) (B : ℝ) (hc : 0 < C)
    (hr : r ∈ Icc 0 S) (hs : s ≤ min S (r+ρ)) (t x : ℝ) :
    let m := localWeight c κ r
    timeBin T r s (cutoffSource (localWeight c κ) κ T R B C) t x ≤
      C*Real.exp (m*(1+B)-R*(κ/4)) * Real.exp (-m*x) := by
  intro m
  unfold timeBin
  by_cases ht : t ∈ Ioc (r*T) (s*T)
  · rw [indicator_of_mem ht]
    refine cutoff_tilt hc (h.pos _ hr).le ?_
    have h₁ := h.variation r hr _ (Icc_subset_Icc_right hs (Ioc_subset_Icc_self (scale_Ioc hT ht)))
    unfold m
    linarith only [mul_le_mul_of_nonneg_right h₁ hR]
  rw [indicator_of_notMem ht]
  exact mul_nonneg (by positivity) (Real.exp_pos _).le

lemma large_emission (hT : 0 < T) (hR : 0 ≤ R) (B : ℝ) (hc : 0 < C)
    {L : ℝ} (hL : 0 ≤ L) (t : ℝ) (ht : t ∈ Ioc 1 (S*T)) (x r s : ℝ) :
    timeBin T r s (cutoffSource (localWeight c κ) κ T R B C) t x ≤
      C*Real.exp (L*(R+1+B)) * Real.exp (-L*x) := by
  unfold timeBin
  by_cases hj : t ∈ Ioc (r*T) (s*T)
  · rw [indicator_of_mem hj]
    have h₁ := h.pos _ (div_mem_window hT ⟨zero_le_one.trans ht.1.le,ht.2⟩)
    have h₂ := h.weight.1
    apply cutoff_tilt hc hL
    exact add_le_of_nonpos_left (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hR)
  rw [indicator_of_notMem hj]
  exact mul_nonneg (by positivity) (Real.exp_pos _).le

end ShortWall

end FrontSelection
