module

public import Solutions.Support.CutError

/-! # Restriction of positive-part mass to an interior height interval -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {N l r C : ℝ} {f χ φ : Scalar} {one : Bool}

structure Trim (N l r : ℝ) : Prop where
  left : -N < l
  right : r < N
  start : l ≤ -N+1
  stop : N-1 ≤ r
  large : 1 < N

namespace Trim
variable (h : Trim N l r)
include h

lemma middle : -N+1 < N-1 := by linarith [h.large]
lemma order : l ≤ r := h.start.trans (h.middle.le.trans h.stop)
lemma sub : Icc l r ⊆ Icc (-N) N := Icc_subset_Icc h.left.le h.right.le

lemma integral_caps (hf : ContinuousOn f (Icc l r)) (hc : 0 ≤ C)
    (hb : ∀ x ∈ Icc l r, f x ≤ C ∧ (x ∈ Ioo (-N+1) (N-1) → f x ≤ 0)) :
    (∫ y in l..r, f y) ≤ 2*C := by
  have h₁ := h.start
  have h₂ := h.middle.le
  have h₃ := h.stop
  have hi {x y} (hx : l ≤ x) (hy : y ≤ r) (hxy : x ≤ y) :=
    (hf.mono (Icc_subset_Icc hx hy)).intervalIntegrable_of_Icc (μ := volume) hxy
  have hj {x y} (hx : l ≤ x) (hy : y ≤ r) (hxy : x ≤ y) (hs : y-x ≤ 1) :
      (∫ z in x..y, f z) ≤ C := by
    have he := intervalIntegral.integral_mono_on hxy (hi hx hy hxy) (intervalIntegrable_const (c := C))
      (fun z hz => (hb z (Icc_subset_Icc hx hy hz)).1)
    rw [intervalIntegral.integral_const,smul_eq_mul] at he
    exact he.trans (mul_le_of_le_one_left hc hs)
  have hm := intervalIntegral.integral_mono_on_of_le_Ioo h₂ (hi h₁ h₃ h₂)
    (intervalIntegrable_const (c := (0:ℝ))) (fun z hz =>
      (hb z (Icc_subset_Icc h₁ h₃ (Ioo_subset_Icc_self hz))).2 hz)
  rw [intervalIntegral.integral_zero] at hm
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi le_rfl h₃ (h₁.trans h₂))
    (hi (h₁.trans h₂) le_rfl h₃),← intervalIntegral.integral_add_adjacent_intervals
    (hi le_rfl (h₂.trans h₃) h₁) (hi h₁ h₃ h₂)]
  linarith only [hj le_rfl (h₂.trans h₃) h₁ (by linarith [h.left]),hm,
    hj (h₁.trans h₂) le_rfl h₃ (by linarith [h.right])]

lemma integral_trim (hf : ContinuousOn f (Icc (-N) N))
    (hl : ∀ x ∈ Icc (-N) l, f x = 0) (hr : ∀ x ∈ Icc r N, f x = 0) :
    (∫ y in -N..N, f y) = ∫ y in l..r, f y := by
  have hi {x y} (hx : -N ≤ x) (hy : y ≤ N) (hxy : x ≤ y) :=
    (hf.mono (Icc_subset_Icc hx hy)).intervalIntegrable_of_Icc (μ := volume) hxy
  have hj {x y} (hxy : x ≤ y) (he : ∀ z ∈ Icc x y, f z = 0) : (∫ z in x..y, f z) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)),intervalIntegral.integral_zero]
    rw [uIcc_of_le hxy]
    exact fun _ hz => he _ hz
  have ha := h.left.le
  have hb := h.right.le
  have hm := h.order
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi le_rfl hb (ha.trans hm))
    (hi (ha.trans hm) le_rfl hb),← intervalIntegral.integral_add_adjacent_intervals
    (hi le_rfl (hm.trans hb) ha) (hi ha hb hm),hj ha hl,hj hb hr,zero_add,add_zero]


lemma comparison {g u : Scalar} {k : ℝ}
    (hf : ContinuousOn f (Icc l r)) (hg : ContinuousOn g (Icc l r))
    (hu : ContinuousOn u (Icc (-N) N)) (hp : ∀ y ∈ Icc (-N) N, 0 ≤ u y)
    (hc : 0 ≤ C)
    (hb : ∀ x ∈ Icc l r, let e := f x - (k*g x+u x)
      e ≤ C ∧ (x ∈ Ioo (-N+1) (N-1) → e ≤ 0)) :
    (∫ y in l..r, f y) ≤ k*(∫ y in l..r, g y) + (∫ y in -N..N, u y) + 2*C := by
  have hi := (hu.mono h.sub).intervalIntegrable_of_Icc (μ := volume) h.order
  have hj := (continuousOn_const (c := k)).fun_mul hg
  have h₁ := h.integral_caps (hf.fun_sub (hj.fun_add (hu.mono h.sub))) hc hb
  have h₂ : (∫ y in l..r, u y) ≤ ∫ y in -N..N, u y := by
    refine intervalIntegral.integral_mono_interval h.left.le h.order h.right.le ?_
      (hu.intervalIntegrable_of_Icc (neg_le_self (zero_le_one.trans h.large.le)))
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy using hp y (Ioc_subset_Icc_self hy)
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable_of_Icc h.order)
    ((hj.fun_add (hu.mono h.sub)).intervalIntegrable_of_Icc h.order),
    intervalIntegral.integral_add (hj.intervalIntegrable_of_Icc h.order) hi,
    intervalIntegral.integral_const_mul] at h₁
  linarith only [h₁,h₂]

end Trim

lemma Cutoff.test_left (hc : Cutoff χ) (φ : Scalar) (one : Bool) (hx : l+N < 1/4) :
    testWeight χ φ one N l = 0 ∧ deriv (testWeight χ φ one N) l = 0 := by
  have he : testWeight χ φ one N =ᶠ[𝓝 l] fun _ => (0:ℝ) := by
    filter_upwards [(continuousAt_id.add_const N).eventually (gt_mem_nhds hx)]
      with z hz using (by rw [testWeight,hc.strip_left (x := z) one (le_of_lt hz),zero_mul])
  exact ⟨he.eq_of_nhds,(locally_const_derivs he).1⟩

lemma Cutoff.test_right (hc : Cutoff χ) (φ : Scalar) (hx : N-r < 1/4) :
    testWeight χ φ false N r = 0 ∧ deriv (testWeight χ φ false N) r = 0 := by
  have he : testWeight χ φ false N =ᶠ[𝓝 r] fun _ => (0:ℝ) := by
    filter_upwards [(continuousAt_id.const_sub N).eventually (gt_mem_nhds hx)]
      with z hz using (by rw [testWeight,hc.strip_right (x := z) (le_of_lt hz),zero_mul])
  exact ⟨he.eq_of_nhds,(locally_const_derivs he).1⟩

end FrontSelection
