module

public import Solutions.Support.SlopeLimits

/-! # Characteristic roots and the minimal speed inequality -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {a P : Scalar} {s c d x y b : ℝ} {g : Medium}

lemma nuPlus_of_eq (h : x^2 - c*x + a s = 0) (he : c ≤ 2*x) : nuPlus a s c = x := by
  rw [nuPlus,show c^2 - 4*a s = (2*x-c)^2 by linarith only [h],
    Real.sqrt_sq (sub_nonneg.mpr he)]
  ring

lemma nuMinus_of_eq (h : x^2 - c*x + a s = 0) (he : 2*x ≤ c) : nuMinus a s c = x := by
  rw [nuMinus,show c^2 - 4*a s = (c-2*x)^2 by linarith only [h],
    Real.sqrt_sq (sub_nonneg.mpr he)]
  ring

lemma nuPlus_of_sum (hp : 0 < x) (ha : a s ≤ x^2) :
    nuPlus a s (x + a s / x) = x := by
  apply nuPlus_of_eq
  · field_simp
    ring
  have h := (div_le_iff₀ hp).mpr (show a s ≤ x*x by simpa [sq] using ha)
  linarith only [h]

lemma nuMinus_of_sum (hp : 0 < x) (ha : x^2 ≤ a s) :
    nuMinus a s (x + a s / x) = x := by
  apply nuMinus_of_eq
  · field_simp
    ring
  have h := (le_div_iff₀ hp).mpr (show x*x ≤ a s by simpa [sq] using ha)
  linarith only [h]

lemma discriminant_nonneg (ha : 0 ≤ a s) (hc : 2 * Real.sqrt (a s) ≤ c) :
    0 ≤ c^2 - 4*a s := by
  have hp := Real.sqrt_nonneg (a s)
  nlinarith only [Real.sq_sqrt ha, sq_le_sq₀ (by positivity) (by linarith only [hc,hp]) |>.mpr hc]

lemma nu_product (ha : 0 ≤ a s) (hc : 2 * Real.sqrt (a s) ≤ c) :
    nuPlus a s c * nuMinus a s c = a s := by
  unfold nuPlus nuMinus
  linarith only [Real.sq_sqrt (discriminant_nonneg ha hc)]

lemma nuPlus_strict (hc : 0 ≤ c) (hcd : c < d) : nuPlus a s c < nuPlus a s d := by
  have hm := Real.sqrt_le_sqrt
    (sub_le_sub (pow_le_pow_left₀ hc hcd.le 2) (le_refl (4*a s)))
  unfold nuPlus
  linarith only [hm,hcd]

lemma nuPlus_pos (a : Scalar) (s : ℝ) (hc : 0 < c) : 0 < nuPlus a s c :=
  half_pos (add_pos_of_pos_of_nonneg hc (Real.sqrt_nonneg _))

lemma nuMinus_pos (ha : 0 < a s) (hc : 2*Real.sqrt (a s) ≤ c) : 0 < nuMinus a s c := by
  have hc' := (mul_pos zero_lt_two (Real.sqrt_pos.mpr ha)).trans_le hc
  exact pos_of_mul_pos_right (ha.trans_eq (nu_product ha.le hc).symm) (nuPlus_pos a s hc').le

lemma SlopeODE.left_limit (h : SlopeODE g s c P) (hg : Frozen g s) :
    Tendsto P atBot (𝓝 (leftRoot g s c)) := by
  obtain ⟨l,hl,ht,he⟩ := (h.ends hg).1
  have hc : 0 < c := by
    obtain ⟨S,hg',hs⟩ := hg
    exact (hg'.frozen hs).speed_positive (h.speed hg' hs)
  have heq : leftRoot g s c = l := by
    rw [leftRoot,show c^2 + 4*g s 1 = (2*l+c)^2 by linarith only [he],
      Real.sqrt_sq (by positivity)]
    ring
  rwa [heq]

namespace Frozen

variable (h : Frozen g s)
include h

lemma speed_lower (hc : c ∈ speeds g s) : 2*Real.sqrt (growth g s) ≤ c := by
  obtain ⟨r,hr,_,he⟩ := ((h.moving hc).ends h).2
  have hp := h.speed_positive hc
  have hle : growth g s ≤ (c/2)^2 := by nlinarith only [he,sq_nonneg (r-c/2)]
  linarith only [Real.sqrt_le_iff.mpr ⟨(half_pos hp).le,hle⟩]

lemma least_lower : 2*Real.sqrt (growth g s) ≤ leastSpeed g s := h.speed_lower h.least.1

lemma beta_pos : 0 < betaStar g s := nuPlus_pos _ _ h.least_pos

lemma beta_product : betaStar g s * nuMinus (growth g) s (leastSpeed g s) = growth g s :=
  nu_product h.growth_nonneg h.least_lower

lemma root_gap (ha : 0 < growth g s) (hc : leastSpeed g s < c) :
    betaStar g s * nuMinus (growth g) s c < growth g s := by
  have he := h.least_lower.trans hc.le
  exact (mul_lt_mul_of_pos_right (nuPlus_strict (a := growth g) (s := s) h.least_pos.le hc)
    (nuMinus_pos ha he)).trans_eq (nu_product ha.le he)

end Frozen

end FrontSelection
