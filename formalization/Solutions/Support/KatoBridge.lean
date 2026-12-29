module

public import Solutions.Support.BranchRate
public import Solutions.Support.TimeKato

/-! # Applying the one-dimensional estimate to a signed reciprocal slope -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

def partSign (plus : Bool) : ℝ := if plus then 1 else -1

def signedGap (plus : Bool) (p : Field) (Q : Scalar) (t y : ℝ) :=
  partSign plus*(Q y-p t y)

variable {S T a b t y l r j k N : ℝ} {g : Medium} {v Q χ φ M : Scalar}
  {u X p : Field} {plus : Bool}

lemma abs_partSign (plus : Bool) (x : ℝ) : |partSign plus*x| = |x| := by
  cases plus <;> simp [partSign]

lemma positivePart_eq (plus : Bool) (W : Field) (t y : ℝ) :
    positivePart plus W t y = max (partSign plus*W t y) 0 := by
  cases plus <;> simp [partSign,positivePart]

lemma signedGap_eq (hp : 0 < p t y) (hq : 0 < Q y) (plus : Bool) :
    signedGap plus p Q t y = heightDiffusion p Q t y*(partSign plus*reciprocal p Q t y) := by
  unfold signedGap heightDiffusion reciprocal
  field_simp

lemma signedGap_pos (hp : 0 < p t y) (hq : 0 < Q y) (plus : Bool) :
    0 < signedGap plus p Q t y ↔ 0 < partSign plus*reciprocal p Q t y := by
  rw [signedGap_eq hp hq,heightDiffusion,mul_pos_iff_of_pos_left (mul_pos hp hq)]

lemma signedGap_max (hp : 0 < p t y) (hq : 0 < Q y) (plus : Bool) :
    max (signedGap plus p Q t y) 0 =
      heightDiffusion p Q t y * positivePart plus (reciprocal p Q) t y := by
  rw [signedGap_eq hp hq,positivePart_eq,heightDiffusion,mul_max_of_nonneg _ _ (mul_pos hp hq).le,mul_zero]

namespace ClosedBranch

variable (h : ClosedBranch S T g v u X a b j k)
    (hQ : ContDiff ℝ 2 Q) (hq : ∀ y ∈ Icc j k, 0 < Q y)
local notation "p₁" => branchSlope u X
include h hQ hq

lemma rec_cont : ContinuousOn (Function.uncurry (reciprocal p₁ Q)) (Icc a b ×ˢ Icc j k) :=
  (h.cont.inv₀ (fun _ hz => (h.pos hz.1 hz.2).ne')).sub
    ((hQ.continuous.comp continuous_snd).continuousOn.inv₀ (fun _ hz => (hq _ hz.2).ne'))

lemma part_cont (plus : Bool) :
    ContinuousOn (Function.uncurry (positivePart plus (reciprocal p₁ Q))) (Icc a b ×ˢ Icc j k) := by
  cases plus
  · exact (h.rec_cont hQ hq).neg.sup continuousOn_const
  exact (h.rec_cont hQ hq).sup continuousOn_const

lemma make_slice (hφ : ContDiff ℝ 2 φ) (hp : ∀ y ∈ Icc l r, 0 ≤ φ y)
    (ht : t ∈ Ioo a b) (hl : j < l) (hr : r < k) (hlr : l ≤ r)
    (ha : φ l = 0 ∧ deriv φ l = 0 ∨ signedGap plus p₁ Q t l ≤ 0)
    (hb : φ r = 0 ∧ deriv φ r = 0 ∨ signedGap plus p₁ Q t r ≤ 0) :
    SpaceKato.Slice l r φ (signedGap plus p₁ Q t) (ratioDrift g T p₁ Q t)
      (fun y => partSign plus * invRate g T p₁ t y)
      (fun y => partSign plus * slopeSource g T Q t y) := by
  have he := Icc_subset_Ioo hl hr
  have he' := Icc_subset_Icc hl.le hr.le
  have hd (y) (hy : y ∈ Icc l r) : (t,y) ∈ Ioo a b ×ˢ Ioo j k := ⟨ht,he hy⟩
  have hs := h.pde.adm.source_cont h.pde.scale h.start h.stop hQ hq
  refine ⟨hlr,hφ,hp,fun y hy => contDiffAt_const.mul
    (hQ.contDiffAt.sub (h.interior.smooth (hd _ hy))),
    fun y hy => h.interior.drift_smooth hQ (hq _ (he' hy)) (hd _ hy),?_,?_,?_,ha,hb⟩
  · exact continuousOn_const.mul
      (slice_cont (h.interior.invRate_cont.mono (prod_mono Subset.rfl he)) ht)
  · exact continuousOn_const.mul ((slice_cont hs (Ioo_subset_Icc_self ht)).mono he')
  exact fun y hy => h.interior.signed_divergence hQ (hq _ (he' hy)) (hd _ hy) _


lemma kato_touch (hc : Cutoff χ) (hφ : ContDiff ℝ 2 φ) (hp : ∀ y ∈ Icc l r, 0 ≤ φ y)
    (ht : t ∈ Ioo a b) (hl : j < l) (hr : r < k) (hlr : l ≤ r)
    (ha : φ l = 0 ∧ deriv φ l = 0 ∨ signedGap plus p₁ Q t l ≤ 0)
    (hb : φ r = 0 ∧ deriv φ r = 0 ∨ signedGap plus p₁ Q t r ≤ 0)
    (hm : ∀ s ∈ Ioo a b, M s = ∫ y in l..r, φ y*positivePart plus (reciprocal p₁ Q) s y) :
    ∃ d, LowerTouch M t d ∧
      d ≤ ∫ y in l..r, SpaceKato.adjoint φ (ratioDrift g T p₁ Q t) y *
        max (signedGap plus p₁ Q t y) 0 + φ y*|slopeSource g T Q t y| := by
  have h₁ := h.make_slice hQ hq hφ hp ht hl hr hlr ha hb
  have h₂ := h₁.estimate hc
  simp only [abs_partSign] at h₂
  refine ⟨_,?_,h₂⟩
  refine gate_touch (W := fun s y => partSign plus*reciprocal p₁ Q s y)
    (V := fun s y => partSign plus*invRate g T p₁ s y)
    ht hlr h₁.z_cont hφ.continuous.continuousOn hp ?_ ?_ ?_ ?_ ?_
  · exact continuousOn_const.mul ((h.rec_cont hQ hq).mono
      (prod_mono Ioo_subset_Icc_self (Icc_subset_Icc hl.le hr.le)))
  · exact continuousOn_const.mul (h.interior.invRate_cont.mono
      (prod_mono Subset.rfl (Icc_subset_Ioo hl hr)))
  · exact fun s hs y hy => (h.interior.inv_time
      (show (s,y) ∈ Ioo a b ×ˢ Ioo j k from ⟨hs,Icc_subset_Ioo hl hr hy⟩) Q).const_mul _
  · intro y hy
    have hy' := Icc_subset_Icc hl.le hr.le hy
    exact signedGap_pos (h.pos (Ioo_subset_Icc_self ht) hy') (hq _ hy') plus
  intro s hs
  simp only [hm s hs,positivePart_eq]

end ClosedBranch

end FrontSelection
