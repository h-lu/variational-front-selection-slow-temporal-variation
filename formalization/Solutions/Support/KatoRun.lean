module

public import Solutions.Support.KatoTrim
public import Solutions.Support.InteriorBounds

/-! # The reciprocal comparison on an actual inverse strip -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

structure KatoRun (S T : ℝ) (g : Medium) (v : Scalar) (u X : Field) (Q : Scalar)
    (a b N m B ρ Y : ℝ) (one plus : Bool) : Prop where
  branch : ClosedBranch S T g v u X a b (-N) N
  drift : DriftStrip g T a b N m B ρ Y (branchSlope u X) Q one plus
  large : 1 < N
  lower : 0 < m

variable {S T a b t y l r N m B ρ Y H κ A γ L C : ℝ}
    {g : Medium} {v Q χ φ : Scalar} {u X : Field} {one plus : Bool}
local notation "p₁" => branchSlope u X
local notation "Z₁" => signedGap plus p₁ Q
local notation "W₁" => positivePart plus (reciprocal p₁ Q)
local notation "F₁" => testWeight χ φ one N
local notation "M₁" => weightedMass χ φ one N W₁
local notation "R₁" => ratioDrift g T p₁ Q

namespace KatoRun

variable (h : KatoRun S T g v u X Q a b N m B ρ Y one plus)
include h

lemma order : -N ≤ N := neg_le_self (zero_le_one.trans h.large.le)

lemma q_pos (y : ℝ) (hy : y ∈ Icc (-N) N) : 0 < Q y :=
  h.lower.trans_le (h.drift.2.1 y hy).1

lemma part_cont : ContinuousOn (Function.uncurry W₁) (Icc a b ×ˢ Icc (-N) N) :=
  h.branch.part_cont h.drift.1 h.q_pos plus

lemma source_cont : ContinuousOn (Function.uncurry (slopeSource g T Q)) (Icc a b ×ˢ Icc (-N) N) :=
  h.branch.pde.adm.source_cont h.branch.pde.scale h.branch.start h.branch.stop h.drift.1 h.q_pos

lemma mass_cont (hc : Cutoff χ) (hφ : ContDiff ℝ 2 φ) : ContinuousOn M₁ (Icc a b) :=
  rect_cont (W := fun s x => F₁ x*W₁ s x)
    (((hc.test_smooth hφ one N).continuous.comp continuous_snd).continuousOn.mul h.part_cont) h.order

lemma ratio {D : ℝ} (hd : ∀ s ∈ Icc 0 S, ∀ z ∈ unitI, |g s z| ≤ D)
    (ht : t ∈ Icc a b) (hy : y ∈ Icc (-N) N) :
    TailDrift one (D/m^2+1) ρ Y y (R₁ t y) := by
  obtain ⟨hp,hl,hr⟩ := h.drift.2.2.1 t ht y hy
  have hq := h.drift.2.1 y hy
  have hv := h.branch.pos ht hy
  have hh := h.q_pos y hy
  refine ⟨?_,hl,hr⟩
  rw [ratioDrift_eq hv hh]
  have hs := div_mem_window h.branch.pde.scale (Ioc_subset_Icc_self (h.branch.time ht))
  apply (abs_sub _ _).trans
  rw [abs_div,abs_of_pos (mul_pos hv hh)]
  refine add_le_add (div_le_div₀ ?_ (hd _ hs _ (logistic_unit _)) ?_ ?_) (skew_abs y)
  · exact (abs_nonneg _).trans (hd _ hs _ (logistic_unit y))
  · exact sq_pos_of_pos h.lower
  rw [sq]
  exact mul_le_mul hp.1 hq.1 h.lower.le hv.le

lemma shortened (hc : Cutoff χ) (hφ : ContDiff ℝ 2 φ) :
    ∃ l r, Trim N l r ∧
      (F₁ l = 0 ∧ deriv F₁ l = 0) ∧
      (∀ t ∈ Icc a b, F₁ r = 0 ∧ deriv F₁ r = 0 ∨ Z₁ t r ≤ 0) ∧
      ∀ s ∈ Ioo a b, M₁ s = ∫ y in l..r, F₁ y*W₁ s y := by
  have hh : ∃ d > (0:ℝ), d < 1/4 ∧
      (one = true → ∀ t ∈ Icc a b, ∀ y ∈ Icc (N-d) N, W₁ t y = 0) := by
    by_cases he : one = true
    · obtain ⟨δ,hδ,h₀⟩ := h.drift.2.2.2 he
      obtain ⟨d,hd,hd'⟩ := exists_between (lt_min (by norm_num : (0:ℝ) < 1/4) hδ)
      obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hd'
      exact ⟨d,hd,h₁,fun _ t ht y hy => h₀ _ ht _ (Icc_subset_Icc_left
        (sub_le_sub_left h₂.le N) hy)⟩
    exact ⟨1/8,by norm_num,by norm_num,fun h => (he h).elim⟩
  obtain ⟨d,hd,hd',hd₀⟩ := hh
  let l := -N+d
  let r := N-d
  have hr : N-r < 1/4 := by unfold r; linarith only [hd']
  have hl : l+N < 1/4 := by unfold l; linarith only [hd']
  have h₁ : Trim N l r :=
    ⟨lt_add_of_pos_right _ hd,sub_lt_self _ hd,by unfold l; linarith,by unfold r; linarith,h.large⟩
  refine ⟨l,r,h₁,hc.test_left _ _ hl,?_,?_⟩
  · intro t ht
    rcases (show one = false ∨ one = true by cases one <;> simp) with he|he
    · left; rw [he]; exact hc.test_right _ hr
    right
    have hy := h₁.sub (right_mem_Icc.mpr h₁.order)
    have h₂ := hd₀ he _ ht _ (left_mem_Icc.mpr h₁.right.le)
    have h₃ := signedGap_max (h.branch.pos ht hy) (h.q_pos _ hy) plus
    rw [h₂,mul_zero] at h₃
    exact (le_max_left _ _).trans_eq h₃
  intro s hs
  have hs' := Ioo_subset_Icc_self hs
  have h₂ := ((hc.test_smooth hφ one N).continuous.continuousOn).fun_mul (slice_cont h.part_cont hs')
  refine h₁.integral_trim h₂ ?_ ?_
  · intro z hz
    rw [hc.strip_left one (show z+N ≤ 1/4 by linarith only [hl,hz.2]),zero_mul,zero_mul]
  intro z hz
  rcases (show one = false ∨ one = true by cases one <;> simp) with he|he
  · rw [he,hc.strip_right (show N-z ≤ 1/4 by linarith only [hr,hz.1]),zero_mul,zero_mul]
  rw [hd₀ he _ hs' _ hz,mul_zero]


lemma touch {D : ℝ} (hd : ∀ s ∈ Icc 0 S, ∀ z ∈ unitI, |g s z| ≤ D)
    (hc : Cutoff χ) (hl : 0 < L) (hL : ∀ one N y, |deriv (stripCutoff χ one N) y| ≤ L ∧
      |deriv (deriv (stripCutoff χ one N)) y| ≤ L)
    (hg : 0 < γ) (w : AdjointWeight one (D/m^2+1) ρ Y γ κ A φ) (ht : t ∈ Ioo a b) :
    ∃ d, LowerTouch M₁ t d ∧ d ≤ -(κ*m^2)*M₁ t + (∫ y in -N..N, φ y*|slopeSource g T Q t y|) +
      2*endCoeff L A (D/m^2+1) γ B * Real.sqrt (1+N)*Real.exp (-γ*N) := by
  obtain ⟨l,r,he,ha,hb,hm⟩ := h.shortened hc w.smooth
  have hf := hc.test_smooth w.smooth one N
  have ht' := Ioo_subset_Icc_self ht
  have hp (y) (_ : y ∈ Icc l r) := hc.test_pos (w.pos y) one N
  obtain ⟨d,h₁,h₂⟩ := h.branch.kato_touch h.drift.1 h.q_pos hc hf hp ht he.left he.right
    he.order (.inl ha) (hb t ht') hm
  have h₃ := h.branch.make_slice h.drift.1 h.q_pos hf hp ht he.left he.right
    he.order (.inl ha) (hb t ht')
  have h₄ : ContinuousOn (SpaceKato.adjoint F₁ (R₁ t)) (Icc l r) :=
    ((hf.deriv' (n := 1)).continuous_deriv le_rfl).continuousOn.sub
      ((hf.continuous_deriv (by decide)).continuousOn.mul h₃.r_cont)
  have h₅ := (slice_cont h.source_cont ht').abs
  have h₆ := w.smooth.continuous.continuousOn.fun_mul h₅
  have h₇ := (h₄.fun_mul (h₃.z_cont.sup (continuousOn_const (c := 0)))).fun_add
    (hf.continuous.continuousOn.fun_mul (h₅.mono he.sub))
  have h₈ := hf.continuous.continuousOn.fun_mul ((slice_cont h.part_cont ht').mono he.sub)
  have h₉ : 0 < B := h.lower.trans_le ((h.drift.2.1 _ (right_mem_Icc.mpr h.order)).1.trans
    (h.drift.2.1 _ (right_mem_Icc.mpr h.order)).2)
  have hD : 0 ≤ D := (abs_nonneg _).trans
    (hd _ (div_mem_window h.branch.pde.scale (Ioc_subset_Icc_self (h.branch.time ht'))) _
      (logistic_unit 0))
  have hA := w.factor
  refine ⟨d,h₁,h₂.trans ?_⟩
  rw [hm _ ht,mul_assoc (2:ℝ),mul_assoc (2:ℝ)]
  refine he.comparison h₇ h₈ h₆ (fun y _ => mul_nonneg (w.pos y).le (abs_nonneg _))
    (by unfold endCoeff; positivity) ?_
  exact fun y hy => w.cutoff_estimate hc hg (hL one N y) (h.ratio hd ht' (he.sub hy))
    (he.sub hy) h.lower (h.drift.2.2.1 _ ht' _ (he.sub hy)).1 (h.drift.2.1 _ (he.sub hy)) plus _

end KatoRun

end FrontSelection
