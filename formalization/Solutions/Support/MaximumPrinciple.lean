module

public import Solutions.Support.SpatialDerivatives
public import Mathlib.Analysis.Calculus.DerivativeTest

/-! # A maximum principle on an unbounded spatial domain -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {t x a b d L M : ℝ} {f : Scalar} {u : Field}

lemma local_max_second (hm : IsLocalMax f x) (hc : ContinuousAt f x) :
    deriv (deriv f) x ≤ 0 := by
  by_contra! h
  have hi := isLocalMin_of_deriv_deriv_pos h hm.deriv_eq_zero hc
  have he : f =ᶠ[𝓝 x] (fun _ => f x) := by
    filter_upwards [hm,hi] with y hy hy'
    exact le_antisymm hy hy'
  have := he.deriv.deriv_eq
  simp at this
  exact h.ne' this

lemma left_max_deriv (hf : HasDerivAt f d t) (ha : a < t)
    (hm : ∀ s ∈ Ico a t, f s ≤ f t) : 0 ≤ d := by
  have hd := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)).mp
    (hf.hasDerivWithinAt (s := Iio t))
  refine ge_of_tendsto hd ?_
  filter_upwards [Ico_mem_nhdsLT ha] with s hs
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (hm s hs)) (sub_nonpos.mpr hs.2.le)

lemma scale_second (_hc : ContDiffAt ℝ 2 f x) (k : ℝ) :
    deriv (deriv (fun z => k*f z)) x = k*deriv (deriv f) x := by
  simp

lemma penalty_second (ε d x : ℝ) :
    deriv (deriv (fun z => ε*(z^2+d))) x = 2*ε := by
  have h : deriv (fun z => ε*(z^2+d)) = fun z => ε*(2*z) := by
    funext z
    simp
  rw [h]
  simp [mul_comm ε]

/-- At positive points the differential inequality suffices. In particular
a zero extension of a subsolution may have corners at its zeros. -/
def SubHeat (a b L : ℝ) (u : Field) :=
  ∀ t ∈ Ioo a b, ∀ x, 0 < u t x →
    ContDiffAt ℝ 2 (u t) x ∧ ∃ d, HasDerivAt (fun r => u r x) d t ∧ d ≤ dxx u t x + L*u t x

def penalize (u : Field) (L a ε : ℝ) : Field :=
  fun t x => Real.exp (-L*t)*u t x - ε*(x^2+3*(t-a))

lemma SubHeat.penalty {ε : ℝ} (hu : SubHeat a b L u)
    (ht : t ∈ Ioo a b) (hx : 0 < u t x)
    (hm : IsLocalMax (penalize u L a ε t) x)
    (hn : ∀ r ∈ Ico a t, penalize u L a ε r x ≤ penalize u L a ε t x) : ε ≤ 0 := by
  obtain ⟨hc,d,hd,he⟩ := hu _ ht _ hx
  have h₁ : ContDiffAt ℝ 2 (fun y => ε*(y^2+3*(t-a))) x := by fun_prop
  have h₂ : ContDiffAt ℝ 2 (fun y => Real.exp (-L*t)*u t y) x := contDiffAt_const.mul hc
  have h₃ := local_max_second hm (h₂.sub h₁).continuousAt
  unfold penalize at h₃
  rw [second_sub h₂ h₁,scale_second hc,penalty_second] at h₃
  have h₄ := left_max_deriv
    ((((hasDerivAt_id' t).const_mul (-L)).exp.mul hd).sub
      (((((hasDerivAt_id' t).sub_const a).const_mul 3).const_add (x^2)).const_mul ε))
    ht.1 hn
  change Real.exp (-L*t)*dxx u t x - 2*ε ≤ 0 at h₃
  linarith only [h₄,h₃,mul_le_mul_of_nonneg_left he (Real.exp_pos (-L*t)).le]

lemma SubHeat.no_positive (hu : SubHeat a b L u) (ha : 0 ≤ a) (hL : 0 ≤ L)
    (hc : ContinuousOn (Function.uncurry u) (Icc a b ×ˢ univ))
    (hb : ∀ r ∈ Icc a b, ∀ y, u r y ≤ M) (h₀ : ∀ y, u a y ≤ 0)
    (ht : t ∈ Ioo a b) (x : ℝ) : u t x ≤ 0 := by
  by_contra! h
  have hp := mul_pos (Real.exp_pos (-L*t)) h
  have hq : 0 < x^2+3*(t-a) := by nlinarith [ht.1,sq_nonneg x]
  obtain ⟨ε,hε,hε'⟩ := exists_between (div_pos hp hq)
  rw [lt_div_iff₀ hq] at hε'
  let R := max |x| (Real.sqrt (|M|/ε)) + 1
  have hx : |x| < R := lt_add_of_le_of_pos (le_max_left _ _) one_pos
  have hR : M < ε*R^2 := by
    have h := lt_add_of_le_of_pos (le_max_right |x| (Real.sqrt (|M|/ε))) one_pos
    rw [← div_lt_iff₀' hε]
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right (le_abs_self _) hε.le)
      ((Real.sqrt_lt' (by exact (Real.sqrt_nonneg _).trans_lt h)).mp h)
  let z := penalize u L a ε
  have he : 0 < z t x := sub_pos.mpr hε'
  have hz : ContinuousOn (Function.uncurry z) (Icc a t ×ˢ Icc (-R) R) := by
    have hc' := hc.mono (prod_mono (Icc_subset_Icc_right ht.2.le) (subset_univ (Icc (-R) R)))
    exact ((continuousOn_const.mul continuous_fst.continuousOn).rexp.mul hc').sub
      (continuousOn_const.mul ((continuous_snd.continuousOn.pow 2).add
        (continuousOn_const.mul (continuous_fst.continuousOn.sub continuousOn_const))))
  have htx : (t,x) ∈ Icc a t ×ˢ Icc (-R) R :=
    ⟨right_mem_Icc.mpr ht.1.le,abs_le.mp hx.le⟩
  obtain ⟨⟨s,y⟩,⟨hs,hy⟩,hm⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn ⟨_,htx⟩ hz
  change s ∈ Icc a t at hs
  change y ∈ Icc (-R) R at hy
  have hpos : 0 < z s y := he.trans_le (hm htx)
  have h₁ : 0 < u s y := by
    have hn : 0 ≤ ε*(y^2+3*(s-a)) := by have := sub_nonneg.mpr hs.1; positivity
    exact pos_of_mul_pos_right (hn.trans_lt (sub_pos.mp hpos)) (Real.exp_pos _).le
  have hs' : s ∈ Ioo a b :=
    ⟨hs.1.lt_of_ne (by rintro rfl; exact h₁.not_ge (h₀ _)),hs.2.trans_lt ht.2⟩
  have h₂ : ε*y^2 < M := by
    have h₃ := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hL) (ha.trans hs.1))
    apply lt_of_lt_of_le _ (hb s (Ioo_subset_Icc_self hs') y)
    have hi : ε*(y^2+3*(s-a)) < Real.exp (-L*s)*u s y := sub_pos.mp hpos
    apply lt_of_lt_of_le _ (mul_le_of_le_one_left h₁.le h₃)
    nlinarith [hs.1]
  have hy' : y ∈ Ioo (-R) R := by
    rcases hy.1.eq_or_lt with h|h
    · rw [← h,neg_sq] at h₂; exact (hR.not_ge h₂.le).elim
    rcases hy.2.eq_or_lt with heq|heq
    · rw [heq] at h₂; exact (hR.not_ge h₂.le).elim
    exact ⟨h,heq⟩
  have hmax : IsMaxOn (z s) (Icc (-R) R) y := fun y' hy' => hm (a := (s,y')) ⟨hs,hy'⟩
  exact hε.not_ge (hu.penalty hs' h₁ (hmax.isLocalMax (Icc_mem_nhds hy'.1 hy'.2))
    (fun r hr => hm (a := (r,y)) ⟨⟨hr.1,hr.2.le.trans hs.2⟩,hy⟩))

lemma SubHeat.compare (hu : SubHeat a b L u) (ha : 0 ≤ a) (hL : 0 ≤ L)
    (hc : ContinuousOn (Function.uncurry u) (Icc a b ×ˢ univ))
    (hb : ∀ r ∈ Icc a b, ∀ y, u r y ≤ M) (h₀ : ∀ y, u a y ≤ 0)
    (ht : t ∈ Icc a b) (x : ℝ) : u t x ≤ 0 := by
  rcases ht.1.eq_or_lt with h|h
  · subst t; exact h₀ _
  have he := closure_Ioo (h.trans_le ht.2).ne
  have hc' : ContinuousOn (fun s => u s x) (Icc a b) :=
    hc.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hr => ⟨hr,mem_univ _⟩)
  exact le_on_closure (fun r hr => hu.no_positive ha hL hc hb h₀ hr x)
    (by rw [he]; exact hc') continuousOn_const (by rwa [he] : t ∈ closure (Ioo a b))

end FrontSelection
