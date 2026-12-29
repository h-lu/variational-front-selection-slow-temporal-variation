module

public import Solutions.Support.MaximumPrinciple

/-! # A local maximum criterion for comparison on closed rectangles -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {a b l r t x L : ℝ} {w : Field}

/-- A differential inequality only at positive spatial local maxima. -/
def BoxTest (a b l r L : ℝ) (w : Field) :=
  ∀ t ∈ Ioo a b, ∀ x ∈ Ioo l r, 0 < w t x → IsLocalMax (w t) x →
    ∃ d, HasDerivAt (fun s => w s x) d t ∧ d ≤ L*w t x

lemma BoxTest.compare (h : BoxTest a b l r L w)
    (hc : ContinuousOn (Function.uncurry w) (Icc a b ×ˢ Icc l r))
    (hi : ∀ x ∈ Icc l r, w a x ≤ 0)
    (hl : ∀ s ∈ Icc a b, w s l ≤ 0) (hr : ∀ s ∈ Icc a b, w s r ≤ 0)
    (ht : t ∈ Icc a b) (hx : x ∈ Icc l r) : w t x ≤ 0 := by
  rcases ht.1.eq_or_lt with e|e
  · exact e ▸ hi _ hx
  have hcont : ContinuousOn (fun s => w s x) (Icc a b) :=
    hc.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hs => ⟨hs,hx⟩)
  have hh := closure_Ioo (e.trans_le ht.2).ne
  refine le_on_closure (f := fun t => w t x) (s := Ioo a b) ?_ (by rw [hh]; exact hcont) continuousOn_const
    (by rwa [hh] : t ∈ closure (Ioo a b))
  intro τ hτ
  change w τ x ≤ 0
  by_contra! hn
  let m (s : ℝ) := Real.exp (-(L+1)*s)
  let f := fun z : ℝ × ℝ => m z.1 * w z.1 z.2
  have hm (s : ℝ) : 0 < m s := Real.exp_pos _
  have hf : ContinuousOn f (Icc a τ ×ˢ Icc l r) :=
    (continuousOn_const.mul continuous_fst.continuousOn).rexp.mul
      (hc.mono (prod_mono (Icc_subset_Icc_right hτ.2.le) Subset.rfl))
  have h₀ : (τ,x) ∈ Icc a τ ×ˢ Icc l r := ⟨right_mem_Icc.mpr hτ.1.le,hx⟩
  obtain ⟨⟨s,y⟩,⟨hs,hy⟩,hmax⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn ⟨_,h₀⟩ hf
  change s ∈ Icc a τ at hs
  change y ∈ Icc l r at hy
  have hs' : s ∈ Icc a b := Icc_subset_Icc_right hτ.2.le hs
  have hp : 0 < w s y := pos_of_mul_pos_right
    ((mul_pos (hm τ) hn).trans_le (hmax h₀)) (hm s).le
  have hsi : s ∈ Ioo a b :=
    ⟨hs.1.lt_of_ne (by rintro rfl; exact hp.not_ge (hi _ hy)),hs.2.trans_lt hτ.2⟩
  have hyi : y ∈ Ioo l r :=
    ⟨hy.1.lt_of_ne (by rintro rfl; exact hp.not_ge (hl _ hs')),
      hy.2.lt_of_ne (by rintro rfl; exact hp.not_ge (hr _ hs'))⟩
  have hsp : IsMaxOn (w s) (Icc l r) y := fun z hz =>
    le_of_mul_le_mul_left (hmax (a := (s,z)) ⟨hs,hz⟩) (hm s)
  obtain ⟨d,hd,he⟩ := h _ hsi _ hyi hp (hsp.isLocalMax (Icc_mem_nhds hyi.1 hyi.2))
  have ht' := left_max_deriv ((((hasDerivAt_id' s).const_mul (-(L+1))).exp).mul hd)
    hsi.1 (fun z hz => hmax (a := (z,y)) ⟨⟨hz.1,hz.2.le.trans hs.2⟩,hy⟩)
  unfold m at *
  linarith only [ht',mul_pos (hm s) hp,mul_le_mul_of_nonneg_left he (hm s).le]

lemma BoxTest.of_subheat (h : SubHeat a b L w) : BoxTest a b l r L w := by
  intro t ht x _ hp hm
  obtain ⟨hc,d,hd,he⟩ := h _ ht _ hp
  exact ⟨d,hd,he.trans (add_le_of_nonpos_left (local_max_second hm hc.continuousAt))⟩

end FrontSelection
