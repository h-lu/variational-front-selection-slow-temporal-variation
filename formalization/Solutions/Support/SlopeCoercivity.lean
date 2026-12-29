module

public import Solutions.Support.Admissible

/-! # One amplitude weight uniform across zero-growth intervals -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

lemma positive_combination {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsCompact s) {f g : X → ℝ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s)
    (hp : ∀ x ∈ s, 0 ≤ g x) (hz : ∀ x ∈ s, g x = 0 → 0 < f x) :
    ∃ L > (0:ℝ), ∃ m > (0:ℝ), ∀ x ∈ s, m ≤ f x + L*g x := by
  let P := fun t : Set X => ∃ L > (0:ℝ), ∃ m > (0:ℝ),
    ∀ x ∈ t, x ∈ s → m ≤ f x + L*g x
  have h : P s := by
    refine hs.induction_on (p := P) ?_ ?_ ?_ ?_
    · exact ⟨1,one_pos,1,one_pos,by simp⟩
    · rintro t u htu ⟨L,hL,m,hm,h⟩
      exact ⟨L,hL,m,hm,fun x hx => h x (htu hx)⟩
    · rintro t u ⟨L,hL,m,hm,h⟩ ⟨L',hL',m',hm',h'⟩
      refine ⟨max L L',lt_max_of_lt_left hL,min m m',lt_min hm hm',?_⟩
      rintro x (hx|hx) hsx
      · exact ((min_le_left _ _).trans (h x hx hsx)).trans
          (add_le_add_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (hp _ hsx)) _)
      exact ((min_le_right _ _).trans (h' x hx hsx)).trans
        (add_le_add_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (hp _ hsx)) _)
    intro x hx
    have hl : ∃ L > (0:ℝ), 0 < f x + L*g x := by
      rcases (hp x hx).eq_or_lt with he|he
      · exact ⟨1,one_pos,by simpa [← he] using hz x hx he.symm⟩
      refine ⟨(|f x|+1)/g x,by positivity,?_⟩
      rw [div_mul_cancel₀ _ he.ne']
      linarith [neg_le_abs (f x)]
    obtain ⟨L,hL,hl⟩ := hl
    obtain ⟨m,hm,hm'⟩ := exists_between hl
    have hc := (hf x hx).tendsto.add ((hg x hx).tendsto.const_mul L)
    exact ⟨{y | m < f y + L*g y},hc.eventually (lt_mem_nhds hm'),L,hL,m,hm,
      fun _ hy _ => le_of_lt hy⟩
  obtain ⟨L,hL,m,hm,h⟩ := h
  exact ⟨L,hL,m,hm,fun x hx => h x hx hx⟩

lemma Admissible.slope_weight {S : ℝ} {g : Medium} (hg : Admissible S g) :
    ∃ L > (0:ℝ), ∃ m > (0:ℝ), ∀ s ∈ Icc 0 S, ∀ z ∈ unitI,
      m ≤ derivWithin (g s) unitI z + L*g s z := by
  have hz : ∀ p ∈ Icc 0 S ×ˢ unitI, Function.uncurry g p = 0 →
      0 < derivWithin (g p.1) unitI p.2 := by
    rintro ⟨s,z⟩ ⟨hs,hz⟩ he
    rcases hz.1.eq_or_lt with rfl|h
    · exact (hg.2.1 _ hs).2.2.2 he
    exact ((hg.2.1 s hs).2.1 z ⟨h,hz.2⟩).ne' he |>.elim
  obtain ⟨L,hL,m,hm,h⟩ := positive_combination (isCompact_Icc.prod isCompact_Icc)
    hg.deriv_continuous hg.continuous (fun _ hp => hg.nonneg hp.1 hp.2) hz
  exact ⟨L,hL,m,hm,fun s hs z hu => h (s,z) ⟨hs,hu⟩⟩

end FrontSelection
