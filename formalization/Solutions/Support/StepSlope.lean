module

public import Solutions.Support.StepTrial
public import Solutions.Support.InteriorBounds

/-! # A uniform lower slope bound for a step -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {S T K m L t a C D E : ℝ} {g : Medium} {u : Field} {F : Scalar}

namespace StepTrial
variable (q : StepTrial S K g F m) (p : Parabolic S T g step u)
include p q

lemma short (hF : ReactionLaw S L (extendedReaction g))
    (he : K = (Real.exp L)^2*Real.sqrt (4*Real.pi))
    (ht : t ∈ Ioc 0 (S*T)) (hl : t ≤ 1) (x : ℝ) :
    0 ≤ slopeDefect u F t x := by
  have h := (q.upper _ (p.step_mem ht x)).trans (he.symm ▸ p.step_factor hF ht hl x :
    u t x*(1-u t x) ≤ K*(-dx u t x))
  rw [mul_comm K] at h
  have hK : 0 < K := by rw [he]; positivity
  exact sub_nonneg.mpr (le_of_mul_le_mul_right h hK)

lemma subheat (hc : ∀ z ∈ unitI, |F z| ≤ C)
    (hd : ∀ z ∈ unitI, |deriv (deriv F) z| ≤ D)
    (he : ∀ s ∈ Icc 0 S, ∀ z ∈ unitI, |reactionD g s z| ≤ E) :
    SubHeat 1 (S*T) (E+D*(2*C)) (fun t x => -slopeDefect u F t x) := by
  intro t ht x h
  have ht' : t ∈ Ioo 0 (S*T) := ⟨zero_lt_one.trans ht.1,ht.2⟩
  have ht₀ := Ioo_subset_Ioc_self ht'
  have hs := div_mem_window p.scale (Ioc_subset_Icc_self ht₀)
  have hz := p.step_mem ht₀ x
  have hz' := Ioo_subset_Icc_self hz
  have hpos := q.positive hz
  obtain ⟨h₂,_,hw,_⟩ := p.identities q.smooth ht' hz hpos.ne'
  refine ⟨h₂.neg,_,hw.neg,?_⟩
  have hneg : dxx (fun t x => -slopeDefect u F t x) t x = -dxx (slopeDefect u F) t x := by
    change deriv (deriv (fun y => -slopeDefect u F t y)) x =
      -deriv (deriv (slopeDefect u F t)) x
    simp
  have hl : |slopeDefect u F t x + 2*F (u t x)| ≤ 2*C := by
    have hdx := p.step_neg ht₀ x
    rw [abs_le]
    simp only [slopeDefect,neg_pos] at h ⊢
    constructor <;> linarith [(le_abs_self _).trans (hc _ hz')]
  have hD := hd _ hz'
  have hd' := mul_le_mul hD hl (abs_nonneg _) ((abs_nonneg _).trans hD)
  rw [← abs_mul] at hd'
  have hd'' := (le_abs_self _).trans hd'
  have hr := (le_abs_self _).trans (he _ hs _ hz')
  have h₄ := mul_le_mul_of_nonneg_right (add_le_add hr hd'') (le_of_lt h)
  have h₅ := mul_nonneg (sq_nonneg (F (u t x))) (q.source _ hs _ hz)
  rw [hneg,(p.reaction_at ht₀ hz).deriv]
  linarith only [h₄,h₅]

lemma global (hF : ReactionLaw S L (extendedReaction g))
    (he : K = (Real.exp L)^2*Real.sqrt (4*Real.pi))
    (ht : t ∈ Ioc 0 (S*T)) (x : ℝ) :
    0 ≤ slopeDefect u F t x := by
  rcases le_total t 1 with hl | hl
  · exact q.short p hF he ht hl x
  obtain ⟨C,hC,hc⟩ := bound_amplitude q.smooth.continuous.continuousOn
  obtain ⟨D,hD,hd⟩ := bound_amplitude ((q.smooth.deriv' (n := 1)).continuous_deriv le_rfl).continuousOn
  obtain ⟨E,hE,he'⟩ := field_bound p.adm.reactD_cont
  have hsub : Icc 1 (S*T) ×ˢ (univ : Set ℝ) ⊆ Ioc 0 (S*T) ×ˢ univ :=
    fun _ h => ⟨⟨zero_lt_one.trans_le h.1.1,h.1.2⟩,h.2⟩
  have hcon : ContinuousOn (Function.uncurry fun t x => -slopeDefect u F t x)
      (Icc 1 (S*T) ×ˢ univ) := by
    exact ((ContinuousOn.mono p.first.data.cont hsub).neg.sub
      (q.smooth.continuous.comp_continuousOn (ContinuousOn.mono p.joint hsub))).neg
  refine neg_nonpos.mp ((q.subheat p hc hd he').compare zero_le_one (by positivity)
    hcon (M := C) ?_ ?_ ⟨hl,ht.2⟩ x)
  · intro s hs y
    have h : s ∈ Ioc 0 (S*T) := ⟨zero_lt_one.trans_le hs.1,hs.2⟩
    have he₀ := (le_abs_self _).trans (hc _ (Ioo_subset_Icc_self (p.step_mem h y)))
    simp only [slopeDefect]
    linarith [p.step_neg h y]
  exact fun y => neg_nonpos.mpr (q.short p hF he ⟨one_pos,hl.trans ht.2⟩ le_rfl y)

lemma at_height (hF : ReactionLaw S L (extendedReaction g))
    (he : K = (Real.exp L)^2*Real.sqrt (4*Real.pi))
    (ht : t ∈ Ioc 0 (S*T)) {x y : ℝ} (hx : u t x = logistic y) :
    m ≤ slopeAt u t x y := by
  rw [slopeAt,le_div_iff₀ (jac_pos y)]
  have h := sub_nonneg.mp (q.global p hF he ht x)
  rw [hx] at h
  exact (q.lower _ (logistic_mem _)).trans h

end StepTrial

end FrontSelection
