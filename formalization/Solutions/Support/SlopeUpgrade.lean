module

public import Solutions.Support.ObservedLimit
public import Solutions.Support.SlopeSecond

/-! # Local interpolation and passage from rational subsequences to all scales -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

lemma derivative_tolerance {K ε D : ℝ} {Q : Scalar}
    (hQ : ContDiff ℝ 2 Q) (hD : 0 < D) (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ p : Scalar, (∀ z ∈ Icc (-(K+1)) (K+1),
      ContDiffAt ℝ 2 p z ∧ |deriv (deriv p) z| ≤ D ∧ |p z-Q z| < δ) →
      ∀ y ∈ Icc (-K) K, |p y-Q y|+|deriv p y-deriv Q y| < ε := by
  let I := Icc (-(K+1)) (K+1)
  have hc := (hQ.deriv' (n := 1)).continuous_deriv le_rfl
  obtain ⟨M,hM⟩ := (show IsCompact I from isCompact_Icc).exists_bound_of_continuousOn hc.continuousOn
  let L := D+|M|
  have hL : 0 < L := by unfold L; positivity
  obtain ⟨d,hd,hd'⟩ := exists_between (lt_min one_pos (div_pos (by positivity : 0 < ε/4) hL))
  obtain ⟨hd₁,hd₂⟩ := lt_min_iff.mp hd'
  have h₁ : L*d < ε/4 := by rw [mul_comm]; exact (lt_div_iff₀ hL).mp hd₂
  refine ⟨ε/8*d,by positivity,fun p hp y hy => ?_⟩
  have h₀ := lt_add_of_pos_right y hd
  have h₂ : Icc y (y+d) ⊆ I := Icc_subset_Icc (by linarith [hy.1]) (by linarith [hy.2])
  have hy' := h₂ (left_mem_Icc.mpr h₀.le)
  have hy'' := h₂ (right_mem_Icc.mpr h₀.le)
  have h₃ (z) (hz : z ∈ I) : DifferentiableAt ℝ p z := (hp z hz).1.differentiableAt (by decide)
  have h₄ := hQ.differentiable (by decide)
  have hf : DifferentiableOn ℝ (fun z => p z-Q z) (Icc y (y+d)) :=
    fun _ hz => ((h₃ _ (h₂ hz)).fun_sub (h₄ _)).differentiableWithinAt
  obtain ⟨z,hz,he⟩ := exists_deriv_eq_slope _ h₀ hf.continuousOn (hf.mono Ioo_subset_Icc_self)
  have hz' := h₂ (Ioo_subset_Icc_self hz)
  rw [deriv_fun_sub (h₃ _ hz') (h₄ _),add_sub_cancel_left] at he
  have h₅ : |deriv p z-deriv Q z| < ε/4 := by
    rw [he,abs_div,abs_of_pos hd,div_lt_iff₀ hd]
    apply (abs_sub _ _).trans_lt
    linarith only [(hp y hy').2.2,(hp _ hy'').2.2]
  have h₆ := scalar_lip (f := deriv p) (D := D) (fun x hx =>
    ⟨((hp x hx).1.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero,(hp x hx).2.1⟩)
    hz' hy'
  have h₇ := scalar_lip (f := deriv Q) (D := |M|) (fun x hx =>
    ⟨(hQ.deriv' (n := 1)).differentiable one_ne_zero _,
      (Real.norm_eq_abs _).symm.trans_le ((hM x hx).trans (le_abs_self _))⟩) hz' hy'
  have h₈ : |y-z| ≤ d := by rw [abs_of_neg (sub_neg.mpr hz.1)]; linarith only [hz.2]
  have h₉ := (mul_le_mul_of_nonneg_left h₈ hL.le).trans_lt h₁
  unfold L at h₉
  have h₁₀ := (hp y hy').2.2.trans (mul_lt_of_lt_one_right (by positivity) hd₁)
  rw [← lt_sub_iff_add_lt',abs_lt]
  constructor <;> linarith only [h₁₀,hε,h₉,(abs_lt.mp h₅).1,(abs_lt.mp h₅).2,
    (abs_le.mp h₆).1,(abs_le.mp h₆).2,(abs_le.mp h₇).1,(abs_le.mp h₇).2,abs_nonneg (p y-Q y)]


variable {S s γ D m C K ε d c Y ρ : ℝ} {g : Medium} {v : Traces} {u : Fields}
    {T t : ℕ → ℝ} {Q : Scalar} {one plus : Bool}
local notation "X" => upperPath g v
local notation "c₀" => deriv X s
local notation "P₀" => frozenSlope g s c₀
local notation "p₀" => fun i => rightSlope (u (T i))
local notation "n₀" => nuMinus (growth g) s c₀

namespace ObservedStrip
variable (h : ObservedStrip S g v u T t s γ D m C)
include h

lemma c1_limit (hK : 0 < K) (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ y ∈ Icc (-K) K, InvertibleAt (u (T i)) (t i) y ∧
      DifferentiableAt ℝ (p₀ i (t i)) y ∧
      |p₀ i (t i) y-P₀ y|+|deriv (p₀ i (t i)) y-deriv P₀ y| < ε := by
  have hK' := (by positivity : 0 < K+1)
  have hC := h.cap
  have hB : 0 < C*Real.sqrt (1+(K+1)) := by positivity
  obtain ⟨M,hM,h₁⟩ := h.path.1.branch_second hK' h.floor hB
  obtain ⟨δ,hδ,h₂⟩ := derivative_tolerance (K := K) ((h.frozen.slope h.speed).c2 h.frozen) hM hε
  filter_upwards [h.rect (K+1),h.limit hK' hδ,h.late.eventually (eventually_ge_atTop 3)]
    with i hi hj ht
  have h₃ := h₂ (p₀ i (t i)) (by
    intro z hz
    obtain ⟨hu,_,hl,hr⟩ := hi.2 _ hz
    refine ⟨hi.1.smooth hu,h₁ hi.1 hu ht hz ⟨hl,hr.trans ?_⟩,hj _ hz⟩
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (add_le_add le_rfl (abs_le.mpr hz))) hC.le)
  intro y hy
  have h₄ := hi.2 _ (Icc_subset_Icc (neg_le_neg (le_add_of_nonneg_right zero_le_one))
    (le_add_of_nonneg_right zero_le_one) hy)
  exact ⟨h₄.2.1,(hi.1.smooth h₄.1).differentiableAt (by decide),h₃ _ hy⟩

end ObservedStrip

lemma CommonPath.of_observed (hc : CommonPath S g v u) (hs : s ∈ Ioo 0 S)
    (hd : DifferentiableAt ℝ X s) (ho : Observes T t s) {P : ℝ → ℝ → Prop}
    (he : ∀ {T t γ D m C}, ObservedStrip S g v u T t s γ D m C →
      ∀ᶠ i in atTop, P (T i) (t i)) : ∀ᶠ i in atTop, P (T i) (t i) := by
  by_contra h
  obtain ⟨j,hj,h₁⟩ := exists_seq_forall_of_frequently (not_eventually.mp h)
  obtain ⟨φ,hφ,ht⟩ := rational_subseq v (ho.1.comp hj)
  have h₂ : Observes ((T ∘ j) ∘ φ) ((t ∘ j) ∘ φ) s :=
    ⟨ht.1,ho.2.comp (hj.comp hφ.tendsto_atTop)⟩
  obtain ⟨γ,_,D,hD,m,hm,C,hC,h₃⟩ := hc.strip ht
    ⟨half_pos hs.1,(half_lt_self hs.1).le.trans hs.2.le,le_rfl⟩
  have hh : ObservedStrip S g v u ((T ∘ j) ∘ φ) ((t ∘ j) ∘ φ) s γ D m C :=
    ⟨hc,ht,h₂,hs,hd,hD,hm,hC,h₃⟩
  obtain ⟨i,hi⟩ := (he hh).exists
  exact h₁ (φ i) hi

end FrontSelection
