module

public import Solutions.Support.TestingWave

/-! # An integrable envelope for the differentiated frozen defect -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {S s r T t N m γ D E : ℝ} {g : Medium} {Q : Scalar} {one : Bool}

lemma Admissible.small_jets (hg : Admissible S g) (hs : s ∈ Ioo 0 S) (he : 0 < E) :
    ∀ᶠ r in 𝓝 s, ∀ u ∈ unitI, |g r u-g s u| ≤ E ∧
      |derivWithin (g r) unitI u-derivWithin (g s) unitI u| ≤ E := by
  obtain ⟨ζ,hζ,C,_,h⟩ := hg.2.2
  have ht : Tendsto (fun r => C*|r-s|^ζ) (𝓝 s) (𝓝 0) := by
    simpa [Real.zero_rpow hζ.1.ne'] using
      ((((tendsto_id (x := 𝓝 s)).sub_const s).abs.rpow_const (Or.inr hζ.1.le)).const_mul C)
  filter_upwards [ht.eventually (gt_mem_nhds he),Icc_mem_nhds hs.1 hs.2] with r hr hr' u hu
  have hj := h r hr' s (Ioo_subset_Icc_self hs)
  exact ⟨by simpa [jet] using (hj 0 (by decide) _ hu).trans hr.le,
    by simpa [jet] using (hj 1 (by decide) _ hu).trans hr.le⟩

lemma exp_abs_integral (hg : 0 < γ) (hN : 0 ≤ N) :
    (∫ y in -N..N, Real.exp (-γ*|y|)) ≤ 2/γ := by
  have hi : Continuous (fun y => Real.exp (-γ*|y|)) := by fun_prop
  have hl : (∫ y in -N..0, Real.exp (-γ*|y|)) ≤ 1/γ := by
    rw [intervalIntegral.integral_of_le (neg_nonpos.mpr hN)]
    have he : (∫ y in Ioc (-N) 0, Real.exp (-γ*|y|)) = ∫ y in Ioc (-N) (0:ℝ), Real.exp (γ*y) :=
      setIntegral_congr_fun measurableSet_Ioc (fun _ hy => by rw [abs_of_nonpos hy.2,neg_mul_neg])
    rw [he]
    have h := setIntegral_mono_set (integrableOn_exp_mul_Iic hg 0)
      (Eventually.of_forall fun _ => (Real.exp_pos _).le) (s := Ioc (-N) 0)
      (Eventually.of_forall fun _ hy => hy.2)
    rw [integral_exp_mul_Iic hg] at h
    simpa using h
  have hr : (∫ y in (0:ℝ)..N, Real.exp (-γ*|y|)) ≤ 1/γ := by
    rw [intervalIntegral.integral_of_le hN]
    have he : (∫ y in Ioc (0:ℝ) N, Real.exp (-γ*|y|)) = ∫ y in Ioc (0:ℝ) N, Real.exp (-γ*y) :=
      setIntegral_congr_fun measurableSet_Ioc (fun _ hy => by rw [abs_of_nonneg hy.1.le])
    rw [he]
    have h := setIntegral_mono_set (integrableOn_exp_mul_Ioi (neg_neg_of_pos hg) 0)
      (Eventually.of_forall fun _ => (Real.exp_pos _).le) (s := Ioc 0 N)
      (Eventually.of_forall fun _ hy => hy.1)
    rw [integral_exp_mul_Ioi (neg_neg_of_pos hg)] at h
    simpa using h
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hi.intervalIntegrable _ (0:ℝ)) (hi.intervalIntegrable 0 _)]
  exact (add_le_add hl hr).trans_eq (by ring)

namespace TestingWave
variable (h : TestingWave g s one Q)
include h

lemma source_eq (hg : Admissible S g) (hs : s ∈ Ioo 0 S) (hT : 0 < T)
    (ht : t ∈ Ioc 0 (S*T)) (y : ℝ) :
    slopeSource g T Q t y =
      (derivWithin (g (t/T)) unitI (logistic y)-derivWithin (g s) unitI (logistic y))*
        (-jac y)/Q y - (g (t/T) (logistic y)-g s (logistic y))*deriv Q y/(Q y)^2 := by
  have hf := h.smooth (hg.frozen (Ioo_subset_Icc_self hs))
  have h₀ : heightSpeedAt g s Q = fun _ => h.ode.choose := by
    ext z
    rw [heightSpeedAt,(h.ode.choose_spec.2 _).deriv]
    ring
  have h₁ : slopeSource g 1 Q s y = 0 := by simp [slopeSource,h₀]
  have hq := h.pos y
  rw [hg.source_formula hT ht hf hq]
  rw [hg.source_formula zero_lt_one (by simpa using Ioo_subset_Ioc_self hs) hf hq,div_one] at h₁
  field_simp at h₁ ⊢
  linarith only [h₁]


lemma source_small (hg : Admissible S g) (hs : s ∈ Ioo 0 S)
    (hm : 0 < m) (hl : ∀ y, m ≤ Q y) (he : 0 < E) :
    ∀ᶠ σ in 𝓝[>] (0:ℝ), ∀ {T t : ℝ}, 0 < T → t ∈ Ioc 0 (S*T) →
      t/T ∈ Icc (s-σ) (s+σ) → ∀ y, |slopeSource g T Q t y| ≤
        E*(1/m+1/m^2)*(jac y+|deriv Q y|) := by
  filter_upwards [small_window (hg.small_jets hs he)] with σ hσ T t hT ht hs' y
  obtain ⟨h₁,h₂⟩ := hσ hs' _ (logistic_unit y)
  have hj := jac_pos y
  have hq := h.pos y
  rw [h.source_eq hg hs hT ht]
  apply (abs_sub _ _).trans
  rw [abs_div,abs_div,abs_mul,abs_mul,abs_neg,abs_of_pos hj,abs_of_pos hq,abs_of_pos (sq_pos_of_pos hq)]
  refine (add_le_add (div_le_div₀ (mul_nonneg he.le hj.le)
    (mul_le_mul_of_nonneg_right h₂ hj.le) hm (hl _))
      (div_le_div₀ (mul_nonneg he.le (abs_nonneg (deriv Q y)))
        (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _)) (sq_pos_of_pos hm)
        (pow_le_pow_left₀ hm.le (hl _) 2))).trans ?_
  exact le_of_sub_nonneg (by
    ring_nf
    positivity)

lemma source_integral {B ρ Y κ A C ε : ℝ} {χ φ : Scalar}
    (hg : Admissible S g) (hs : s ∈ Ioo 0 S)
    (w : KatoLaw S g χ one m B ρ Y γ κ C A φ)
    (hD : 0 < D) (hd : ∀ y,
      referenceWeight one γ y*(jac y+|deriv Q y|) ≤ D*Real.exp (-γ*|y|)) (he : 0 < ε) :
    ∀ᶠ σ in 𝓝[>] (0:ℝ), ∀ {T t N : ℝ}, 0 < T → t ∈ Ioc 0 (S*T) →
      t/T ∈ Icc (s-σ) (s+σ) → 0 ≤ N →
      (∫ y in -N..N, φ y*|slopeSource g T Q t y|) ≤ ε := by
  obtain ⟨m',hm,hl⟩ := h.floor
  have ha := w.factor
  have hγ := w.rate
  let L := 1/m'+1/m'^2
  have hL : 0 < L := by unfold L; positivity
  let E := ε/(A*L*D*(2/γ))
  have hE : 0 < E := by unfold E; positivity
  filter_upwards [h.source_small hg hs hm hl hE] with σ hσ T t N hT ht hs' hN
  have hor := neg_le_self hN
  have hq := h.smooth (hg.frozen (Ioo_subset_Icc_self hs))
  have hi : ContinuousOn (slopeSource g T Q t) (Icc (-N) N) :=
    slice_cont (hg.source_cont hT ht.1 ht.2 hq (fun y _ => h.pos y)) (left_mem_Icc.mpr le_rfl)
  have hj : Continuous (fun y => A*E*L*D*Real.exp (-γ*|y|)) := by fun_prop
  refine (intervalIntegral.integral_mono_on hor
    ((w.smooth.continuous.continuousOn.fun_mul hi.abs).intervalIntegrable_of_Icc hor)
    (hj.intervalIntegrable _ _) ?_).trans ?_
  · intro y _
    refine (mul_le_mul (w.weights y).2.2 (hσ hT ht hs' y)
      (abs_nonneg _) (mul_pos ha (reference_pos _ _ _)).le).trans ?_
    change _*(E*L*_) ≤ _
    calc
      _ = A*E*L*(referenceWeight one γ y*(jac y+|deriv Q y|)) := by ring
      _ ≤ _ := by
        rw [mul_assoc (A*E*L) D]
        exact mul_le_mul_of_nonneg_left (hd _) (by positivity)
  rw [intervalIntegral.integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (exp_abs_integral hγ hN) (by positivity : 0 ≤ A*E*L*D)).trans_eq ?_
  unfold E
  field_simp

end TestingWave

end FrontSelection
