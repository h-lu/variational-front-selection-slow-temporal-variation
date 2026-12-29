module

public import Solutions.Support.TestingMass

/-! # From a weighted estimate to a uniform inequality on compact height intervals -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {S T a b t y l r N m B ρ Y H κ A γ L C ε D s σ δ K : ℝ}
    {g : Medium} {v Q χ φ : Scalar} {u X : Field} {one plus : Bool}
local notation "p₁" => branchSlope u X
local notation "Z₁" => signedGap plus p₁ Q
local notation "W₁" => positivePart plus (reciprocal p₁ Q)
local notation "F₁" => testWeight χ φ one N
local notation "M₁" => weightedMass χ φ one N W₁
local notation "R₁" => ratioDrift g T p₁ Q


lemma Admissible.branch_deriv (hg : Admissible S g) (hK : 0 < K) (hm : 0 < m) :
    ∃ D > (0:ℝ), ∀ {T t y : ℝ} {v : Scalar} {u X : Field} {U : Set (ℝ × ℝ)},
      OpenBranch S T g v u X U → (t,y) ∈ U → 2 ≤ t → y ∈ Icc (-K) K →
      m ≤ branchSlope u X t y → |deriv (branchSlope u X t) y| ≤ D := by
  obtain ⟨D,hD,hd⟩ := hg.inverse_bound hK hm
  refine ⟨D,hD,?_⟩
  intro T t y v u X U h h₀ ht hy hp
  have p := h.pde
  have h₁ := hd T p.scale v u p.initial p.solves t ⟨ht,(h.time h₀).2.le⟩ y hy (X t y) hp
  change |dx _ _ _| ≤ _
  rw [h.slope_space h₀]
  exact (le_add_of_nonneg_left (abs_nonneg _)).trans h₁

lemma scalar_lip {f : Scalar} (hd : ∀ z ∈ Icc l r,
    DifferentiableAt ℝ f z ∧ |deriv f z| ≤ D) {x : ℝ} (hx : x ∈ Icc l r) (hy : y ∈ Icc l r) :
    |f y-f x| ≤ D*|y-x| := by
  simpa only [Real.norm_eq_abs] using
    (convex_Icc l r).norm_image_sub_le_of_norm_deriv_le (fun z hz => (hd z hz).1)
      (fun z hz => (Real.norm_eq_abs _).trans_le (hd z hz).2) hx hy

lemma gap_near {p : Field} {d : ℝ} (hD : 0 < D)
    (hd : ∀ z ∈ Icc (-K) K, DifferentiableAt ℝ (p t) z ∧ |deriv (p t) z| ≤ D)
    (hq : ∀ z ∈ Icc (-K) K, DifferentiableAt ℝ Q z ∧ |deriv Q z| ≤ D)
    (he : ε ≤ signedGap plus p Q t y)
    (hδ : 2*D*d ≤ ε/2) (hy : y ∈ Icc (-K) K) {z : ℝ} (hz : z ∈ Icc (-K) K)
    (hz' : z ∈ Icc y (y+d)) :
    ε/2 ≤ signedGap plus p Q t z := by
  have h₁ := scalar_lip hd hy hz
  have h₂ := scalar_lip hq hy hz
  have h₃ : |z-y| ≤ d := by rw [abs_of_nonneg (sub_nonneg.mpr hz'.1)]; linarith only [hz'.2]
  have h₄ : |signedGap plus p Q t z-signedGap plus p Q t y| ≤ ε/2 := by
    rw [signedGap,signedGap,← mul_sub,abs_partSign,sub_sub_sub_comm]
    exact (abs_sub _ _).trans ((add_le_add h₂ h₁).trans (by
      linarith only [hδ,mul_le_mul_of_nonneg_left h₃ hD.le]))
  linarith only [he,(abs_le.mp h₄).1]

def localMassFloor (γ K A B ε : ℝ) :=
  Real.exp (-γ*K)/A * (ε/(B*Real.sqrt (1+K)*B))

namespace KatoRun

variable (h : KatoRun S T g v u X Q a b N m B ρ Y one plus)
    (w : KatoLaw S g χ one m B ρ Y γ κ C A φ)
include h w

lemma mass_floor (hB : 0 < B) (ht : t ∈ Icc a b) (hN : K+1 ≤ N)
    (hy : y ∈ Icc (-K) K) (he : ε ≤ Z₁ t y) :
    localMassFloor γ K A B ε ≤ F₁ y*W₁ t y := by
  have hk := (abs_nonneg y).trans (abs_le.mpr hy)
  have hn : K < N := by linarith
  have hy' := Icc_subset_Icc (neg_le_neg hn.le) hn.le hy
  have hp := (h.drift.2.2.1 _ ht _ hy').1
  have hq := h.drift.2.1 _ hy'
  have hg := w.rate
  have hw : Real.exp (-γ*K) ≤ referenceWeight one γ y := by
    unfold referenceWeight
    split
    · rw [neg_mul,← mul_neg]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy.1 hg.le)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (abs_le.mpr hy) (neg_nonpos.mpr hg.le))
  have ha := w.factor
  have hφ := (div_le_div_of_nonneg_right hw ha.le).trans (w.weights y).2.1
  have hf := w.cutoff.strip_one one (show 1 ≤ y+N by linarith only [hN,hy.1])
    (fun _ => by linarith only [hN,hy.2])
  rw [testWeight,hf,one_mul]
  refine mul_le_mul_of_nonneg_right hφ (le_max_right _ _) |>.trans' ?_
  refine mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity : 0 < B*Real.sqrt (1+K)*B)).mpr ?_)
    (by positivity)
  have h₁ := he.trans (le_max_left _ 0)
  rw [signedGap_max (h.branch.pos ht hy') (h.q_pos _ hy') plus,heightDiffusion] at h₁
  rw [mul_comm _ (B*Real.sqrt (1+K)*B)]
  exact h₁.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (hp.2.trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (add_le_add le_rfl (abs_le.mpr hy))) hB.le)) hq.2
        (h.q_pos _ hy').le (by positivity)) (le_max_right _ _))


lemma mass_segment (hB : 0 < B) (ht : t ∈ Icc a b) (hN : K+1 ≤ N)
    (hlr : l ≤ r) (hl : -K ≤ l) (hr : r ≤ K)
    (he : ∀ y ∈ Icc l r, ε ≤ Z₁ t y) :
    (r-l)*localMassFloor γ K A B ε ≤ M₁ t := by
  have hn : K < N := by linarith only [hN]
  have h₁ := (neg_le_neg hn.le).trans hl
  have h₂ := hr.trans hn.le
  have hc := ((w.cutoff.test_smooth w.smooth one N).continuous.continuousOn).fun_mul
    (slice_cont h.part_cont ht)
  have h₃ := (hc.mono (Icc_subset_Icc h₁ h₂)).intervalIntegrable_of_Icc (μ := volume) hlr
  rw [← smul_eq_mul,← intervalIntegral.integral_const]
  refine (intervalIntegral.integral_mono_on hlr intervalIntegrable_const h₃
    (fun z hz => h.mass_floor w hB ht hN (Icc_subset_Icc hl hr hz) (he z hz))).trans ?_
  refine intervalIntegral.integral_mono_interval h₁ hlr h₂ ?_ (hc.intervalIntegrable_of_Icc h.order)
  exact Eventually.of_forall fun y =>
    mul_nonneg (w.cutoff.test_pos (w.weights y).1 one N) (le_max_right _ _)

end KatoRun


lemma KatoLaw.point_small (w : KatoLaw S g χ one m B ρ Y γ κ C A φ)
    (hg : Admissible S g) (hs : s ∈ Ioo 0 S) (hq : TestingWave g s one Q)
    (hm : 0 < m) (hB : 0 < B)
    (hD : 0 < D) (hd : ∀ y,
      referenceWeight one γ y*(jac y+|deriv Q y|) ≤ D*Real.exp (-γ*|y|))
    (hK : 0 < K) (he : 0 < ε) :
    ∀ᶠ σ in 𝓝[>] (0:ℝ), ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ T : ℝ in atTop,
      ∀ {t : ℝ} {v : Scalar} {u X : Field} {plus : Bool},
      KatoRun S T g v u X Q ((s-σ)*T) ((s+σ)*T) (δ*T) m B ρ Y one plus →
      2 ≤ t → |t/T-s| ≤ σ/2 → ∀ y ∈ Icc (-K) K,
        signedGap plus (branchSlope u X) Q t y < ε := by
  have hf := hg.frozen (Ioo_subset_Icc_self hs)
  obtain ⟨m',hm',hl⟩ := hq.floor
  obtain ⟨L,hL,h₁⟩ := hq.ode.choose_spec.deriv_bound hf hm' hl
  obtain ⟨J,hJ,h₂⟩ := hg.branch_deriv (K := K+1) (by positivity) hm
  let R := L+J
  have hR : 0 < R := add_pos hL hJ
  obtain ⟨d,h₀,hr⟩ := exists_between (lt_min one_pos (div_pos (half_pos he)
    (show 0 < 2*R by positivity)))
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp hr
  have h₅ : 2*R*d ≤ ε/2 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 2*R)).mp h₄.le
  have ha := w.factor
  have he' : 0 < d*localMassFloor γ (K+1) A B (ε/2) := by unfold localMassFloor; positivity
  filter_upwards [w.mass_small hg hs hq hD hd he',eventually_mem_nhdsWithin] with σ hσ hσ'
  filter_upwards [hσ,eventually_mem_nhdsWithin] with δ hδ hδ'
  have hδ₀ : 0 < δ := hδ'
  filter_upwards [hδ,eventually_gt_atTop (0:ℝ),
    (tendsto_id.const_mul_atTop hδ₀).eventually (eventually_ge_atTop (K+1+1))]
    with T hT' hT hN t v u X plus h ht ht' y hy
  have ht₁ := (middle_window hT hσ' ht').1
  have ht₂ := Ioo_subset_Icc_self ht₁
  have hN' : K+1 < δ*T := lt_of_lt_of_le (lt_add_one _) hN
  have hp (z : ℝ) (hz : z ∈ Icc (-(K+1)) (K+1)) :
      DifferentiableAt ℝ (branchSlope u X t) z ∧ |deriv (branchSlope u X t) z| ≤ R := by
    have hz' : z ∈ Ioo (-(δ*T)) (δ*T) :=
      ⟨(neg_lt_neg hN').trans_le hz.1,hz.2.trans_lt hN'⟩
    have hb := h.branch.interior
    have hu := (h.drift.2.2.1 _ ht₂ _ (Ioo_subset_Icc_self hz')).1.1
    exact ⟨(hb.smooth ⟨ht₁,hz'⟩).differentiableAt (by decide),
      (h₂ hb ⟨ht₁,hz'⟩ ht hz hu).trans (le_add_of_nonneg_left hL.le)⟩
  have hq' (z : ℝ) (_ : z ∈ Icc (-(K+1)) (K+1)) :
      DifferentiableAt ℝ Q z ∧ |deriv Q z| ≤ R :=
    ⟨(hq.ode.choose_spec.2 z).differentiableAt,(h₁ _).trans (le_add_of_nonneg_right hJ.le)⟩
  have hl' : -(K+1) ≤ y := by linarith only [hy.1]
  have hr' : y+d ≤ K+1 := by linarith only [hy.2,h₃]
  have hd' := (le_add_of_nonneg_right h₀.le : y ≤ y+d)
  by_contra! he''
  refine (hT' h ht').not_ge ?_
  have h₆ := h.mass_segment w hB ht₂ hN hd' hl' hr'
    (fun z hz => gap_near hR hp hq' he'' h₅ ⟨hl',hd'.trans hr'⟩ (Icc_subset_Icc hl' hr' hz) hz)
  rwa [add_sub_cancel_left] at h₆

lemma Admissible.test_wave (hg : Admissible S g) (hs : s ∈ Ioo 0 S)
    (hq : TestingWave g s one Q) (hm : 0 < m) (hB : 0 < B) (hr : 0 < ρ) (hY : 0 < Y)
    (hK : 0 < K) (he : 0 < ε) :
    ∀ᶠ σ in 𝓝[>] (0:ℝ), ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ T : ℝ in atTop,
      ∀ {t : ℝ} {v : Scalar} {u X : Field} {plus : Bool},
      KatoRun S T g v u X Q ((s-σ)*T) ((s+σ)*T) (δ*T) m B ρ Y one plus →
      2 ≤ t → |t/T-s| ≤ σ/2 → ∀ y ∈ Icc (-K) K,
        signedGap plus (branchSlope u X) Q t y < ε := by
  obtain ⟨χ,hχ⟩ := cutoff_nonempty
  obtain ⟨γ,⟨κ,C,A,φ,w⟩,D,hD,hd⟩ :=
    ((hg.kato_law hχ one hm hB hr hY).and (hq.small_exponents (hg.frozen
      (Ioo_subset_Icc_self hs)))).exists
  exact w.point_small hg hs hq hm hB hD hd hK he

end FrontSelection
