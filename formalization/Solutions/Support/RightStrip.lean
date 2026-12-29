module

public import Solutions.Support.SlopeBarrier

/-! # Uniform upper control through the growing interval of heights -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {S T s L R a b D γ δ m C t y B α k Y : ℝ} {g : Medium} {u : Field} {v X : Scalar}

lemma FrontStrip.closed (h : FrontStrip u X T L R γ D m C)
    (p : Parabolic S T g v u) (hw : SlowWindow S L R) :
    ClosedBranch S T g v u (rightInverse u) (L*T) (R*T) (-(D*T)) (D*T) :=
  ⟨p,mul_pos hw.1 p.scale,mul_le_mul_of_nonneg_right hw.2.2 p.scale.le,h.inv⟩

lemma FrontStrip.sub (h : FrontStrip u X T L R γ D m C)
    (p : Parabolic S T g v u) (hw : SlowWindow S L R)
    (ha : L ≤ a) (hb : b ≤ R) (hd : δ ≤ D) :
    ClosedBranch S T g v u (rightInverse u) (a*T) (b*T) (-(δ*T)) (δ*T) :=
  (h.closed p hw).sub (mul_le_mul_of_nonneg_right ha p.scale.le)
    (mul_le_mul_of_nonneg_right hb p.scale.le) (neg_le_neg (mul_le_mul_of_nonneg_right hd p.scale.le))
    (mul_le_mul_of_nonneg_right hd p.scale.le)

lemma FrontStrip.control (h : FrontStrip u X T L R γ D m C) (hT : 0 < T)
    (ha : L ≤ a) (hb : b ≤ R) (hd : δ ≤ D)
    (ht : t ∈ Icc (a*T) (b*T)) (hy : y ∈ Icc (-(δ*T)) (δ*T)) :
    InvertibleAt u t y ∧ rightSlope u t y ∈ Icc m (C*Real.sqrt (1+|y|)) := by
  have he := h.level _ (Icc_subset_Icc (mul_le_mul_of_nonneg_right ha hT.le)
    (mul_le_mul_of_nonneg_right hb hT.le) ht) _
    (Icc_subset_Icc (neg_le_neg (mul_le_mul_of_nonneg_right hd hT.le))
      (mul_le_mul_of_nonneg_right hd hT.le) hy)
  exact ⟨he.1,he.2.2⟩

lemma UpperRegion.apply_strip {σ : ℝ} (h : UpperRegion g (s-2*σ) (s+2*σ) B α k Y)
    (hs : FrontStrip u X T L R γ D m C)
    (p : Parabolic S T g v u) (hw : SlowWindow S L R)
    (hσ : 0 < σ) (ha : L ≤ s-2*σ) (hb : s+2*σ ≤ R)
    (hd : 2*δ ≤ D) (hδ : 2*δ ≤ k*B^2*σ) (hC : 0 < C)
    (hM : 1 ≤ δ*T)
    (hf : ∀ t y : ℝ, y ≤ δ*T → 2*(δ*T) ≤ k*B^2*(t-(s-2*σ)*T) →
      slopeBarrier B α k Y (3*C*(δ*T)) (2*(δ*T)) ((s-2*σ)*T) t y ≤ B+α+α)
    (hl : ∀ t, t/T ∈ Icc (s-2*σ) (s+2*σ) → InvertibleAt u t Y → rightSlope u t Y ≤ B)
    (ht : |t/T-s| ≤ σ) (hy : y ∈ Icc Y (δ*T)) :
    InvertibleAt u t y ∧ rightSlope u t y ≤ B+α+α := by
  have hT := p.scale
  have hp := zero_lt_one.trans_le hM
  have hY := h.start
  let J := Icc ((s-2*σ)*T) ((s+2*σ)*T)
  have h₁ : Icc Y (2*(δ*T)) ⊆ Icc (-(2*δ*T)) (2*δ*T) := by
    rw [mul_assoc]
    exact Icc_subset_Icc_left (by linarith only [hp,hY])
  have h₂ := (hs.sub p hw ha hb hd).sub le_rfl le_rfl
    (show -(2*δ*T) ≤ Y by rw [mul_assoc]; linarith only [hp,hY]) (mul_assoc _ _ _).symm.le
  have he (r) (hr : r ∈ J) (z) (hz : z ∈ Icc Y (2*(δ*T))) :=
    hs.control hT ha hb hd hr (h₁ hz)
  rw [abs_le] at ht
  have ht₁ := ht.1
  have ht₂ := ht.2
  have ht' : t ∈ J := ⟨(le_div_iff₀ hT).mp (by linarith only [ht₁,hσ]),
    (div_le_iff₀ hT).mp (by linarith only [ht₂,hσ])⟩
  have hy' : y ∈ Icc Y (2*(δ*T)) := ⟨hy.1,by linarith only [hp,hy.2]⟩
  have hm : ∀ r ∈ J, ∀ z ∈ Icc Y (2*(δ*T)), rightSlope u r z ≤ 3*C*(δ*T) :=
    fun r hr z hz => (he r hr z hz).2.2.trans (barrier_pad hC hM hY hz)
  have hj : ∀ r ∈ J, rightSlope u r Y ≤ B :=
    fun r hr => hl _ (physical_closed hT hr)
      (he _ hr _ (left_mem_Icc.mpr (hy'.1.trans hy'.2))).1
  have h₃ := h.compare h₂ (fun _ hr => physical_closed hT hr)
    (by positivity : 0 < 3*C*(δ*T)) hm hj ht' hy'
  refine ⟨(he _ ht' _ hy').1,h₃.trans (hf _ _ hy.2 ?_)⟩
  have h₄ : (s-σ)*T ≤ t := (le_div_iff₀ hT).mp (by linarith only [ht₁])
  have h₅ : σ*T ≤ t-(s-2*σ)*T := by linarith only [h₄]
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hδ hT.le).trans (by
    rw [mul_assoc (k*B^2)]
    exact mul_le_mul_of_nonneg_left h₅ (mul_nonneg h.rate.le (sq_nonneg _)))


lemma CommonPath.right_strip {T : ℕ → ℝ} {u : Fields} {v : Traces}
    (hc : CommonPath S g v u) (ht : RationalLimits v T) (hs : s ∈ Ioo 0 S)
    {η : ℝ} (hη : 0 < η) :
    ∃ Y : ℝ, ∀ᶠ σ in 𝓝[>] (0:ℝ), ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ i in atTop,
      ∀ t : ℝ, |t/T i-s| ≤ σ → ∀ y ∈ Icc Y (δ*T i),
        InvertibleAt (u (T i)) t y ∧ rightSlope (u (T i)) t y ≤ betaStar g s+η := by
  let α := η/3
  let B := betaStar g s+α
  have hα : 0 < α := by unfold α; positivity
  have hB : betaStar g s < B := lt_add_of_pos_right _ hα
  have hp := (hc.1.frozen (Ioo_subset_Icc_self hs)).beta_pos.trans hB
  obtain ⟨k,hk,Y,hY,hy,h⟩ := hc.1.upper_region hs hB hα
  have hl := half_lt_self hs.1
  have hw : SlowWindow S (s/2) S := ⟨half_pos hs.1,hl.le.trans hs.2.le,le_rfl⟩
  obtain ⟨γ,_,D,hD,m,_,C,hC,he⟩ := hc.strip ht hw
  refine ⟨Y,?_⟩
  filter_upwards [h,hc.late_at hs hY hy,double_window (Icc_mem_nhds hl hs.2),
    eventually_mem_nhdsWithin] with σ hσ hh h₀ hσ'
  have h₁ : 0 < σ := hσ'
  have h₂ : s-2*σ ≤ s+2*σ := by linarith
  have ha := (h₀ (left_mem_Icc.mpr h₂)).1
  have hb := (h₀ (right_mem_Icc.mpr h₂)).2
  have h₃ := mul_pos (mul_pos hk (sq_pos_of_pos hp)) h₁
  filter_upwards [Ioo_mem_nhdsGT (lt_min (half_pos hD) (half_pos h₃))] with δ hδ
  obtain ⟨hd,hd'⟩ := lt_min_iff.mp hδ.2
  filter_upwards [he,ht.1.eventually hh,ht.1.eventually (eventually_gt_atTop 0),
    (ht.1.const_mul_atTop hδ.1).eventually (barrier_small hα hC hk)]
    with i hi hj hT h₄ t ht' y hy'
  rw [show betaStar g s+η = B+α+α by unfold B α; ring]
  exact hσ.apply_strip hi (hc.pde hT) hw h₁ ha hb (by linarith only [hd]) (by linarith only [hd'])
    hC h₄.1 (fun t y => h₄.2 B Y _ t y hY.le) hj ht' hy'

end FrontSelection
