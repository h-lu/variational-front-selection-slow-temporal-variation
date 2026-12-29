module

public import Solutions.Support.BandInverse
public import Solutions.Support.FrontDecrease

/-! # Uniform inversion on compact slow-time windows -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

structure FrontStrip (w : Field) (X : Scalar) (T L R γ δ m C : ℝ) : Prop where
  inv : InverseOn w (rightInverse w) (Icc (L*T) (R*T) ×ˢ Icc (-(δ*T)) (δ*T))
  neg : ∀ t ∈ Icc (L*T) (R*T), ∀ x, |x/T-X (t/T)| ≤ γ → dx w t x < 0
  level : ∀ t ∈ Icc (L*T) (R*T), ∀ y ∈ Icc (-(δ*T)) (δ*T),
    InvertibleAt w t y ∧ |rightInverse w t y/T-X (t/T)| ≤ γ ∧
    rightSlope w t y ∈ Icc m (C*Real.sqrt (1+|y|))

lemma scaled_band {T x c γ : ℝ} (hT : 0 < T) :
    |x/T-c| ≤ γ ↔ x ∈ Icc ((c-γ)*T) ((c+γ)*T) := by
  rw [abs_le,mem_Icc,← le_div_iff₀ hT,← div_le_iff₀ hT]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

variable {S L R : ℝ} {g : Medium} {v : Traces} {u : Fields} {T : ℕ → ℝ}

local notation "X" => upperPath g v

lemma CommonPath.strip (hc : CommonPath S g v u) (ht : RationalLimits v T)
    (hw : SlowWindow S L R) :
    ∃ γ > (0:ℝ), ∃ δ > (0:ℝ), ∃ m > (0:ℝ), ∃ C > (0:ℝ),
      ∀ᶠ i in atTop, FrontStrip (u (T i)) X (T i) L R γ δ m C := by
  have hL := hw.1
  have hR := hw.2.1
  have hS := hw.2.2
  obtain ⟨E⟩ := ExteriorWindow.exists_window hc ht
    (show SlowWindow S (L/2) R from ⟨half_pos hL,(half_lt_self hL).le.trans hR,hS⟩)
  obtain ⟨γ,hγ,hγ',m,hm,hd⟩ := E.decrease (half_lt_self hL)
  obtain ⟨c,hc',h₁⟩ := E.far_small hγ hγ'
  have hL' := show L ∈ Ioc 0 S from ⟨hL,hR.trans hS⟩
  have hp := E.path_pos hL'
  obtain ⟨ε,hε,hε'⟩ := exists_between (lt_min hp (half_pos hγ))
  obtain ⟨he,he'⟩ := lt_min_iff.mp hε'
  obtain ⟨δ,hδ,hδ'⟩ := exists_between (lt_min hc' (mul_pos hm (half_pos hγ)))
  obtain ⟨h₂,h₃⟩ := lt_min_iff.mp hδ'
  obtain ⟨K,hF⟩ := hc.1.extension
  have hK := gradientConstant_pos hF.pos
  refine ⟨γ,hγ,δ,hδ,m,hm,4*gradientConstant K,by positivity,?_⟩
  filter_upwards [hd,E.strict_range,h₁,ht.1.eventually (logistic_floor hδ h₂),
    ht.1.eventually (hc.filling hw hε (by norm_num : (0:ℝ) < 1/2)),
    (ht.1.const_mul_atTop hL).eventually (eventually_ge_atTop 1),
    ht.1.eventually (eventually_gt_atTop 0)] with i hi hu hj h₄ h₅ h₆ hT
  let J := Icc (L*T i) (R*T i)
  let B := Icc (-(δ*T i)) (δ*T i)
  let l := fun t => (X (t/T i)-γ)*T i
  let r := fun t => (X (t/T i)+γ)*T i
  have p := hc.pde hT
  have hJ : J ⊆ Ioc 0 (S*T i) := fun _ h => ⟨(mul_pos hL hT).trans_le h.1,
    h.2.trans (mul_le_mul_of_nonneg_right hS hT.le)⟩
  have hcX : ContinuousOn (fun t => X (t/T i)) J := hc.cont.comp
    (continuousOn_id.div_const _) (fun _ h => div_mem_window hT (Ioc_subset_Icc_self (hJ h)))
  have hb (t : ℝ) (h : t ∈ J) : DecreaseOn (u (T i)) t (l t) (r t) m := by
    refine ⟨hm,p.path.diff (hJ h),hu _ (hJ h),?_⟩
    intro x hx
    simpa only [div_mul_cancel₀ _ hT.ne'] using hi _ (physical_closed hT h) _ ((scaled_band hT).mpr hx)
  have hv (t : ℝ) (h : t ∈ J) (y : ℝ) (hy : y ∈ B) :
      InvertibleAt (u (T i)) t y ∧ rightInverse (u (T i)) t y ∈ Ioo (l t) (r t) ∧
      m ≤ rightSlope (u (T i)) t y := by
    have hs := physical_closed hT h
    have hs' := Icc_subset_Icc_left (half_lt_self hL).le hs
    have h₇ := hc.strict.monotoneOn (Ioc_subset_Icc_self hL')
      (Ioc_subset_Icc_self (E.window hs')) hs.1
    let x := (X (t/T i)-ε)*T i
    have hx : x ∈ Icc (l t) (r t) :=
      ⟨mul_le_mul_of_nonneg_right (by linarith only [he',hγ]) hT.le,
        mul_le_mul_of_nonneg_right (by linarith only [hε,hγ]) hT.le⟩
    refine (hb _ h).inverse (hx.1.trans hx.2) ((hb _ h).above hx ?_ ?_) ?_
    · have hz := h₅ _ hs x ⟨mul_nonneg (sub_nonneg.mpr (he.le.trans h₇)) hT.le,
        (mul_comm _ _).le⟩
      rw [div_mul_cancel₀ _ hT.ne'] at hz
      linarith only [(abs_lt.mp hz).1]
    · have h₈ : δ < m*(γ-ε) := h₃.trans (mul_lt_mul_of_pos_left (by linarith) hm)
      unfold l x
      linarith only [mul_lt_mul_of_pos_right h₈ hT,hy.1]
    intro z hz
    have h₈ := hj _ hs' z ((le_div_iff₀ hT).mpr hz)
    rw [div_mul_cancel₀ _ hT.ne'] at h₈
    exact (h₈.trans_lt h₄).trans_le (logistic_anti.antitone hy.2)
  refine ⟨band_inverse (l := l) (r := r) hJ p.joint
    ((hcX.sub continuousOn_const).mul continuousOn_const)
    ((hcX.add continuousOn_const).mul continuousOn_const)
    (fun _ h => (hb _ h).anti) (fun _ h _ hy => ⟨(hv _ h _ hy).1,(hv _ h _ hy).2.1⟩),
    fun t h x hx => (hb _ h).neg ((scaled_band hT).mp hx),?_⟩
  intro t h y hy
  obtain ⟨hi,hx,hm'⟩ := hv t h y hy
  exact ⟨hi,(scaled_band hT).mpr (Ioo_subset_Icc_self hx),hm',(le_abs_self _).trans
    ((p.gradient_estimate hF ⟨h₆.trans h.1,(hJ h).2⟩ _).2 _ hi.1.2)⟩

end FrontSelection
