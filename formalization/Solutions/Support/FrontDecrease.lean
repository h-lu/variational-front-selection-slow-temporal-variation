module

public import Solutions.Support.FrontReflection
public import Solutions.Support.RatioBarrier

/-! # A quantitative derivative bound across the physical front -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {S s r l h ξ k L R : ℝ} {g : Medium} {v : Traces} {u : Fields} {T : ℕ → ℝ}
local notation "X" => upperPath g v
local notation "A" => growth g
local notation "H₀" => subCost v T
local notation "I" => exteriorRate A X H₀
local notation "K" => halfSlopes A X H₀

namespace ExteriorWindow

variable (E : ExteriorWindow S g v u T L R)

lemma decrease {P : ℝ} (hP : L < P) :
    ∃ γ > (0:ℝ), γ < E.z ∧ ∃ μ > (0:ℝ),
      ∀ᶠ i in atTop, ∀ s ∈ Icc P R, ∀ x : ℝ, |x/T i-X s| ≤ γ →
        let w := u (T i)
        let t := s*T i
        μ*(w t x*(1-w t x)) ≤ -dx w t x := by
  let k := floorSpeed S (leastSpeed g)/4
  have hk : 0 < k := by have := E.hc.1.geometry.floor.1; unfold k; positivity
  obtain ⟨F,d,m,w,hm⟩ := E.hc.1.ratio_weight hk (half_pos E.m_pos)
  obtain ⟨Q,hQ,hQ'⟩ := exists_between hP
  obtain ⟨e,he,he',h₀⟩ := E.reflect hQ
  obtain ⟨h,hh,hh'⟩ := exists_between (lt_min (sub_pos.mpr hQ') (div_pos (half_pos he) E.pos))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hh'
  have h₃ := (lt_div_iff₀' E.pos).mp h₂
  obtain ⟨γ,hγ,hγ'⟩ := exists_between (lt_min (half_pos he) (half_pos (mul_pos hk hh)))
  obtain ⟨h₄,h₅⟩ := lt_min_iff.mp hγ'
  refine ⟨γ,hγ,(h₄.trans (half_lt_self he)).trans he',_,mul_pos (half_pos w.height) w.coeff,?_⟩
  filter_upwards [E.strict_range,h₀,E.edge_physical hγ he',
    E.ht.1.eventually (eventually_gt_atTop 0),
    (E.ht.1.const_mul_atTop (mul_pos hk hγ)).eventually (eventually_ge_atTop 1)]
    with i hu hn hi hT hT' s hs x hx
  obtain ⟨hr,h₆,h₇⟩ := E.lag_estimate hs hh (h₁.trans (sub_lt_sub_left hQ _))
  have hr' : Q ≤ s-h := by linarith only [hs.1,h₁]
  have hs₀ := E.window (show s ∈ Icc L R from ⟨hP.le.trans hs.1,hs.2⟩)
  let a := (s-h)*T i
  let b := s*T i
  let α := (X (s-h)+γ)*T i
  let β := (X s+γ)*T i
  have ha : 0 < a := mul_pos (E.window hr).1 hT
  have hab : a ≤ b := mul_le_mul_of_nonneg_right (sub_le_self _ hh.le) hT.le
  have hb : b ≤ S*T i := mul_le_mul_of_nonneg_right hs₀.2 hT.le
  have hβ : β/T i = X s+γ := mul_div_cancel_right₀ _ hT.ne'
  have h₈ (t) (ht : t ∈ Icc a b) :
      t/T i ∈ Icc Q R ∧ X (s-h) ≤ X (t/T i) ∧ X (t/T i) ≤ X s := by
    have ht' := physical_closed hT ht
    have h := Ioc_subset_Icc_self (E.window
      (show t/T i ∈ Icc L R from ⟨hr.1.trans ht'.1,ht'.2.trans hs.2⟩))
    exact ⟨⟨hr'.trans ht'.1,ht'.2.trans hs.2⟩,
      E.hc.strict.monotoneOn (Ioc_subset_Icc_self (E.window hr)) h ht'.1,
      E.hc.strict.monotoneOn h (Ioc_subset_Icc_self hs₀) ht'.2⟩
  have h₉ (y) (hy : y ∈ Icc α β) : X (s-h)+γ ≤ y/T i ∧ y/T i ≤ X s+γ :=
    ⟨(le_div_iff₀ hT).mpr hy.1,(div_le_iff₀ hT).mpr hy.2⟩
  rw [abs_le] at hx
  have hj : 4*k*h ≤ X s-X (s-h) := by unfold k; linarith only [h₆]
  have hj' := mul_pos hk hh
  have hl : γ ≤ x/T i-(X (s-h)+γ)-2*k*h := by linarith only [hx.1,h₅,hj,hj']
  have hx' : x ∈ Icc α β :=
    ⟨(le_div_iff₀ hT).mp (by linarith only [hl,hγ,hj']),
      (div_le_iff₀ hT).mp (by linarith only [hx.2])⟩
  refine w.invade (E.hc.pde hT) ha hab hb hu ?_ ?_ ?_ hx' ?_
  · intro t ht y hy
    obtain ⟨ht',ht₁,ht₂⟩ := h₈ _ ht
    obtain ⟨hy₁,hy₂⟩ := h₉ _ hy
    have h : |y/T i-X (t/T i)| ≤ e := by
      rw [abs_le]
      constructor <;> linarith only [ht₁,ht₂,hy₁,hy₂,h₇,h₃,h₄,hγ]
    simpa only [div_mul_cancel₀ _ hT.ne'] using hn _ ht' y h
  · intro y hy
    obtain ⟨h₁,h₂⟩ := h₉ _ hy
    exact hm.trans (hi _ hr y ⟨by linarith only [h₁],by linarith only [h₂,h₄,h₇,h₃]⟩).2.le
  · intro t ht
    obtain ⟨ht',ht₁,ht₂⟩ := h₈ _ ht
    have h : β/T i-X (t/T i) ∈ Icc γ e := by
      rw [hβ]
      constructor <;> linarith only [ht₁,ht₂,h₇,h₃,h₄]
    have h' := hi _ (Icc_subset_Icc_left hQ.le ht') β h
    rw [div_mul_cancel₀ _ hT.ne'] at h'
    exact hm.trans h'.2.le
  have h₁₀ := mul_le_mul_of_nonneg_right hl hT.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ hT.ne'] at h₁₀
  apply hT'.trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hk.le
  unfold α a
  linarith only [h₁₀]

end ExteriorWindow

end FrontSelection
