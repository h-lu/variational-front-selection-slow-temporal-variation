module

public import Solutions.Support.StepBranch
public import Solutions.Support.LogGradient
public import Solutions.Support.SmoothedPrice

/-! # Rightmost levels on a decreasing band with an exterior bound -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {u : Field} {t x a b y m : ℝ}

/-- The quantitative derivative inequality is needed only between the endpoints. -/
structure DecreaseOn (u : Field) (t a b m : ℝ) : Prop where
  pos : 0 < m
  diff : Differentiable ℝ (u t)
  range : ∀ x, u t x ∈ Ioo (0:ℝ) 1
  bound : ∀ x ∈ Icc a b, m*(u t x*(1-u t x)) ≤ -dx u t x

namespace DecreaseOn
variable (h : DecreaseOn u t a b m)
include h

lemma neg (hx : x ∈ Icc a b) : dx u t x < 0 := by
  have hu := h.range x
  exact neg_pos.mp ((mul_pos h.pos (mul_pos hu.1 (sub_pos.mpr hu.2))).trans_le (h.bound _ hx))

lemma anti : StrictAntiOn (u t) (Icc a b) :=
  strictAntiOn_of_deriv_neg (convex_Icc _ _) h.diff.continuous.continuousOn
    (fun _ hx => h.neg (interior_subset hx))

lemma height_growth (hx : x ∈ Icc a b) : m*(x-a) ≤ height (u t x)-height (u t a) := by
  rcases hx.1.eq_or_lt with e|e
  · rw [e,sub_self,sub_self,mul_zero]
  let f := fun z => height (u t z)
  let f' := fun z => -(u t z*(1-u t z))⁻¹ * dx u t z
  have hd (z) : HasDerivAt f (f' z) z :=
    (height_deriv (h.range z)).comp z (h.diff z).hasDerivAt
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope f f' e
    (fun z _ => (hd z).continuousAt.continuousWithinAt) (fun z _ => hd z)
  have hu := h.range z
  have hb := h.bound z ⟨hz.1.le,hz.2.le.trans hx.2⟩
  apply (le_div_iff₀ (sub_pos.mpr e)).mp
  change m ≤ (f x-f a)/(x-a)
  rw [← he]
  unfold f'
  rw [neg_mul,mul_comm,← div_eq_mul_inv,← neg_div]
  exact (le_div_iff₀ (mul_pos hu.1 (sub_pos.mpr hu.2))).mpr hb

lemma above (hx : x ∈ Icc a b) (hp : 1/2 ≤ u t x) (hy : -m*(x-a) < y) :
    logistic y < u t a := by
  have he := logistic_height (h.range x)
  have ht : height (u t x) ≤ 0 := logistic_anti.le_iff_ge.mp
    (by rw [logistic_zero,he]; exact hp)
  rw [← logistic_height (h.range a),logistic_anti.lt_iff_gt]
  linarith only [h.height_growth hx,ht,hy]

lemma inverse (hab : a ≤ b) (hl : logistic y < u t a)
    (hr : ∀ z ≥ b, u t z < logistic y) :
    InvertibleAt u t y ∧ rightInverse u t y ∈ Ioo a b ∧ m ≤ rightSlope u t y := by
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc' hab h.diff.continuous.continuousOn
    (show logistic y ∈ Icc (u t b) (u t a) from ⟨(hr b le_rfl).le,hl.le⟩)
  have hz' : z ∈ Ioo a b := by
    exact ⟨hz.1.lt_of_ne (by rintro rfl; exact he.le.not_gt hl),
      hz.2.lt_of_ne (by rintro rfl; exact he.ge.not_gt (hr _ le_rfl))⟩
  have hb (w : ℝ) (hw : logistic y ≤ u t w) : w ≤ z := by
    by_contra! hn
    have hw' := lt_of_not_ge (fun h => hw.not_gt (hr _ h))
    exact (h.anti hz ⟨hz.1.trans hn.le,hw'.le⟩ hn).not_ge (he.trans_le hw)
  obtain ⟨h₁,h₂⟩ := level_eq he hb
  change rightInverse u t y = z at h₁
  refine ⟨⟨h₂,h₁.symm ▸ h.neg hz⟩,h₁.symm ▸ hz',?_⟩
  rw [rightSlope,branchSlope,slopeAt,h₁,le_div_iff₀ (jac_pos _),jac,← he]
  exact h.bound _ hz

end DecreaseOn


lemma inverse_limit {ι : Type*} {f : Filter ι} {t' y' l r : ι → ℝ}
    (hx : rightInverse u t y ∈ Ioo a b)
    (ha : StrictAntiOn (u t) (Icc a b)) (he : u t (rightInverse u t y) = logistic y)
    (hi : ∀ᶠ i in f, StrictAntiOn (u (t' i)) (Icc (l i) (r i)) ∧
      rightInverse u (t' i) (y' i) ∈ Ioo (l i) (r i) ∧
      u (t' i) (rightInverse u (t' i) (y' i)) = logistic (y' i))
    (hl : Tendsto l f (𝓝 a)) (hr : Tendsto r f (𝓝 b))
    (hu : ∀ x, Tendsto (fun i => u (t' i) x) f (𝓝 (u t x)))
    (hg : Tendsto (fun i => logistic (y' i)) f (𝓝 (logistic y))) :
    Tendsto (fun i => rightInverse u (t' i) (y' i)) f (𝓝 (rightInverse u t y)) := by
  have hm (x : ℝ) (h : x ∈ Ioo a b) : ∀ᶠ i in f, x ∈ Icc (l i) (r i) := by
    filter_upwards [hl.eventually (gt_mem_nhds h.1),hr.eventually (lt_mem_nhds h.2)] with z hz hw
    exact ⟨le_of_lt hz,le_of_lt hw⟩
  have hx' := Ioo_subset_Icc_self hx
  rw [tendsto_order]
  constructor
  · intro c hc
    obtain ⟨x,hx₁,hx₂⟩ := exists_between (max_lt hc hx.1)
    have hx₃ : x ∈ Ioo a b := ⟨(max_lt_iff.mp hx₁).2,hx₂.trans hx.2⟩
    have h₀ := he.symm.trans_lt (ha (Ioo_subset_Icc_self hx₃) hx' hx₂)
    filter_upwards [hi,hm x hx₃,hg.eventually_lt (hu x) h₀] with i hz hz' he'
    exact (max_lt_iff.mp hx₁).1.trans ((hz.1.lt_iff_gt
      (Ioo_subset_Icc_self hz.2.1) hz').mp (hz.2.2.trans_lt he'))
  intro c hc
  obtain ⟨x,hx₁,hx₂⟩ := exists_between (lt_min hc hx.2)
  have hx₃ : x ∈ Ioo a b := ⟨hx.1.trans hx₁,(lt_min_iff.mp hx₂).2⟩
  have h₀ := (ha hx' (Ioo_subset_Icc_self hx₃) hx₁).trans_eq he
  filter_upwards [hi,hm x hx₃,(hu x).eventually_lt hg h₀] with i hz hz' he'
  exact ((hz.1.lt_iff_gt hz' (Ioo_subset_Icc_self hz.2.1)).mp
    (he'.trans_eq hz.2.2.symm)).trans (lt_min_iff.mp hx₂).1

lemma band_inverse {J B : Set ℝ} {l r : Scalar} {H : ℝ}
    (hj : J ⊆ Ioc 0 H) (hu : JointOn 0 H u)
    (hl : ContinuousOn l J) (hr : ContinuousOn r J)
    (ha : ∀ t ∈ J, StrictAntiOn (u t) (Icc (l t) (r t)))
    (hi : ∀ t ∈ J, ∀ y ∈ B, InvertibleAt u t y ∧ rightInverse u t y ∈ Ioo (l t) (r t)) :
    InverseOn u (rightInverse u) (J ×ˢ B) := by
  have he (t) (ht : t ∈ J) (y) (hy : y ∈ B) :
      u t (rightInverse u t y) = logistic y := (hi _ ht _ hy).1.1.2
  refine ⟨?_,fun z hz => ⟨he _ hz.1 _ hz.2,(hi _ hz.1 _ hz.2).1.2⟩⟩
  rintro ⟨t,y⟩ ⟨ht,hy⟩
  let f := 𝓝[J ×ˢ B] (t,y)
  have ht' : t ∈ J := ht
  have hy' : y ∈ B := hy
  have hm : ∀ᶠ z in f, z ∈ J ×ˢ B := eventually_mem_nhdsWithin
  have ht₁ : Tendsto Prod.fst f (𝓝 t) := continuous_fst.continuousWithinAt
  have ht₂ : Tendsto Prod.fst f (𝓝[J] t) := tendsto_nhdsWithin_iff.mpr ⟨ht₁,hm.mono fun _ h => h.1⟩
  have hg : Tendsto (fun z => logistic z.2) f (𝓝 (logistic y)) :=
    (logistic_continuous.comp continuous_snd).continuousWithinAt
  have hu' (x : ℝ) := hu.tendsto (hj ht') ht₁ (tendsto_const_nhds (x := x))
    (hm.mono fun _ h => hj h.1)
  refine inverse_limit (f := f) (t' := Prod.fst) (y' := Prod.snd) (l := l ∘ Prod.fst)
    (r := r ∘ Prod.fst) (hi _ ht' _ hy').2 (ha _ ht') (he _ ht' _ hy') ?_
    ((hl t ht').tendsto.comp ht₂) ((hr t ht').tendsto.comp ht₂) hu' hg
  filter_upwards [hm] with z hz
  exact ⟨ha _ hz.1,(hi _ hz.1 _ hz.2).2,he _ hz.1 _ hz.2⟩

lemma logistic_floor {δ c : ℝ} (hd : 0 < δ) (hc : δ < c) :
    ∀ᶠ T in atTop, Real.exp (-T*c) < logistic (δ*T) := by
  filter_upwards [eventually_gt_atTop 0,absorb_exp hc 3] with T hT he
  have h : 1 + Real.exp (δ*T) ≤ 2*Real.exp (δ*T) := by
    linarith only [Real.one_le_exp_iff.mpr (mul_pos hd hT).le]
  rw [logistic,lt_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans_lt ?_
  rw [← mul_assoc,mul_comm _ 2,← lt_div_iff₀ (Real.exp_pos _),one_div,← Real.exp_neg,
    mul_comm δ,← neg_mul]
  exact (mul_lt_mul_of_pos_right (by norm_num : (2:ℝ) < 3) (Real.exp_pos _)).trans_le he

end FrontSelection
