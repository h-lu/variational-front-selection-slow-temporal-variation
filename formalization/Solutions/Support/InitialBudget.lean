module

public import Solutions.Support.MovingWall

/-! # The time-one omission and weighted propagation of a single spatial interval -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {S T d η σ r s t l p N : ℝ} {a c F k v : Scalar} {H : Cost} {u : Field}

lemma Weight.initial_mono (hk : Weight 0 s k) (hr : r ∈ Ico 0 s) :
    initialWeight k r ≤ initialWeight k 0 := by
  have h := hk.restrict hr.1 (le_refl s)
  exact (h.initial hr.2).1.2 (upperBounds_mono_set
    (image_mono (Ioo_subset_Ioo_left hr.1)) ((hk.initial (hr.1.trans_lt hr.2)).1.1))

lemma Reflected.slow_bound {m : ℝ}
    (hu : Reflected (r*T) (s*T) (graphDrift F T) (graphRate a T σ) v 0 u)
    (hT : 0 < T) (hrs : r < s) (ha : ContinuousOn a (Icc r s))
    (hF : ∃ L, LipschitzOnWith L F (Icc r s)) (hv : HalfData N v) (hp : ∀ y > 0, 0 ≤ v y)
    (hk : Weight r s k) (hm : 0 ≤ m)
    (hi : ∀ y > 0, v y ≤ m*Real.exp (-(initialWeight k r)*y))
    (x : ℝ) (hx : 0 < x) :
    u (s*T) x ≤ m * Real.exp (T*(∫ z in r..s, slowRate F a k σ z)) := by
  obtain ⟨L,hb⟩ := drift_bounds hT hrs ha hF σ
  obtain ⟨hj,h₁,h₂⟩ := hk.scaled_weight hrs hT
  have he : ∀ᵐ y ∂volume.restrict (Ioi 0), v y ≤ m*Real.exp (-(initialWeight k r)*y) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun _ hy => hi _ hy
  have hh := hu.weighted hb hv hp hj hm (by rwa [h₁]) x hx
  rw [weighted_scale F a k σ r s hT,h₂] at hh
  exact hh.trans (mul_le_of_le_one_right (by positivity) (exp_unit (hk.ends hrs).1 hx.le))

namespace MovingWall

variable (h : MovingWall S a c H d η σ F)
include h

lemma expense (hs : s ∈ Ioc 0 S) (hr : r ∈ Ico 0 s) (hk : Weight 0 s k)
    {L : ℝ≥0} (hL : LipschitzOnWith L F (Icc 0 S)) :
    -((L:ℝ)^2/4)*r ≤ ∫ z in (0:ℝ)..r, slowRate F a k σ z := by
  have hi := hk.slow_int hs.1 (h.growth le_rfl hs.2) (h.lip_on le_rfl hs.2) σ
  have hj := hi.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le hr.1 hr.2.le))
  have he : (∫ _ in (0:ℝ)..r, -((L:ℝ)^2/4)) ≤ ∫ z in (0:ℝ)..r, slowRate F a k σ z := by
    rw [← open_integral hr.1,← open_integral hr.1]
    refine setIntegral_mono_on (integrableOn_const (by simp))
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hr.1).mp hj) measurableSet_Ioo ?_
    intro z hz
    have hz' : z ∈ Ioo 0 S := ⟨hz.1,(hz.2.trans hr.2).trans_le hs.2⟩
    have hd := norm_deriv_le_of_lipschitzOn (Icc_mem_nhds hz'.1 hz'.2) hL
    rw [Real.norm_eq_abs] at hd
    have h₁ : (deriv F z)^2 ≤ (L:ℝ)^2 :=
      sq_le_sq.mpr (hd.trans (le_abs_self _))
    rw [slowRate]
    nlinarith only [sq_nonneg (2*k z - deriv F z),h₁,h.positive,
      (h.geo.2.2.2 _ (Ioo_subset_Icc_self hz')).1]
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero,mul_comm] at he
  exact he

lemma initial_budget (hs : s ∈ Ioc 0 S) (hr : r ∈ Ico 0 s) (hk : Weight 0 s k)
    {L : ℝ≥0} (hL : LipschitzOnWith L F (Icc 0 S))
    (he : (∫ z in (0:ℝ)..s, (k z)^2-k z*deriv F z+a z) + initialWeight k 0*l ≤ p) :
    (∫ z in r..s, slowRate F a k σ z) + initialWeight k 0*l ≤ p + σ*S + (L:ℝ)^2/4*r := by
  have hi := hk.slow_int hs.1 (h.growth le_rfl hs.2) (h.lip_on le_rfl hs.2) σ
  have hj := hi.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le hr.1 hr.2.le))
  have hc := intervalIntegral.integral_add_adjacent_intervals hj
    ((hk.restrict hr.1 le_rfl).slow_int hr.2 (h.growth hr.1 hs.2) (h.lip_on hr.1 hs.2) σ)
  rw [hk.integral_rate hs.1 (h.growth le_rfl hs.2) (h.lip_on le_rfl hs.2),sub_zero] at hc
  linarith only [h.expense hs hr hk hL,he,hc,mul_le_mul_of_nonneg_left hs.2 h.positive.le]

lemma initial_step (hT : 0 < T) (hs : s ∈ Ioc 0 S) (hr : 1/T < s)
    (hu : Reflected 1 (s*T) (graphDrift F T) (graphRate a T σ) v 0 u)
    (hv : HalfData N v) (hp : ∀ y > 0, 0 ≤ v y) (hk : Weight 0 s k)
    {L : ℝ≥0} (hL : LipschitzOnWith L F (Icc 0 S))
    (he : (∫ z in (0:ℝ)..s, (k z)^2-k z*deriv F z+a z) + initialWeight k 0*l ≤ p)
    (hi : ∀ y > 0, v y ≤ Real.exp (-T*(p+d*η/4)))
    (hz : k = 0 ∨ ∀ y > T*l, v y = 0)
    (x : ℝ) (hx : 0 < x) :
    u (s*T) x ≤ Real.exp ((L:ℝ)^2/4 - T*(d*η/8)) := by
  have hh : 1/T ∈ Ico 0 s := ⟨by positivity,hr⟩
  have hc := h.initial_budget hs hh hk hL he
  let m := Real.exp (-T*(p+d*η/4)+T*initialWeight k 0*l)
  have hj : ∀ y > 0, v y ≤ m*Real.exp (-(initialWeight k (1/T))*y) := by
    intro y hy
    by_cases hb : y ≤ T*l ∨ k = 0
    · refine (hi _ hy).trans ?_
      unfold m
      rw [← Real.exp_add,Real.exp_le_exp]
      rcases hb with hb|hb
      · have h₁ := hk.ends hs.1
        linarith only [mul_le_mul_of_nonneg_left hb (h₁.1.trans h₁.2.1),
          mul_le_mul_of_nonneg_right (hk.initial_mono hh) hy.le]
      subst k
      change _ ≤ _ + T * initialWeight (fun _ => 0) 0 * l + -(initialWeight (fun _ => 0) (1/T))*y
      simp
    rw [hz.resolve_left (not_or.mp hb).2 _ (lt_of_not_ge (not_or.mp hb).1)]
    unfold m
    positivity
  have hu' : Reflected (1/T*T) (s*T) (graphDrift F T) (graphRate a T σ) v 0 u := by
    rwa [slow_one hT]
  refine (hu'.slow_bound hT hr (h.growth hh.1 hs.2) (h.lip_on hh.1 hs.2) hv hp
    (hk.restrict hh.1 le_rfl) (Real.exp_pos _).le hj x hx).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  have hd : T*((L:ℝ)^2/4*(1/T)) = (L:ℝ)^2/4 := by field_simp
  linarith only [mul_le_mul_of_nonneg_left hc hT.le,hd,mul_lt_mul_of_pos_left h.price hT]

end MovingWall

end FrontSelection
