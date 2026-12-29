module

public import Solutions.Support.UniformExterior

/-! # Heat lower bound across the front for reflection -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

lemma seed_exponential {c a : ℝ} (C : ℝ) (ha : 0 < a) (hc : C^2*a/4 < c) :
    ∀ᶠ t : ℝ in atTop, Real.exp (-t*c) ≤ kernel (a*t) (C*a*t) * (1/2) := by
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (4*Real.pi*a),
    linear_le_exp (sub_pos.mpr hc) 2] with t ht ht' he
  have hd : Real.sqrt (4*Real.pi*(a*t)) ≤ t :=
    Real.sqrt_le_iff.mpr ⟨ht.le,by linarith only [mul_le_mul_of_nonneg_right ht' ht.le]⟩
  rw [kernel,show -( (C*a*t)^2)/(4*(a*t)) = -t*(C^2*a/4) by field_simp,
    ← div_eq_mul_one_div,div_div,le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left
    ((show Real.sqrt (4*Real.pi*(a*t))*2 ≤ 2*t by linarith).trans he) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

variable {S s r l h ξ k L R : ℝ} {g : Medium} {v : Traces} {u : Fields} {T : ℕ → ℝ}
local notation "X" => upperPath g v
local notation "A" => growth g
local notation "H₀" => subCost v T
local notation "I" => exteriorRate A X H₀
local notation "K" => halfSlopes A X H₀

namespace ExteriorWindow

variable (E : ExteriorWindow S g v u T L R)

variable {c α : ℝ}

include E in
lemma path_pos (hs : s ∈ Ioc 0 S) : 0 < X s :=
  FrontSelection.path_pos E.hc.1.geometry E.hc.lower.floor hs

include E in
lemma left_large (hc : 0 < c) :
    ∀ᶠ α in 𝓝[>] (0:ℝ), ∀ᶠ i in atTop, ∀ s ∈ Icc L R, ∀ x : ℝ,
      0 ≤ x → x/T i ≤ X s+α → Real.exp (-T i*c) ≤ u (T i) (s*T i) x := by
  have hL := E.win.1
  have hR := E.win.2.1
  have hS := E.win.2.2
  have hL' := (half_lt_self hL).le.trans hR
  have hp := E.path_pos (show L/2 ∈ Ioc 0 S from ⟨half_pos hL,hL'.trans hS⟩)
  have hC := E.pos
  have hd : 0 < (E.C+3)^2 := by positivity
  filter_upwards [Ioo_mem_nhdsGT (half_pos hL),Ioo_mem_nhdsGT (half_pos hp),
    Ioo_mem_nhdsGT (div_pos (mul_pos (by norm_num : (0:ℝ) < 4) hc) hd)]
    with α hα hα' hα''
  have h₁ : (E.C+3)^2*α/4 < c := by
    linarith only [(lt_div_iff₀' hd).mp hα''.2]
  have hw : SlowWindow S (L/2) R := ⟨half_pos hL,hL',hS⟩
  filter_upwards [E.ht.1.eventually (E.hc.filling hw hα.1 (by norm_num : (0:ℝ) < 1/2)),
    E.ht.1.eventually (eventually_gt_atTop (0:ℝ)),
    E.ht.1.eventually (seed_exponential _ hα.1 h₁),
    (E.ht.1.const_mul_atTop hα.1).eventually (eventually_ge_atTop 1)]
    with i hi hT hi' ha s hs x hx hx'
  let r := s-α
  have hr : r ∈ Icc (L/2) R :=
    ⟨by unfold r; linarith [hα.2,hs.1],(sub_le_self _ hα.1.le).trans hs.2⟩
  have hr' : r ∈ Icc 0 S := Icc_subset_Icc (half_pos hL).le hS hr
  have h₂ := E.hc.strict.monotoneOn ⟨(half_pos hL).le,hL'.trans hS⟩ hr' hr.1
  have h₃ := E.lip r hr' s ⟨sub_le_self _ hα.1.le,hs.2.trans hS⟩
  rw [show s-r = α by unfold r; ring] at h₃
  let z := min x ((X r-2*α)*T i)
  have hz : 0 ≤ z := le_min hx (mul_nonneg (by linarith [hα'.2]) hT.le)
  have hz' := min_le_right x ((X r-2*α)*T i)
  have h₄ : r*T i ∈ Icc 0 (S*T i) :=
    ⟨mul_nonneg hr'.1 hT.le,mul_le_mul_of_nonneg_right hr'.2 hT.le⟩
  have h₅ : s*T i ∈ Ioc (r*T i) (S*T i) :=
    ⟨mul_lt_mul_of_pos_right (sub_lt_self _ hα.1) hT,mul_le_mul_of_nonneg_right (hs.2.trans hS) hT.le⟩
  have p := E.hc.pde hT
  have hm : (1:ℝ)/2 ≤ ∫ y in z..z+1, u (T i) (r*T i) y := by
    have he := intervalIntegral.integral_mono_on (le_add_of_nonneg_right (a := z) zero_le_one)
      (intervalIntegrable_const (c := (1:ℝ)/2)) ((p.trace h₄).intervalIntegrable _ _)
    rw [intervalIntegral.integral_const,smul_eq_mul,add_sub_cancel_left,one_mul] at he
    refine he (fun y hy => ?_)
    have h₆ : y ≤ T i*(X r-α) := by
      change z ≤ (X r-2*α)*T i at hz'
      linarith only [hy.2,hz',ha]
    linarith only [(abs_lt.mp (hi _ hr _ ⟨hz.trans hy.1,h₆⟩)).1]
  have h₆ : s*T i-r*T i = α*T i := by unfold r; ring
  apply hi'.trans
  rw [← h₆]
  apply p.seed_le h₄ h₅ (le_add_of_nonneg_right zero_le_one) hm
  intro y hy
  have h₇ : x ≤ z + (E.C+3)*α*T i := by
    rw [← sub_le_iff_le_add]
    exact le_min (sub_le_self _ (by have := hα.1; positivity))
      (by linarith only [(div_le_iff₀ hT).mp hx',mul_le_mul_of_nonneg_right h₃ hT.le])
  have h₈ := min_le_left x ((X r-2*α)*T i)
  rw [abs_le]
  constructor
  · have h₉ : 1 ≤ (E.C+3)*α*T i := by linarith only [ha,mul_pos hC (mul_pos hα.1 hT)]
    change z ≤ x at h₈
    linarith only [hy.2,h₈,h₉]
  linarith only [hy.1,h₇]

end ExteriorWindow

end FrontSelection
