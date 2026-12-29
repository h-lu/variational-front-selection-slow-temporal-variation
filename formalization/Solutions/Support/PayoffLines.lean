module

public import Solutions.Support.ExteriorMinima

/-! # Affine upper bounds and constant tests for the dual functional -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {r s ξ l h k S : ℝ} {w X a : Scalar} {g : Medium} {v : Traces} {u : Fields}

lemma Weight.last_nonneg (hw : Weight r s w) (hrs : r < s) : 0 ≤ finalWeight w s :=
  (hw.2 s (right_mem_Icc.mpr hrs.le)).trans (hw.final hrs).2

lemma Weight.straight (hw : Weight r s w) (hrs : r < s) (ha : ContinuousOn a (Icc r s))
    (hx : AbsolutelyContinuousOnInterval X r s)
    (ht : ∀ y ∈ Icc r s, X y ≤ l + 2*k*(y-r)) (he : ξ ≤ l+2*k*(s-r)) :
    dualPayoff a X s ξ r l w ≤ k^2*(s-r) - ∫ y in r..s, a y := by
  let Z := lineAt r l (2*k)
  have hz : AbsolutelyContinuousOnInterval Z r s := by
    have hi : ContDiffOn ℝ 1 Z (Icc r s) := by unfold Z lineAt; fun_prop
    obtain ⟨L,hL⟩ := hi.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
    exact ac_lip hL hrs.le
  have h₁ := hw.by_parts hrs (hz.sub hx) (fun y hy => sub_nonneg.mpr (ht y hy))
  have h₂ : ξ ≤ Z s := he
  have h₃ : Z r = l := by simp [Z,lineAt]
  rw [Pi.sub_apply,Pi.sub_apply,h₃] at h₁
  refine le_trans (b := (∫ t in r..s, w t * deriv X t - (w t)^2 - a t) +
    (∫ t in r..s, w t * deriv (Z-X) t)) ?_ ?_
  · unfold dualPayoff
    linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (hw.last_nonneg hrs)]
  rw [← intervalIntegral.integral_add (hw.pay_int hrs ha hx)
    (hw.mul_int hrs (hz.sub hx).intervalIntegrable_deriv)]
  have hi : k^2*(s-r) - (∫ t in r..s, a t) = ∫ t in r..s, k^2-a t := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (ha.intervalIntegrable_of_Icc hrs.le),
      intervalIntegral.integral_const,smul_eq_mul,mul_comm]
  rw [hi]
  refine intervalIntegral.integral_mono_ae_restrict hrs.le
    ((hw.pay_int hrs ha hx).add (hw.mul_int hrs (hz.sub hx).intervalIntegrable_deriv))
    (intervalIntegrable_const.sub (ha.intervalIntegrable_of_Icc hrs.le)) ?_
  filter_upwards [ae_diff_ac hx hrs.le] with t hd
  have hd' : HasDerivAt Z (2*k) t := line_deriv _ _ _ _
  rw [deriv_sub hd'.differentiableAt hd,hd'.deriv]
  nlinarith only [sq_nonneg (w t-k)]

lemma payoff_const (hrs : r < s) (ha : ContinuousOn a (Icc r s))
    (hx : AbsolutelyContinuousOnInterval X r s) (l ξ k : ℝ) :
    dualPayoff a X s ξ r l (fun _ => k) =
      k*(ξ-l) - k^2*(s-r) - ∫ t in r..s, a t := by
  rw [dualPayoff,final_const,initial_const,
    intervalIntegral.integral_sub ((hx.intervalIntegrable_deriv.const_mul k).sub
      intervalIntegrable_const) (ha.intervalIntegrable_of_Icc hrs.le),
    intervalIntegral.integral_sub (hx.intervalIntegrable_deriv.const_mul k)
      intervalIntegrable_const,intervalIntegral.integral_const_mul,hx.integral_deriv_eq_sub,
    intervalIntegral.integral_const,smul_eq_mul]
  ring

namespace CommonPath
variable (hc : CommonPath S g v u)
include hc
local notation "Y" => upperPath g v
local notation "A" => growth g

lemma ac (hr : 0 ≤ r) (hrs : r < s) (hs : s ≤ S) :
    AbsolutelyContinuousOnInterval Y r s :=
  ac_lip (hc.lip.choose_spec.mono (Icc_subset_Icc hr hs)) hrs.le

lemma growth_on (hr : 0 ≤ r) (hs : s ≤ S) :
    ContinuousOn A (Icc r s) := hc.1.geometry.2.1.mono (Icc_subset_Icc hr hs)

lemma pay_bound (hr : 0 ≤ r) (hrs : r < s) (hs : s ≤ S) (hw : Weight r s w)
    (ht : ∀ y ∈ Icc r s, Y y ≤ l+2*k*(y-r)) (he : ξ ≤ l+2*k*(s-r)) :
    dualPayoff A Y s ξ r l w ≤ k^2*(s-r) - primitive A s + primitive A r := by
  have h := hw.straight hrs (hc.growth_on hr hs) (hc.ac hr hrs hs) ht he
  rw [← primitive_sub hc.1.geometry.2.1 ⟨hr,hrs.le.trans hs⟩ ⟨hr.trans hrs.le,hs⟩] at h
  linarith only [h]

lemma pay_const (hr : 0 ≤ r) (hrs : r < s) (hs : s ≤ S) (l ξ k : ℝ) :
    dualPayoff A Y s ξ r l (fun _ => k) =
      k*(ξ-l)-k^2*(s-r)-primitive A s+primitive A r := by
  rw [payoff_const hrs (hc.growth_on hr hs) (hc.ac hr hrs hs),
    ← primitive_sub hc.1.geometry.2.1 ⟨hr,hrs.le.trans hs⟩ ⟨hr.trans hrs.le,hs⟩]
  ring

end CommonPath

variable {T : ℕ → ℝ} {L R : ℝ}
local notation "Y" => upperPath g v
local notation "A" => growth g
local notation "H₀" => subCost v T

namespace ExteriorWindow
variable (E : ExteriorWindow S g v u T L R)
include E

lemma payoff_lub (hs : s ≤ S) (e : Emission Y H₀ s r l h) (ξ : ℝ) :
    IsLUB (dualPayoff A Y s ξ r l '' {w | Weight r s w}) (dual A Y s ξ r l h - h) := by
  have hrs := e.2.1
  have hl := (e.shift (show Y 0 = 0 from path_zero _ _ _)).1
  let k := max E.C (lineRate s ξ r l)
  have h₁ : E.C ≤ 2*k := by
    have h₁ : E.C ≤ k := le_max_left _ _
    linarith only [h₁,E.pos]
  have h₂ : ∀ y ∈ Icc r s, Y y ≤ l+2*k*(y-r) := by
    intro y hy
    have hh := E.lip r ⟨e.1,hrs.le.trans hs⟩ y ⟨hy.1,hy.2.trans hs⟩
    linarith only [hh,hl,mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr hy.1)]
  have h₃ : ξ ≤ l+2*k*(s-r) := by
    have h₃ : lineRate s ξ r l ≤ k := le_max_right _ _
    linarith only [lineRate_eq hrs ξ l,mul_le_mul_of_nonneg_right h₃ (sub_nonneg.mpr hrs.le)]
  rw [dual,add_sub_cancel_left]
  refine isLUB_csSup ⟨_,_,constant_weight r s le_rfl,rfl⟩ ⟨k^2*(s-r)-primitive A s+primitive A r,?_⟩
  rintro _ ⟨w,hw,rfl⟩
  exact E.hc.pay_bound e.1 hrs hs hw h₂ h₃

lemma le_dual (hs : s ≤ S) (e : Emission Y H₀ s r l h) (hw : Weight r s w) (ξ : ℝ) :
    h + dualPayoff A Y s ξ r l w ≤ dual A Y s ξ r l h :=
  le_sub_iff_add_le'.mp ((E.payoff_lub hs e ξ).1 ⟨w,hw,rfl⟩)

lemma dual_bound (hs : s ≤ S) (e : Emission Y H₀ s r l h)
    (ht : ∀ y ∈ Icc r s, Y y ≤ l+2*k*(y-r)) (he : ξ ≤ l+2*k*(s-r)) :
    dual A Y s ξ r l h ≤ h+k^2*(s-r)-primitive A s+primitive A r := by
  have hu : dual A Y s ξ r l h - h ≤ k^2*(s-r)-primitive A s+primitive A r := by
    apply (E.payoff_lub hs e ξ).2
    rintro _ ⟨w,hw,rfl⟩
    exact E.hc.pay_bound e.1 e.2.1 hs hw ht he
  linarith only [hu]

lemma straight_dual (hs : s ≤ S) (e : Visible Y H₀ s ξ r l h) :
    dual A Y s ξ r l h = action A s ξ r l h := by
  have hrs := e.1.2.1
  have h₁ := E.le_dual hs e.1 (constant_weight r s e.nonneg) ξ
  rw [E.hc.pay_const e.1.1 hrs hs] at h₁
  rw [action_eq hrs]
  exact le_antisymm (E.dual_bound hs e.1 (visible_iff.mp e).2.2
    (by linarith only [lineRate_eq hrs ξ l])) (by
      linarith only [h₁,congrArg (lineRate s ξ r l * ·) (lineRate_eq hrs ξ l)])

end ExteriorWindow

end FrontSelection
