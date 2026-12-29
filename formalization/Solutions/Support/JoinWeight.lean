module

public import Solutions.Support.FinalContact

/-! # Gluing the prefix weight to a constant terminal slope -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {r s t l k ξ : ℝ} {w X a : Scalar}

lemma Weight.append (hw : Weight r t w) (hr : r < t) (hs : t < s)
    (hk : 0 ≤ k) (hk' : k ≤ w t) :
    ∃ q, Weight r s q ∧ EqOn q w (Ioo r t) ∧ EqOn q (fun _ => k) (Ioo t s) ∧
      initialWeight q r = initialWeight w r ∧ finalWeight q s = k := by
  let q := fun x => if x < t then w x else k
  have h₁ : EqOn q w (Ioo r t) := fun _ hx => ite_eq_left hx.2
  have h₂ : EqOn q (fun _ => k) (Ioo t s) := fun _ hx => ite_eq_right hx.1.not_gt
  refine ⟨q,⟨?_,?_⟩,h₁,h₂,?_,?_⟩
  · intro x hx y hy hxy
    by_cases h : y < t
    · rw [show q x = _ from ite_eq_left (hxy.trans_lt h),show q y = _ from ite_eq_left h]
      exact hw.1 ⟨hx.1,hxy.trans h.le⟩ ⟨hy.1,h.le⟩ hxy
    unfold q
    rw [ite_eq_right h]
    split
    next h => exact hk'.trans (hw.1 ⟨hx.1,h.le⟩ (right_mem_Icc.mpr hr.le) h.le)
    exact le_rfl
  · intro x hx
    unfold q
    split
    next h => exact hw.2 _ ⟨hx.1,h.le⟩
    exact hk
  · have he : q =ᶠ[𝓝[>] r] w := (eventually_mem_set.mpr (Ioo_mem_nhdsGT hr)).mono
      fun _ hx => h₁ hx
    unfold initialWeight limUnder
    rw [Filter.map_congr he]
  · exact (tendsto_const_nhds.congr' ((eventually_mem_set.mpr
      (Ioo_mem_nhdsLT hs)).mono fun _ hx => (h₂ hx).symm)).limUnder_eq

lemma Weight.append_payoff (hw : Weight r t w) (hr : r < t) (hs : t < s)
    (hk : 0 ≤ k) (hk' : k ≤ w t) (ha : ContinuousOn a (Icc r s))
    (hx : AbsolutelyContinuousOnInterval X r s) (l ξ : ℝ) :
    ∃ q, Weight r s q ∧ dualPayoff a X s ξ r l q =
      dualPayoff a X t (X t) r l w + dualPayoff a X s ξ t (X t) (fun _ => k) := by
  obtain ⟨q,hq,h₁,h₂,h₃,h₄⟩ := hw.append hr hs hk hk'
  have hi := hq.pay_int (hr.trans hs) ha hx
  have ht : t ∈ Icc r s := ⟨hr.le,hs.le⟩
  refine ⟨q,hq,?_⟩
  have he₁ : EqOn (fun z => q z * deriv X z - q z ^ 2 - a z)
      (fun z => w z * deriv X z - w z ^ 2 - a z) (Ioo r t) := by
    intro z hz
    dsimp only
    rw [h₁ hz]
  have he₂ : EqOn (fun z => q z * deriv X z - q z ^ 2 - a z)
      (fun z => k * deriv X z - k ^ 2 - a z) (Ioo t s) := by
    intro z hz
    dsimp only
    rw [h₂ hz]
  simp only [dualPayoff,h₃,h₄,initial_const,final_const]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (ii_subinterval hi (hr.trans hs).le (left_mem_Icc.mpr (hr.trans hs).le) ht)
    (ii_subinterval hi (hr.trans hs).le ht (right_mem_Icc.mpr (hr.trans hs).le)),
    integral_congr_inside hr.le he₁,integral_congr_inside hs.le he₂]
  ring

end FrontSelection
