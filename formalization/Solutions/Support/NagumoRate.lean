module

public import Solutions.Support.NagumoSwitch
public import Solutions.Support.IncreasingRate

/-! # Unbounded critical rate in the ramped Nagumo equation -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

namespace Nagumo

lemma infimum {s : ℝ} (hs : 1 ≤ s) :
    sInf (sufficientRates nagumo s) = (nagumoRoot s : EReal) := by
  have hp := one_pos.trans_le hs
  rw [medium.rate_inf (by rw [growth_eq]; exact monotoneOn_id) hp,
    step_late hs,primitive_eq,mul_pow,root_sq hp.le]
  rw [show (2*s)^2*(s/2)-4*s*(s^2/2) = 0 by ring,
    Real.sqrt_zero,sub_zero,mul_div_cancel_left₀ _ (by positivity)]

lemma critical : criticalRate nagumo = ⊤ := by
  by_contra hn
  obtain ⟨b,hb,_⟩ := EReal.lt_iff_exists_real_btwn.mp (lt_top_iff_ne_top.mpr hn)
  let k := max 1 b
  have hk : 0 < k := lt_of_lt_of_le one_pos (le_max_left _ _)
  let s := max 1 (2*k^2)
  have hs : 1 ≤ s := le_max_left _ _
  have hh : sInf (sufficientRates nagumo s) ≤ criticalRate nagumo :=
    le_sSup (mem_image_of_mem _ (one_pos.trans_le hs))
  rw [infimum hs] at hh
  exact hb.not_ge ((EReal.coe_le_coe_iff.mpr ((le_max_right 1 b).trans
    ((root_ge hk).mpr (le_max_right _ _)))).trans hh)

end Nagumo

end FrontSelection
