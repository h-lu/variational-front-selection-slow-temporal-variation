module

public import Solutions.Support.Emission
public import Solutions.Support.HeatTrace

/-! # Local heat estimates inside a constant interval of forcing -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {M N x y t h R T S C B κ K : ℝ} {v w k F Q : Scalar}

def heatLoss (R t : ℝ) := 2*Real.exp (-(R^2)/(8*t))

lemma heatLoss_limit (hR : 0 < R) :
    Tendsto (heatLoss R) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun t => -(R^2)/(8*t)) (𝓝[>] (0:ℝ)) atBot := by
    have he : (fun t => -(R^2)/(8*t)) = fun t : ℝ => -((R^2/8)*t⁻¹) := by
      funext t; rw [← div_eq_mul_inv,div_div,neg_div]
    rw [he]
    exact tendsto_neg_atTop_atBot.comp
      (tendsto_inv_nhdsGT_zero.const_mul_atTop (by positivity))
  simpa only [mul_zero] using! (Real.tendsto_exp_atBot.comp ht).const_mul 2

lemma BoundedData.heat_local (hv : BoundedData M v) (hw : BoundedData N w)
    (ht : 0 < t) (hR : 0 ≤ R) (he : ∀ y, |x-y| < R → v y = w y) :
    |heat t v x - heat t w x| ≤ heatLoss R t * (M+N) := by
  have h₁ := hv.sub hw
  have h₂ := ((kernel_int (by positivity : 0 < 2*t)).comp_sub_left x).const_mul (heatLoss R t)
  rw [← hv.heat_sub hw ht,heat,← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  refine (integral_mono (h₁.heat_int ht x).norm (h₂.mul_const (M+N)) (fun y => ?_)).trans_eq ?_
  · rw [heatTerm,norm_mul,Real.norm_eq_abs,abs_of_nonneg (kernel_nonneg _ _)]
    rcases lt_or_ge |x-y| R with hl|hl
    · rw [he y hl,sub_self,norm_zero,mul_zero]
      exact mul_nonneg (mul_nonneg (by unfold heatLoss; positivity) (kernel_nonneg _ _)) h₁.nonneg
    exact mul_le_mul (kernel_tail ht hl hR) (h₁.norm _) (norm_nonneg _)
      (mul_nonneg (by unfold heatLoss; positivity) (kernel_nonneg _ _))
  rw [integral_mul_const,integral_const_mul,kernel_translate_mass (by positivity : 0 < 2*t),mul_one]

lemma cutoff_local (hC : 0 < C) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hx : x-B ∈ Icc (R+1/3) (R+2/3)) (ht : 0 < h) (hh : heatLoss (1/4) h ≤ 1/4)
    (hw : BoundedData K (cutoffSource k κ T R B C t)) :
    C * Real.exp (-(k (t/T)+κ/2)*R) / 2 ≤
      heat h (oddPart (cutoffSource k κ T R B C t)) x := by
  let A := C * Real.exp (-(k (t/T)+κ/2)*R)
  have hp : 0 < A := by unfold A; positivity
  have hm : BoundedData A (cutoffSource k κ T R B C t) := by
    refine ⟨hw.meas,fun y => ?_⟩
    unfold cutoffSource
    split
    · exact (abs_of_pos hp).le
    rw [abs_zero]; exact hp.le
  have he : ∀ y, |x-y| < 1/4 → oddPart (cutoffSource k κ T R B C t) y = A := by
    intro y hy
    obtain ⟨h₁,h₂⟩ := abs_lt.mp hy
    rw [oddPart_pos _ (by linarith [hx.1]),cutoffSource,ite_eq_left (show y-B ∈ Icc R (R+1) from
      ⟨by linarith [hx.1],by linarith [hx.2]⟩)]
  have hj := hm.half.odd.heat_local (const_data A) ht (by norm_num) he
  rw [heat_const ht,abs_of_pos hp] at hj
  change A/2 ≤ _
  linarith only [(abs_le.mp hj).1,mul_le_mul_of_nonneg_right hh hp.le]

lemma cutoff_cap (hk : ContinuousOn k (Icc 0 S)) (hT : 0 < T)
    (hC : 0 < C) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hw : MeasStrip 1 (S*T) K (cutoffSource k κ T R B C))
    (p : TimeProbe 1 (S*T) F Q t) (hx : x-B ∈ Icc (R+1/3) (R+2/3))
    (hh : 0 < h) (he : heatLoss (1/4) h < 1/4) :
    SourceCap p (-1) h x (cutoffSource k κ T R B C)
      (-(C * Real.exp (-(k (t/T)+κ/2)*R) / 2)) := by
  let f := fun r => C * Real.exp (-(k (r/T)+κ/2)*R) / 2
  have hc : ContinuousOn f (Ioc 1 t) := by
    have h₁ : ContinuousOn (fun r => k (r/T)) (Ioc 1 t) :=
      hk.comp (continuousOn_id.div_const T)
        (fun _ hr => div_mem_window hT ⟨zero_le_one.trans hr.1.le,hr.2.trans p.time.2⟩)
    exact (continuousOn_const.mul
      (((h₁.add continuousOn_const).neg.mul continuousOn_const).rexp)).div_const _
  have hj : ContinuousAt (fun r => heatLoss (1/4) (h+(t-r))) t := by
    have : 8*(h+(t-t)) ≠ 0 := by rw [sub_self,add_zero]; positivity
    unfold heatLoss
    fun_prop
  have hj' : ∀ᶠ r in 𝓝 t, heatLoss (1/4) (h+(t-r)) < 1/4 :=
    hj.eventually (gt_mem_nhds (by simpa using he))
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp hj'
  refine ⟨_,(p.mean_cont hc).neg,?_⟩
  filter_upwards [p.tend.eventually (Metric.ball_mem_nhds _ hδ)] with n hn
  rw [neg_one_mul,neg_le_neg_iff,meanOn,meanOn]
  have hi : uIcc (p.prev n) t ⊆ Ioc 1 t := by
    rw [uIcc_of_le (p.inside n).2.le]
    exact fun _ hr => ⟨(p.inside n).1.trans_le hr.1,hr.2⟩
  refine div_le_div_of_nonneg_right (intervalIntegral.integral_mono_on (p.inside n).2.le
    (hc.mono hi).intervalIntegrable
    (hw.source_int p.time (Ioo_subset_Ico_self (p.inside n)) hh x) (fun r hr => ?_)) (p.lag n).le
  have hr' : r ∈ Ioc 1 (S*T) := ⟨(p.mem n).1.trans_le hr.1,hr.2.trans p.time.2⟩
  have h₁ : dist r t < δ := by
    rw [Real.dist_eq,abs_of_neg (sub_neg.mpr (p.inside n).2)] at hn
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hr.2)]
    linarith [hr.1]
  exact cutoff_local hC hB hR hx (add_pos_of_pos_of_nonneg hh (sub_nonneg.mpr hr.2))
    (hd h₁).le (hw.data hr')

end FrontSelection
