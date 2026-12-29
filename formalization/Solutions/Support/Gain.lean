module

public import Solutions.Support.RateDensity
public import Solutions.Support.PathLaw
public import Solutions.Support.WaveLaw

/-! # Optimization at a fixed total growth price -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {a c : Scalar} {S s k h r l B : ℝ} {g : Medium}

lemma GrowthWindow.gain_max (A : GrowthWindow S a) (hs : s ∈ Icc 0 S) (hk : 0 < k) :
    IntervalIntegrable (rateIntegrand a k s) volume 0 s ∧
    IsGreatest ((fun h => h/k + effective a 0 s h) '' Icc 0 (primitive a s)) (gain a k s) := by
  rcases hs.1.eq_or_lt with he|he
  · simp [← he,gain]
  have hs' : s ∈ Ioc 0 S := ⟨he,hs.2⟩
  obtain ⟨h,hh,hbest⟩ := A.best_price hs' hk
  obtain ⟨hi,hval⟩ := A.paid_int_value hs' k hh
  have hri : IntervalIntegrable (rateIntegrand a k s) volume 0 s := by
    apply hi.congr_ae
    rwa [uIoc_of_le he.le,restrict_Ioc_eq_restrict_Icc]
  rw [integral_congr_closed he.le hbest] at hval
  refine ⟨hri,⟨_,hh,hval.symm⟩,?_⟩
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨hi',he'⟩ := A.paid_int_value hs' k hp
  exact he'.symm.trans_le (intervalIntegral.integral_mono_ae_restrict he.le hi' hri
    (A.paid_density_le hs' hk hp))

lemma Geometry.gain_le (hg : Geometry S a c) (hs : s ∈ Ioc 0 S)
    (hk : 0 < k) (hbound : ∀ x ∈ Icc 0 s, a x ≤ k^2) :
    gain a k s ≤ ordinary a c 0 s := by
  have A := hg.window
  have he : rateIntegrand a k s =ᵐ[volume.restrict (Icc 0 s)]
      fun t => 2 * Real.sqrt (hullSlope a 0 s t) := by
    filter_upwards [A.slope_free le_rfl hs.1 hs.2,
      A.paid_bounds le_rfl hs.1 hs.2 (A.rate_zero hs)] with t ht ht'
    rw [ht] at ht'
    have hle := Real.sqrt_le_iff.mpr ⟨hk.le,ht'.2.trans
      (A.cap_bound le_rfl hs.1 hs.2 le_rfl hbound)⟩
    simp [rateIntegrand,max_eq_right (sub_nonpos.mpr hle)]
  have hle := ordinary_effective hg le_rfl hs.1.le hs.2
  rw [A.effective_free le_rfl hs.1.le hs.2] at hle
  rwa [gain,integral_congr_closed hs.1.le he,intervalIntegral.integral_const_mul]

lemma GlobalMedium.geometry (hg : GlobalMedium g) (hs : 0 ≤ s) :
    Geometry (s+1) (growth g) (leastSpeed g) :=
  (hg _ (by linarith)).geometry

lemma GlobalMedium.gain_max (hg : GlobalMedium g) (hs : 0 ≤ s) (hk : 0 < k) :
    IntervalIntegrable (rateIntegrand (growth g) k s) volume 0 s ∧
    IsGreatest ((fun h => h/k + effective (growth g) 0 s h) '' Icc 0 (primitive (growth g) s))
      (gain (growth g) k s) :=
  (hg.geometry hs).window.gain_max ⟨hs,by linarith⟩ hk

lemma GlobalMedium.sufficient (hg : GlobalMedium g) (hs : 0 < s) :
    (sufficientRates g s).Nonempty ∧ LeastHull 0 s (primitive (growth g)) := by
  have H := (hg s hs).geometry
  have A := H.window
  let M := sSup (growth g '' Icc 0 s)
  let k := Real.sqrt M + 1
  have hk : 0 < k := by unfold k; positivity
  have hle : M ≤ k^2 := by
    have h₁ := le_max_left M 0
    have h₂ := Real.sq_sqrt' (x := M)
    unfold k
    nlinarith only [h₁,h₂,Real.sqrt_nonneg M]
  refine ⟨⟨↑k,k,hk,rfl,H.gain_le ⟨hs,le_rfl⟩ hk ?_⟩,
    (A.ordinary_data le_rfl hs le_rfl).least⟩
  exact fun _ hx => ((A.max le_rfl hs.le le_rfl).2 ⟨_,hx,rfl⟩).trans hle

lemma rate_cost (k : ℝ) (hl : 0 ≤ l) : rateCost k l = ↑(k*l) := by
  rcases hl.eq_or_lt with rfl|h <;> simp [rateCost,EReal.coe_mul, *]

lemma rate_regular (hk : 0 < k) : RegularWith (rateCost k) k := by
  refine ⟨⟨by simp [rateCost],fun l hl => ?_⟩,hk,.inr ⟨fun l hl => ?_,?_,?_⟩⟩
  · rw [rate_cost k hl.le]
    exact EReal.coe_nonneg.mpr (mul_nonneg hk.le hl.le)
  · rw [rate_cost k hl.le]
    exact EReal.coe_lt_top _
  · apply ((continuous_const (y := k)).mul continuous_id).continuousOn.congr
    intro l hl
    simp only [rate_cost k (le_of_lt hl),EReal.toReal_coe,Pi.mul_apply,id_eq]
  intro w v hw hwv
  rw [rate_cost k hw,rate_cost k (hw.trans hwv.le),← EReal.coe_add,EReal.coe_le_coe_iff]
  linarith only

lemma rate_start (hg : Geometry S a c) (hs : s ≤ S) (hk : 0 < k) (hr : r ∈ Icc 0 s)
    (hh : h ∈ Icc 0 (primitive a r)) :
    h/k + effective a 0 r h + ordinary a c r s ≤ path a c (rateCost k) s := by
  have hl := div_nonneg hh.1 hk.le
  have he : rateCost k (h/k) = ↑h := by rw [rate_cost k hl,mul_div_cancel₀ _ hk.ne']
  have hf : Feasible a (rateCost k) s r (h/k) :=
    ⟨hr,hl,he.trans_le (EReal.coe_le_coe_iff.mpr hh.2)⟩
  have hle := hf.start_le hg (general_of_regular (rate_regular hk)) hs
  rwa [startValue,he,EReal.toReal_coe] at hle

lemma rate_max (hg : Geometry S a c) (hs : s ∈ Icc 0 S) (hk : 0 < k) :
    IsGreatest ((fun r => gain a k r + ordinary a c r s) '' Icc 0 s)
      (path a c (rateCost k) s) := by
  have hle (r : ℝ) (hr : r ∈ Icc 0 s) :
      gain a k r + ordinary a c r s ≤ path a c (rateCost k) s := by
    obtain ⟨h,hh,he⟩ := (hg.window.gain_max ⟨hr.1,hr.2.trans hs.2⟩ hk).2.1
    rw [← he]
    exact rate_start hg hs.2 hk hr hh
  have hH := general_of_regular (rate_regular hk)
  obtain ⟨r,l,hf,he⟩ := (starts_greatest hg hH hs).1
  refine ⟨⟨r,hf.1,le_antisymm (hle r hf.1) ?_⟩,?_⟩
  · have hp := hf.price hH.1
    have hgain := (hg.window.gain_max ⟨hf.1.1,hf.1.2.trans hs.2⟩ hk).2
    have h₁ := hgain.2 ⟨_,hp,rfl⟩
    dsimp only at h₁
    rw [rate_cost k hf.2.1,EReal.toReal_coe,mul_div_cancel_left₀ _ hk.ne'] at h₁
    rw [he,startValue,rate_cost k hf.2.1,EReal.toReal_coe]
    exact add_le_add h₁ le_rfl
  rintro _ ⟨u,hu,rfl⟩
  exact hle _ hu

lemma GlobalMedium.rate_max (hg : GlobalMedium g) (hs : 0 ≤ s) (hk : 0 < k) :
    IsGreatest ((fun r => gain (growth g) k r + ordinary (growth g) (leastSpeed g) r s)
      '' Icc 0 s) (ratePath g k s) :=
  FrontSelection.rate_max (hg.geometry hs) ⟨hs,by linarith⟩ hk

lemma GlobalMedium.step_le (hg : GlobalMedium g) (hs : 0 ≤ s) (hk : 0 < k) :
    stepPath g s ≤ ratePath g k s := by
  have h := (hg.rate_max hs hk).2 ⟨0,left_mem_Icc.mpr hs,rfl⟩
  simpa [gain] using! h

lemma GlobalMedium.gain_le (hg : GlobalMedium g) (hs : 0 ≤ s) (hk : 0 < k) :
    gain (growth g) k s ≤ ratePath g k s := by
  simpa using (hg.rate_max hs hk).2 ⟨s,right_mem_Icc.mpr hs,rfl⟩

end FrontSelection
