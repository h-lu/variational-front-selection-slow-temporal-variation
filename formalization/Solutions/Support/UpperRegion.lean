module

public import Solutions.Support.EdgeLog
public import Solutions.Support.LateSlope

/-! # Drift and reaction bounds above the larger root -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {S s B α k Y y p a b : ℝ} {g : Medium}

/-- The slope equation has a drift to the left above B, and a small reaction. -/
structure UpperRegion (g : Medium) (a b B α k Y : ℝ) : Prop where
  base : 0 < B
  size : 0 < α
  rate : 0 < k
  start : 0 < Y
  drift : ∀ s ∈ Icc a b, ∀ y ≥ Y, ∀ p ≥ B, g s (logistic y)-skew y*p^2 ≤ -2*k*p^2
  source : ∀ s ∈ Icc a b, ∀ y ≥ Y, ∀ p ≥ B,
    p*(deriv (g s) (logistic y)-2*p^2)*jac y ≤ p^2*(α/4*Real.exp (-(y-Y)/2))

lemma Frozen.growth_beta (h : Frozen g s) : growth g s ≤ (betaStar g s)^2 := by
  have hm : Real.sqrt (growth g s) ≤ betaStar g s := by
    unfold betaStar nuPlus
    linarith only [h.least_lower,Real.sqrt_nonneg ((leastSpeed g s)^2-4*growth g s)]
  exact (Real.sq_sqrt h.growth_nonneg).symm.trans_le
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) hm 2)

lemma Admissible.high_drift (hg : Admissible S g) (hs : s ∈ Ioo 0 S) (hB : betaStar g s < B) :
    ∃ k > (0:ℝ), ∃ Y : ℝ, ∀ᶠ r in 𝓝 s, ∀ y ≥ Y, ∀ p ≥ B,
      g r (logistic y)-skew y*p^2 ≤ -2*k*p^2 := by
  have hf := hg.frozen (Ioo_subset_Icc_self hs)
  have hp := hf.beta_pos.trans hB
  have ha := hf.growth_beta.trans_lt (pow_lt_pow_left₀ hB hf.beta_pos.le (by decide : 2 ≠ 0))
  obtain ⟨k,hk,hk'⟩ := exists_between (div_pos (sub_pos.mpr ha) (show 0 < 2*B^2 by positivity))
  have h₀ : growth g s < (1-2*k)*B^2 := by
    linarith only [(lt_div_iff₀ (by positivity : 0 < 2*B^2)).mp hk']
  let f := 𝓝 s ×ˢ (atTop : Filter ℝ)
  have h₁ : Tendsto Prod.fst f (𝓝 s) := tendsto_fst
  have h₂ : Tendsto (fun z => logistic z.2) f (𝓝 0) := logistic_top.comp tendsto_snd
  have h₃ : Tendsto (fun z => g z.1 (logistic z.2)) f (𝓝 (growth g s)) := by
    have hm := hg.continuous (s,0) ⟨Ioo_subset_Icc_self hs,left_mem_Icc.mpr zero_le_one⟩
    apply hm.tendsto.comp (f := fun z : ℝ × ℝ => (z.1,logistic z.2))
    exact tendsto_nhdsWithin_iff.mpr ⟨h₁.prodMk_nhds h₂,
      (h₁.eventually (Icc_mem_nhds hs.1 hs.2)).mono fun _ h => ⟨h,logistic_unit _⟩⟩
  have h₄ : Tendsto (fun z => (skew z.2-2*k)*B^2) f (𝓝 ((1-2*k)*B^2)) := by
    simpa only [mul_zero,sub_zero] using! (((h₂.const_mul 2).const_sub 1).sub_const (2*k)).mul_const (B^2)
  obtain ⟨U,hU,V,hV,he⟩ := mem_prod_iff.mp (h₃.eventually_lt h₄ h₀)
  obtain ⟨Y,hY⟩ := mem_atTop_sets.mp hV
  refine ⟨k,hk,Y,?_⟩
  filter_upwards [hU,Icc_mem_nhds hs.1 hs.2] with r hr hr' y hy p hp'
  have hj : g r (logistic y) < (skew y-2*k)*B^2 :=
    he (show (r,y) ∈ U ×ˢ V from ⟨hr,hY _ hy⟩)
  have hq := pos_of_mul_pos_left ((hg.logistic_pos hr' y).trans hj) (sq_nonneg _)
  linarith only [hj.trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hp' 2) hq.le)]

lemma Admissible.amp_bound (hg : Admissible S g) :
    ∃ C > (0:ℝ), ∀ r ∈ Icc 0 S, ∀ y, |deriv (g r) (logistic y)| ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hg.deriv_continuous
  refine ⟨|C|+1,by positivity,fun r hr y => ?_⟩
  rw [← derivWithin_of_mem_nhds (Icc_mem_nhds (FrontSelection.logistic_pos y) (logistic_lt y)),← Real.norm_eq_abs]
  exact (hC (r,logistic y) ⟨hr,logistic_unit y⟩).trans
    ((le_abs_self _).trans (le_add_of_nonneg_right one_pos.le))


lemma Admissible.high_source (hg : Admissible S g) (hB : 0 < B) (hα : 0 < α) :
    ∀ᶠ Y in atTop, ∀ r ∈ Icc 0 S, ∀ y ≥ Y, ∀ p ≥ B,
      p*(deriv (g r) (logistic y)-2*p^2)*jac y ≤ p^2*(α/4*Real.exp (-(y-Y)/2)) := by
  obtain ⟨C,hC,h₀⟩ := hg.amp_bound
  have he := Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C
  rw [mul_zero] at he
  filter_upwards [he.eventually (gt_mem_nhds (by positivity : 0 < B*(α/4)))]
    with Y hY r hr y hy p hp
  have h₁ := hB.trans_le hp
  have h₂ : jac y ≤ Real.exp (-y) :=
    (mul_le_of_le_one_right (FrontSelection.logistic_pos _).le
      (sub_le_self _ (FrontSelection.logistic_pos _).le)).trans (logi_bound _)
  have h₃ : deriv (g r) (logistic y)-2*p^2 ≤ C :=
    (sub_le_self _ (by positivity)).trans ((le_abs_self _).trans (h₀ r hr y))
  have h₄ : Real.exp (-y) ≤ Real.exp (-Y)*Real.exp (-(y-Y)/2) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [hy]
  have h₅ := (show C*Real.exp (-Y) < B*(α/4) from hY).le.trans
    (mul_le_mul_of_nonneg_right hp (by positivity))
  rw [mul_assoc]
  nth_rw 2 [sq]
  rw [mul_assoc p p,← mul_assoc p (α/4)]
  apply mul_le_mul_of_nonneg_left _ h₁.le
  refine (mul_le_mul h₃ (h₂.trans h₄) (jac_pos y).le hC.le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h₅ (Real.exp_pos _).le

lemma double_window {s : ℝ} {U : Set ℝ} (hu : U ∈ 𝓝 s) :
    ∀ᶠ σ in 𝓝[>] (0:ℝ), Icc (s-2*σ) (s+2*σ) ⊆ U := by
  have ht : Tendsto (fun σ => 2*σ) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,eventually_mem_nhdsWithin.mono fun _ h =>
      mul_pos zero_lt_two h⟩
    simpa using! ((tendsto_id (x := 𝓝 (0:ℝ))).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))).const_mul 2
  exact ht.eventually (small_window hu)

lemma Admissible.upper_region (hg : Admissible S g) (hs : s ∈ Ioo 0 S)
    (hB : betaStar g s < B) (hα : 0 < α) :
    ∃ k > (0:ℝ), ∃ Y > (0:ℝ), leastSlope g s Y < B ∧
      ∀ᶠ σ in 𝓝[>] (0:ℝ), UpperRegion g (s-2*σ) (s+2*σ) B α k Y := by
  have hf := hg.frozen (Ioo_subset_Icc_self hs)
  have hp := hf.beta_pos.trans hB
  obtain ⟨k,hk,Y,hd⟩ := hg.high_drift hs hB
  obtain ⟨z,hz₁,hz₂,hz₃,hz₄⟩ := ((eventually_gt_atTop (0:ℝ)).and ((eventually_ge_atTop Y).and
    ((hf.star_top.eventually (gt_mem_nhds hB)).and (hg.high_source hp hα)))).exists
  refine ⟨k,hk,z,hz₁,hz₃,?_⟩
  filter_upwards [double_window (U := {r | ∀ y ≥ Y, ∀ p ≥ B, g r (logistic y)-skew y*p^2 ≤ -2*k*p^2}) (s := s) hd,double_window (Icc_mem_nhds hs.1 hs.2)]
    with σ hσ hσ'
  exact ⟨hp,hα,hk,hz₁,fun r hr y hy => hσ hr y (hz₂.trans hy),fun r hr => hz₄ r (hσ' hr)⟩


lemma slow_uniform {q : ℝ → ℝ → Prop}
    (he : ∀ T t : ℕ → ℝ, Observes T t s → ∀ᶠ i in atTop, q (T i) (t i)) :
    ∀ᶠ σ in 𝓝[>] (0:ℝ), ∀ᶠ T in atTop, ∀ t, t/T ∈ Icc (s-2*σ) (s+2*σ) → q T t := by
  have h : ∀ᶠ z in (atTop : Filter ℝ) ×ˢ 𝓝 s, q z.1 (z.2*z.1) := by
    by_contra! hn
    obtain ⟨z,hz,h₀⟩ := exists_seq_forall_of_frequently hn
    have h₁ : Tendsto (fun i => (z i).1) atTop atTop := tendsto_fst.comp hz
    have h₂ : Tendsto (fun i => (z i).2) atTop (𝓝 s) := tendsto_snd.comp hz
    refine (he _ (fun i => (z i).2*(z i).1) ⟨h₁,h₂.congr' ?_⟩).exists.elim (fun i hi => h₀ i hi)
    filter_upwards [h₁.eventually (eventually_gt_atTop 0)] with i hi
    exact (mul_div_cancel_right₀ _ (ne_of_gt hi)).symm
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_prod_iff.mp h
  filter_upwards [double_window hV] with σ hσ
  filter_upwards [hU,eventually_gt_atTop (0:ℝ)] with T hT hp t ht
  simpa only [Set.mem_ofPred_eq,div_mul_cancel₀ _ hp.ne'] using
    hUV (show (T,t/T) ∈ U ×ˢ V from ⟨hT,hσ ht⟩)

lemma CommonPath.late_at {u : Fields} {v : Traces} (hc : CommonPath S g v u) (hs : s ∈ Ioo 0 S)
    (hY : 0 < Y) (hB : leastSlope g s Y < B) :
    ∀ᶠ σ in 𝓝[>] (0:ℝ), ∀ᶠ T in atTop, ∀ t, t/T ∈ Icc (s-2*σ) (s+2*σ) →
      InvertibleAt (u T) t Y → rightSlope (u T) t Y ≤ B := by
  apply slow_uniform
  intro T t ho
  have hm : ∀ᶠ i in atTop, t i ∈ Ioc 0 (S*T i) := by
    filter_upwards [ho.1.eventually (eventually_gt_atTop 0),
      ho.2.eventually (Ioc_mem_nhds hs.1 hs.2)] with i hT ht
    exact ⟨by simpa using (lt_div_iff₀ hT).mp ht.1,(div_le_iff₀ hT).mp ht.2⟩
  filter_upwards [hc.1.late_slope s (Ioo_subset_Ioc_self hs) T t ho hm _ hY _ (sub_pos.mpr hB),
    ho.1.eventually (eventually_gt_atTop 0)] with i hi hT he
  have h := hi _ _ (hc.trace _ hT) (hc.flow _ hT) Y (right_mem_Icc.mpr (by linarith)) _ he.1.2
  rw [add_sub_cancel] at h
  exact h

end FrontSelection
