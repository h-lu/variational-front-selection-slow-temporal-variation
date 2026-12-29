module

public import Solutions.Support.MovingHull

/-! # Joint continuity of the integral of the square root of a moving concave slope -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {a : Scalar} {S r s x : ℝ} {p : BudgetPoint}

lemma concave_limit_deriv {ι : Type*} {l : Filter ι} {F : ι → Scalar} {G : Scalar}
    {J : ι → Set ℝ} (hx : x ∈ Ioo r s)
    (hJ : ∀ t ∈ Ioo r s, ∀ᶠ i in l, t ∈ J i)
    (hc : ∀ᶠ i in l, ConcaveOn ℝ (J i) (F i))
    (ht : ∀ t ∈ Ioo r s, Tendsto (fun i => F i t) l (𝓝 (G t)))
    (hd : ∀ᶠ i in l, DifferentiableAt ℝ (F i) x) (hg : DifferentiableAt ℝ G x) :
    Tendsto (fun i => deriv (F i) x) l (𝓝 (deriv G x)) := by
  have hsec (t : ℝ) (hrt : t ∈ Ioo r s) (hnt : t ≠ x) :
      Tendsto (fun i => slope (F i) x t) l (𝓝 (slope G x t)) := by
    simp only [slope_def_field]
    exact ((ht _ hrt).sub (ht _ hx)).div_const _
  have hs := hg.hasDerivAt.tendsto_slope
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro b hb
    obtain ⟨t,ht,ht'⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hx.2)).and
      (tendsto_const_nhds.eventually_lt (hs.mono_left (nhdsGT_le_nhdsNE x)) hb)).exists
    have htx : t ∈ Ioo r s := ⟨hx.1.trans ht.1,ht.2⟩
    filter_upwards [hJ _ hx,hJ _ htx,hc,hd,
      tendsto_const_nhds.eventually_lt (hsec t htx ht.1.ne') ht'] with i hx' ht'' hc' hd' hs'
    exact hs'.trans_le (hc'.slope_le_deriv hx' ht'' ht.1 hd')
  intro b hb
  obtain ⟨t,ht,ht'⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hx.1)).and
    ((hs.mono_left (nhdsLT_le_nhdsNE x)).eventually_lt tendsto_const_nhds hb)).exists
  have htx : t ∈ Ioo r s := ⟨ht.1,ht.2.trans hx.2⟩
  filter_upwards [hJ _ hx,hJ _ htx,hc,hd,
    (hsec t htx ht.2.ne).eventually_lt tendsto_const_nhds ht'] with i hx' ht'' hc' hd' hs'
  rw [slope_comm] at hs'
  exact (hc'.deriv_le_slope ht'' hx' ht.2 hd').trans_lt hs'

def slopeDensity (a : Scalar) (p : BudgetPoint) :=
  (Ioo p.1 p.2.1).indicator (fun x => Real.sqrt (deriv (paidHull a p) x))

lemma slopeDensity_int (hp : p ∈ budget S a) :
    effective a p.1 p.2.1 p.2.2 = 2 * ∫ x in Icc (0:ℝ) S, slopeDensity a p x := by
  rw [effective,intervalIntegral.integral_of_le hp.2.1.1,slopeDensity,integral_indicator
    measurableSet_Ioo,Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_self_of_subset_left (Ioo_subset_Icc_self.trans (Icc_subset_Icc hp.1.1 hp.2.1.2)),
    restrict_Ioo_eq_restrict_Icc,restrict_Ioc_eq_restrict_Icc]
  rfl

lemma slopeDensity_meas (a : Scalar) (p : BudgetPoint) :
    Measurable (slopeDensity a p) :=
  (measurable_deriv _).sqrt.indicator measurableSet_Ioo

lemma ae_not_point (t : ℝ) : ∀ᵐ x ∂volume, x ≠ t := by
  rw [ae_iff]
  simp

namespace GrowthWindow

variable (A : GrowthWindow S a)
include A

lemma slopeDensity_bound (hp : p ∈ budget S a) :
    ∀ᵐ x ∂volume, ‖slopeDensity a p x‖ ≤ Real.sqrt (sSup (a '' Icc 0 S)) := by
  rcases hp.2.1.1.eq_or_lt with e|e
  · simp [slopeDensity,e,Real.sqrt_nonneg]
  have hc := A.cap_bound hp.1.1 e hp.2.1.2 hp.2.2.1 (M := sSup (a '' Icc 0 S))
    (fun v hv => (A.max le_rfl (hp.1.1.trans hp.1.2) le_rfl).2
      ⟨v,Icc_subset_Icc hp.1.1 hp.2.1.2 hv,rfl⟩)
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
    (A.paid_bounds hp.1.1 e hp.2.1.2 hp.2.2)] with x hx
  unfold slopeDensity
  by_cases hx' : x ∈ Ioo p.1 p.2.1
  · rw [indicator_of_mem hx',Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt ((hx (Ioo_subset_Icc_self hx')).2.trans hc)
  rw [indicator_of_notMem hx',norm_zero]
  exact Real.sqrt_nonneg _

lemma paid_diff_inside (p : BudgetPoint) :
    ∀ᵐ x ∂volume, p ∈ budget S a → x ∈ Ioo p.1 p.2.1 →
      DifferentiableAt ℝ (paidHull a p) x := by
  by_cases hp : p ∈ budget S a
  · rcases hp.2.1.1.eq_or_lt with e|e
    · simp [e]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
      (A.paid_data hp.1.1 e hp.2.1.2 hp.2.2.1).ae_diff] with x hx
      using fun _ h => hx (Ioo_subset_Icc_self h)
  simp [hp]

lemma slopeDensity_tendsto {w : ℕ → BudgetPoint}
    (hw : Tendsto w atTop (𝓝[budget S a] p)) (hp : p ∈ budget S a) :
    ∀ᵐ x ∂volume, Tendsto (fun n => slopeDensity a (w n) x) atTop (𝓝 (slopeDensity a p x)) := by
  have hd := ae_all_iff.mpr (fun n => A.paid_diff_inside (w n))
  filter_upwards [hd,A.paid_diff_inside p,ae_not_point p.1,ae_not_point p.2.1]
    with x hd' hd₀ hx₁ hx₂
  obtain ⟨hw',hw₀⟩ := tendsto_nhdsWithin_iff.mp hw
  have h₁ := hw'.fst_nhds
  have h₂ := hw'.snd_nhds.fst_nhds
  by_cases hx : x ∈ Ioo p.1 p.2.1
  · have hJ (t : ℝ) (ht : t ∈ Ioo p.1 p.2.1) :
        ∀ᶠ n in atTop, t ∈ Ioo (w n).1 (w n).2.1 :=
      (h₁.eventually_lt tendsto_const_nhds ht.1).and
        (tendsto_const_nhds.eventually_lt h₂ ht.2)
    have hlim : Tendsto (fun n => deriv (paidHull a (w n)) x) atTop
        (𝓝 (deriv (paidHull a p) x)) := by
      refine concave_limit_deriv (J := fun n => Icc (w n).1 (w n).2.1) hx
        (fun t ht => (hJ t ht).mono fun _ h => Ioo_subset_Icc_self h) ?_
        (fun _ ht => A.paidHull_tendsto hw hp ht) ?_ (hd₀ hp hx)
      · filter_upwards [hw₀,hJ x hx] with n hn hn' using
          (A.paid_data hn.1.1 (hn'.1.trans hn'.2) hn.2.1.2 hn.2.2.1).concave
      · filter_upwards [hw₀,hJ x hx] with n hn hn' using hd' n hn hn'
    rw [slopeDensity,indicator_of_mem hx]
    refine hlim.sqrt.congr' ?_
    filter_upwards [hJ x hx] with n hn using (indicator_of_mem hn (fun y => Real.sqrt (deriv (paidHull a (w n)) y))).symm
  have hJ : ∀ᶠ n in atTop, x ∉ Ioo (w n).1 (w n).2.1 := by
    rcases lt_or_gt_of_ne hx₁ with h|h
    · filter_upwards [tendsto_const_nhds.eventually_lt h₁ h] with n hn
        using fun H => hn.not_ge H.1.le
    have h' : p.2.1 < x := (le_of_not_gt (fun h' => hx ⟨h,h'⟩)).lt_of_ne hx₂.symm
    filter_upwards [h₂.eventually_lt tendsto_const_nhds h'] with n hn
      using fun H => hn.not_ge H.2.le
  rw [slopeDensity,indicator_of_notMem hx]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hJ] with n hn using (indicator_of_notMem hn (fun y => Real.sqrt (deriv (paidHull a (w n)) y))).symm

lemma effective_continuous :
    ContinuousOn (fun p : BudgetPoint => effective a p.1 p.2.1 p.2.2) (budget S a) := by
  intro p hp
  apply tendsto_iff_seq_tendsto.mpr
  intro w hw
  have hw' := (tendsto_nhdsWithin_iff.mp hw).2
  have him := tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Icc 0 S)) (F := fun n => slopeDensity a (w n))
    (fun _ => Real.sqrt (sSup (a '' Icc 0 S)))
    (Eventually.of_forall fun _ => (slopeDensity_meas _ _).aestronglyMeasurable)
    (hw'.mono fun _ h => ae_restrict_of_ae (A.slopeDensity_bound h))
    (integrableOn_const (s := Icc 0 S) measure_Icc_lt_top.ne)
    (ae_restrict_of_ae (A.slopeDensity_tendsto hw hp))
  simp only [Function.comp_def]
  rw [slopeDensity_int hp]
  apply (him.const_mul 2).congr'
  filter_upwards [hw'] with n hn using (slopeDensity_int hn).symm

end GrowthWindow

end FrontSelection
