module

public import Solutions.Support.LaunchMaximum
public import Mathlib.Tactic.Choose

/-! # Differentiation of a maximum with a continuous launch -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {r s t S sf : ℝ} {J : Set ℝ} {Y ρ : Scalar} {f F : ℝ → Scalar}

/-- A pair of competitors based at the endpoints bounds the secant between them. -/
lemma moving_slope (hρ : MapsTo ρ (Ioc sf S) J)
    (he : ∀ u ∈ Ioc sf S, Y u = f (ρ u) u)
    (hmax : ∀ u ∈ Ioc sf S, ∀ v ∈ J, f v u ≤ Y u)
    (hc : ∀ v ∈ J, ContinuousOn (f v) (Ioc sf S))
    (hd : ∀ v ∈ J, ∀ u ∈ Ioo sf S, HasDerivAt (f v) (F v u) u)
    (hs : s ∈ Ioc sf S) (ht : t ∈ Ioc sf S) (hst : s < t) :
    ∃ x ∈ Ioo s t, ∃ y ∈ Ioo s t, F (ρ s) x ≤ slope Y s t ∧ slope Y s t ≤ F (ρ t) y := by
  have mh (v : ℝ) (hv : v ∈ J) :=
    exists_hasDerivAt_eq_slope (f v) (F v) hst
      ((hc v hv).mono (show Icc s t ⊆ Ioc sf S from
        fun _ h => ⟨hs.1.trans_le h.1, h.2.trans ht.2⟩))
      (fun u hu => hd v hv u (Ioo_subset_Ioo hs.1.le ht.2 hu))
  obtain ⟨x,hx,hx'⟩ := mh _ (hρ hs)
  obtain ⟨y,hy,hy'⟩ := mh _ (hρ ht)
  refine ⟨x,hx,y,hy,?_⟩
  rw [hx',hy',slope_def_field]
  constructor
  · exact div_le_div_of_nonneg_right (sub_le_sub (hmax t ht _ (hρ hs)) (he s hs).le)
      (sub_nonneg.mpr hst.le)
  · exact div_le_div_of_nonneg_right (sub_le_sub (he t ht).le (hmax s hs _ (hρ ht)))
      (sub_nonneg.mpr hst.le)

lemma moving_deriv (hρ : MapsTo ρ (Ioc sf S) J) (hcont : ContinuousOn ρ (Ioc sf S))
    (he : ∀ u ∈ Ioc sf S, Y u = f (ρ u) u)
    (hmax : ∀ u ∈ Ioc sf S, ∀ v ∈ J, f v u ≤ Y u)
    (hc : ∀ v ∈ J, ContinuousOn (f v) (Ioc sf S))
    (hd : ∀ v ∈ J, ∀ u ∈ Ioo sf S, HasDerivAt (f v) (F v u) u)
    (hF : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (J ×ˢ Ioc sf S))
    (hs : s ∈ Ioc sf S) : HasDerivWithinAt Y (F (ρ s) s) (Ioc sf S) s := by
  refine hasDerivWithinAt_iff_tendsto_slope.mpr (Metric.tendsto_nhdsWithin_nhds.mpr ?_)
  intro ε hε
  obtain ⟨δ,hδ,hδ'⟩ := Metric.continuousWithinAt_iff.mp (hF (ρ s,s) ⟨hρ hs,hs⟩) ε hε
  obtain ⟨η,hη,hη'⟩ := Metric.continuousWithinAt_iff.mp (hcont s hs) δ hδ
  refine ⟨min η δ,lt_min hη hδ,?_⟩
  rintro t ⟨ht,hts⟩ hdist
  have hbound {u v : ℝ} (hu : u ∈ Ioc sf S) (hv : v ∈ Ioc sf S) (huv : u < v)
      (h1 : dist u s < min η δ) (h2 : dist v s < min η δ) :
      dist (slope Y u v) (F (ρ s) s) < ε := by
    obtain ⟨x,hx,y,hy,hlo,hhi⟩ := moving_slope hρ he hmax hc hd hu hv huv
    have hclose {w z : ℝ} (hw : w ∈ Ioc sf S) (hw' : dist w s < min η δ) (hz : z ∈ Ioo u v) :
        dist (F (ρ w) z) (F (ρ s) s) < ε := by
      apply hδ' (x := (ρ w,z)) ⟨hρ hw,hu.1.trans hz.1,hz.2.le.trans hv.2⟩
      rw [Prod.dist_eq]
      refine max_lt (hη' hw (lt_min_iff.mp hw').1) ?_
      simp only [Real.dist_eq] at h1 h2 ⊢
      exact (abs_le_max_abs_abs (sub_le_sub hz.1.le (le_refl s))
        (sub_le_sub hz.2.le (le_refl s))).trans_lt
        (max_lt (lt_min_iff.mp h1).2 (lt_min_iff.mp h2).2)
    have hx' := hclose hu h1 hx
    have hy' := hclose hv h2 hy
    simp only [Real.dist_eq] at hx' hy' ⊢
    exact (abs_le_max_abs_abs (sub_le_sub hlo le_rfl) (sub_le_sub hhi le_rfl)).trans_lt
      (max_lt hx' hy')
  have hs' : dist s s < min η δ := by simpa using lt_min hη hδ
  rcases lt_or_gt_of_ne (show t ≠ s from hts) with h|h
  · rw [slope_comm]
    exact hbound ht hs h hdist hs'
  exact hbound hs ht h hs' hdist

namespace Ramp

variable {g : Medium} {b : Scalar} (R : Ramp S sf g b)
include R

lemma g_cont_right (hr : r ∈ Icc 0 sf) :
    ContinuousOn (testG (growth g) b r) (Ioc sf S) :=
  continuousOn_const.sub ((average_continuous R.adm.growth_continuous).comp
    (continuousOn_const.prodMk continuousOn_id)
    (fun _ h => ⟨hr.1,hr.2.trans h.1.le,h.2⟩))

lemma launch_continuous (hρ : MapsTo ρ (Ioc sf S) (Icc 0 sf))
    (hl : ∀ s ∈ Ioc sf S, ∀ v ∈ Icc 0 sf, v < ρ s → 0 < testG (growth g) b v s)
    (hu : ∀ s ∈ Ioc sf S, ∀ v ∈ Icc 0 sf, ρ s < v → testG (growth g) b v s < 0) :
    ContinuousOn ρ (Ioc sf S) := by
  intro s hs
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro a ha
    by_cases ha' : a < 0
    · filter_upwards [self_mem_nhdsWithin] with t ht using ha'.trans_le (hρ ht).1
    obtain ⟨v,hav,hv⟩ := exists_between ha
    have hv' : v ∈ Icc 0 sf := ⟨(le_of_not_gt ha').trans hav.le,hv.le.trans (hρ hs).2⟩
    filter_upwards [self_mem_nhdsWithin,
      tendsto_const_nhds.eventually_lt (R.g_cont_right hv' s hs).tendsto (hl s hs _ hv' hv)]
      with t ht ht'
    exact hav.trans_le (le_of_not_gt fun h => (hu t ht _ hv' h).not_ge ht'.le)
  intro a ha
  by_cases ha' : sf < a
  · filter_upwards [self_mem_nhdsWithin] with t ht using (hρ ht).2.trans_lt ha'
  obtain ⟨v,hv,hav⟩ := exists_between ha
  have hv' : v ∈ Icc 0 sf := ⟨(hρ hs).1.trans hv.le,hav.le.trans (le_of_not_gt ha')⟩
  filter_upwards [self_mem_nhdsWithin,
    (R.g_cont_right hv' s hs).tendsto.eventually_lt tendsto_const_nhds (hu s hs _ hv' hv)]
    with t ht ht'
  exact lt_of_le_of_lt (le_of_not_gt fun h => (hl t ht _ hv' h).not_ge ht'.le) hav

lemma launch_deriv (hρ : MapsTo ρ (Ioc sf S) (Icc 0 sf)) (hcont : ContinuousOn ρ (Ioc sf S))
    (he : ∀ s ∈ Ioc sf S, stepPath g s = objective (growth g) b s (ρ s))
    (hs : s ∈ Ioc sf S) :
    SpeedAt S (stepPath g) s (arrival (growth g) s (chordRoot (growth g) (ρ s) s)) := by
  refine speedAt_of_within hs (moving_deriv (f := fun r s => objective (growth g) b s r)
    (F := fun r s => arrival (growth g) s (chordRoot (growth g) r s))
    hρ hcont he (fun _ h _ hv => R.step_objective hv (hv.2.trans h.1.le) h.2) ?_ ?_ ?_ hs)
  · intro r hr
    exact continuousOn_const.add ((linear_continuous_right R.adm.growth_continuous hr.1).mono
      (fun _ h => ⟨hr.2.trans h.1.le,h.2⟩))
  · intro r hr u hu
    have hru := hr.2.trans_lt hu.1
    have hd := linear_deriv_right R.adm.growth_continuous hr.1 hru hu.2.le
      (R.average_pos hr.1 hru hu.2.le)
    exact (hd.hasDerivAt (Ioc_mem_nhds hru hu.2)).const_add _
  have hk := (chordRoot_continuous R.adm.growth_continuous).mono
    (show Icc 0 sf ×ˢ Ioc sf S ⊆ timeTriangle S from
      fun _ h => ⟨h.1.1,h.1.2.trans h.2.1.le,h.2.2⟩)
  exact hk.add ((R.adm.growth_continuous.comp continuous_snd.continuousOn
    (fun _ (h : _ ∈ Icc 0 sf ×ˢ Ioc sf S) => ⟨R.transition.1.le.trans h.2.1.le,h.2.2⟩)).div hk
    (fun _ h => (R.roots h.1.1 (h.1.2.trans_lt h.2.1) h.2.2).1.ne'))

lemma negative_test (h : LaunchSign S sf (growth g) b false) :
    EqOn (stepPath g) (continued (growth g) b) (Icc 0 sf) ∧ ∀ s ∈ Ioc sf S,
      ∃ r ∈ Ico 0 sf,
        (if testG (growth g) b 0 s ≤ 0 then r = 0
        else UniqueRoot (Ioo 0 sf) (fun v => testG (growth g) b v s) r) ∧
        stepPath g s = objective (growth g) b s r ∧
        IsGreatest (objective (growth g) b s '' Icc 0 sf) (stepPath g s) ∧
        SpeedAt S (stepPath g) s (arrival (growth g) s (chordRoot (growth g) r s)) := by
  have hpre := R.pre_path (fun _ hs _ hr => R.objective_before h hs hr)
  choose! ρ hρ htest hl hu using fun s hs => R.best_start h (s := s) hs
  have hmap : MapsTo ρ (Ioc sf S) (Icc 0 sf) := fun _ hs => Ico_subset_Icc_self (hρ _ hs)
  have hcont := R.launch_continuous hmap hl hu
  have hmax (s : ℝ) (hs : s ∈ Ioc sf S) := R.post_max hpre (Ioc_subset_Icc_self hs) (hmap hs)
    fun v hv => if e : v = ρ s then e ▸ le_rfl
      else (R.maximize hs (hρ s hs) (hl s hs) (hu s hs) v hv e).le
  exact ⟨hpre,fun s hs => ⟨ρ s,hρ s hs,htest s hs,(hmax s hs).1,(hmax s hs).2,
    R.launch_deriv hmap hcont (fun v hv => (hmax v hv).1) hs⟩⟩

end Ramp

end FrontSelection
