module

public import Solutions.Support.MeanGrowth

/-! # Kinematics on a branch with one frozen transition -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {S sf r s t : ℝ} {g : Medium} {b a : Scalar}

lemma strictMono_deriv {f : Scalar} (hc : ContinuousOn f (Icc r s))
    (hd : ∀ t ∈ Ioo r s, ∃ v, HasDerivAt f v t ∧ 0 < v) : StrictMonoOn f (Icc r s) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hc ?_
  rw [interior_Icc]
  intro t ht
  obtain ⟨v,hv,h⟩ := hd t ht
  rwa [hv.deriv]

lemma strictAnti_deriv {f : Scalar} (hc : ContinuousOn f (Icc r s))
    (hd : ∀ t ∈ Ioo r s, ∃ v, HasDerivAt f v t ∧ v < 0) : StrictAntiOn f (Icc r s) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hc ?_
  rw [interior_Icc]
  intro t ht
  obtain ⟨v,hv,h⟩ := hd t ht
  rwa [hv.deriv]

lemma mono_deriv {f : Scalar} (hc : ContinuousOn f (Icc r s))
    (hd : ∀ t ∈ Ioo r s, ∃ v, HasDerivAt f v t ∧ 0 ≤ v) : MonotoneOn f (Icc r s) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc ?_ ?_
  · rw [interior_Icc]
    intro t ht
    obtain ⟨v,hv,_⟩ := hd t ht
    exact hv.differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    obtain ⟨v,hv,h⟩ := hd t ht
    rwa [hv.deriv]

lemma linear_root_bounds (ha : ContinuousOn a (Icc 0 S)) (hm : StrictMonoOn a (Icc 0 S))
    (hp : 0 ≤ a r) (hr : 0 ≤ r) (hrs : r < s) (hs : s ≤ S) :
    0 < chordRoot a r s ∧ Real.sqrt (a r) < chordRoot a r s ∧
      chordRoot a r s < Real.sqrt (a s) := by
  have h := average_strict_bounds ha hm hr hrs hs
  exact ⟨Real.sqrt_pos.mpr (hp.trans_lt h.1),Real.sqrt_lt_sqrt hp h.1,
    Real.sqrt_lt_sqrt (hp.trans h.1.le) h.2⟩

lemma linear_after_wave (ha : ContinuousOn a (Icc 0 S)) (hm : StrictMonoOn a (Icc 0 S))
    (hp : 0 ≤ a r) (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s ≤ S) :
    (∫ x in r..s, 2*Real.sqrt (a x)) ≤ linear a r s := by
  rcases hrs.eq_or_lt with h|h
  · simp [h]
  let k := chordRoot a r s
  have hk : 0 < k := (linear_root_bounds ha hm hp hr h hs).1
  have heq : k^2*(s-r) = primitive a s - primitive a r :=
    chordRoot_budget (hp.trans (average_strict_bounds ha hm hr h hs).1.le)
  have hr' : r ∈ Icc 0 S := ⟨hr,hrs.trans hs⟩
  have hs' : s ∈ Icc 0 S := ⟨hr.trans hrs,hs⟩
  have hi := window_integrable ha hr' hs'
  have hle := intervalIntegral.integral_mono_on hrs
    (window_integrable (continuousOn_const.mul ha.sqrt) hr' hs')
    ((intervalIntegrable_const (c := k)).add (hi.div_const k))
    (fun x hx => speed_above (hp.trans (hm.monotoneOn hr' (Icc_subset_Icc hr hs hx) hx.1)) hk)
  apply hle.trans
  rw [intervalIntegral.integral_add intervalIntegrable_const (hi.div_const k),
    intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_div,
    ← primitive_sub ha hr' hs',← heq]
  change _ ≤ 2*(s-r)*k
  field_simp
  exact le_of_eq (by ring)

def objective (a b : Scalar) (s r : ℝ) := continued a b r + linear a r s

@[simp] lemma objective_zero (a b : Scalar) (s : ℝ) : objective a b s 0 = linear a 0 s := by
  simp [objective,continued]

@[simp] lemma objective_diag (a b : Scalar) (s : ℝ) : objective a b s s = continued a b s := by
  simp [objective]

/-- Only the hypotheses used in the geometric launch analysis. -/
structure Ramp (S sf : ℝ) (g : Medium) (b : Scalar) : Prop where
  adm : Admissible S g
  branch : Branch S g b
  growing : StrictMonoOn (growth g) (Icc 0 S)
  crossing : FrozenCrossing S (growth g) b sf

namespace Ramp

variable (R : Ramp S sf g b)

include R

lemma transition : sf ∈ Ioo 0 S := R.crossing.1

lemma geo : Geometry S (growth g) (leastSpeed g) := R.branch.geometry R.adm

lemma before (hr : r ∈ Icc 0 sf) : growth g r ≤ b r ^ 2 := by
  rcases hr.2.eq_or_lt with h|h
  · rw [h, R.crossing.2.1]
  exact (R.crossing.2.2.1 _ ⟨hr.1,h⟩).le

lemma after (hr : r ∈ Icc sf S) : leastSpeed g r = 2 * Real.sqrt (growth g r) := by
  have hr' := Icc_subset_Icc_left R.transition.1.le hr
  rw [R.branch.least_eq r hr']
  rcases hr.1.eq_or_lt with h|h
  · subst r
    have hp := R.branch.pos sf hr'
    simp only [R.crossing.2.1,le_refl,ite_true,branchSpeed,Real.sqrt_sq hp.le]
    field_simp
    ring
  rw [ite_eq_right (R.crossing.2.2.2 r ⟨h,hr.2⟩).not_ge]

lemma wave_before (hr : r ∈ Icc 0 s) (hs : s ≤ sf) :
    (∫ x in r..s, leastSpeed g x) =
    continued (growth g) b s - continued (growth g) b r := by
  have h := hs.trans R.transition.2.le
  rw [continued,primitive_sub (R.branch.speed_continuous R.adm)
    ⟨hr.1,hr.2.trans h⟩ ⟨hr.1.trans hr.2,h⟩]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hr.2]
  intro x hx
  rw [R.branch.least_eq x (Icc_subset_Icc hr.1 h hx),
    ite_eq_left (R.before (Icc_subset_Icc hr.1 hs hx))]

lemma wave_after (hr : r ∈ Icc sf s) (hs : s ≤ S) :
    (∫ x in r..s, leastSpeed g x) ≤ linear (growth g) r s := by
  have h := R.transition.1.le.trans hr.1
  refine le_trans (le_of_eq ?_) (linear_after_wave R.adm.growth_continuous R.growing
    (R.adm.growth_nonneg r ⟨h,hr.2.trans hs⟩) h hr.2 hs)
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hr.2]
  exact fun x hx => R.after (Icc_subset_Icc hr.1 hs hx)

lemma step_ge (hs : s ∈ Icc 0 sf) : continued (growth g) b s ≤ stepPath g s := by
  have hs' := Icc_subset_Icc_right R.transition.2.le hs
  have hw := (path_lub R.geo step_floor hs').1 (sums_wave _ _ _ _ _ hs.1)
  rw [R.wave_before (left_mem_Icc.mpr hs.1) hs.2] at hw
  simpa [continued,stepPath,position] using hw

lemma step_objective (hr : r ∈ Icc 0 sf) (hrs : r ≤ s) (hs : s ≤ S) :
    objective (growth g) b s r ≤ stepPath g s :=
  (add_le_add (R.step_ge hr) le_rfl).trans
    (path_linear R.geo R.growing.monotoneOn step_floor ⟨hr.1,hrs⟩ hs)

lemma average_pos (hr : 0 ≤ r) (hrs : r < s) (hs : s ≤ S) :
    0 < average (growth g) r s :=
  (R.adm.growth_nonneg _ ⟨hr, hrs.le.trans hs⟩).trans_lt
    (average_strict_bounds R.adm.growth_continuous R.growing hr hrs hs).1

lemma roots (hr : 0 ≤ r) (hrs : r < s) (hs : s ≤ S) :
    0 < chordRoot (growth g) r s ∧ Real.sqrt (growth g r) < chordRoot (growth g) r s ∧
      chordRoot (growth g) r s < Real.sqrt (growth g s) :=
  linear_root_bounds R.adm.growth_continuous R.growing
    (R.adm.growth_nonneg _ ⟨hr,hrs.le.trans hs⟩) hr hrs hs

lemma merge (hr : 0 ≤ r) (hrt : r ≤ t) (hts : t ≤ s) (hs : s ≤ S) :
    linear (growth g) r t + linear (growth g) t s ≤ linear (growth g) r s :=
  linear_merge R.adm.growth_continuous R.growing hr hrt hts hs
    (R.adm.growth_nonneg _ ⟨hr, hrt.trans (hts.trans hs)⟩)

lemma objective_cont (hs : s ≤ S) : ContinuousOn (objective (growth g) b s) (Icc 0 s) :=
  ((R.branch.continued_continuous R.adm).mono (Icc_subset_Icc_right hs)).add
    (linear_continuous_left R.adm.growth_continuous hs)

lemma g_cont (hs : s ≤ S) :
    ContinuousOn (fun r => testG (growth g) b r s) (Icc 0 s) :=
  (((R.branch.1.mono (Icc_subset_Icc_right hs)).pow 2).sub
    ((average_continuous R.adm.growth_continuous).comp
      (continuousOn_id.prodMk continuousOn_const) (fun _ h => ⟨h.1,h.2,hs⟩)))

lemma g_mono (h : LaunchSign S sf (growth g) b true) (hs : s ∈ Ioc 0 S) :
    StrictMonoOn (fun r => testG (growth g) b r s) (Icc 0 (min s sf)) :=
  strictMono_deriv ((R.g_cont hs.2).mono (Icc_subset_Icc_right (min_le_left _ _))) (h s hs)

lemma g_anti (h : LaunchSign S sf (growth g) b false) (hs : s ∈ Ioc 0 S) :
    StrictAntiOn (fun r => testG (growth g) b r s) (Icc 0 (min s sf)) :=
  strictAnti_deriv ((R.g_cont hs.2).mono (Icc_subset_Icc_right (min_le_left _ _))) (h s hs)

lemma objective_sign (hs : s ∈ Ioc 0 S) (hr : r ∈ Ioo 0 (min s sf)) :
    ∃ v, HasDerivAt (objective (growth g) b s) v r ∧
      (0 < testG (growth g) b r s → 0 < v) ∧
      (testG (growth g) b r s < 0 → v < 0) ∧
      (testG (growth g) b r s = 0 → v = 0) := by
  obtain ⟨hrs,hrf⟩ := lt_min_iff.mp hr.2
  let k := chordRoot (growth g) r s
  have hb := R.branch.pos r ⟨hr.1.le,hrs.le.trans hs.2⟩
  have hk : 0 < k := (R.roots hr.1.le hrs hs.2).1
  have ha := R.adm.growth_nonneg r ⟨hr.1.le,hrs.le.trans hs.2⟩
  have hsqr := (R.roots hr.1.le hrs hs.2).2.1
  have he : testG (growth g) b r s = (b r-k)*(b r+k) := by
    unfold testG
    rw [← chordRoot_sq (R.average_pos hr.1.le hrs hs.2).le]
    unfold k
    ring
  have hbk : growth g r < b r*k := by
    have h1 : Real.sqrt (growth g r) ≤ b r :=
      Real.sqrt_le_iff.mpr ⟨hb.le,R.before ⟨hr.1.le,hrf.le⟩⟩
    have h2 : Real.sqrt (growth g r) < k := hsqr
    nlinarith [Real.sq_sqrt ha, mul_lt_mul_of_pos_left h2 hb,
      mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg (growth g r))]
  let d := (b r*k-growth g r)/(b r*k)
  have hd : 0 < d := div_pos (sub_pos.mpr hbk) (mul_pos hb hk)
  have hn : 0 < b r+k := add_pos hb hk
  have h₁ := primitive_deriv_interior (R.branch.speed_continuous R.adm)
    (show r ∈ Ioo 0 S from ⟨hr.1, hrs.trans_le hs.2⟩)
  have h₂ := (linear_deriv_left R.adm.growth_continuous hr.1.le hrs hs.2
    (R.average_pos hr.1.le hrs hs.2)).hasDerivAt (Ico_mem_nhds hr.1 hrs)
  have eq : branchSpeed (growth g) b r + -arrival (growth g) r k = (b r-k)*d := by
    unfold d branchSpeed arrival
    field_simp
    ring
  refine ⟨(b r-k)*d,eq ▸ (show HasDerivAt (objective (growth g) b s)
    (branchSpeed (growth g) b r + -arrival (growth g) r k) r from h₁.add h₂),?_⟩
  rw [he]
  exact ⟨fun h => mul_pos (pos_of_mul_pos_left h hn.le) hd,
    fun h => mul_neg_of_neg_of_pos (neg_of_mul_neg_left h hn.le) hd,
    fun h => by rw [(mul_eq_zero.mp h).resolve_right hn.ne',zero_mul]⟩

lemma obj_increasing (hs : s ∈ Ioc 0 S) (hr : 0 ≤ r) (ht : t ≤ min s sf)
    (h : ∀ v ∈ Ioo r t, 0 < testG (growth g) b v s) :
    StrictMonoOn (objective (growth g) b s) (Icc r t) := by
  refine strictMono_deriv ((R.objective_cont hs.2).mono
    (Icc_subset_Icc hr (le_trans ht (min_le_left _ _)))) ?_
  intro v hv
  obtain ⟨z,hz,h1,_⟩ := R.objective_sign hs (Ioo_subset_Ioo hr ht hv)
  exact ⟨z,hz,h1 (h v hv)⟩

lemma obj_decreasing (hs : s ∈ Ioc 0 S) (hr : 0 ≤ r) (ht : t ≤ min s sf)
    (h : ∀ v ∈ Ioo r t, testG (growth g) b v s < 0) :
    StrictAntiOn (objective (growth g) b s) (Icc r t) := by
  refine strictAnti_deriv ((R.objective_cont hs.2).mono
    (Icc_subset_Icc hr (le_trans ht (min_le_left _ _)))) ?_
  intro v hv
  obtain ⟨z,hz,_,h2,_⟩ := R.objective_sign hs (Ioo_subset_Ioo hr ht hv)
  exact ⟨z,hz,h2 (h v hv)⟩

lemma test_terminal (hs : s ∈ Icc 0 sf) : 0 ≤ testG (growth g) b s s := by
  simpa [testG] using sub_nonneg.mpr (R.before hs)

lemma test_late (hs : s ∈ Ioc sf S) : testG (growth g) b sf s < 0 := by
  rw [testG, ← R.crossing.2.1]
  exact sub_neg.mpr (average_strict_bounds R.adm.growth_continuous R.growing
    R.transition.1.le hs.1 hs.2).1

lemma objective_before (h : LaunchSign S sf (growth g) b false) (hs : s ∈ Ioc 0 sf)
    (hr : r ∈ Icc 0 s) : objective (growth g) b s r ≤ continued (growth g) b s := by
  have hs' : s ∈ Ioc 0 S := ⟨hs.1,hs.2.trans R.transition.2.le⟩
  have hm := R.g_anti h hs'
  rw [min_eq_left hs.2] at hm
  have hpos := R.test_terminal (Ioc_subset_Icc_self hs)
  have hi : StrictMonoOn (objective (growth g) b s) (Icc 0 s) :=
    R.obj_increasing hs' le_rfl (le_min le_rfl hs.2)
      (fun _ hv => hpos.trans_lt (hm (Ioo_subset_Icc_self hv)
        (right_mem_Icc.mpr hs.1.le) hv.2))
  simpa using hi.monotoneOn hr (right_mem_Icc.mpr hs.1.le) hr.2

lemma endpoint_max (h : LaunchSign S sf (growth g) b true) (hs : s ∈ Ioc 0 sf)
    (hr : r ∈ Icc 0 s) : objective (growth g) b s r ≤
    max (linear (growth g) 0 s) (continued (growth g) b s) := by
  have hs' : s ∈ Ioc 0 S := ⟨hs.1,hs.2.trans R.transition.2.le⟩
  have hm := R.g_mono h hs'
  rw [min_eq_left hs.2] at hm
  rcases le_total (testG (growth g) b r s) 0 with hle|hge
  · have h1 := R.obj_decreasing hs' (r := 0) (t := r) le_rfl
      (le_min hr.2 (hr.2.trans hs.2)) fun _ hv =>
        (hm ⟨hv.1.le,hv.2.le.trans hr.2⟩ hr hv.2).trans_le hle
    refine le_max_of_le_left ?_
    simpa using h1.antitoneOn (left_mem_Icc.mpr hr.1) (right_mem_Icc.mpr hr.1) hr.1
  have h2 := R.obj_increasing hs' (r := r) (t := s) hr.1 (le_min le_rfl hs.2)
    fun _ hv => hge.trans_lt (hm hr ⟨hr.1.trans hv.1.le,hv.2.le⟩ hv.1)
  refine le_max_of_le_right ?_
  simpa using h2.monotoneOn (left_mem_Icc.mpr hr.2) (right_mem_Icc.mpr hr.2) hr.2

lemma obj_late_decreasing (h : LaunchSign S sf (growth g) b true) (hs : s ∈ Icc sf S) :
    StrictAntiOn (objective (growth g) b s) (Icc 0 sf) := by
  have hs' : s ∈ Ioc 0 S := ⟨R.transition.1.trans_le hs.1,hs.2⟩
  have hm := R.g_mono h hs'
  rw [min_eq_right hs.1] at hm
  have hend : testG (growth g) b sf s ≤ 0 := by
    rcases hs.1.eq_or_lt with h|h
    · subst s
      simp [testG,R.crossing.2.1]
    exact (R.test_late ⟨h,hs.2⟩).le
  exact R.obj_decreasing hs' le_rfl (le_min hs.1 le_rfl)
    fun _ hv => (hm (Ioo_subset_Icc_self hv) (right_mem_Icc.mpr R.transition.1.le) hv.2).trans_le hend

end Ramp

end FrontSelection
