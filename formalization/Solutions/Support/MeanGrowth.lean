module

public import Solutions.Support.Branch

/-! # Joint continuity of chord data through the diagonal -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {S r s t : ℝ} {a : Scalar}

def timeTriangle (S : ℝ) := {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ S}

@[simp] lemma average_diag (a : Scalar) (s : ℝ) : average a s s = a s := by simp [average]
@[simp] lemma linear_diag (a : Scalar) (s : ℝ) : linear a s s = 0 := by simp [linear]

lemma average_continuous (ha : ContinuousOn a (Icc 0 S)) :
    ContinuousOn (fun p : ℝ × ℝ => average a p.1 p.2) (timeTriangle S) := by
  rintro ⟨r,s⟩ ⟨hr,hrs,hs⟩
  change 0 ≤ r at hr
  change r ≤ s at hrs
  change s ≤ S at hs
  rcases hrs.eq_or_lt with rfl|h
  · apply Metric.continuousWithinAt_iff.mpr
    intro ε hε
    obtain ⟨δ,hδ,he⟩ := Metric.continuousWithinAt_iff.mp (ha r ⟨hr,hs⟩) ε hε
    refine ⟨δ,hδ,?_⟩
    rintro ⟨x,y⟩ ⟨hx,hxy,hy⟩ hd
    change x ≤ y at hxy
    change dist (average a x y) (average a r r) < ε
    rw [average_diag]
    rw [Prod.dist_eq] at hd
    rcases hxy.eq_or_lt with h|h
    · subst y
      rw [average_diag]
      exact he ⟨hx,hy⟩ (max_lt_iff.mp hd).1
    obtain ⟨z,hz,eq⟩ := average_witness ha hx h hy
    rw [← eq]
    apply he (Ioo_subset_Icc_self (Ioo_subset_Ioo hx hy hz))
    simp only [Real.dist_eq] at hd ⊢
    exact (abs_le_max_abs_abs (sub_le_sub hz.1.le (le_refl r))
      (sub_le_sub hz.2.le (le_refl r))).trans_lt hd
  · have hp := primitive_continuous ha
    have hq : ContinuousWithinAt (fun p : ℝ × ℝ =>
        (primitive a p.2 - primitive a p.1) / (p.2 - p.1)) (timeTriangle S) (r,s) :=
      (((hp.comp continuous_snd.continuousOn (fun p (h : p ∈ timeTriangle S) =>
          ⟨h.1.trans h.2.1,h.2.2⟩)).sub
        (hp.comp continuous_fst.continuousOn (fun p (h : p ∈ timeTriangle S) =>
          ⟨h.1,h.2.1.trans h.2.2⟩))) (r,s) ⟨hr,h.le,hs⟩).div
        (continuous_snd.sub continuous_fst).continuousWithinAt (sub_ne_zero.mpr h.ne')
    apply hq.congr_of_eventuallyEq
    · filter_upwards [eventually_nhdsWithin_of_eventually_nhds
        ((continuous_fst.continuousAt (x := (r,s))).eventually_lt
          continuous_snd.continuousAt h)] with p hp
      exact ite_eq_right hp.ne
    · exact ite_eq_right h.ne

lemma chordRoot_continuous (ha : ContinuousOn a (Icc 0 S)) :
    ContinuousOn (fun p : ℝ × ℝ => chordRoot a p.1 p.2) (timeTriangle S) :=
  (average_continuous ha).sqrt

lemma linear_continuous (ha : ContinuousOn a (Icc 0 S)) :
    ContinuousOn (fun p : ℝ × ℝ => linear a p.1 p.2) (timeTriangle S) :=
  (continuousOn_const.mul (continuous_snd.sub continuous_fst).continuousOn).mul
    (chordRoot_continuous ha)

lemma linear_continuous_left (ha : ContinuousOn a (Icc 0 S)) (hs : s ≤ S) :
    ContinuousOn (fun r => linear a r s) (Icc 0 s) :=
  (linear_continuous ha).comp (continuousOn_id.prodMk continuousOn_const)
    (fun _ h => ⟨h.1,h.2,hs⟩)

lemma linear_continuous_right (ha : ContinuousOn a (Icc 0 S)) (hr : 0 ≤ r) :
    ContinuousOn (linear a r) (Icc r S) :=
  (linear_continuous ha).comp (continuousOn_const.prodMk continuousOn_id)
    (fun _ h => ⟨hr,h.1,h.2⟩)

lemma linear_merge (ha : ContinuousOn a (Icc 0 S)) (hm : StrictMonoOn a (Icc 0 S))
    (hr : 0 ≤ r) (hrt : r ≤ t) (hts : t ≤ s) (hs : s ≤ S) (hp : 0 ≤ a r) :
    linear a r t + linear a t s ≤ linear a r s := by
  rcases hrt.eq_or_lt with rfl | h
  · simp
  rcases hts.eq_or_lt with rfl | h'
  · simp
  exact (linear_strict_merge ha hm hr h h' hs hp).le

lemma speedAt_of_within {X : Scalar} {v : ℝ} (hs : s ∈ Ioc r S)
    (hd : HasDerivWithinAt X v (Ioc r S) s) : SpeedAt S X s v := by
  unfold SpeedAt
  split
  next h =>
    subst s
    exact hd.mono_of_mem_nhdsWithin (by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (Ioi_mem_nhds hs.1)] with x hx hx' using ⟨hx',hx.le⟩)
  next h => exact hd.hasDerivAt (Ioc_mem_nhds hs.1 (lt_of_le_of_ne hs.2 h))

end FrontSelection
