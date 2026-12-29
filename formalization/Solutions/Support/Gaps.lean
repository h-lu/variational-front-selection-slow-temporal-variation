module

public import Solutions.Support.SlopeFormula

/-! # Disjoint gaps and summation over the contact complement -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {r s u v x : ℝ} {B f D : Scalar}

@[ext] structure Gap (r s : ℝ) (B : Scalar) where
  left : ℝ
  right : ℝ
  lo : r ≤ left
  lt : left < right
  hi : right ≤ s
  first : hull r s B left = B left
  last : hull r s B right = B right
  gap : ∀ y ∈ Ioo left right, B y < hull r s B y

namespace Gap

variable (i j : Gap r s B)

def region := Ioo i.left i.right

lemma left_mem : i.left ∈ Icc r s := ⟨i.lo,i.lt.le.trans i.hi⟩

lemma right_mem : i.right ∈ Icc r s := ⟨i.lo.trans i.lt.le,i.hi⟩

lemma order (hne : i ≠ j) : i.right ≤ j.left ∨ j.right ≤ i.left := by
  rcases lt_trichotomy i.left j.left with h|h|h
  · exact .inl (le_of_not_gt fun h' => (i.gap _ ⟨h,h'⟩).ne' j.first)
  · rcases lt_trichotomy i.right j.right with e|e|e
    · exact False.elim ((j.gap _ ⟨h ▸ i.lt,e⟩).ne' i.last)
    · exact False.elim (hne (Gap.ext h e))
    · exact False.elim ((i.gap _ ⟨h.symm ▸ j.lt,e⟩).ne' j.last)
  · exact .inr (le_of_not_gt fun h' => (j.gap _ ⟨h,h'⟩).ne' i.first)

lemma disjoint : Pairwise (Function.onFun Disjoint (region (B := B) (r := r) (s := s))) := by
  intro i j hne
  apply disjoint_left.mpr
  intro z hi hj
  rcases i.order j hne with h|h
  · exact (hi.2.trans_le h).not_ge hj.1.le
  · exact (hj.2.trans_le h).not_ge hi.1.le

instance : Countable (Gap r s B) :=
  disjoint.countable_of_isOpen_disjoint (fun _ => isOpen_Ioo) (fun i => nonempty_Ioo.mpr i.lt)

lemma affine (D : HullData r s B) (h : RaisedEndpoints r s B) :
    EqOn (hull r s B) (lineAt i.left (hull r s B i.left) (slope (hull r s B) i.left i.right))
      (Icc i.left i.right) :=
  D.affine_of_gap h i.lo i.lt i.hi i.gap

lemma deriv_eq (D : HullData r s B) (h : RaisedEndpoints r s B)
    (hx : x ∈ i.region) : deriv (hull r s B) x = slope (hull r s B) i.left i.right := by
  apply HasDerivAt.deriv
  apply (line_deriv i.left (hull r s B i.left) _ x).congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds hx.1 hx.2] with _ hy using i.affine D h hy

lemma integral_eq : (∫ t in i.region, f t) = ∫ t in i.left..i.right, f t := by
  rw [region,intervalIntegral.integral_of_le i.lt.le,restrict_Ioo_eq_restrict_Icc,
    restrict_Ioc_eq_restrict_Icc]

lemma sum_increments (hm : MonotoneOn D (Icc r s)) (t : Finset (Gap r s B))
    (hv : v ∈ Icc r s) (ht : ∀ i ∈ t, i.right ≤ v) :
    (∑ i ∈ t, (D i.right - D i.left)) ≤ D v - D r := by
  induction t using Finset.strongInductionOn generalizing v with
  | _ t ih =>
    rcases t.eq_empty_or_nonempty with e|h
    · rw [e,Finset.sum_empty]
      exact sub_nonneg.mpr (hm (left_mem_Icc.mpr (hv.1.trans hv.2)) hv hv.1)
    obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image t Gap.right h
    have he : ∀ j ∈ t.erase i, j.right ≤ i.left := by
      intro j hj
      obtain ⟨hne,hj'⟩ := Finset.mem_erase.mp hj
      exact (j.order i hne).resolve_right (j.lt.trans_le (hmax j hj')).not_ge
    rw [← Finset.sum_erase_add _ _ hi]
    linarith only [ih _ (Finset.erase_ssubset hi) i.left_mem he,hm i.right_mem hv (ht _ hi)]

end Gap

def openGaps (r s : ℝ) (B : Scalar) := ⋃ i : Gap r s B, i.region

lemma openGaps_sub : openGaps r s B ⊆ Icc r s := by
  apply iUnion_subset
  exact fun i => Ioo_subset_Icc_self.trans (Icc_subset_Icc i.lo i.hi)

lemma HullData.gap_at (H : HullData r s B) (h : RaisedEndpoints r s B)
    (hx : x ∈ Ioo r s) (hlt : B x < hull r s B x) : ∃ i : Gap r s B, x ∈ i.region := by
  obtain ⟨u,hu,v,hv,h1,h2,hg⟩ := H.gap h hx hlt
  exact ⟨⟨u,v,hu.1,hu.2.trans hv.1,hv.2,h1,h2,hg⟩,hu.2,hv.1⟩

lemma HullData.contact_of_not_gap (H : HullData r s B) (h : RaisedEndpoints r s B)
    (hx : x ∈ Icc r s) (hn : x ∉ openGaps r s B) : hull r s B x = B x := by
  rcases hx.1.eq_or_lt with e|e
  · rw [← e,H.left]
  rcases hx.2.eq_or_lt with e'|e'
  · rw [e',H.right]
  exact ((H.above hx).eq_of_not_lt fun h' => hn (mem_iUnion.mpr
    (H.gap_at h ⟨e,e'⟩ h'))).symm

lemma HullData.integral_le_gaps (H : HullData r s B) (h : RaisedEndpoints r s B)
    (hf : IntervalIntegrable f volume r s)
    (hc : ∀ᵐ x ∂volume.restrict (Icc r s), hull r s B x = B x → f x ≤ 0) :
    (∫ t in r..s, f t) ≤ ∫ t in openGaps r s B, f t := by
  have hm : MeasurableSet (openGaps r s B) := MeasurableSet.iUnion fun i => measurableSet_Ioo
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le H.lt.le).mp hf
  rw [intervalIntegral.integral_of_le H.lt.le,restrict_Ioc_eq_restrict_Icc,← sub_nonpos,
    ← setIntegral_sdiff hm hi openGaps_sub]
  apply integral_nonpos_of_ae
  filter_upwards [ae_restrict_mem (measurableSet_Icc.diff hm),
    ae_mono (Measure.restrict_mono (sdiff_subset (s := Icc r s)) le_rfl) hc] with x hx hc'
  exact hc' (H.contact_of_not_gap h hx.1 hx.2)

lemma HullData.gap_sum (H : HullData r s B) (hf : IntervalIntegrable f volume r s) :
    HasSum (fun i : Gap r s B => ∫ t in i.left..i.right, f t)
      (∫ t in openGaps r s B, f t) := by
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le H.lt.le).mp hf
  simp_rw [← Gap.integral_eq]
  exact hasSum_integral_iUnion (fun i => measurableSet_Ioo) Gap.disjoint
    (hi.mono_set openGaps_sub)

lemma HullData.integral_le_increment (H : HullData r s B) (h : RaisedEndpoints r s B)
    (hf : IntervalIntegrable f volume r s)
    (hc : ∀ᵐ x ∂volume.restrict (Icc r s), hull r s B x = B x → f x ≤ 0)
    (hm : MonotoneOn D (Icc r s)) {z : ℝ} (hz : 0 ≤ z)
    (he : z = 0 ∨ ∃ i : Gap r s B, i.left = r)
    (hg : ∀ i : Gap r s B, (if i.left = r then z else 0) +
      (∫ t in i.left..i.right, f t) ≤ D i.right - D i.left) :
    z + (∫ t in r..s, f t) ≤ D s - D r := by
  let K (i : Gap r s B) := if i.left = r then z else 0
  have hK (i : Gap r s B) : 0 ≤ K i := by unfold K; split; exacts [hz,le_rfl]
  have hev : ∀ᶠ t : Finset (Gap r s B) in atTop, z ≤ ∑ i ∈ t, K i := by
    rcases he with rfl|⟨i,hi⟩
    · exact Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => hK _
    filter_upwards [eventually_ge_atTop ({i} : Finset (Gap r s B))] with t ht
    have him : i ∈ t := ht (Finset.mem_singleton_self i)
    exact (show z = K i from (ite_eq_left hi).symm).trans_le
      (Finset.single_le_sum (fun i _ => hK i) him)
  refine (add_le_add le_rfl (H.integral_le_gaps h hf hc)).trans ?_
  apply le_of_tendsto ((H.gap_sum hf).const_add z)
  filter_upwards [hev] with t ht
  apply (add_le_add ht le_rfl).trans
  rw [← Finset.sum_add_distrib]
  exact (Finset.sum_le_sum (fun i _ => hg i)).trans
    (Gap.sum_increments hm t (right_mem_Icc.mpr H.lt.le) fun i _ => i.hi)

lemma HullData.integral_gap_zero (H : HullData r s B) (h : RaisedEndpoints r s B)
    (hf : IntervalIntegrable f volume r s)
    (hc : ∀ᵐ x ∂volume.restrict (Icc r s), hull r s B x = B x → f x = 0)
    (hg : ∀ i : Gap r s B, (∫ t in i.left..i.right, f t) = 0) :
    (∫ t in r..s, f t) = 0 := by
  have hz : (∫ t in openGaps r s B, f t) = 0 := by
    have hi := H.gap_sum hf
    simp_rw [hg] at hi
    exact hi.unique hasSum_zero
  apply le_antisymm ((H.integral_le_gaps h hf (hc.mono fun _ h he => (h he).le)).trans_eq hz)
  have h' := H.integral_le_gaps h hf.neg (hc.mono fun _ h he => by simp [h he])
  simpa [intervalIntegral.integral_neg,integral_neg,hz] using h'

end FrontSelection
