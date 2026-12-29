module

public import Solutions.Support.ConcaveLine

/-! # Endpoint slopes and Lipschitz bounds at raised endpoints -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {r s x y p q : ℝ} {G B : Scalar}

def initialSlopes (r s : ℝ) (B : Scalar) := (fun v => (B v-B r)/(v-r)) '' Ioc r s
def finalSlopes (r s : ℝ) (B : Scalar) := (fun v => (B s-B v)/(s-v)) '' Ico r s

lemma RaisedEndpoints.bounds (h : RaisedEndpoints r s B) (hrs : r < s) :
    BddAbove (initialSlopes r s B) ∧ BddBelow (finalSlopes r s B) := by
  obtain ⟨f,L,hf,he,hr,hs⟩ := h
  have hbound (u v : ℝ) (hu : u ∈ Icc r s) (hv : v ∈ Icc r s) (huv : u < v) :
      |f v - f u| ≤ L * (v-u) := by
    simpa [Real.dist_eq,abs_of_pos (sub_pos.mpr huv)] using hf.dist_le_mul v hv u hu
  constructor
  · refine ⟨max (L:ℝ) (slope B r s),?_⟩
    rintro _ ⟨v,hv,rfl⟩
    rcases hv.2.eq_or_lt with heq|hvs
    · subst v
      rw [slope_def_field]
      exact le_max_right _ _
    apply le_max_of_le_left
    apply (div_le_iff₀ (sub_pos.mpr hv.1)).mpr
    rw [he ⟨hv.1,hvs⟩]
    exact (sub_le_sub le_rfl hr).trans ((le_abs_self _).trans
      (hbound _ _ (left_mem_Icc.mpr hrs.le) (Ioc_subset_Icc_self hv) hv.1))
  refine ⟨min (-(L:ℝ)) (slope B r s),?_⟩
  rintro _ ⟨v,hv,rfl⟩
  rcases hv.1.eq_or_lt with heq|hrv
  · subst v
    rw [slope_def_field]
    exact min_le_right _ _
  apply min_le_of_left_le
  apply (le_div_iff₀ (sub_pos.mpr hv.2)).mpr
  rw [he ⟨hrv,hv.2⟩,neg_mul]
  exact (neg_le.mp ((neg_le_abs _).trans
    (hbound _ _ (Ico_subset_Icc_self hv) (right_mem_Icc.mpr hrs.le) hv.2))).trans
      (sub_le_sub hs le_rfl)

lemma firstLine (h : IsLUB (initialSlopes r s B) p) :
    Majorizes r s B (lineAt r (B r) p) := by
  refine ⟨line_concave _ _ _ _ _,fun x hx => ?_⟩
  rcases hx.1.eq_or_lt with e|e
  · simp [lineAt,e]
  have he : slope B r x ≤ p := h.1 ⟨x,⟨e,hx.2⟩,(slope_def_field _ _ _).symm⟩
  unfold lineAt
  linarith only [(slope_le_iff e).mp he]

lemma lastLine (h : IsGLB (finalSlopes r s B) q) :
    Majorizes r s B (lineAt s (B s) q) := by
  refine ⟨line_concave _ _ _ _ _,fun x hx => ?_⟩
  rcases hx.2.eq_or_lt with e|e
  · simp [lineAt,e]
  have he : q ≤ slope B x s := h.1 ⟨x,⟨hx.1,e⟩,(slope_def_field _ _ _).symm⟩
  unfold lineAt
  linarith only [(le_slope_iff e).mp he]

/-- Endpoint formulas and estimates in a form reusable without unfolding the infimum. -/
structure HullData (r s : ℝ) (B : Scalar) : Prop where
  lt : r < s
  least : LeastHull r s B
  left : hull r s B r = B r
  right : hull r s B s = B s
  lub : IsLUB (initialSlopes r s B) (sSup (initialSlopes r s B))
  glb : IsGLB (finalSlopes r s B) (sInf (finalSlopes r s B))
  upper : ∀ v ∈ Ioc r s, slope (hull r s B) r v ≤ sSup (initialSlopes r s B)
  lower : ∀ v ∈ Ico r s, sInf (finalSlopes r s B) ≤ slope (hull r s B) v s

lemma RaisedEndpoints.data (h : RaisedEndpoints r s B) (hrs : r < s) : HullData r s B := by
  obtain ⟨hl,hr⟩ := h.bounds hrs
  have h₁ := isLUB_csSup (show (initialSlopes r s B).Nonempty from ⟨_,s,⟨hrs,le_rfl⟩,rfl⟩) hl
  have h₂ := isGLB_csInf (show (finalSlopes r s B).Nonempty from ⟨_,r,⟨le_rfl,hrs⟩,rfl⟩) hr
  have h' := least_hull_of_exists ⟨_,firstLine h₁⟩
  have hU := h'.2 _ (firstLine h₁)
  have hL := h'.2 _ (lastLine h₂)
  have hr' := left_mem_Icc.mpr hrs.le
  have hs' := right_mem_Icc.mpr hrs.le
  have hle : hull r s B r = B r :=
    le_antisymm (by simpa [lineAt] using hU _ hr') (h'.1.2 _ hr')
  have hre : hull r s B s = B s :=
    le_antisymm (by simpa [lineAt] using hL _ hs') (h'.1.2 _ hs')
  refine ⟨hrs,h',hle,hre,h₁,h₂,?_,?_⟩
  · intro v hv
    rw [slope_le_iff hv.1,hle]
    have h := hU _ (Ioc_subset_Icc_self hv)
    unfold lineAt at h
    linarith only [h]
  intro v hv
  rw [le_slope_iff hv.2,hre]
  have h := hL _ (Ico_subset_Icc_self hv)
  unfold lineAt at h
  linarith only [h]

namespace HullData

variable (D : HullData r s B)
include D

lemma concave : ConcaveOn ℝ (Icc r s) (hull r s B) := D.least.1.1

lemma above (hx : x ∈ Icc r s) : B x ≤ hull r s B x := D.least.1.2 x hx

lemma lip : ∃ L, LipschitzOnWith L (hull r s B) (Icc r s) :=
  concave_lip D.concave D.upper D.lower

lemma cont : ContinuousOn (hull r s B) (Icc r s) := D.lip.choose_spec.continuousOn

lemma right_deriv :
    HasDerivWithinAt (hull r s B) (sSup (initialSlopes r s B)) (Ioi r) r := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  apply Tendsto.mono_left _ (nhdsWithin_mono _ sdiff_subset)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨_,⟨v,hv,rfl⟩,hav,_⟩ := D.lub.exists_between ha
    have h : slope B r v ≤ slope (hull r s B) r v := by
      rw [slope_def_field,slope_def_field,D.left]
      exact div_le_div_of_nonneg_right (sub_le_sub (D.above (Ioc_subset_Icc_self hv)) le_rfl)
        (sub_pos.mpr hv.1).le
    rw [slope_def_field B] at h
    filter_upwards [Ioc_mem_nhdsGT hv.1] with u hu
    exact lt_of_lt_of_le hav (h.trans
      (slopes_right D.concave (left_mem_Icc.mpr D.lt.le) hu.1 hu.2 hv.2))
  intro a ha
  filter_upwards [Ioc_mem_nhdsGT D.lt] with u hu using (D.upper _ hu).trans_lt ha

lemma left_deriv :
    HasDerivWithinAt (hull r s B) (sInf (finalSlopes r s B)) (Iio s) s := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  apply Tendsto.mono_left _ (nhdsWithin_mono _ sdiff_subset)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [Ico_mem_nhdsLT D.lt] with u hu
    rw [slope_comm]
    exact ha.trans_le (D.lower _ hu)
  intro a ha
  obtain ⟨_,⟨v,hv,rfl⟩,_,hav⟩ := D.glb.exists_between ha
  have h : slope (hull r s B) v s ≤ slope B v s := by
    rw [slope_def_field,slope_def_field,D.right]
    exact div_le_div_of_nonneg_right (sub_le_sub le_rfl (D.above (Ico_subset_Icc_self hv)))
      (sub_pos.mpr hv.2).le
  rw [slope_def_field B] at h
  filter_upwards [Ico_mem_nhdsLT hv.2] with u hu
  rw [slope_comm]
  exact (slopes_left D.concave (right_mem_Icc.mpr D.lt.le) hv.1 hu.1 hu.2).trans_lt
    (h.trans_lt hav)

end HullData

end FrontSelection
