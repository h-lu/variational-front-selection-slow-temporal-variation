module

public import Solutions.Support.Chords
public import Solutions.Support.HullContacts
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! # Cumulative and paid growth on nonnegative windows -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {a : Scalar} {S r s t x y h M : ℝ}

structure GrowthWindow (S : ℝ) (a : Scalar) : Prop where
  cont : ContinuousOn a (Icc 0 S)
  nonneg : ∀ v ∈ Icc 0 S, 0 ≤ a v

lemma Geometry.window {c : Scalar} (hg : Geometry S a c) : GrowthWindow S a :=
  ⟨hg.2.1,fun v hv => (hg.2.2.2 v hv).1⟩

lemma HullData.ac {B : Scalar} (D : HullData r s B) :
    AbsolutelyContinuousOnInterval (hull r s B) r s :=
  LipschitzOnWith.absolutelyContinuousOnInterval
    (show LipschitzOnWith D.lip.choose _ _ from by
      rw [uIcc_of_le D.lt.le]
      exact D.lip.choose_spec)

lemma HullData.ae_diff {B : Scalar} (D : HullData r s B) :
    ∀ᵐ v ∂volume.restrict (Icc r s), DifferentiableAt ℝ (hull r s B) v := by
  rw [← restrict_Ioo_eq_restrict_Icc]
  exact ae_diff_open (D.lip.choose_spec.mono Ioo_subset_Icc_self)

lemma HullData.integral_deriv {B : Scalar} (D : HullData r s B) :
    (∫ v in r..s, deriv (hull r s B) v) = B s - B r := by
  rw [D.ac.integral_deriv_eq_sub,D.left,D.right]

lemma ae_Icc_open (r s : ℝ) : ∀ᵐ x ∂volume.restrict (Icc r s), x ∈ Ioo r s := by
  rw [← restrict_Ioo_eq_restrict_Icc]
  exact ae_restrict_mem measurableSet_Ioo

lemma ii_of_ae_bound {f : Scalar} (hrs : r ≤ s) (hf : Measurable f)
    (hb : ∀ᵐ x ∂volume.restrict (Icc r s), |f x| ≤ M) : IntervalIntegrable f volume r s := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hrs]
  exact (integrableOn_const (C := M) (s := Icc r s) (μ := volume) measure_Icc_lt_top.ne).mono'
    hf.aestronglyMeasurable (by simpa using hb)

@[simp] lemma paid_zero (a : Scalar) (r h : ℝ) : paidGrowth a r h r = 0 := by simp [paidGrowth]

lemma paid_value (a : Scalar) (h : ℝ) (hrs : r < s) :
    paidGrowth a r h s = primitive a s - primitive a r - h :=
  ite_eq_right hrs.ne'

lemma paid_upper (a : Scalar) (h : ℝ) (hh : 0 ≤ h) (r x : ℝ) :
    primitive a x - primitive a r - h ≤ paidGrowth a r h x := by
  by_cases hx : x = r
  · simp [hx,hh]
  exact (ite_eq_right hx).ge

namespace GrowthWindow

variable (A : GrowthWindow S a)
include A

lemma mono : MonotoneOn (primitive a) (Icc 0 S) := by
  intro u hu v hv huv
  rw [← sub_nonneg,primitive_sub A.cont hu hv]
  exact intervalIntegral.integral_nonneg huv fun x hx =>
    A.nonneg x (Icc_subset_Icc hu.1 hv.2 hx)

lemma prim_nonneg (hr : r ∈ Icc 0 S) : 0 ≤ primitive a r := by
  simpa using A.mono (left_mem_Icc.mpr (hr.1.trans hr.2)) hr hr.1

lemma max (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s ≤ S) :
    IsGreatest (a '' Icc r s) (sSup (a '' Icc r s)) := by
  obtain ⟨v,hv,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hrs)
    (A.cont.mono (Icc_subset_Icc hr hs))
  have h : IsGreatest (a '' Icc r s) (a v) := ⟨⟨v,hv,rfl⟩,by
    rintro _ ⟨x,hx,rfl⟩
    exact hm hx⟩
  rwa [h.csSup_eq]

lemma bound (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s ≤ S)
    (hm : ∀ v ∈ Icc r s, a v ≤ M) :
    primitive a s - primitive a r ≤ M*(s-r) := by
  have hr' : r ∈ Icc 0 S := ⟨hr,hrs.trans hs⟩
  have hs' : s ∈ Icc 0 S := ⟨hr.trans hrs,hs⟩
  rw [primitive_sub A.cont hr' hs']
  have h := intervalIntegral.integral_mono_on hrs (window_integrable A.cont hr' hs')
    (intervalIntegrable_const (c := M)) hm
  simpa [mul_comm] using h

lemma prim_lip (hS : 0 ≤ S) :
    ∃ L, LipschitzOnWith L (primitive a) (Icc 0 S) := by
  let M := sSup (a '' Icc 0 S)
  have hb (v : ℝ) (hv : v ∈ Icc 0 S) : a v ≤ M := (A.max le_rfl hS le_rfl).2 ⟨v,hv,rfl⟩
  have hM := (A.nonneg 0 (left_mem_Icc.mpr hS)).trans (hb 0 (left_mem_Icc.mpr hS))
  have h (x : ℝ) (hx : x ∈ Icc 0 S) (y : ℝ) (hy : y ∈ Icc 0 S) (h : x ≤ y) :
      dist (primitive a y) (primitive a x) ≤ M * dist y x := by
    rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (A.mono hx hy h)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact A.bound hx.1 h hy.2 (fun v hv => hb v (Icc_subset_Icc hx.1 hy.2 hv))
  refine ⟨⟨M,hM⟩,LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  rcases le_total y x with hxy|hxy
  · exact h _ hy _ hx hxy
  rw [dist_comm,dist_comm x]
  exact h _ hx _ hy hxy

lemma ordinary_raised (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s ≤ S) :
    RaisedEndpoints r s (primitive a) := by
  obtain ⟨L,hL⟩ := A.prim_lip (hr.trans (hrs.trans hs))
  exact ⟨_,L,hL.mono (Icc_subset_Icc hr hs),fun _ _ => rfl,le_rfl,le_rfl⟩

lemma paid_raised (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s ≤ S) (hh : 0 ≤ h) :
    RaisedEndpoints r s (paidGrowth a r h) := by
  obtain ⟨L,hL⟩ := A.prim_lip (hr.trans (hrs.trans hs))
  refine ⟨fun x => primitive a x - primitive a r - h,L,LipschitzOnWith.of_dist_le_mul ?_,
    fun _ hx => paid_value _ _ hx.1,paid_upper _ _ hh _ _,paid_upper _ _ hh _ _⟩
  intro x hx y hy
  simp only [dist_sub_right]
  exact (hL.mono (Icc_subset_Icc hr hs)).dist_le_mul _ hx _ hy

lemma ordinary_data (hr : 0 ≤ r) (hrs : r < s) (hs : s ≤ S) :
    HullData r s (primitive a) := (A.ordinary_raised hr hrs.le hs).data hrs

lemma paid_data (hr : 0 ≤ r) (hrs : r < s) (hs : s ≤ S) (hh : 0 ≤ h) :
    HullData r s (paidGrowth a r h) := (A.paid_raised hr hrs.le hs hh).data hrs

end GrowthWindow

end FrontSelection
