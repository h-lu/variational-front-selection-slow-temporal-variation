module

public import Solutions.Support.HullDual

/-! # Terminal slope for the obstacle with elevated endpoints -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {r s l ξ : ℝ} {X a : Scalar}

lemma raisedGraph_left (X : Scalar) (r s l ξ : ℝ) : raisedGraph X r s l ξ r = l := by
  simp [raisedGraph]

lemma raisedGraph_right (X : Scalar) (hrs : r < s) (l ξ : ℝ) : raisedGraph X r s l ξ s = ξ := by
  simp [raisedGraph,hrs.ne']

lemma raisedGraph_eq (X : Scalar) (r s l ξ : ℝ) :
    EqOn (raisedGraph X r s l ξ) X (Ioo r s) := by
  intro x hx
  simp [raisedGraph,hx.1.ne',hx.2.ne]

lemma terminal_slopes (hrs : r < s) (hm : MonotoneOn X (Icc r s)) (hx : X s ≤ ξ)
    (hl : l ≤ ξ) :
    let B := raisedGraph X r s l ξ
    let R := (fun v => (ξ-X v)/(s-v)) '' Ioo r s
    IsGLB R (sInf R) ∧ 0 ≤ sInf (finalSlopes r s B) ∧
      sInf (finalSlopes r s B) = min ((ξ-l)/(s-r)) (sInf R) := by
  intro B R
  have hp : 0 ∈ lowerBounds R := by
    rintro _ ⟨x,hx',rfl⟩
    exact div_nonneg (sub_nonneg.mpr ((hm (Ioo_subset_Icc_self hx')
      (right_mem_Icc.mpr hrs.le) hx'.2.le).trans hx)) (sub_nonneg.mpr hx'.2.le)
  have hb := isGLB_csInf (show R.Nonempty from (nonempty_Ioo.mpr hrs).image _) ⟨_,hp⟩
  have he : finalSlopes r s B = insert ((ξ-l)/(s-r)) R := by
    unfold B
    ext p
    constructor
    · rintro ⟨x,hx',rfl⟩
      rcases hx'.1.eq_or_lt with e|e
      · left
        simp only [← e,raisedGraph_left,raisedGraph_right X hrs]
      right
      refine ⟨x,⟨e,hx'.2⟩,?_⟩
      simp only [raisedGraph_right X hrs,raisedGraph_eq X _ _ l ξ ⟨e,hx'.2⟩]
    rintro (rfl|⟨x,hx',rfl⟩)
    · exact ⟨r,left_mem_Ico.mpr hrs,by simp only [raisedGraph_left,raisedGraph_right X hrs]⟩
    exact ⟨x,⟨hx'.1.le,hx'.2⟩,by simp only [raisedGraph_right X hrs,raisedGraph_eq X _ _ l ξ hx']⟩
  rw [he,csInf_insert (show BddBelow R from ⟨_,hp⟩) (show R.Nonempty from (nonempty_Ioo.mpr hrs).image _)]
  exact ⟨hb,le_min (div_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hrs.le)) (hb.2 hp),rfl⟩

lemma terminal_pay (hrs : r < s) (ha : ContinuousOn a (Icc r s)) (hm : MonotoneOn X (Icc r s))
    (hlip : ∃ L, LipschitzOnWith L X (Icc r s)) (hr : X r ≤ l) (hx : X s ≤ ξ) (hl : l ≤ ξ) :
    let B := raisedGraph X r s l ξ
    let G := hull r s B
    let k := halfSlope r s B
    let D := dualPayoff a X s ξ r l
    HullData r s B ∧ Weight r s k ∧
    IntervalIntegrable (fun v => (deriv G v)^2 / 4 - a v) volume r s ∧
    IsGreatest (D '' {w | Weight r s w}) (D k) ∧
    D k = (∫ v in r..s, (deriv G v)^2 / 4 - a v) := by
  intro B G k D
  obtain ⟨L,hL⟩ := hlip
  have hb := raisedGraph_eq X r s l ξ
  have h₁ : B r = l := raisedGraph_left _ _ _ _ _
  have h₂ : B s = ξ := raisedGraph_right _ hrs _ _
  have he : RaisedEndpoints r s B :=
    ⟨X,L,hL,hb,hr.trans_eq h₁.symm,hx.trans_eq h₂.symm⟩
  have H := he.data hrs
  have hw := H.half_weight (terminal_slopes hrs hm hx hl).2.1
  have hp : ∀ x ∈ Icc r s, X x ≤ G x := by
    intro x hx'
    apply le_trans _ (H.above hx')
    rcases hx'.1.eq_or_lt with e|e
    · rwa [← e,h₁]
    rcases hx'.2.eq_or_lt with f|f
    · rwa [f,h₂]
    exact (hb ⟨e,f⟩).ge
  have hpay := H.pay_eq he ha (ac_lip hL hrs.le) hp hb hw
  rw [h₁,h₂] at hpay
  refine ⟨H,hw,H.energy_int ha hw,⟨⟨k,hw,rfl⟩,?_⟩,hpay⟩
  rintro _ ⟨w,hw',rfl⟩
  have hle := H.pay_bound ha (ac_lip hL hrs.le) hp hw hw'
  rw [h₁,h₂] at hle
  exact hle.trans_eq hpay.symm

end FrontSelection
