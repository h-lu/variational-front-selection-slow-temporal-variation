module

public import Solutions.Support.SlopeFormula

/-! # Stability of the paid hull on overlapping intervals -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {a B : Scalar} {S r s x h M : ℝ}

lemma HullData.support (D : HullData r s B) (hx : x ∈ Ioo r s)
    (hl : 0 ≤ sInf (finalSlopes r s B)) (hu : sSup (initialSlopes r s B) ≤ M) :
    ∃ k ∈ Icc 0 M, ∀ t ∈ Icc r s, hull r s B t ≤ lineAt x (hull r s B x) k t := by
  let G := hull r s B
  let E := slope G x '' Ioc x s
  have hp (z : ℝ) (hz : z ∈ Ico r x) : slope G z x ∈ upperBounds E := by
    rintro _ ⟨y,hy,rfl⟩
    rw [slope_def_field,slope_def_field]
    exact D.concave.slope_anti_adjacent ⟨hz.1,hz.2.le.trans hx.2.le⟩
      ⟨(hx.1.trans hy.1).le,hy.2⟩ hz.2 hy.1
  have hp' := hp r (left_mem_Ico.mpr hx.1)
  have hs := isLUB_csSup (show E.Nonempty from ⟨_,s,⟨hx.2,le_rfl⟩,rfl⟩) ⟨_,hp'⟩
  have hk : 0 ≤ sSup E := hl.trans
    ((D.lower _ ⟨hx.1.le,hx.2⟩).trans (hs.1 ⟨s,⟨hx.2,le_rfl⟩,rfl⟩))
  refine ⟨sSup E,⟨hk,(hs.2 hp').trans ((D.upper _ ⟨hx.1,hx.2.le⟩).trans hu)⟩,?_⟩
  intro t ht
  rcases lt_trichotomy t x with h|e|h
  · have hk' := (le_slope_iff h).mp (hs.2 (hp t ⟨ht.1,h⟩))
    change G t ≤ G x + _ * _
    linarith only [hk']
  · simp [e,lineAt]
  have he : slope G x t ≤ sSup E := hs.1 ⟨t,⟨h,ht.2⟩,rfl⟩
  change G t ≤ G x + _ * _
  linarith only [(slope_le_iff h).mp he]

abbrev BudgetPoint := ℝ × ℝ × ℝ

def paidHull (a : Scalar) (p : BudgetPoint) := hull p.1 p.2.1 (paidGrowth a p.1 p.2.2)

def hullError (a : Scalar) (M : ℝ) (p q : BudgetPoint) :=
  M*|p.1-q.1| + M*|p.2.1-q.2.1| +
    |primitive a p.1 - primitive a q.1| + |p.2.2-q.2.2|

lemma hullError_symm (a : Scalar) (M : ℝ) (p q : BudgetPoint) :
    hullError a M p q = hullError a M q p := by
  unfold hullError
  rw [abs_sub_comm p.1,abs_sub_comm p.2.1,abs_sub_comm (primitive a p.1),abs_sub_comm p.2.2]

namespace GrowthWindow

variable (A : GrowthWindow S a) {p q : BudgetPoint}
include A

lemma support_transfer (hM : 0 ≤ M) (hm : ∀ v ∈ Icc 0 S, a v ≤ M)
    (hp : p ∈ budget S a) (hq : q ∈ budget S a)
    {z k : ℝ} (hk : k ∈ Icc 0 M)
    (hsup : ∀ t ∈ Icc p.1 p.2.1, paidGrowth a p.1 p.2.2 t ≤ lineAt x z k t) :
    Majorizes q.1 q.2.1 (paidGrowth a q.1 q.2.2) (lineAt x (z + hullError a M p q) k) := by
  have hr := hp.1.1
  have hq0 := hq.2.2.1
  have hp0 := hp.2.2.1
  have he₁ := mul_nonneg hM (abs_nonneg (p.1-q.1))
  have he₂ := mul_nonneg hM (abs_nonneg (p.2.1-q.2.1))
  have he₃ := abs_nonneg (primitive a p.1 - primitive a q.1)
  have he₄ := abs_nonneg (p.2.2-q.2.2)
  have he₅ := le_abs_self (primitive a p.1 - primitive a q.1)
  have he₆ := le_abs_self (p.2.2-q.2.2)
  have hz := hsup p.1 (left_mem_Icc.mpr hp.2.1.1)
  rw [paid_zero,lineAt] at hz
  refine ⟨line_concave _ _ _ _ _,?_⟩
  intro v hv
  have hv' := Icc_subset_Icc hq.1.1 hq.2.1.2 hv
  have hlo : 0 ≤ lineAt x (z + hullError a M p q) k v := by
    have h1 := mul_le_mul_of_nonneg_left
      (show p.1-v ≤ |p.1-q.1| from (sub_le_sub le_rfl hv.1).trans (le_abs_self _)) hk.1
    have h2 := mul_le_mul_of_nonneg_right hk.2 (abs_nonneg (p.1-q.1))
    unfold lineAt hullError
    linarith only [h1,h2,hz,he₂,he₃,he₄]
  rcases hv.1.eq_or_lt with e|hlt
  · rw [← e,paid_zero]
    rwa [← e] at hlo
  rw [paid_value _ _ hlt]
  rcases le_total v p.1 with h|h
  · have h1 := mul_le_mul_of_nonneg_left
      (show p.1-v ≤ |p.1-q.1| from (sub_le_sub le_rfl hv.1).trans (le_abs_self _)) hk.1
    have h2 := mul_le_mul_of_nonneg_right hk.2 (abs_nonneg (p.1-q.1))
    unfold lineAt hullError
    linarith only [h1,h2,hz,he₂,he₅,he₄,A.mono hv' hp.1 h,hq0]
  rcases le_total v p.2.1 with h'|h'
  · have ht := (paid_upper _ _ hp0 _ _).trans (hsup v ⟨h,h'⟩)
    unfold lineAt hullError at *
    linarith only [ht,he₁,he₂,he₅,he₆]
  have ht := (paid_upper _ _ hp0 _ _).trans (hsup _ (right_mem_Icc.mpr hp.2.1.1))
  have hd := A.bound (hr.trans hp.2.1.1) h' hv'.2
    (fun _ hi => hm _ (Icc_subset_Icc (hr.trans hp.2.1.1) hv'.2 hi))
  have hd' := mul_le_mul_of_nonneg_left
    ((sub_le_sub hv.2 (le_refl p.2.1)).trans (show q.2.1 - p.2.1 ≤ |p.2.1-q.2.1| by
      rw [abs_sub_comm]; exact le_abs_self _)) hM
  have hm' := mul_nonneg hk.1 (sub_nonneg.mpr h')
  unfold lineAt hullError at *
  linarith only [ht,hd,hd',hm',he₁,he₅,he₆]

lemma paidHull_le (hM : 0 ≤ M) (hm : ∀ v ∈ Icc 0 S, a v ≤ M)
    (hp : p ∈ budget S a) (hq : q ∈ budget S a)
    (hx : x ∈ Ioo p.1 p.2.1) (hx' : x ∈ Ioo q.1 q.2.1) :
    paidHull a q x ≤ paidHull a p x + hullError a M p q := by
  have ht := hx.1.trans hx.2
  have D := A.paid_data hp.1.1 ht hp.2.1.2 hp.2.2.1
  have hb := A.cap_bound hp.1.1 ht hp.2.1.2 hp.2.2.1
    (fun _ hv => hm _ (Icc_subset_Icc hp.1.1 hp.2.1.2 hv))
  obtain ⟨k,hk,hk'⟩ := D.support hx (A.paid_last hp.1.1 ht hp.2.1.2 hp.2.2)
    ((cap_eq _ _ _ _).trans_le hb)
  have hmaj := A.support_transfer hM hm hp hq hk fun v hv => (D.above hv).trans (hk' _ hv)
  have D' := A.paid_data hq.1.1 (hx'.1.trans hx'.2) hq.2.1.2 hq.2.2.1
  simpa [paidHull,lineAt] using D'.least.2 _ hmaj x (Ioo_subset_Icc_self hx')

lemma paidHull_tendsto {ι : Type*} {l : Filter ι} {w : ι → BudgetPoint}
    (hw : Tendsto w l (𝓝[budget S a] p)) (hp : p ∈ budget S a) (hx : x ∈ Ioo p.1 p.2.1) :
    Tendsto (fun n => paidHull a (w n) x) l (𝓝 (paidHull a p x)) := by
  let M := sSup (a '' Icc 0 S)
  have hm (v : ℝ) (hv : v ∈ Icc 0 S) : a v ≤ M :=
    (A.max le_rfl (hp.1.1.trans hp.1.2) le_rfl).2 ⟨v,hv,rfl⟩
  have hM : 0 ≤ M := (A.nonneg _ hp.1).trans (hm _ hp.1)
  obtain ⟨hw',hw₀⟩ := tendsto_nhdsWithin_iff.mp hw
  have hw₁ := hw'.fst_nhds
  have hw₂ := hw'.snd_nhds.fst_nhds
  have hw₃ := hw'.snd_nhds.snd_nhds
  have hw₄ := (primitive_continuous A.cont p.1 hp.1).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hw₁,hw₀.mono fun _ h => h.1⟩)
  have he : Tendsto (fun n => hullError a M p (w n)) l (𝓝 0) := by
    have he := (((((tendsto_const_nhds (x := p.1)).sub hw₁).abs.const_mul M).add
      (((tendsto_const_nhds (x := p.2.1)).sub hw₂).abs.const_mul M)).add ((tendsto_const_nhds (x := primitive a p.1)).sub hw₄).abs).add
      ((tendsto_const_nhds (x := p.2.2)).sub hw₃).abs
    unfold hullError
    simpa [Function.comp_def] using he
  have hi : ∀ᶠ n in l, w n ∈ budget S a ∧ x ∈ Ioo (w n).1 (w n).2.1 :=
    hw₀.and ((hw₁.eventually_lt tendsto_const_nhds hx.1).and
      (tendsto_const_nhds.eventually_lt hw₂ hx.2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun n => paidHull a p x - hullError a M p (w n)) l _ from
      by simpa using he.const_sub (paidHull a p x))
    (show Tendsto (fun n => paidHull a p x + hullError a M p (w n)) l _ from
      by simpa using he.const_add (paidHull a p x)) ?_ ?_
  · filter_upwards [hi] with n hn
    have hb := A.paidHull_le hM hm hn.1 hp hn.2 hx
    rw [hullError_symm] at hb
    linarith only [hb]
  · filter_upwards [hi] with n hn using A.paidHull_le hM hm hp hn.1 hx hn.2

end GrowthWindow

end FrontSelection
