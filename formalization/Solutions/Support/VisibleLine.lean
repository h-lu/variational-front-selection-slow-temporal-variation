module

public import Solutions.Support.RationalCost

/-! # Budget constraints and strict action of exterior lines -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

def lineRate (s ξ r l : ℝ) := (ξ-l)/(2*(s-r))

variable {r s l h k ξ y S : ℝ} {H : Cost} {X a : Scalar}
    {g : Medium} {T : ℕ → ℝ} {v : Traces} {u : Fields}

lemma Emission.shift (e : Emission X H s r l h) (hz : X 0 = 0) :
    X r ≤ l ∧ Launch H r (l-X r) h := by
  rcases e.2.2 with ⟨rfl,rfl⟩|⟨rfl,hl,he⟩
  · simp [Launch]
  exact ⟨by rw [hz]; exact hl.le,.inr ⟨rfl,by simpa [hz],by simpa [hz]⟩⟩

lemma Emission.nonneg (e : Emission X H s r l h) (hh : IsCost H) : 0 ≤ h := by
  rcases e.2.2 with ⟨_,rfl⟩|⟨_,hl,he⟩
  · exact le_rfl
  exact EReal.coe_nonneg.mp ((hh.2 _ hl).trans_eq he)

lemma lineRate_eq (h : r < s) (ξ l : ℝ) :
    2*lineRate s ξ r l*(s-r) = ξ-l := by
  have := sub_pos.mpr h
  unfold lineRate
  field_simp

lemma action_eq (hrs : r < s) (a : Scalar) (ξ l h : ℝ) :
    action a s ξ r l h = h + lineRate s ξ r l ^ 2*(s-r) - primitive a s + primitive a r := by
  have := sub_pos.mpr hrs
  unfold lineRate action
  field_simp
  ring

lemma visible_iff :
    Visible X H s ξ r l h ↔ Emission X H s r l h ∧ l ≤ ξ ∧
      ∀ y ∈ Icc r s, X y ≤ l + 2*lineRate s ξ r l*(y-r) := by
  have he (y : ℝ) : (ξ-l)*(y-r)/(s-r) = 2*lineRate s ξ r l*(y-r) := by
    unfold lineRate
    by_cases he : s-r = 0
    · simp [he]
    field_simp
  simp only [Visible,he]

lemma Visible.front (e : Visible X H s ξ r l h) (hy : y ∈ Icc r s) :
    2*lineRate s ξ r l*(s-y) ≤ ξ-X y := by
  linarith only [(visible_iff.mp e).2.2 y hy,lineRate_eq e.1.2.1 ξ l]

lemma Visible.prefix (e : Visible X H s ξ r l h) (hy : y ∈ Icc r s) :
    X y ≤ l + 2*lineRate s ξ r l*(y-r) := (visible_iff.mp e).2.2 _ hy

lemma Visible.nonneg (e : Visible X H s ξ r l h) : 0 ≤ lineRate s ξ r l :=
  div_nonneg (sub_nonneg.mpr e.2.1) (mul_nonneg zero_le_two (sub_nonneg.mpr e.1.2.1.le))

namespace CommonPath
variable (hc : CommonPath S g v u) (ht : RationalLimits v T)
include hc
local notation "X" => upperPath g v
local notation "A" => growth g
local notation "H₀" => subCost v T

lemma lip : ∃ L, LipschitzOnWith L X (Icc 0 S) := path_lip hc.1.geometry hc.lower

lemma wave_lower (hr : r ∈ Icc 0 s) (hs : s ≤ S) :
    floorSpeed S (leastSpeed g)*(s-r) ≤ X s-X r :=
  path_wave_lower hc.1.geometry hc.lower.general.floor hr hs

include ht

lemma budget (hs : s ≤ S) (e : Visible X H₀ s ξ r l h) (hy : y ∈ Icc r s) :
    primitive A y - primitive A r - h ≤ lineRate s ξ r l^2*(y-r) := by
  have hx : X 0 = 0 := path_zero _ _ _
  have hp := ht.path hc
  have he := (e.1.shift hx).2
  have hr : r ∈ Icc 0 S := ⟨e.1.1,e.1.2.1.le.trans hs⟩
  refine path_line hc.1.geometry (ht.general hc.lower).floor ⟨hr.1,e.1.2.1.le⟩ hs
    he e.nonneg ?_ hy
  intro z hz
  rw [launch_add he (path_zero _ _ _),show path A (leastSpeed g) H₀ r = X r from hp hr,
    show path A (leastSpeed g) H₀ z = X z from hp (Icc_subset_Icc hr.1 hs hz),add_sub_cancel]
  exact e.prefix hz

lemma action_pos (hs : s ≤ S) (e : Visible X H₀ s ξ r l h) (hx : X s < ξ) :
    0 < action A s ξ r l h := by
  have hrs := e.1.2.1
  have h₁ := hc.budget ht hs e (right_mem_Icc.mpr hrs.le)
  rw [action_eq hrs]
  by_contra! hn
  have hk : Chord A r s h (lineRate s ξ r l) :=
    ⟨hrs,e.nonneg,by linarith only [mul_nonneg (sq_nonneg (lineRate s ξ r l)) (sub_nonneg.mpr hrs.le),hn],
      by linarith only [hn,h₁],fun _ hy => hc.budget ht hs e (Ioo_subset_Icc_self hy)⟩
  have hl := (e.1.shift (show X 0 = 0 from path_zero _ _ _)).2
  have hj := path_chord hc.1.geometry (ht.general hc.lower).floor e.1.1 hs hl hk
  rw [launch_add hl (path_zero _ _ _),
    show path A (leastSpeed g) H₀ r = X r from ht.path hc ⟨e.1.1,hrs.le.trans hs⟩,
    show path A (leastSpeed g) H₀ s = X s from ht.path hc ⟨e.1.1.trans hrs.le,hs⟩,
    lineRate_eq hrs] at hj
  linarith

end CommonPath

end FrontSelection
