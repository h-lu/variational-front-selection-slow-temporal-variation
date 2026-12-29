module

public import Solutions.Support.ExteriorMinima
public import Solutions.Support.Exposed

/-! # Zero action on the front and active segments for the bounding costs -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {r s ξ l h k S z : ℝ} {g : Medium} {v : Traces} {u : Fields} {T : ℕ → ℝ}
local notation "X" => upperPath g v
local notation "Z" => lowerPath g v
local notation "A" => growth g
local notation "C" => leastSpeed g
local notation "H₀" => subCost v T

lemma action_raise (a : Scalar) (hrs : r < s) (ξ l h z : ℝ) :
    action a s (ξ+z) r l h =
      action a s ξ r l h + lineRate s ξ r l*z + z^2/(4*(s-r)) := by
  have := sub_pos.mpr hrs
  unfold lineRate action
  field_simp
  ring

lemma Visible.raise {F : Scalar} {H : Cost} (e : Visible F H s ξ r l h) (hz : 0 ≤ z) :
    Visible F H s (ξ+z) r l h := by
  refine ⟨e.1,e.2.1.trans (le_add_of_nonneg_right hz),fun t ht => (e.2.2 _ ht).trans ?_⟩
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (sub_le_sub (le_add_of_nonneg_right hz) le_rfl) (sub_nonneg.mpr ht.1))
    (sub_nonneg.mpr e.1.2.1.le))

namespace CommonPath
variable (hc : CommonPath S g v u)
include hc

lemma active_of_free_line (hs : s ≤ S) (hr : 0 ≤ r) (hrs : r < s)
    (hl : X r ≤ l) (hm : r = 0 ∨ l = X r)
    (hh : lowerCost v (l-X r) ≤ ↑h) (he : action A s (X s) r l h = 0)
    (hp : ∀ y ∈ Icc r s, X y ≤ l + 2*lineRate s (X s) r l*(y-r))
    (hk : 0 ≤ lineRate s (X s) r l) :
    Active A C (lowerCost v) s r (l-X r) h (lineRate s (X s) r l) := by
  let k := lineRate s (X s) r l
  have h₁ := cost_real hc.lower.general.1 (sub_nonneg.mpr hl) (hh.trans_lt (EReal.coe_lt_top _))
  let h' := (lowerCost v (l-X r)).toReal
  have h₂ : Launch (lowerCost v) r (l-X r) h' := by
    rcases hl.eq_or_lt with h₃|h₃
    · left; simp [h',h₃,hc.lower.general.1.1]
    exact .inr ⟨hm.resolve_right h₃.ne',sub_pos.mpr h₃,h₁⟩
  have h₃ : launchPoint X r (l-X r) = l := by
    rw [launch_add h₂ (show X 0 = 0 from path_zero _ _ _),add_sub_cancel]
  have h₄ (y) (hy : y ∈ Icc r s) := path_line hc.1.geometry hc.lower.general.floor
    (show r ∈ Icc 0 s from ⟨hr,hrs.le⟩) hs h₂ hk (by
      change ∀ t ∈ Icc r s, X t ≤ launchPoint X r (l-X r) + _
      rwa [h₃]) hy
  rw [action_eq hrs] at he
  have h₅ : h = h' := le_antisymm (by
    linarith only [he,h₄ _ (right_mem_Icc.mpr hrs.le)]) (EReal.coe_le_coe_iff.mp (h₁.symm.trans_le hh))
  refine ⟨hr,h₅.symm ▸ h₂,⟨hrs,hk,?_,?_,?_⟩,?_⟩
  · linarith only [he,mul_nonneg (sq_nonneg (lineRate s (X s) r l)) (sub_nonneg.mpr hrs.le)]
  · linarith only [he]
  · rw [h₅]; exact fun _ hy => h₄ _ (Ioo_subset_Icc_self hy)
  change X s = launchPoint X r (l-X r)+_
  rw [h₃,lineRate_eq hrs,add_sub_cancel]

lemma upper_active (ht : RationalLimits v T) (hs : s ≤ S)
    (ac : Active A C (upperCost v) s r l h k) :
    let x := launchPoint Z r l
    Visible X H₀ s (X s) r x h ∧ action A s (X s) r x h = 0 ∧ lineRate s (X s) r x = k := by
  intro x
  have hr := ac.1
  have hh := ac.2.2.1
  have hrs := hh.1
  have hs' : s ∈ Icc 0 S := ⟨hr.trans hrs.le,hs⟩
  have he : X s = x+2*k*(s-r) := (hc.equal hs').symm.trans ac.2.2.2
  have hk : lineRate s (X s) r x = k := (div_eq_iff
    (mul_pos zero_lt_two (sub_pos.mpr hrs)).ne').mpr (by linarith only [he])
  have h₁ : ∀ y ∈ Icc r s, X y ≤ x+2*lineRate s (X s) r x*(y-r) := by
    rw [hk]
    exact fun y hy => (hc.equal (Icc_subset_Icc hr hs hy)).symm.trans_le
      (ac.support hc.1.geometry hc.upper.general.floor hs hy)
  have hx : x ≤ X s := he.symm ▸ le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg zero_le_two hh.2.1) (sub_nonneg.mpr hrs.le))
  have hc' : ∃ a ≤ h, Emission X H₀ s r x a := by
    have h₂ : x = Z r+l := launch_add ac.2.1 (show Z 0 = 0 from path_zero _ _ _)
    rcases ac.2.1 with ⟨h₃,h₄⟩|⟨h₃,h₄,h₅⟩
    · rw [h₃,add_zero,hc.equal ⟨hr,hrs.le.trans hs⟩] at h₂
      exact ⟨h,le_rfl,hr,hrs,.inl ⟨h₂,h₄⟩⟩
    rw [h₃,show Z 0 = 0 from path_zero _ _ _,zero_add] at h₂
    have h₆ := (ht.between hc.lower h₄.le).2.trans_eq h₅
    have h₇ := cost_real (ht.general hc.lower).1 h₄.le (h₆.trans_lt (EReal.coe_lt_top _))
    exact ⟨_,EReal.coe_le_coe_iff.mp (h₇.symm.trans_le h₆),hr,hrs,
      .inr ⟨h₃,h₂.symm ▸ h₄,h₂.symm ▸ h₇⟩⟩
  obtain ⟨a,ha,ha'⟩ := hc'
  have hv := visible_iff.mpr ⟨ha',hx,h₁⟩
  have hb := hc.budget ht hs hv (right_mem_Icc.mpr hrs.le)
  rw [hk] at hb
  have h₈ := hh.2.2.2.1
  have h₉ : h = a := by linarith only [ha,h₈,hb]
  refine ⟨h₉.symm ▸ hv,?_,hk⟩
  rw [action_eq hrs,hk]
  linarith only [h₈]

end CommonPath

end FrontSelection
