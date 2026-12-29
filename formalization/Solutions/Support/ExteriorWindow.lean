module

public import Solutions.Support.VisibleLine

/-! # Uniform margins and short straight competitors for the exterior action -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

structure ExteriorWindow (S : ℝ) (g : Medium) (v : Traces) (u : Fields) (T : ℕ → ℝ) (L R : ℝ) where
  hc : CommonPath S g v u
  ht : RationalLimits v T
  win : SlowWindow S L R
  C : ℝ
  pos : 0 < C
  lip : ∀ r ∈ Icc 0 S, ∀ s ∈ Icc r S, upperPath g v s - upperPath g v r ≤ C*(s-r)
  ρ : ℝ
  margin : 0 < ρ
  z : ℝ
  width : 0 < z
  length : z ≤ L*C
  gap : ∀ s ∈ Icc L R, ∀ l ≥ upperPath g v s - ρ,
    ↑(primitive (growth g) s + 4*C*z) ≤ subCost v T l

variable {r s l h k ξ y S L R : ℝ} {g : Medium} {T : ℕ → ℝ} {v : Traces} {u : Fields}

local notation "X" => upperPath g v
local notation "A" => growth g
local notation "H₀" => subCost v T

namespace ExteriorWindow

lemma exists_window (hc : CommonPath S g v u) (ht : RationalLimits v T) (hw : SlowWindow S L R) :
    Nonempty (ExteriorWindow S g v u T L R) := by
  obtain ⟨ρ,hρ,δ,hd,h⟩ := ht.margin hc hw
  obtain ⟨K,hK⟩ := hc.lip
  let C := (K:ℝ)+1
  have hp : 0 < C := by unfold C; positivity
  let z := min (L*C) (δ/(4*C))
  have hw' := hw.1
  refine ⟨hc,ht,hw,C,hp,?_,ρ,hρ,z,lt_min (by positivity) (by positivity),min_le_left _ _,?_⟩
  · intro r hr s hs
    have hm := hK.dist_le_mul s ⟨hr.1.trans hs.1,hs.2⟩ r hr
    rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hs.1)] at hm
    exact (le_abs_self _).trans (hm.trans (mul_le_mul_of_nonneg_right
      (lt_add_one _).le (sub_nonneg.mpr hs.1)))
  intro s hs l hl
  have h₁ := (le_div_iff₀' (by positivity : 0 < 4*C)).mp (min_le_right (L*C) (δ/(4*C)))
  exact (EReal.coe_le_coe_iff.mpr (add_le_add le_rfl h₁)).trans ((h s hs l hl).1.trans (h s hs l hl).2)

variable (E : ExteriorWindow S g v u T L R)

def inside (s ξ : ℝ) := s ∈ Icc L R ∧ ξ-X s ∈ Ioc 0 E.z

def closedBand := {p : ℝ × ℝ | E.inside p.1 p.2}

include E

lemma window (hs : s ∈ Icc L R) : s ∈ Ioc 0 S :=
  ⟨E.win.1.trans_le hs.1,hs.2.trans E.win.2.2⟩

lemma price : GeneralCost H₀ := E.ht.general E.hc.lower

lemma top (hs : E.inside s ξ) : X s < ξ := sub_pos.mp hs.2.1

lemma competitor (hs : E.inside s ξ) :
    ∃ r, Visible X H₀ s ξ r (X r) 0 ∧ action A s ξ r (X r) 0 ≤ E.C*(ξ-X s) := by
  let d := ξ-X s
  let r := s-d/E.C
  have h₀ := E.pos
  have hd : 0 < d := hs.2.1
  have hrs : r < s := sub_lt_self _ (div_pos hd h₀)
  have hr : 0 ≤ r := sub_nonneg.mpr ((div_le_iff₀ h₀).mpr
    ((hs.2.2.trans E.length).trans (mul_le_mul_of_nonneg_right hs.1.1 h₀.le)))
  have h₁ := E.window hs.1
  have hr' : r ∈ Icc 0 S := ⟨hr,hrs.le.trans h₁.2⟩
  have h₂ : E.C*(s-r) = d := by unfold r; rw [sub_sub_cancel,mul_div_cancel₀ _ h₀.ne']
  have h₃ := E.lip r hr' s ⟨hrs.le,h₁.2⟩
  have h₄ := E.hc.strict hr' (Ioc_subset_Icc_self h₁) hrs
  have h₅ := lineRate_eq hrs ξ (X r)
  have h₆ : E.C ≤ 2*lineRate s ξ r (X r) :=
    le_of_mul_le_mul_right (by unfold d at h₂; linarith) (sub_pos.mpr hrs)
  have h₇ : lineRate s ξ r (X r) ≤ E.C :=
    le_of_mul_le_mul_right (by unfold d at h₂; linarith) (sub_pos.mpr hrs)
  have h₈ := h₄.trans (E.top hs)
  refine ⟨r,visible_iff.mpr ⟨⟨hr,hrs,.inl ⟨rfl,rfl⟩⟩,h₈.le,fun t ht => ?_⟩,?_⟩
  · exact sub_le_iff_le_add'.mp ((E.lip r hr' t ⟨ht.1,ht.2.trans h₁.2⟩).trans
      (mul_le_mul_of_nonneg_right h₆ (sub_nonneg.mpr ht.1)))
  have h₉ := E.hc.1.geometry.window.mono hr' (Ioc_subset_Icc_self h₁) hrs.le
  change primitive A r ≤ primitive A s at h₉
  rw [action_eq hrs]
  have h₁₀ := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by linarith : 0 ≤ lineRate s ξ r (X r)) h₇ 2) (sub_nonneg.mpr hrs.le)
  unfold d at h₂
  linarith only [h₁₀,congrArg (E.C * ·) h₂,h₉]

end ExteriorWindow

end FrontSelection
