module

public import Solutions.Support.ExteriorContinuity

/-! # A spatial minorant with coefficients approaching the set of minimizing slopes -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {s r ξ l h k b S L R : ℝ} {g : Medium} {v : Traces} {u : Fields} {T : ℕ → ℝ}
    {X : Scalar} {H : Cost}
local notation "Y" => upperPath g v
local notation "A" => growth g
local notation "H₀" => subCost v T
local notation "I" => exteriorRate A Y H₀
local notation "K" => halfSlopes A Y H₀

def ratioEdge (x b : ℝ) := x/(x+b)

lemma scaled_terminal (e : Visible X H s (ξ+b) r l h)
    (hx : X s < ξ) (hy : X s < ξ+b) (hl' : l ≤ X s)
    (hm : MonotoneOn X (Icc r s)) (D : HullData r s (raisedGraph X r s l ξ)) :
    ratioEdge (ξ-X s) b * lineRate s (ξ+b) r l * b ≤
      finalWeight (halfSlope r s (raisedGraph X r s l ξ)) s * b := by
  let q := ratioEdge (ξ-X s) b
  let k := lineRate s (ξ+b) r l
  let B := raisedGraph X r s l ξ
  have hrs := e.1.2.1
  have h₁ : 0 < ξ-X s+b := by linarith
  have hq : 0 < q := div_pos (sub_pos.mpr hx) h₁
  have hq' : q*(ξ-X s+b) = ξ-X s := div_mul_cancel₀ _ h₁.ne'
  have h₂ : 2*k*(s-r) = ξ+b-l := lineRate_eq hrs _ _
  rw [D.half_last]
  rcases le_total 0 b with hb|hb
  · apply mul_le_mul_of_nonneg_right _ hb
    apply (le_div_iff₀ zero_lt_two).mpr
    apply D.glb.2
    rintro _ ⟨y,hy',rfl⟩
    apply (le_div_iff₀ (sub_pos.mpr hy'.2)).mpr
    have h₃ : q ≤ 1 := (div_le_one h₁).mpr (le_add_of_nonneg_right hb)
    have h₄ : B y ≤ X s ∧ 2*k*(s-y) ≤ ξ+b-B y := by
      rcases hy'.1.eq_or_lt with h|h
      · rw [← h,show B r = l from raisedGraph_left _ _ _ _ _]
        exact ⟨hl',h₂.le⟩
      rw [show B y = X y from raisedGraph_eq _ _ _ _ _ ⟨h,hy'.2⟩]
      exact ⟨hm (Ico_subset_Icc_self hy') (right_mem_Icc.mpr hrs.le) hy'.2.le,
        e.front (Ico_subset_Icc_self hy')⟩
    rw [raisedGraph_right X hrs]
    change q*k*2*(s-y) ≤ ξ-B y
    linarith only [hq',mul_le_mul_of_nonneg_left h₄.2 hq.le,
      mul_le_mul_of_nonneg_right h₃ (sub_nonneg.mpr h₄.1)]
  apply mul_le_mul_of_nonpos_right _ hb
  have h₃ : 1 ≤ q := (one_le_div h₁).mpr (add_le_of_nonpos_right hb)
  have h₄ := D.glb.1 (show (B s-B r)/(s-r) ∈ finalSlopes r s B from
    ⟨r,left_mem_Ico.mpr hrs,rfl⟩)
  rw [show B s = ξ from raisedGraph_right _ hrs _ _,show B r = l from raisedGraph_left _ _ _ _ _] at h₄
  refine (div_le_div_of_nonneg_right h₄ zero_le_two).trans ?_
  rw [div_div]
  apply (div_le_iff₀ (mul_pos (sub_pos.mpr hrs) zero_lt_two)).mpr
  change _ ≤ q*k*_
  linarith only [hq',congrArg (q * ·) h₂,
    mul_le_mul_of_nonneg_right h₃ (sub_nonneg.mpr hl')]

namespace ExteriorWindow
variable (E : ExteriorWindow S g v u T L R)

lemma minorize (hs : E.inside s ξ) (hs' : E.inside s (ξ+b))
    (hk : k ∈ K s (ξ+b)) :
    I s ξ + ratioEdge (ξ-Y s) b*k*b ≤ I s (ξ+b) := by
  obtain ⟨r,l,h,hv,he,rfl⟩ := hk
  have hp : E.candidate s (ξ+b) r l h := ⟨hs',hv,he.trans_le (E.cost_small hs').le⟩
  have h₁ := candidate.start E hp
  have h₂ := (hv.1.shift (show Y 0 = 0 from path_zero _ _ _)).1
  have h₃ := (E.window hs.1).2
  have h₄ := Icc_subset_Icc hv.1.1 h₃
  have hm := E.hc.strict.monotoneOn.mono h₄
  obtain ⟨D,hw,_,hmax,_⟩ := terminal_pay hv.1.2.1 (E.hc.growth_on hv.1.1 h₃) hm
    ⟨_,E.hc.lip.choose_spec.mono h₄⟩ h₂ (E.top hs).le (h₁.trans (E.top hs).le)
  let w := halfSlope r s (raisedGraph Y r s l ξ)
  have h₅ : dual A Y s ξ r l h = h + dualPayoff A Y s ξ r l w := by
    rw [dual,hmax.isLUB.csSup_eq (by exact ⟨_,hmax.1⟩)]
  have h₆ := E.le_dual h₃ hv.1 hw (ξ+b)
  have h₇ := E.dual_lower hs hv.1
  rw [E.straight_dual h₃ hv,he] at h₆
  rw [h₅] at h₇
  change h + dualPayoff A Y s (ξ+b) r l w ≤ _ at h₆
  have hj := scaled_terminal hv (E.top hs) (E.top hs') h₁ hm D
  unfold dualPayoff at h₆ h₇
  change ratioEdge _ _ * _ * b ≤ finalWeight w s * b at hj
  unfold lineRate at hj
  linarith only [h₆,h₇,hj]

lemma slope_min (hs : E.inside s ξ) : sInf (K s ξ) ∈ K s ξ :=
  (E.slopes_compact hs).isClosed.csInf_mem (E.slopes_nonempty hs) (E.slopes_compact hs).bddBelow

lemma minorant (hs : E.inside s ξ) (hz : ξ-Y s < E.z) :
    ∃ μ : Scalar, (∀ᶠ b in 𝓝 0, I s ξ + μ b*b ≤ I s (ξ+b)) ∧
      Tendsto (fun b => Metric.infDist (μ b) (K s ξ)) (𝓝 0) (𝓝 0) := by
  let μ := fun b => ratioEdge (ξ-Y s) b * sInf (K s (ξ+b))
  have hd := hs.2.1
  have h₁ : Tendsto (fun b => ξ+b) (𝓝 0) (𝓝 ξ) := by
    simpa using (tendsto_id (x := 𝓝 (0:ℝ))).const_add ξ
  have h₂ : ∀ᶠ b in 𝓝 0, E.inside s (ξ+b) :=
    ((h₁.sub_const (Y s)).eventually (Ioc_mem_nhds hd hz)).mono fun _ h => ⟨hs.1,h⟩
  have h₃ : Tendsto (ratioEdge (ξ-Y s)) (𝓝 0) (𝓝 1) := by
    simpa [hd.ne'] using! (tendsto_const_nhds (x := ξ-Y s)).div
      ((tendsto_id (x := 𝓝 (0:ℝ))).const_add (ξ-Y s)) (by simpa using hd.ne')
  refine ⟨μ,h₂.mono fun _ h => E.minorize hs h (E.slope_min h),?_⟩
  rw [Metric.tendsto_nhds]
  intro ε he
  let U := {x | Metric.infDist x (K s ξ) < ε}
  have ho : IsOpen U := isOpen_lt (Metric.continuous_infDist_pt _) continuous_const
  have hu : K s ξ ⊆ U := by
    intro x hx
    change Metric.infDist x _ < ε
    exact (Metric.infDist_le_dist_of_mem hx).trans_lt (by simpa)
  filter_upwards [E.scaled_neighborhood hs tendsto_const_nhds h₁ h₂ ho hu h₃,h₂] with b hb hb'
  rw [Real.dist_eq,sub_zero,abs_of_nonneg Metric.infDist_nonneg]
  exact hb _ (E.slope_min hb')

end ExteriorWindow

end FrontSelection
