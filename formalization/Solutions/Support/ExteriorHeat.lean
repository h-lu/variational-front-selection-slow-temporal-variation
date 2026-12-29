module

public import Solutions.Support.RelativeHeat
public import Solutions.Support.ExteriorLogs

/-! # Uniform last-interval heat approximation on compact exterior sets -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {S s r l h ξ k L R : ℝ} {g : Medium} {v : Traces} {u : Fields} {T : ℕ → ℝ}
local notation "X" => upperPath g v
local notation "A" => growth g
local notation "H₀" => subCost v T
local notation "I" => exteriorRate A X H₀
local notation "K" => halfSlopes A X H₀

namespace ExteriorWindow

variable (E : ExteriorWindow S g v u T L R)

lemma heat_ball (hs : E.inside s ξ) :
    ∃ δ > (0:ℝ), ∃ η > (0:ℝ), ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ᶠ i in atTop,
      ∀ z ∈ Metric.ball (s,ξ) δ, z.1 ≤ S →
        h ∈ Ioo 0 z.1 ∧ HeatAccurate A (u (T i)) (T i) z.1 h z.2 η := by
  obtain ⟨M,hM,hM'⟩ := field_bound E.hc.1.continuous
  have h₀ (s : ℝ) (hs : s ∈ Icc 0 S) : A s ≤ M :=
    (le_abs_self _).trans (hM' _ hs 0 (left_mem_Icc.mpr zero_le_one))
  obtain ⟨C,hC,hr⟩ := E.hc.1.linear_error
  let η := I s ξ/16
  let p := I s ξ-η
  let q := I s ξ+η
  have hi := E.cost_pos hs
  have hη : 0 < η := by unfold η; positivity
  have hp : 0 < p := by unfold p η; linarith
  obtain ⟨ρ,hρ,hρ'⟩ := E.local_bounds hs (show p < I s ξ from sub_lt_self _ hη)
    (show I s ξ < q from lt_add_of_pos_right _ hη)
  let δ := min (ρ/3) (s/3)
  have ht := (E.window hs.1).1
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ ≤ ρ/3 := min_le_left _ _
  have hd'' : δ ≤ s/3 := min_le_right _ _
  refine ⟨δ,hd,η,hη,?_⟩
  filter_upwards [Ioo_mem_nhdsGT hd,Ioo_mem_nhdsGT (div_pos (sq_pos_of_pos hd)
    (mul_pos (by norm_num : (0:ℝ) < 32) hp)),Ioo_mem_nhdsGT (div_pos hη hM)]
    with h hh h₁ h₂
  filter_upwards [hρ',E.ht.1.eventually (eventually_gt_atTop (0:ℝ)),
    (E.ht.1.const_mul_atTop hh.1).eventually (eventually_ge_atTop 1),
    E.ht.1.eventually (linear_le_exp hη (30*h*C))] with i ha hT htime hl z hz hz'
  rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq] at hz
  have h₃ : h ∈ Ioo 0 z.1 := ⟨hh.1,by linarith [hh.2,(abs_lt.mp hz.1).1]⟩
  have hs' : z.1 ∈ Ioc 0 S := ⟨h₃.1.trans h₃.2,hz'⟩
  refine ⟨h₃,(E.hc.pde hT).heat_accurate hs' h₃ h₀ hM.le hr hC.le hp.le hd
    ((lt_div_iff₀' (by positivity)).mp h₁.2).le ((lt_div_iff₀' hM).mp h₂.2).le
    (q := q) (by unfold q p η; linarith) htime (by linarith only [hl]) ?_ ?_⟩
  · intro t htz y hy
    have h₄ : t ∈ Icc 0 S := ⟨(sub_nonneg.mpr h₃.2.le).trans htz.1,htz.2.trans hz'⟩
    apply (ha t h₄ y ?_ ?_).2
    · rw [abs_lt]; constructor <;> linarith [hh.2,htz.1,htz.2,(abs_lt.mp hz.1).1,(abs_lt.mp hz.1).2]
    rw [abs_lt]; constructor <;> linarith [(abs_lt.mp hy).1,(abs_lt.mp hy).2,
      (abs_lt.mp hz.2).1,(abs_lt.mp hz.2).2]
  exact (ha _ (Ioc_subset_Icc_self hs') _ (hz.1.trans_le (by linarith))
    (hz.2.trans_le (by linarith))).1

lemma heat_compact {B : Set (ℝ × ℝ)} (hB : B ⊆ exteriorBand X L R E.z) (hc : IsCompact B) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ η > (0:ℝ), ∀ᶠ i in atTop, ∀ z ∈ B,
      HeatAccurate A (u (T i)) (T i) z.1 h z.2 η := by
  choose δ hδ η hη he using fun z : B => E.heat_ball (E.on_band (hB z.2))
  obtain ⟨F,hF⟩ := hc.elim_finite_subcover (fun z : B => Metric.ball (z:ℝ × ℝ) (δ z))
    (fun _ => Metric.isOpen_ball) (fun z hz => mem_iUnion.mpr
      ⟨⟨z,hz⟩,Metric.mem_ball_self (hδ ⟨z,hz⟩)⟩)
  rcases F.eq_empty_or_nonempty with h|h
  · have hb : B = ∅ := by simpa [h] using hF
    simp [hb]
    exact ⟨1,zero_lt_one⟩
  obtain ⟨z,_,hz⟩ := Finset.exists_min_image F η h
  filter_upwards [(eventually_all_finset F).mpr fun t _ => he t] with h hh
  refine ⟨η z,hη _,?_⟩
  filter_upwards [(eventually_all_finset F).mpr hh,E.ht.1.eventually (eventually_gt_atTop (0:ℝ))]
    with i hi hT p hp
  obtain ⟨t,ht,ht'⟩ := mem_iUnion₂.mp (hF hp)
  exact (hi t ht _ ht' (E.window (hB hp).1).2).2.weaken hT (hz _ ht)

end ExteriorWindow

end FrontSelection
