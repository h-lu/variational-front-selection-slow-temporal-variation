module

public import Solutions.Support.DualPlane

/-! # Finite covers of the moving boundary by effective weights -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

lemma finite_selection {ι W : Type*} {f : Filter ι} {P : W → Prop} {Q : ι → ℝ → W → Prop}
    {D B : Set ℝ} (hB : IsCompact B)
    (h : ∀ t ∈ B, ∃ w, P w ∧ ∀ᶠ z in f ×ˢ 𝓝[D] t, Q z.1 z.2 w) :
    ∃ F : Finset W, (∀ w ∈ F, P w) ∧ ∃ U, IsOpen U ∧ B ⊆ U ∧
      ∀ᶠ i in f, ∀ t ∈ U ∩ D, ∃ w ∈ F, Q i t w := by
  have h₁ (t : B) : ∃ w, P w ∧ ∃ V ∈ 𝓝 (t:ℝ), ∀ᶠ i in f, ∀ y ∈ V ∩ D, Q i y w := by
    obtain ⟨w,hw,he⟩ := h _ t.2
    obtain ⟨_,hi,_,ht,hq⟩ := eventually_prod_iff.mp he
    obtain ⟨V,hV,hv⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp ht
    exact ⟨w,hw,V,hV,hi.mono fun _ ha _ hb => hq ha (hv hb)⟩
  choose w hw V hV hv using h₁
  obtain ⟨J,hJ⟩ := hB.elim_finite_subcover (fun t => interior (V t)) (fun _ => isOpen_interior)
    (fun t ht => mem_iUnion.mpr ⟨⟨t,ht⟩,mem_interior_iff_mem_nhds.mpr (hV ⟨t,ht⟩)⟩)
  refine ⟨J.image w,?_,_,isOpen_biUnion (fun _ _ => isOpen_interior),hJ,?_⟩
  · intro y hy
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hy
    exact hw t
  filter_upwards [(eventually_all_finset J).mpr (fun t _ => hv t)] with i hi y hy
  obtain ⟨t,ht,ht'⟩ := mem_iUnion₂.mp hy.1
  exact ⟨w t,Finset.mem_image_of_mem w ht,hi _ ht _ ⟨interior_subset ht',hy.2⟩⟩

variable {S s r l h ξ k L R : ℝ} {g : Medium} {v : Traces} {u : Fields} {T : ℕ → ℝ}
local notation "X" => upperPath g v
local notation "A" => growth g
local notation "H₀" => subCost v T
local notation "I" => exteriorRate A X H₀
local notation "K" => halfSlopes A X H₀

namespace ExteriorWindow

variable (E : ExteriorWindow S g v u T L R)

variable {c : ℝ}

lemma wall_family (hs : E.inside s ξ) (hc : c < I s ξ) :
    ∃ F : Finset (PlaneWeight S), (∀ w ∈ F, w.effective X A s ξ c) ∧
      ∃ α > (0:ℝ), ∀ᶠ b in 𝓝 s, b ≤ S → ∀ r ∈ Icc 0 b, covers g v F α r := by
  have ht := E.window hs.1
  have h (r) (hr : r ∈ Icc 0 s) :
      ∃ w : PlaneWeight S, w.effective X A s ξ c ∧
        ∀ᶠ z in 𝓝[>] (0:ℝ) ×ˢ 𝓝[Icc 0 S] r, 2*w.k 0*z.1 ≤ w.phase X A z.2 := by
    obtain ⟨w,hw,h₁⟩ := E.wall_plane hs hc hr
    obtain ⟨M,hM⟩ := E.hc.drift
    have h₂ := ((w.phase_cont hM) r (Icc_subset_Icc_right ht.2 hr)).tendsto
    have h₃ : Tendsto (fun z : ℝ × ℝ => 2*w.k 0*z.1)
        (𝓝[>] (0:ℝ) ×ˢ 𝓝[Icc 0 S] r) (𝓝 0) := by
      have he : Tendsto Prod.fst (𝓝[>] (0:ℝ) ×ˢ 𝓝[Icc 0 S] r) (𝓝 (0:ℝ)) :=
        tendsto_fst.mono_right nhdsWithin_le_nhds
      simpa using he.const_mul (2*w.k 0)
    exact ⟨w,hw,(h₃.eventually_lt (h₂.comp tendsto_snd) h₁).mono fun _ hz => hz.le⟩
  obtain ⟨F,hF,U,hU,hsub,hα⟩ := finite_selection (P := fun w : PlaneWeight S => w.effective X A s ξ c)
    (Q := fun α r w => 2*w.k 0*α ≤ w.phase X A r) isCompact_Icc h
  obtain ⟨α,ha,ha'⟩ := (hα.and (eventually_mem_nhdsWithin (s := Ioi (0:ℝ)))).exists
  obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (hsub (right_mem_Icc.mpr ht.1.le)))
  refine ⟨F,hF,α,ha',?_⟩
  filter_upwards [gt_mem_nhds (lt_add_of_pos_right s hδ)] with b hb hb' r hr
  apply ha r
  refine ⟨?_,hr.1,hr.2.trans hb'⟩
  rcases le_total r s with h|h
  · exact hsub ⟨hr.1,h⟩
  apply hδ'
  rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h)]
  linarith only [hr.2,hb]

end ExteriorWindow

end FrontSelection
