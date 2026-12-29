module

public import Solutions.Support.WallComparison

/-! # Exterior smallness on arbitrary diverging families of scales -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {ι : Type*} {f : Filter ι} {T : ι → ℝ} {S δ ε η : ℝ} {g : Medium}
  {H : Cost} {v : Traces} {u : Fields}

lemma upper_moving [f.NeBot] (hg : Admissible S g) (hv : ∀ t > (0:ℝ), Trace (v t))
    (hu : Evolves S g v u) (hH : Regular H) (hT : Tendsto T f atTop)
    (hh : ∀ l > (0:ℝ), H l ≤ liminf (fun i => scaleCost v (T i) l) f)
    (hδ : 0 < δ) (he : 0 < ε) :
    ∀ᶠ i in f, OutsideSmall S (position g H) u δ ε (T i) := by
  have hS := hg.1
  let η := δ/2/(1+S)
  have hη : 0 < η := by unfold η; positivity
  let F := shifted (position g H) η
  obtain ⟨d,hd⟩ := hH
  obtain ⟨κ,σ,ρ,h⟩ := short_wall hg.geometry hd hη
  obtain ⟨K,hK,hK'⟩ := uniform_drift hS hg.geometry.2.1 h.lip σ
  obtain ⟨P,hp,Y,hY⟩ := hg.blended hη h.weight.1
  obtain ⟨γ,⟨c,hc,hc'⟩,hγ⟩ := ((hp.core_test hg hη hY).and (Ioo_mem_nhdsGT zero_lt_one)).exists
  obtain ⟨C,hC,hC'⟩ := hp.cut_test hg (hp.interpolated hY) hγ hc hK h.weight.1 h.pos
  have ha : 0 < coreMargin c γ := by have := hγ.1; unfold coreMargin; positivity
  obtain ⟨e,hm,he'⟩ := ((hg.reaction_margin h.positive ha).and (Ioo_mem_nhdsGT he)).exists
  obtain ⟨b,hb,hb'⟩ := ((hp.left hγ.1).and (eventually_ge_atTop (0:ℝ))).exists
  let B := b+1
  have hB : 1 ≤ B := le_add_of_nonneg_left hb'
  have h₁ := h.prepared hg hv hu hT hh
  obtain ⟨R,hR,hR'⟩ := ((h.vanish hC h₁ B e he'.1).and (eventually_ge_atTop (1:ℝ))).exists
  have h₂ : ∀ᶠ i in f, B+R+1 ≤ T i*(δ/2) :=
    (hT.atTop_mul_const (half_pos hδ)).eventually (eventually_ge_atTop _)
  filter_upwards [hR,h₂,hT.eventually (hc' B (R+1))] with i hs hi htest
  let W := cutCore (blendProfile P) γ R B (T i)
  have h₃ := hs.scale
  have p := (hu (T i) h₃).regular hg h₃ (hv _ h₃)
  have h₄ : ∀ t ∈ Ioc 1 (S*T i), ∀ x ≤ 1, W t x = 1 := by
    intro t ht x hx
    exact cutCore_left hR' hB (by rw [show B-1 = b by unfold B; ring]; exact hb) hx _ _
  have h₅ := hC' B R (T i) h₃ (zero_le_one.trans hR') htest
  intro t ht x hx
  have ht' : t ∈ Icc 0 (S*T i) := ⟨zero_le_one.trans ht.1,ht.2⟩
  have h₆ : F (t/T i) + δ/2 ≤ x/T i := by
    have h₇ := mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (div_mem_window h₃ ht').2 : 1+t/T i ≤ 1+S) hη.le
    have h₈ : η*(1+S) = δ/2 := div_mul_cancel₀ _ (by positivity)
    unfold F shifted
    linarith only [h₇,h₈,hx]
  let y := x-graphOffset (T i) F t
  have hy : B+R+1 ≤ y := by
    unfold y graphOffset
    linarith only [hi,(le_div_iff₀ h₃).mp h₆]
  have hy' : 0 < y := by linarith
  have h₇ := h.compare p (zero_le_one.trans hB) (zero_le_one.trans hR') hC hm
    (hK' _ h₃) (cutCore_mem P hγ.1 R B (T i))
    (cutCore_cont hp γ R B (T i)).continuousOn h₄ h₅ hs ht hy'
  change u (T i) t (y+graphOffset (T i) F t) < W t y + e at h₇
  rw [show y+graphOffset (T i) F t = x from sub_add_cancel _ _,
    show W t y = 0 from cutCore_right (by linarith) _ _ _ _,zero_add] at h₇
  rw [abs_of_nonneg (p.range _ ht' x).1]
  exact h₇.trans he'.2

lemma upper_all (hg : Admissible S g) (hv : ∀ t > (0:ℝ), Trace (v t))
    (hu : Evolves S g v u) (hH : Regular H)
    (hh : ∀ l > (0:ℝ), H l ≤ lowerCost v l)
    (hδ : 0 < δ) (he : 0 < ε) :
    ∀ᶠ t in atTop, OutsideSmall S (position g H) u δ ε t := by
  refine upper_moving hg hv hu hH (tendsto_id (x := atTop)) ?_ hδ he
  intro l hl
  simpa [lowerCost,hl] using hh l hl

end FrontSelection
