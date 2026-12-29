/- SPDX-License-Identifier: Apache-2.0
Mathematics adapted from Haibo Lu, A variational law for front selection under
slow temporal variation, 27 December 2026, 37-page edition (CC BY 4.0). -/
module

public import Statement
public import Solutions.Support.ExteriorTangents
public import Solutions.Support.EdgeLong
public import Solutions.Support.ExteriorHeat

/-! # Exterior rates, boundary slopes and approximation by heat flow -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

/-- Proposition 7.2. At every converging sequence of slow coordinates
the slopes are bounded and every subsequential limit lies in the stated interval. -/
theorem proposition_7_2 :
  ∀ (S : ℝ) (g : Medium) (v : Traces) (u : Fields) (T : ℕ → ℝ),
    CommonPath S g v u → RationalLimits v T →
    let a := growth g
    let X := upperPath g v
    let H := subCost v T
    ∀ L R, SlowWindow S L R → ∃ z > (0 : ℝ),
      let D := exteriorBand X L R z
      ExteriorMinima a X H L R z ∧ LogOrders u T (exteriorRate a X H) D ∧
      ∀ p ∈ D, ∀ q : ℕ → ℝ × ℝ, Tendsto q atTop (𝓝[D] p) →
        let K := halfSlopes a X H p.1 p.2
        let b := fun i => logSlope (u (T i)) ((q i).1 * T i) ((q i).2 * T i)
        (∃ C : ℝ, ∀ i, |b i| ≤ C) ∧
        ∀ φ : ℕ → ℕ, StrictMono φ → ∀ y, Tendsto (b ∘ φ) atTop (𝓝 y) →
          y ∈ Icc (sInf K) (sSup K) := by
  intro S g v u T hc ht a X H L R hw
  obtain ⟨E⟩ := ExteriorWindow.exists_window hc ht hw
  refine ⟨E.z,E.width,?_⟩
  intro D
  refine ⟨E.minima,E.orders,?_⟩
  intro p hp q hq K V
  have hs := E.on_band hp
  have ht' := hq.mono_right nhdsWithin_le_nhds
  have hm : ∀ᶠ i in atTop, (q i).1 ∈ Icc 0 S :=
    (hq.eventually eventually_mem_nhdsWithin).mono fun _ hi => Ioc_subset_Icc_self (E.window hi.1)
  obtain ⟨h,_,he⟩ := E.tangents hs hp.2.2 ht'.fst_nhds ht'.snd_nhds hm
  refine ⟨signed_bounds (B := fun d => exteriorRate a X H p.1 (p.2+d) -
    exteriorRate a X H p.1 p.2-d^2/(4*h)) he,?_⟩
  intro φ hφ y hy
  obtain ⟨μ,h₁,h₂⟩ := E.minorant hs hp.2.2
  refine signed_interval (H := h) (E.slopes_compact hs) (E.slopes_nonempty hs) h₂ ?_
  filter_upwards [he,h₁] with d hd hd'
  obtain ⟨b,hb,hb'⟩ := hd
  have hh := le_of_tendsto_of_tendsto (hb.comp hφ.tendsto_atTop) (hy.const_mul d)
    (hφ.tendsto_atTop.eventually hb')
  linarith only [hd',hh]

/-- Lemma 7.3. The lower limit is an extended-real limit, with full
convergence required above the least speed. -/
theorem lemma_7_3 :
  ∀ (S : ℝ) (g : Medium) (v : Traces) (u : Fields) (T : ℕ → ℝ),
    CommonPath S g v u → RationalLimits v T →
    let X := upperPath g v
    let a := growth g
    ∀ s ∈ Ioo 0 S, DifferentiableAt ℝ X s → 0 < a s →
      let c := deriv X s
      let n := nuMinus a s c
      ∀ r z k : ℕ → ℝ, Tendsto r atTop (𝓝 s) → Tendsto z atTop (𝓝[>] 0) →
        (∀ᶠ i in atTop, k i ∈ halfSlopes a X (subCost v T) (r i) (X (r i) + z i)) →
        ↑n ≤ liminf (fun i => (↑(k i) : EReal)) atTop ∧
        (leastSpeed g s < c → Tendsto k atTop (𝓝 n)) := by
  intro S g v u T hc ht X a s hs hd _ c n r z k hr hz hk
  obtain ⟨E⟩ := ExteriorWindow.exists_window hc ht
    (show SlowWindow S (s/2) S from ⟨half_pos hs.1, (half_lt_self hs.1).le.trans hs.2.le,le_rfl⟩)
  have he : ∀ᶠ i in atTop, E.inside (r i) (X (r i)+z i) := by
    filter_upwards [hr.eventually (Icc_mem_nhds (half_lt_self hs.1) hs.2),
      hz.eventually (Ioc_mem_nhdsGT E.width)] with i hi hi'
    exact ⟨hi,by rw [add_sub_cancel_left]; exact hi'⟩
  constructor
  · apply coe_le_of_all
    intro b hb
    refine le_liminf_of_le (h := ?_)
    have hbn : b < c/2 := hb.trans_le (by
      unfold n nuMinus
      linarith [Real.sqrt_nonneg (c^2 - 4*a s)])
    filter_upwards [hk,E.near_slopes hs hd hr hz he (Ioi_mem_nhds hb)
      (.inr ⟨b,hbn,Subset.rfl⟩)] with i hi hi'
    exact EReal.coe_le_coe_iff.mpr (show b < k i from hi' hi).le
  intro hf
  refine tendsto_def.mpr ?_
  intro U hu
  filter_upwards [hk,E.near_slopes hs hd hr hz he hu (.inl hf)] with i hi hi' using hi' hi

/-- (7.9) uniformly on compact subsets of a sufficiently small exterior band. -/
theorem heat_approximation :
  ∀ (S : ℝ) (g : Medium) (v : Traces) (u : Fields) (T : ℕ → ℝ),
    CommonPath S g v u → RationalLimits v T →
    let X := upperPath g v
    ∀ L R, SlowWindow S L R → ∃ z > (0 : ℝ),
      ∀ K ⊆ exteriorBand X L R z, IsCompact K → ∀ᶠ h : ℝ in 𝓝[>] 0,
        ∃ c > (0 : ℝ), ∀ᶠ i in atTop, ∀ p ∈ K,
          let w := u (T i)
          let t := p.1 * T i
          let x := p.2 * T i
          let f := lastHeat (growth g) w (T i) p.1 h
          0 < w t x ∧ DifferentiableAt ℝ f x ∧
          |w t x - f x| + |dx w t x - deriv f x| ≤ Real.exp (-c*T i) * w t x := by
  intro S g v u T hc ht X L R hw
  obtain ⟨E⟩ := ExteriorWindow.exists_window hc ht hw
  exact ⟨E.z,E.width,fun _ hB hK => E.heat_compact hB hK⟩

end FrontSelection
