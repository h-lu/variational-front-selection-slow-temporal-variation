module

public import Solutions.Support.UpperBounds
public import Solutions.Support.LowerBounds

/-! # Finite attained levels on a common variational path -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {ι : Type*} {f : Filter ι} {T t : ι → ℝ} {s b S x y θ ε : ℝ} {g : Medium}
    {v : Traces} {u : Fields}

lemma crosses_between {U : Field} {r : ℝ} (hc : Continuous (U r))
    (h : ∃ z, θ ≤ U r z) (h' : ∀ z ≥ x, U r z < θ) : Crosses U θ r := by
  let A := {z | θ ≤ U r z}
  have ha : IsClosed A := isClosed_le continuous_const hc
  have hb : BddAbove A := ⟨x,fun z hz => le_of_not_ge (fun hj => (h' z hj).not_ge hz)⟩
  have hm := ha.isGreatest_csSup h hb
  have he : U r (sSup A) = θ := by
    refine le_antisymm (le_of_not_gt (fun hh => ?_)) hm.1
    obtain ⟨w,hw,hw'⟩ := ((eventually_mem_nhdsWithin (s := Ioi (sSup A)) (a := sSup A)).and
      ((hc.continuousWithinAt).eventually (lt_mem_nhds hh))).exists
    exact (show sSup A < w from hw).not_ge (hm.2 (le_of_lt hw'))
  exact (level_eq he (fun _ hz => hm.2 hz)).2

lemma Crosses.le_level {U : Field} {r : ℝ} (h : Crosses U θ r) (hx : θ ≤ U r x) :
    x ≤ level U θ r := EReal.coe_le_coe_iff.mp ((le_rightmost hx).trans_eq h.1)

lemma scaled_time_top (hT : Tendsto T f atTop) (ht : Tendsto (fun i => t i/T i) f (𝓝 s))
    (hs : 0 < s) : Tendsto t f atTop := by
  simpa using (physical_lag hT ht hs)

namespace CommonPath
variable (h : CommonPath S g v u)
include h

lemma trace : ∀ T > (0:ℝ), Trace (v T) := h.2.1.trace

lemma flow : Evolves S g v u := h.2.2.2.1

lemma pde {T : ℝ} (hT : 0 < T) : Parabolic S T g (v T) (u T) :=
  (h.flow _ hT).regular h.1 hT (h.trace _ hT)

lemma equal : Agreement S g v := h.2.2.2.2
lemma lower : Regular (lowerCost v) := h.2.2.1.1
lemma upper : Regular (upperCost v) := h.2.2.1.2

lemma cont : ContinuousOn (upperPath g v) (Icc 0 S) := path_continuous h.1.geometry h.lower

lemma strict : StrictMonoOn (upperPath g v) (Icc 0 S) := path_mono h.1.geometry h.lower.floor

lemma outside {δ : ℝ} (hδ : 0 < δ) (he : 0 < ε) :
    ∀ᶠ T in atTop, OutsideSmall S (upperPath g v) u δ ε T :=
  upper_all h.1 h.trace h.flow h.lower (fun _ _ => le_rfl) hδ he

lemma high [f.NeBot] (hs : s ∈ Ioc 0 S) (hθ : θ ∈ Ioo (0:ℝ) 1)
    (hT : Tendsto T f atTop) (ht : Tendsto (fun i => t i/T i) f (𝓝 s))
    (hm : ∀ᶠ i in f, t i ∈ Ioc 0 (S*T i)) (hy : y < upperPath g v s) :
    ∀ᶠ i in f, ∃ x, θ ≤ u (T i) (t i) x ∧ y ≤ x/T i := by
  obtain ⟨d,hd⟩ := h.upper
  have q : SeedRun false f T S g v u (upperCost v) d := ⟨h.1,h.2.1,h.flow,hd,hT,
    supply_eventual (upper_supply hT (fun _ _ => le_rfl))⟩
  rw [← h.equal (Ioc_subset_Icc_self hs)] at hy
  exact q.height hs hθ ht hm hy

lemma locate [f.NeBot] (hs : s ∈ Ioc 0 S) (hθ : θ ∈ Ioo (0:ℝ) 1)
    (hT : Tendsto T f atTop) (ht : Tendsto (fun i => t i/T i) f (𝓝 s))
    (hm : ∀ᶠ i in f, t i ∈ Ioc 0 (S*T i)) (he : 0 < ε) :
    ∀ᶠ i in f, Crosses (u (T i)) θ (t i) ∧
      |level (u (T i)) θ (t i)/T i - upperPath g v s| < ε := by
  let X := upperPath g v
  have h₁ := h.high hs hθ hT ht hm (sub_lt_self (X s) (half_pos he))
  have h₂ : Tendsto (fun i => X (t i/T i)) f (𝓝 (X s)) := by
    apply (h.cont _ (Ioc_subset_Icc_self hs)).tendsto.comp (f := fun i => t i/T i)
    refine tendsto_nhdsWithin_iff.mpr ⟨ht,?_⟩
    filter_upwards [hm,hT.eventually (eventually_gt_atTop (0:ℝ))] with i hi hi'
    exact div_mem_window hi' (Ioc_subset_Icc_self hi)
  filter_upwards [hm,hT.eventually (eventually_gt_atTop (0:ℝ)),h₁,
    hT.eventually (h.outside (half_pos he) hθ.1),
    (scaled_time_top hT ht hs.1).eventually (eventually_ge_atTop 1),
    h₂.eventually (gt_mem_nhds (lt_add_of_pos_right _ (half_pos he)))] with i hi hti h₃ h₄ h₅ h₆
  obtain ⟨z,hz,hz'⟩ := h₃
  have h₇ : ∀ z ≥ (X (t i/T i) + ε/2)*T i, u (T i) (t i) z < θ := fun w hw =>
    (le_abs_self _).trans_lt (h₄ _ ⟨h₅,hi.2⟩ _ ((le_div_iff₀ hti).mpr hw))
  have h₈ := crosses_between ((h.pde hti).joint.slice hi) ⟨z,hz⟩ h₇
  have h₉ := lt_of_not_ge (fun hh => (h₇ _ hh).ne h₈.2)
  refine ⟨h₈,abs_lt.mpr ?_⟩
  constructor
  · change -ε < _ - X s
    linarith only [he,hz'.trans (div_le_div_of_nonneg_right (h₈.le_level hz) hti.le)]
  change _ - X s < ε
  linarith only [(div_lt_iff₀ hti).mpr h₉,h₆]

end CommonPath

end FrontSelection
