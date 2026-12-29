module

public import Solutions.Support.RaisedCost

/-! # Sharp extended position envelopes and necessity of agreement -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {ι : Type*} {f : Filter ι} {T : ι → ℝ} {S s θ : ℝ}
  {g : Medium} {v : Traces} {u : Fields} {H : Cost}
local notation "X" => upperPath g v
local notation "Z" => lowerPath g v

lemma upper_fixed [f.NeBot] (hg : Admissible S g) (hv : ∀ R > (0:ℝ), Trace (v R))
    (hu : Evolves S g v u) (hH : Regular H) (hs : s ∈ Ioc 0 S) (hθ : 0 < θ)
    (hT : Tendsto T f atTop) (hh : ∀ l > (0:ℝ), H l ≤ liminf (fun i => scaleCost v (T i) l) f) :
    limsup (fun i => observed u θ s (T i)) f ≤ (↑(position g H s) : EReal) := by
  by_contra! h
  obtain ⟨x,hx,hx'⟩ := EReal.lt_iff_exists_real_btwn.mp h
  have hδ := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hx)
  apply hx'.not_ge
  refine limsup_le_of_le (h := ?_)
  filter_upwards [upper_moving hg hv hu hH hT hh hδ hθ,hT.eventually (eventually_gt_atTop 0),
    (hT.const_mul_atTop hs.1).eventually (eventually_ge_atTop 1)] with i hi hti ht
  have h₁ : s*T i ∈ Icc 1 (S*T i) := ⟨ht,mul_le_mul_of_nonneg_right hs.2 hti.le⟩
  refine (scaled_le (x := x*T i) hti (fun z hz => (le_abs_self _).trans_lt (hi _ h₁ z ?_))).trans_eq
    (congrArg (fun r : ℝ => (r:EReal)) (mul_div_cancel_right₀ _ hti.ne'))
  rw [mul_div_cancel_right₀ _ hti.ne',add_sub_cancel]
  exact (lt_div_iff₀ hti).mpr hz |>.le

lemma Admissible.envelopes (hg : Admissible S g) (hv : SeedFamily v) (hr : RegularTails v)
    (hu : Evolves S g v u) : Envelopes S u X Z := by
  intro s hs θ hθ
  have ht : Tendsto (id : ℝ → ℝ) atTop atTop := tendsto_id
  exact ⟨lower_fixed hg hv hu hr.2 hs hθ ht (fun _ _ => le_rfl),liminf_le_limsup,
    le_antisymm (upper_fixed hg hv.trace hu hr.1 hs hθ.1 ht (fun _ hl => by simp [lowerCost,hl]))
      (lower_frequent hg hv hu hr.1 hs hθ ht (fun _ hl => by simp [lowerCost,hl]))⟩

lemma Envelopes.converge {Y W : Scalar} (h : Envelopes S u Y W)
    (he : EqOn W Y (Icc 0 S)) : AllHeights u (Ioc 0 S) Y := by
  intro θ hθ s hs
  obtain ⟨h₁,_,h₂⟩ := h _ hs _ hθ
  rw [he (Ioc_subset_Icc_self hs)] at h₁
  exact tendsto_of_le_liminf_of_limsup_le h₁ h₂.le

lemma AllHeights.one {I : Set ℝ} {Y : Scalar} (h : AllHeights u I Y) : OneHeight u I :=
  ⟨1/2,by constructor <;> norm_num,fun _ hs => ⟨_,h _ (by constructor <;> norm_num) _ hs⟩⟩

lemma CommonPath.all_heights (h : CommonPath S g v u) : AllHeights u (Ioc 0 S) X :=
  (h.1.envelopes h.2.1 h.2.2.1 h.flow).converge h.equal

lemma Admissible.criterion (hg : Admissible S g) (hv : SeedFamily v) (hr : RegularTails v)
    (hu : Evolves S g v u) : OneHeight u (Ioc 0 S) ↔ Agreement S g v := by
  have h := hg.envelopes hv hr hu
  refine ⟨?_,fun he => (h.converge he).one⟩
  rintro ⟨θ,hθ,ht⟩
  by_contra hn
  obtain ⟨s,hs,hd,hR⟩ := path_record hg.geometry hr.1 hr.2 (cost_order v) hn
  obtain ⟨l,hl,hg',_,hu'⟩ := hR.unique hg.geometry hr.1 hr.2 hs hd (cost_order v)
  obtain ⟨K,hK,hk,h₁,T,hT,h₂⟩ := raised_subseq hr hl hg'
  have hs' := Ioo_subset_Ioc_self hs
  have h₃ := raised_strict hg.geometry hr.1.general hK.general hs' hk h₁ hu'
  obtain ⟨z,hz⟩ := ht _ hs'
  have h₄ := upper_fixed hg hv.trace hu hK hs' hθ.1 hT h₂
  change limsup (observed u θ s ∘ T) atTop ≤ _ at h₄
  rw [(hz.comp hT).limsup_eq,← hz.limsup_eq,(h s hs' θ hθ).2.2] at h₄
  exact h₃.not_ge (EReal.coe_le_coe_iff.mp h₄)

end FrontSelection
