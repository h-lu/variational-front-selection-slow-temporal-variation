module

public import Solutions.Support.HalfSuperposition

/-! # Uniform smallness for a finite sum of linear contributions -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

/-- One heat problem with physical starting time 1. -/
structure SmallHeat (S : ℝ) (F a : Scalar) (σ T : ℝ) (v : Scalar) (w : Field) (ε : ℝ) : Prop where
  scale : 0 < T
  coeff : ∃ L, DriftBounds 1 (S*T) L (graphDrift F T) (graphRate a T σ)
  initial : ∃ M, HalfData M v
  source : ∃ K, MeasStrip 1 (S*T) K w
  small : ∃ u, Reflected 1 (S*T) (graphDrift F T) (graphRate a T σ) v w u ∧
    ∀ t ∈ Icc 1 (S*T), ∀ x > 0, u t x < ε

def HeatVanishes {ι : Type*} (l : Filter ι) (T : ι → ℝ)
    (S : ℝ) (F a : Scalar) (σ : ℝ) (V : ι → Scalar) (W : ι → Field) :=
  ∀ ε > (0:ℝ), ∀ᶠ i in l, SmallHeat S F a σ (T i) (V i) (W i) ε

variable {ι : Type*} {l : Filter ι} {T : ι → ℝ} {V Z : ι → Scalar} {W Y : ι → Field}
  {S σ τ ε δ : ℝ} {F a v z : Scalar} {w y : Field}

lemma half_zero : HalfData 0 0 :=
  ⟨aemeasurable_const,fun _ _ => by simp⟩

lemma slow_one (hτ : 0 < τ) : 1/τ*τ = 1 := div_mul_cancel₀ _ hτ.ne'

lemma start_slow (hτ : 0 < τ) (ht : 1 < S*τ) : 1/τ ∈ Ioo 0 S :=
  ⟨by positivity,(div_lt_iff₀ hτ).mpr ht⟩

lemma small_coeff (hτ : 0 < τ) (ht : 1 < S*τ) (ha : ContinuousOn a (Icc 0 S))
    (hF : ∃ L, LipschitzOnWith L F (Icc 0 S)) (σ : ℝ) :
    ∃ L, DriftBounds 1 (S*τ) L (graphDrift F τ) (graphRate a τ σ) := by
  obtain ⟨L,hL⟩ := hF
  have hi := start_slow hτ ht
  have hj := Icc_subset_Icc_left (b := S) hi.1.le
  simpa only [slow_one hτ] using
    drift_bounds hτ hi.2 (ha.mono hj) ⟨L,hL.mono hj⟩ σ

namespace SmallHeat

variable (h : SmallHeat S F a σ τ v w ε)
include h

lemma add (h' : SmallHeat S F a σ τ z y δ) :
    SmallHeat S F a σ τ (v+z) (w+y) (ε+δ) := by
  obtain ⟨M,hm⟩ := h.initial
  obtain ⟨N,hn⟩ := h'.initial
  obtain ⟨K,hk⟩ := h.source
  obtain ⟨P,hp⟩ := h'.source
  obtain ⟨u,hu,hs⟩ := h.small
  obtain ⟨U,hU,hs'⟩ := h'.small
  exact ⟨h.scale,h.coeff,⟨_,hm.add hn⟩,⟨_,hk.sum hp⟩,u+U,
    hu.add hU h.coeff.choose_spec hm hn hk hp,
    fun _ ht _ hx => add_lt_add (hs _ ht _ hx) (hs' _ ht _ hx)⟩

lemma congr (hv : EqOn v z (Ioi 0)) (hw : EqOn w y (Ioc 1 (S*τ))) :
    SmallHeat S F a σ τ z y ε := by
  obtain ⟨M,hm⟩ := h.initial
  obtain ⟨K,⟨⟨W,hW,hW'⟩,hk⟩⟩ := h.source
  obtain ⟨u,hu,hs⟩ := h.small
  refine ⟨h.scale,h.coeff,⟨M,?_,fun _ hx => (congrArg abs (hv hx)).symm.trans_le (hm.bound _ hx)⟩,
    ⟨K,⟨W,hW,hW'.trans hw⟩,fun _ ht => by rw [← hw ht]; exact hk _ ht⟩,u,
    hu.congr hv (hw.mono Ioo_subset_Ioc_self),hs⟩
  exact hm.meas.congr ((ae_restrict_mem measurableSet_Ioi).mono fun _ hx => hv hx)

lemma half (hv : ∀ y > 0, 0 ≤ v y) (hw : PositiveSource 1 (S*τ) w) :
    (∃ u, HalfHeat F a τ σ (1/τ) S v w u) ∧
    ∀ u, HalfHeat F a τ σ (1/τ) S v w u →
      ∀ t ∈ Icc 1 (S*τ), ∀ x > 0, u t x < ε := by
  obtain ⟨u,hu,hs⟩ := h.small
  obtain ⟨L,hb⟩ := h.coeff
  obtain ⟨M,hm⟩ := h.initial
  obtain ⟨K,hk⟩ := h.source
  have he := slow_one h.scale
  have hp : ∀ t ∈ Ioc 1 (S*τ), ∀ x ≥ 0, 0 ≤ u t x := fun _ ht _ hx => hu.nonneg hb hm hk hv hw ht hx
  constructor
  · refine ⟨u,Reflected.half (L := L) (K := K) ?_ hm ?_ ?_ ?_⟩ <;> rwa [he]
  intro U hU t ht x hx
  have hU' := HalfHeat.reflected hU (L := L) (K := K) (by rwa [he]) hm (by rwa [he])
  rw [he] at hU'
  have heq := congrFun (hb.unique hk hU' hu ht) x
  simp only [oddPart_pos _ hx] at heq
  exact heq.trans_lt (hs _ ht _ hx)

end SmallHeat

lemma small_of_bound {M K L : ℝ} (hτ : 0 < τ)
    (hb : DriftBounds 1 (S*τ) L (graphDrift F τ) (graphRate a τ σ))
    (hv : HalfData M v) (hw : MeasStrip 1 (S*τ) K w)
    (h : ∀ u, Reflected 1 (S*τ) (graphDrift F τ) (graphRate a τ σ) v w u →
      ∀ t ∈ Icc 1 (S*τ), ∀ x > 0, u t x < ε) : SmallHeat S F a σ τ v w ε := by
  obtain ⟨u,hu⟩ := hb.exists_reflected hv hw
  exact ⟨hτ,⟨L,hb⟩,⟨_,hv⟩,⟨_,hw⟩,u,hu,h _ hu⟩

lemma HeatVanishes.add (h : HeatVanishes l T S F a σ V W)
    (h' : HeatVanishes l T S F a σ Z Y) :
    HeatVanishes l T S F a σ (V+Z) (W+Y) := by
  intro ε he
  filter_upwards [h _ (half_pos he),h' _ (half_pos he)] with i hi hi'
  simpa only [add_halves] using! hi.add hi'

lemma HeatVanishes.congr (h : HeatVanishes l T S F a σ V W)
    (he : ∀ᶠ i in l, EqOn (V i) (Z i) (Ioi 0) ∧ EqOn (W i) (Y i) (Ioc 1 (S*T i))) :
    HeatVanishes l T S F a σ Z Y := by
  intro ε hε
  filter_upwards [h ε hε,he] with i hi hi' using hi.congr hi'.1 hi'.2

lemma heat_zero (hT : Tendsto T l atTop) (hS : 0 < S) (ha : ContinuousOn a (Icc 0 S))
    (hF : ∃ L, LipschitzOnWith L F (Icc 0 S)) (σ : ℝ) : HeatVanishes l T S F a σ 0 0 := by
  intro ε hε
  filter_upwards [hT.eventually (eventually_gt_atTop (0:ℝ)),
    (hT.const_mul_atTop hS).eventually (eventually_gt_atTop 1)] with i hi hi'
  exact ⟨hi,small_coeff hi hi' ha hF σ,⟨_,half_zero⟩,⟨_,source_zero _ _⟩,
    0,Reflected.trivial _ _ _ _,fun _ _ _ _ => hε⟩

lemma HeatVanishes.pullback {α : Type*} {m : Filter α} {f : α → ι}
    (h : HeatVanishes l T S F a σ V W) (hf : Tendsto f m l) :
    HeatVanishes m (T ∘ f) S F a σ (V ∘ f) (W ∘ f) :=
  fun _ he => hf.eventually (h _ he)

end FrontSelection
