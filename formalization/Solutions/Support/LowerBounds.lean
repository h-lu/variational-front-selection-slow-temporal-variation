module

public import Solutions.Support.PartitionSeeds
public import Solutions.Support.StepBranch

/-! # Lower estimates along arbitrary scales, moving observations and frequent launches -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {α : Type*} {f : Filter α} {T t : α → ℝ} {H : Cost} {v : Traces} {u : Fields}
    {S x d s b p h r k y z θ : ℝ} {g : Medium} {frequent : Bool}

lemma scaled_ge (hp : 0 < p) (hx : θ ≤ u p r x) :
    (↑(x/p) : EReal) ≤ scaled u θ p r := by
  rw [div_eq_inv_mul,EReal.coe_mul]
  exact mul_le_mul_of_nonneg_left (le_rightmost hx) (EReal.coe_nonneg.mpr (inv_pos.mpr hp).le)

lemma scaled_le (hp : 0 < p) (hx : ∀ z > x, u p r z < θ) :
    scaled u θ p r ≤ (↑(x/p) : EReal) := by
  rw [div_eq_inv_mul,EReal.coe_mul]
  exact mul_le_mul_of_nonneg_left (rightmost_le (fun z hz =>
    le_of_not_gt (fun h => hz.not_gt (hx z h)))) (EReal.coe_nonneg.mpr (inv_pos.mpr hp).le)

lemma physical_lag (hT : Tendsto T f atTop) (ht : Tendsto (fun i => t i/T i) f (𝓝 s))
    (hb : b < s) : Tendsto (fun i => t i - b*T i) f atTop := by
  refine ((ht.sub_const b).pos_mul_atTop (sub_pos.mpr hb) hT).congr' ?_
  filter_upwards [hT.eventually (eventually_gt_atTop (0:ℝ))] with i hi
  rw [sub_mul,div_mul_cancel₀ _ hi.ne']

lemma position_before (hg : Admissible S g) (hH : Regular H) (hs : s ∈ Ioc 0 S)
    (hy : y < position g H s) : ∃ b ∈ Ioo 0 s, y < position g H b := by
  have hc := path_continuous hg.geometry hH _ (Ioc_subset_Icc_self hs)
  have he : ∀ᶠ r in 𝓝[<] s, r ∈ Ioo 0 s := Ioo_mem_nhdsLT hs.1
  have ht : Tendsto id (𝓝[<] s) (𝓝[Icc 0 S] s) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_id.mono_left nhdsWithin_le_nhds,
      he.mono fun _ h => ⟨h.1.le,h.2.le.trans hs.2⟩⟩
  exact (he.and ((hc.tendsto.comp ht).eventually_const_lt hy)).exists

lemma SeedRun.height [f.NeBot] (q : SeedRun frequent f T S g v u H d)
    (hs : s ∈ Ioc 0 S) (hθ : θ ∈ Ioo (0:ℝ) 1)
    (ht : Tendsto (fun i => t i/T i) f (𝓝 s))
    (hm : ∀ᶠ i in f, t i ∈ Ioc 0 (S*T i)) (hy : y < FrontSelection.position g H s) :
    Available frequent f (fun i => ∃ x, θ ≤ u (T i) (t i) x ∧ y ≤ x/T i) := by
  obtain ⟨b,hb,hy'⟩ := position_before q.adm ⟨d,q.price⟩ hs hy
  have hb' : b ∈ Icc 0 S := ⟨hb.1.le,hb.2.le.trans hs.2⟩
  obtain ⟨R,hR,m,hm',he⟩ := q.position hb' _ hy'
  obtain ⟨c,hc,L,_,hl⟩ := q.adm.seed_speed hR hm' hθ
  have hd := (physical_lag q.scales ht hb.2).eventually (eventually_ge_atTop L)
  refine he.then_eventually (hm.and (hd.and (q.scales.eventually (eventually_gt_atTop (0:ℝ))))) ?_
  rintro i ⟨x,hx,hx'⟩ ⟨hi,h₁,h₂⟩
  refine ⟨x,hl _ _ _ (q.run h₂) _ ⟨mul_nonneg hb.1.le h₂.le,
    mul_le_mul_of_nonneg_right hb'.2 h₂.le⟩ x hx _ ⟨by linarith,hi.2⟩ x ?_,hx'⟩
  rw [sub_self,abs_zero]
  exact mul_nonneg hc.le (by linarith)

lemma coe_le_of_all {z : EReal} (h : ∀ y < x, (y : EReal) ≤ z) : (x : EReal) ≤ z := by
  by_contra! hh
  obtain ⟨y,hy,hy'⟩ := EReal.lt_iff_exists_real_btwn.mp hh
  exact hy.not_ge (h y (EReal.coe_lt_coe_iff.mp hy'))

lemma lower_moving [f.NeBot] (hg : Admissible S g) (hv : SeedFamily v) (hu : Evolves S g v u)
    (hH : Regular H) (hs : s ∈ Ioc 0 S) (hθ : θ ∈ Ioo (0:ℝ) 1)
    (hT : Tendsto T f atTop) (ht : Tendsto (fun i => t i/T i) f (𝓝 s))
    (hm : ∀ᶠ i in f, t i ∈ Ioc 0 (S*T i))
    (hh : ∀ l > (0:ℝ), limsup (fun i => scaleCost v (T i) l) f ≤ H l) :
    (↑(position g H s) : EReal) ≤ liminf (fun i => scaled u θ (T i) (t i)) f := by
  obtain ⟨d,hH⟩ := hH
  have q : SeedRun false f T S g v u H d := ⟨hg,hv,hu,hH,hT,supply_eventual hh⟩
  apply coe_le_of_all
  intro y hy
  refine le_liminf_of_le (h := ?_)
  have he : ∀ᶠ i in f, ∃ x, θ ≤ u (T i) (t i) x ∧ y ≤ x/T i := q.height hs hθ ht hm hy
  filter_upwards [he,hT.eventually (eventually_gt_atTop (0:ℝ))] with i hi hi'
  obtain ⟨x,hx,hx'⟩ := hi
  exact (EReal.coe_le_coe_iff.mpr hx').trans (scaled_ge hi' hx)

lemma fixed_observation (s : ℝ) (hT : Tendsto T f atTop) :
    Tendsto (fun i => (s*T i)/T i) f (𝓝 s) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hT.eventually (eventually_gt_atTop (0:ℝ))] with i hi
  exact (mul_div_cancel_right₀ _ hi.ne').symm

lemma fixed_in_window (hs : s ∈ Ioc 0 S) (hT : Tendsto T f atTop) :
    ∀ᶠ i in f, s*T i ∈ Ioc 0 (S*T i) := by
  filter_upwards [hT.eventually (eventually_gt_atTop (0:ℝ))] with i hi
  exact ⟨mul_pos hs.1 hi,mul_le_mul_of_nonneg_right hs.2 hi.le⟩

lemma lower_frequent [f.NeBot] (hg : Admissible S g) (hv : SeedFamily v) (hu : Evolves S g v u)
    (hH : Regular H) (hs : s ∈ Ioc 0 S) (hθ : θ ∈ Ioo (0:ℝ) 1) (hT : Tendsto T f atTop)
    (hh : ∀ l > (0:ℝ), liminf (fun i => scaleCost v (T i) l) f ≤ H l) :
    (↑(position g H s) : EReal) ≤ limsup (fun i => observed u θ s (T i)) f := by
  obtain ⟨d,hH⟩ := hH
  have q : SeedRun true f T S g v u H d := ⟨hg,hv,hu,hH,hT,supply_frequent hh⟩
  apply coe_le_of_all
  intro y hy
  have he : ∃ᶠ i in f, ∃ x, θ ≤ u (T i) (s*T i) x ∧ y ≤ x/T i :=
    q.height (t := fun i => s*T i) hs hθ (fixed_observation s hT) (fixed_in_window hs hT) hy
  refine le_limsup_of_frequently_le ?_
  refine (he.and_eventually (hT.eventually (eventually_gt_atTop (0:ℝ)))).mono ?_
  rintro i ⟨⟨x,hx,hx'⟩,hi⟩
  exact (EReal.coe_le_coe_iff.mpr hx').trans (scaled_ge hi hx)

lemma upper_supply [f.NeBot] (hT : Tendsto T f atTop)
    (hh : ∀ l > (0:ℝ), upperCost v l ≤ H l) :
    ∀ l > (0:ℝ), limsup (fun i => scaleCost v (T i) l) f ≤ H l := by
  intro l hl
  have h := hh l hl
  rw [upperCost,ite_eq_left hl] at h
  exact (limsup_comp (fun t => scaleCost v t l) T f).trans_le
    ((limsup_le_limsup_of_le hT).trans h)

lemma lower_fixed [f.NeBot] (hg : Admissible S g) (hv : SeedFamily v) (hu : Evolves S g v u)
    (hH : Regular H) (hs : s ∈ Ioc 0 S) (hθ : θ ∈ Ioo (0:ℝ) 1) (hT : Tendsto T f atTop)
    (hh : ∀ l > (0:ℝ), upperCost v l ≤ H l) :
    (↑(position g H s) : EReal) ≤ liminf (fun i => observed u θ s (T i)) f :=
  lower_moving hg hv hu hH hs hθ hT (t := fun i => s*T i)
    (fixed_observation _ hT) (fixed_in_window hs hT) (upper_supply hT hh)

end FrontSelection
