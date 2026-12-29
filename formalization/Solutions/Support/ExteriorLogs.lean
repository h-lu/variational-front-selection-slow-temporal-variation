module

public import Solutions.Support.ExteriorUpper
public import Solutions.Support.ExteriorContinuity

/-! # Uniform exterior logarithmic asymptotics for values and right suprema -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

lemma neglog_between {a b t z : ℝ} (ht : 0 < t) (h : Real.exp (-t*b) ≤ z)
    (h' : z ≤ Real.exp (-t*a)) : -Real.log z / t ∈ Icc a b := by
  have hz := (Real.exp_pos _).trans_le h
  rw [← Real.log_le_log_iff (Real.exp_pos _) hz,Real.log_exp] at h
  rw [← Real.log_le_log_iff hz (Real.exp_pos _),Real.log_exp] at h'
  exact ⟨(le_div_iff₀ ht).mpr (by linarith only [h']), (div_le_iff₀ ht).mpr (by linarith only [h])⟩

variable {ι : Type*} {f : Filter ι} {b y : ι → ℝ} {j : ι → ℕ}
variable {S s r l h ξ k L R : ℝ} {g : Medium} {v : Traces} {u : Fields} {T : ℕ → ℝ}
local notation "X" => upperPath g v
local notation "A" => growth g
local notation "H₀" => subCost v T
local notation "I" => exteriorRate A X H₀
local notation "K" => halfSlopes A X H₀

namespace ExteriorWindow

variable (E : ExteriorWindow S g v u T L R)

local notation "D" => exteriorBand X L R E.z

lemma on_band {p : ℝ × ℝ} (hp : p ∈ D) : E.inside p.1 p.2 :=
  ⟨hp.1,Ioo_subset_Ioc_self hp.2⟩

lemma paired_estimates (hs : E.inside s ξ) (ht : Tendsto j f atTop) (hb : Tendsto b f (𝓝 s))
    (hy : Tendsto y f (𝓝 ξ)) (hm : ∀ᶠ i in f, b i ∈ Icc 0 S) {c d : ℝ}
    (hc : c < I s ξ) (hd : I s ξ < d) :
    ∀ᶠ i in f, ∀ z ∈ ({u (T (j i)) (b i*T (j i)) (y i*T (j i)),
      farValue (u (T (j i))) (b i*T (j i)) (y i*T (j i))} : Set ℝ),
      z ∈ Icc (Real.exp (-T (j i)*d)) (Real.exp (-T (j i)*c)) := by
  filter_upwards [E.lower_point hs ht hb hy hm hd,E.upper_point hs ht hb hy hm hc,
    (E.ht.1.comp ht).eventually (eventually_gt_atTop (0:ℝ)),hm] with i hi hj hT hi' z hz
  have hp := (E.hc.pde hT).far_lub
    ⟨mul_nonneg hi'.1 hT.le,mul_le_mul_of_nonneg_right hi'.2 hT.le⟩ (y i*T (j i))
  have he := hp.1 ⟨y i*T (j i),le_rfl,rfl⟩
  rcases hz with rfl|hz
  · exact ⟨hi,he.trans hj⟩
  rw [mem_singleton_iff] at hz
  subst z
  exact ⟨hi.trans he,hj⟩

lemma local_bounds (hs : E.inside s ξ) {c d : ℝ} (hc : c < I s ξ) (hd : I s ξ < d) :
    ∃ δ > (0:ℝ), ∀ᶠ i in atTop, ∀ t ∈ Icc 0 S, ∀ x, |t-s| < δ → |x-ξ| < δ →
      u (T i) (t*T i) (x*T i) ∈ Icc (Real.exp (-T i*d)) (Real.exp (-T i*c)) := by
  let B := Icc 0 S ×ˢ (univ : Set ℝ)
  let F := (atTop : Filter ℕ) ×ˢ 𝓝[B] (s,ξ)
  have h₁ : Tendsto Prod.snd F (𝓝 (s,ξ)) := tendsto_snd.mono_right nhdsWithin_le_nhds
  have h₂ : ∀ᶠ i in F, i.2.1 ∈ Icc 0 S :=
    tendsto_snd.eventually ((eventually_mem_nhdsWithin (s := B) (a := (s,ξ))).mono fun _ h => h.1)
  obtain ⟨_,hi,_,hy,h⟩ := eventually_prod_iff.mp
    (E.paired_estimates hs tendsto_fst h₁.fst_nhds h₁.snd_nhds h₂ hc hd)
  obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhdsWithin_iff.mp hy
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hi] with i hi' t ht x ht' hx
  have h₃ : (t,x) ∈ Metric.ball (s,ξ) δ := by
    simpa only [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,max_lt_iff] using! And.intro ht' hx
  exact h hi' (hδ' ⟨h₃,ht,mem_univ _⟩) _ (mem_insert _ _)

lemma log_limit (hs : E.inside s ξ) (ht : Tendsto j f atTop) (hb : Tendsto b f (𝓝 s))
    (hy : Tendsto y f (𝓝 ξ)) (hm : ∀ᶠ i in f, b i ∈ Icc 0 S) :
    Tendsto (fun i => -Real.log (u (T (j i)) (b i*T (j i)) (y i*T (j i)))/T (j i))
      f (𝓝 (I s ξ)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨c,hc,hc'⟩ := exists_between ha
    filter_upwards [E.paired_estimates hs ht hb hy hm hc' (lt_add_one _),
      (E.ht.1.comp ht).eventually (eventually_gt_atTop (0:ℝ))] with i hi hi'
    have h := hi _ (mem_insert _ _)
    exact hc.trans_le (neglog_between hi' h.1 h.2).1
  intro a ha
  obtain ⟨d,hd,hd'⟩ := exists_between ha
  filter_upwards [E.paired_estimates hs ht hb hy hm (sub_lt_self _ zero_lt_one) hd,
    (E.ht.1.comp ht).eventually (eventually_gt_atTop (0:ℝ))] with i hi hi'
  have h := hi _ (mem_insert _ _)
  exact (neglog_between hi' h.1 h.2).2.trans_lt hd'

lemma orders : LogOrders u T I D := by
  intro p hp ε hε
  let F := (atTop : Filter ℕ) ×ˢ 𝓝[D] p
  have h : Tendsto Prod.snd F (𝓝 p) := tendsto_snd.mono_right nhdsWithin_le_nhds
  have h₁ : ∀ᶠ i in F, E.inside i.2.1 i.2.2 :=
    tendsto_snd.eventually (eventually_mem_nhdsWithin.mono fun _ hi => E.on_band hi)
  have h₂ := h₁.mono fun _ hi => Ioc_subset_Icc_self (E.window hi.1)
  have h₃ := E.cost_limit (E.on_band hp) h.fst_nhds h.snd_nhds h₁
  have h₄ := E.paired_estimates (E.on_band hp) tendsto_fst h.fst_nhds h.snd_nhds h₂
    (sub_lt_self _ (half_pos hε)) (lt_add_of_pos_right _ (half_pos hε))
  obtain ⟨_,hi,V,hV,he⟩ := eventually_prod_iff.mp
    (h₄.and ((Metric.tendsto_nhds.mp h₃ _ (half_pos hε)).and
      (tendsto_fst.eventually (E.ht.1.eventually (eventually_gt_atTop (0:ℝ))))))
  refine ⟨{q | V q},hV,?_⟩
  filter_upwards [hi] with i hi' q hq _ _ z hz
  obtain ⟨hz₁,hz₂,hz₃⟩ := he hi' hq.1
  have hb := hz₁ z hz
  have hp' := (Real.exp_pos _).trans_le hb.1
  refine ⟨hp',_,negLog_ofReal _ hp',?_⟩
  rw [Real.dist_eq] at hz₂
  obtain ⟨hl,hu⟩ := neglog_between hz₃ hb.1 hb.2
  dsimp only at hl hu hz₂ ⊢
  exact abs_lt.mpr (by constructor <;> linarith only [hl,hu,(abs_lt.mp hz₂).1,(abs_lt.mp hz₂).2])

end ExteriorWindow

end FrontSelection
