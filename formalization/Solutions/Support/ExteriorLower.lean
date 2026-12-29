module

public import Solutions.Support.ExteriorTrial
public import Solutions.Support.ExteriorSeed

/-! # Uniform logarithmic lower bounds for exterior observations -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {ι : Type*} {f : Filter ι} {b y : ι → ℝ} {j : ι → ℕ}
variable {S s r l h ξ k L R : ℝ} {g : Medium} {v : Traces} {u : Fields} {T : ℕ → ℝ}
local notation "X" => upperPath g v
local notation "A" => growth g
local notation "H₀" => subCost v T
local notation "I" => exteriorRate A X H₀
local notation "K" => halfSlopes A X H₀

namespace ExteriorWindow

variable (E : ExteriorWindow S g v u T L R)

lemma budget_near (hs : E.inside s ξ) (e : Visible X H₀ s ξ r l h)
    {d p : ℝ} (hd : h < d) (hp : lineRate s ξ r l < p)
    (hb : Tendsto b f (𝓝 s)) (hm : ∀ᶠ i in f, b i ≤ S) :
    ∀ᶠ i in f, LineBudget A r (b i) d p := by
  have hs' := Ioc_subset_Icc_self (E.window hs.1)
  have ht : ∀ z ∈ Icc r s, primitive A z - primitive A r - d < p^2*(z-r) := by
    intro z hz
    have h₁ := E.hc.budget E.ht hs'.2 e hz
    have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ e.nonneg hp.le 2) (sub_nonneg.mpr hz.1)
    linarith only [hd,h₁,h₂]
  have ha := (primitive_continuous E.hc.1.growth_continuous) _ hs'
  have hi : ∀ᶠ z in 𝓝[Icc 0 S] s, primitive A z - primitive A r - d < p^2*(z-r) :=
    (ha.tendsto.sub_const _ |>.sub_const _).eventually_lt
      (((tendsto_id.mono_left nhdsWithin_le_nhds).sub_const _).const_mul _)
      (ht s (right_mem_Icc.mpr e.1.2.1.le))
  obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhdsWithin_iff.mp hi
  filter_upwards [hb.eventually (gt_mem_nhds (lt_add_of_pos_right s hδ)),hm] with i hi hi' z hz
  rcases le_total z s with h|h
  · exact (ht _ ⟨hz.1,h⟩).le
  have h₀ : z ∈ Metric.ball s δ := by
    rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [hz.2,hi]
  exact (hδ' ⟨h₀,hs'.1.trans h,hz.2.trans hi'⟩).le

include E in
lemma speed_near (ht : Tendsto j f atTop) (hb : Tendsto b f (𝓝 s)) (hy : Tendsto y f (𝓝 ξ))
    (hrs : r < s) {V : ℝ} (hv : 2*lineRate s ξ r l ∈ Ioo 0 V) (N : ℝ) :
    ∃ δ > (0:ℝ), ∀ᶠ i in f, ∀ x, |x/T (j i)-l| < δ →
      ∃ w ∈ Ioc 0 V, y i*T (j i)-(x+w*(b i*T (j i)-r*T (j i))) = N/2 := by
  let F := f ×ˢ 𝓝 l
  have hT := E.ht.1.comp ht
  have h₀ : Tendsto Prod.fst F f := tendsto_fst
  have h₁ : Tendsto Prod.snd F (𝓝 l) := tendsto_snd
  have hd := sub_pos.mpr hrs
  have h₂ := (((hy.comp h₀).sub h₁).sub ((hT.comp h₀).const_div_atTop (N/2))).div
    ((hb.comp h₀).sub_const r) hd.ne'
  rw [sub_zero,show (ξ-l)/(s-r) = 2*lineRate s ξ r l from
    (div_eq_iff hd.ne').mpr (lineRate_eq hrs _ _).symm] at h₂
  obtain ⟨_,h₃,_,h₄,h₅⟩ := eventually_prod_iff.mp (h₂.eventually (Ioo_mem_nhds hv.1 hv.2))
  obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhds_iff.mp h₄
  refine ⟨δ,hδ,?_⟩
  filter_upwards [h₃,hT.eventually (eventually_gt_atTop (0:ℝ)),hb.eventually (lt_mem_nhds hrs)]
    with i hi hi' hr' x hx
  have h₆ := h₅ hi (hδ' (show x/T (j i) ∈ Metric.ball l δ by simpa [Real.dist_eq]))
  refine ⟨_,Ioo_subset_Ioc_self h₆,?_⟩
  simp only [Pi.div_apply,Function.comp_apply] at hi' ⊢
  have hd' : 0 < b i - r := sub_pos.mpr hr'
  field_simp
  ring

lemma lower_point (hs : E.inside s ξ) (ht : Tendsto j f atTop) (hb : Tendsto b f (𝓝 s))
    (hy : Tendsto y f (𝓝 ξ)) (hm : ∀ᶠ i in f, b i ∈ Icc 0 S) {c : ℝ} (hc : I s ξ < c) :
    ∀ᶠ i in f, Real.exp (-T (j i)*c) ≤ u (T (j i)) (b i*T (j i)) (y i*T (j i)) := by
  obtain ⟨r,l,h,e,h₀⟩ := (E.least hs).1
  let k := lineRate s ξ r l
  have hk : 0 < k := E.rate_pos hs e h₀.symm
  have hrs := e.1.2.1
  obtain ⟨c',hc',hc''⟩ := exists_between hc
  have h₁ : Tendsto (fun z => h+z+(k+z)^2*(s-r)-primitive A s+primitive A r)
      (𝓝[>] 0) (𝓝 (I s ξ)) := by
    rw [h₀,action_eq hrs]
    have ha : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [add_zero,id_eq] using!
      (((ha.const_add h).add (((ha.const_add k).pow 2).mul_const (s-r))).sub_const
        (primitive A s) |>.add_const (primitive A r))
  obtain ⟨z,hz,hz'⟩ := ((eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)).and
    (h₁.eventually (gt_mem_nhds hc'))).exists
  have hd := lt_add_of_pos_right h hz
  have hp := lt_add_of_pos_right k hz
  obtain ⟨V,hV,hV'⟩ := exists_between (mul_lt_mul_of_pos_left hp zero_lt_two)
  obtain ⟨B,hB,hseed⟩ := E.locate_emission hs e h₀.symm hd
  have hv := mul_pos zero_lt_two hk
  obtain ⟨N,_,D,hD,hw⟩ := E.hc.1.trial_bound (show V ∈ Ioo 0 (2*(k+z)) from
    ⟨hv.trans hV,hV'⟩) hB
  obtain ⟨δ,hδ,hspeed⟩ := E.speed_near ht hb hy hrs ⟨hv,hV⟩ N
  have hT := E.ht.1.comp ht
  have htime := (hb.sub_const r).pos_mul_atTop (sub_pos.mpr hrs) hT
  have h₂ : Tendsto (fun i => primitive A (b i)) f (𝓝 (primitive A s)) :=
    ((primitive_continuous E.hc.1.growth_continuous) _
      (Ioc_subset_Icc_self (E.window hs.1))).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hb,hm⟩)
  have h₃ := ((((hb.sub_const r).const_mul ((k+z)^2)).const_add (h+z)).sub h₂).add_const
    (primitive A r)
  filter_upwards [hm,hT.eventually (eventually_gt_atTop (0:ℝ)),ht.eventually (hseed δ hδ),
    hspeed,E.budget_near hs e hd hp hb (hm.mono fun _ h => h.2),h₃.eventually (gt_mem_nhds hz'),
    htime.eventually (eventually_ge_atTop 1),hT.eventually (absorb_exp hc'' D⁻¹)]
    with i hi hi' hj hj' hi₁ hi₂ hi₃ hi₄
  obtain ⟨x,hx,hx'⟩ := hj
  obtain ⟨w,hw',he⟩ := hj' x hx'
  rw [inv_mul_le_iff₀ hD] at hi₄
  change 1 ≤ (b i-r)*T (j i) at hi₃
  simp only [Function.comp_apply] at hi' hi₄
  exact hi₄.trans ((mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hi₂.le (neg_nonpos.mpr hi'.le))) hD.le).trans
    (hw (E.hc.pde hi') e.1.1 hi.2 (by linarith only [hi₃]) hi₁ hw' hx _ he))

end ExteriorWindow

end FrontSelection
