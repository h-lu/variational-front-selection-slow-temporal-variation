module

public import Solutions.Support.RapidComparison
public import Solutions.Support.LocalCorrection

/-! # Positive partial derivative for the smooth shooting map -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

namespace Shooting

lemma smooth {a b : ℝ} {h : Scalar} (H : Perturbation a b h) : SmoothPair a b h := by
  obtain ⟨J,hj⟩ := represent H.2.2.1
  obtain ⟨V,F,ho,hp,hc,hout⟩ := local_output H hj
  refine ⟨J,hj,V,F,ho,hp,hc,?_,hout⟩
  have hi : ContDiffAt ℝ ∞ (fun v : ℝ => (a,v,J)) b :=
    contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const)
  have hd := (((hc.contDiffAt (ho.mem_nhds hp)).comp b hi).fst.differentiableAt
    (by simp)).hasDerivAt
  refine ⟨_,?_,hd⟩
  refine lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/20)
    (ge_of_tendsto (hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE b)) ?_)
  have hv : ∀ᶠ c in 𝓝[>] b, (a,c,J) ∈ V :=
    (hi.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually (ho.mem_nhds hp)
  filter_upwards [hv,self_mem_nhdsWithin] with c hc' hbc
  have hbc' : b < c := hbc
  rw [slope_def_field,le_div_iff₀ (sub_pos.mpr hbc')]
  exact le_trans (by ring_nf; exact le_rfl : 1/20 * (c-b) ≤ (c-b)/20)
    (RapidPair.separated H (hout _ hp h hj H).1 (hout _ hc' h hj (H.larger hbc'.le)).1 hbc').le

end Shooting

end FrontSelection
