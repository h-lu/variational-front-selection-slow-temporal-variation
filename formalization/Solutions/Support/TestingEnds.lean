module

public import Solutions.Support.TestingPoint

/-! # Uniform signs of the comparison drift and vanishing at the right boundary -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {S T a b t y l r N m B ρ Y H κ A γ L C ε D s σ δ K : ℝ}
    {g : Medium} {v Q χ φ : Scalar} {u X : Field} {one plus : Bool}
local notation "p₁" => branchSlope u X
local notation "Z₁" => signedGap plus p₁ Q
local notation "W₁" => positivePart plus (reciprocal p₁ Q)
local notation "F₁" => testWeight χ φ one N
local notation "M₁" => weightedMass χ φ one N W₁
local notation "R₁" => ratioDrift g T p₁ Q


lemma ClosedBranch.edge_blank (hb : ClosedBranch S T g v u X a b (-N) N)
    (hN : 0 < N) (hq : ContDiff ℝ 2 Q) (hp : ∀ y, 0 < Q y)
    (he : ∀ t ∈ Icc a b, Z₁ t N < 0) :
    ∃ d > (0:ℝ), ∀ t ∈ Icc a b, ∀ y ∈ Icc (N-d) N, W₁ t y = 0 := by
  have hn : -N < N := neg_lt_self hN
  have hc : ContinuousOn (Function.uncurry Z₁) (Icc a b ×ˢ Icc (-N) N) :=
    continuousOn_const.mul ((hq.continuous.comp continuous_snd).continuousOn.sub hb.cont)
  have ho : ∀ᶠ y in 𝓝[≤] N, ∀ t ∈ Icc a b, Z₁ t y < 0 := by
    apply compact_eventually isCompact_Icc
    intro t ht
    have h₁ := hc (t,N) ⟨ht,right_mem_Icc.mpr hn.le⟩
    have h₂ : Tendsto (fun z : ℝ × ℝ => (z.2,z.1)) (𝓝[≤] N ×ˢ 𝓝[Icc a b] t)
        (𝓝[Icc a b ×ˢ Icc (-N) N] (t,N)) := by
      rw [nhdsWithin_prod_eq]
      exact tendsto_snd.prodMk (tendsto_nhdsWithin_iff.mpr
        ⟨tendsto_fst.mono_right nhdsWithin_le_nhds,tendsto_fst.eventually (Icc_mem_nhdsLE hn)⟩)
    exact (h₁.tendsto.comp h₂).eventually (gt_mem_nhds (he t ht))
  obtain ⟨z,hz,h⟩ := mem_nhdsLE_iff_exists_Ioc_subset.mp (ho.and (Icc_mem_nhdsLE hn))
  have hz' : z < N := hz
  refine ⟨(N-z)/2,half_pos (sub_pos.mpr hz'),fun t ht y hy => ?_⟩
  obtain ⟨h₁,h₂⟩ := h (show y ∈ Ioc z N from ⟨by linarith only [hz',hy.1],hy.2⟩)
  rw [positivePart_eq,max_eq_right]
  exact not_lt.mp (fun he' => (h₁ _ ht).not_ge
    ((signedGap_pos (hb.pos ht h₂) (hp y) plus).mpr he').le)

lemma Admissible.test_ratio (hg : Admissible S g) (hs : s ∈ Ioo 0 S)
    {P n : ℝ} (hP : 0 < P) (hn : 0 < n) (hq : Tendsto Q atTop (𝓝 n)) :
    Tendsto (fun z : ℝ × ℝ => g z.1 (logistic z.2)/(P*Q z.2)-skew z.2)
      (𝓝 s ×ˢ atTop) (𝓝 (growth g s/(P*n)-1)) := by
  let f := 𝓝 s ×ˢ (atTop : Filter ℝ)
  have h₁ : Tendsto Prod.fst f (𝓝 s) := tendsto_fst
  have h₂ : Tendsto (fun z => logistic z.2) f (𝓝 0) := logistic_top.comp tendsto_snd
  have h₃ : Tendsto (fun z => g z.1 (logistic z.2)) f (𝓝 (growth g s)) := by
    have hm := hg.continuous (s,0) ⟨Ioo_subset_Icc_self hs,left_mem_Icc.mpr zero_le_one⟩
    apply hm.tendsto.comp (f := fun z : ℝ × ℝ => (z.1,logistic z.2))
    exact tendsto_nhdsWithin_iff.mpr ⟨h₁.prodMk_nhds h₂,
      (h₁.eventually (Icc_mem_nhds hs.1 hs.2)).mono fun _ h => ⟨h,logistic_unit _⟩⟩
  exact (h₃.div ((hq.comp tendsto_snd).const_mul P) (mul_pos hP hn).ne').sub
    (skew_top.comp tendsto_snd)

lemma Frozen.root_decreases {c d : ℝ} (hf : Frozen g s) (ha : 0 < growth g s)
    (hc : leastSpeed g s ≤ c) (hd : c < d) :
    nuMinus (growth g) s d < nuMinus (growth g) s c := by
  have hp := hf.least_pos.trans_le hc
  apply lt_of_mul_lt_mul_left _ (nuPlus_pos (growth g) s hp).le
  exact (mul_lt_mul_of_pos_right (nuPlus_strict hp.le hd)
    (nuMinus_pos ha (hf.least_lower.trans (hc.trans hd.le)))).trans_eq
      ((nu_product ha.le (hf.least_lower.trans (hc.trans hd.le))).trans
        (nu_product ha.le (hf.least_lower.trans hc)).symm)

end FrontSelection
