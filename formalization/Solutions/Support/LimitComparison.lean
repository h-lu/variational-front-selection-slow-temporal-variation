module

public import Solutions.Support.ProbeMaximum

/-! # Half-line comparison by smoothing on compact subrectangles -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

lemma compact_on {α ι : Type*} [TopologicalSpace α] {l : Filter ι} {S : Set α}
    {p : ι → α → Prop} (hS : IsCompact S)
    (h : ∀ y ∈ S, ∀ᶠ z in l ×ˢ 𝓝[S] y, p z.1 z.2) :
    ∀ᶠ i in l, ∀ x ∈ S, p i x := by
  refine hS.induction_on (p := fun A => ∀ᶠ i in l, ∀ x ∈ A, p i x) ?_ ?_ ?_ ?_
  · simp
  · exact fun _ _ hab hb => hb.mono fun _ hi x hx => hi x (hab hx)
  · intro a b ha hb
    filter_upwards [ha,hb] with i hi hi' x hx
    exact hx.elim (hi _) (hi' _)
  intro y hy
  obtain ⟨s,hs,t,ht,hst⟩ := mem_prod_iff.mp (h y hy)
  exact ⟨t,ht,mem_of_superset hs fun i hi x hx => hst (show (i,x) ∈ s ×ˢ t from ⟨hi,hx⟩)⟩

variable {a b L M N A t x h c : ℝ} {B Q v : Scalar} {u w f : Field}

lemma StripData.approx {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {r d y : ι → ℝ} (hu : StripData a b M u) (ht : t ∈ Ioc a b)
    (hd : Tendsto d l (𝓝[>] 0)) (hr : Tendsto r l (𝓝 t)) (hy : Tendsto y l (𝓝 x))
    (he : ∀ᶠ i in l, r i ∈ Ioc a b) :
    Tendsto (fun i => smoothHeat (d i) u (r i) (y i)) l (𝓝 (u t x)) := by
  obtain ⟨hd₀,hd₁⟩ := tendsto_nhdsWithin_iff.mp hd
  let F := fun i z => kernel 1 z * u (r i) (y i-Real.sqrt (d i)*z)
  let G := fun z => kernel 1 z * u t x
  have h₁ : Tendsto (fun i => ∫ z, F i z) l (𝓝 (∫ z, G z)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z => kernel 1 z*M)
      ?_ ?_ ((kernel_int one_pos).mul_const M) (Eventually.of_forall fun z => ?_)
    · filter_upwards [he] with i hi
      exact ((kernel_cont _).mul ((hu.cont.slice hi).comp
        (continuous_const.sub (continuous_const.mul continuous_id)))).aestronglyMeasurable
    · filter_upwards [he] with i hi
      exact Eventually.of_forall fun z => by
        dsimp only [F]
        rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (kernel_nonneg _ _)]
        exact mul_le_mul_of_nonneg_left (hu.bound _ hi _) (kernel_nonneg _ _)
    have hy' : Tendsto (fun i => y i-Real.sqrt (d i)*z) l (𝓝 x) := by
      simpa using hy.sub (hd₀.sqrt.mul_const z)
    exact tendsto_const_nhds.mul (hu.cont.tendsto ht hr hy' he)
  unfold G at h₁
  rw [integral_mul_const,kernel_mass one_pos,one_mul] at h₁
  refine h₁.congr' (hd₁.mono fun i hi => ?_)
  dsimp only [smoothHeat]
  rw [heat_reflect]
  exact (kernel_change hi (fun z => u (r i) (y i-z))).symm

lemma StripData.compact_smooth (hu : StripData a b M u)
    {S : Set (ℝ × ℝ)} (hs : IsCompact S) (h : S ⊆ Ioc a b ×ˢ univ)
    (c : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ l in 𝓝[>] (0:ℝ), ∀ p ∈ S, |c*smoothHeat l u p.1 p.2 - c*u p.1 p.2| < ε := by
  apply compact_on hs
  intro p hp
  let l := 𝓝[>] (0:ℝ) ×ˢ 𝓝[S] p
  have hi : Tendsto Prod.snd l (𝓝 p) := tendsto_snd.mono_right nhdsWithin_le_nhds
  have hm : ∀ᶠ q in l, q.2.1 ∈ Ioc a b :=
    (tendsto_snd.eventually eventually_mem_nhdsWithin).mono fun _ hq => (h hq).1
  have hh := (hu.approx (h hp).1 (tendsto_fst (f := 𝓝[>] (0:ℝ)) (g := 𝓝[S] p))
    hi.fst_nhds hi.snd_nhds hm).const_mul c
  have hh' := (hu.cont.tendsto (h hp).1 hi.fst_nhds hi.snd_nhds hm).const_mul c
  exact ((hh.sub hh').abs.eventually (gt_mem_nhds (by simpa using he :
    |c*u p.1 p.2 - c*u p.1 p.2| < ε)))

def heatGap (c : ℝ) (u f : Field) : Field := fun t x => c*u t x - f t x

lemma JointOn.boundary (hz : JointOn a b u)
    (hd : ∀ r ∈ Ioc a b, u r 0 ≤ 0) {τ ε : ℝ} (ha : a < τ) (he : 0 < ε) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ r ∈ Icc τ b, u r d < ε := by
  apply compact_on isCompact_Icc
  intro t ht
  let l := 𝓝[>] (0:ℝ) ×ˢ 𝓝[Icc τ b] t
  have hi : Tendsto Prod.snd l (𝓝 t) := tendsto_snd.mono_right nhdsWithin_le_nhds
  have hj : Tendsto Prod.fst l (𝓝 (0:ℝ)) :=
    tendsto_fst.mono_right nhdsWithin_le_nhds
  have hm : ∀ᶠ q in l, q.2 ∈ Ioc a b :=
    (tendsto_snd.eventually eventually_mem_nhdsWithin).mono fun _ hq => ⟨ha.trans_le hq.1,hq.2⟩
  have ht' : t ∈ Ioc a b := ⟨ha.trans_le ht.1,ht.2⟩
  exact (hz.tendsto ht' hi hj hm).eventually (gt_mem_nhds ((hd _ ht').trans_lt he))

/-- The order at the open initial edge is expressed by a uniform one-sided error. -/
def InitialOrder (a : ℝ) (u : Field) :=
  ∀ ε > (0:ℝ), ∀ᶠ r in 𝓝[>] a, ∀ y ≥ 0, u r y < ε

lemma limit_comparison (hb : DriftBounds a b L B Q) (hu : StripData a b M u)
    (hf : JointOn a b f) (hl : ∀ r ∈ Ioc a b, ∀ y ≥ 0, -N ≤ f r y)
    (hd : ∀ r ∈ Ioc a b, heatGap c u f r 0 ≤ 0)
    (hi : InitialOrder a (heatGap c u f)) (hA : 0 ≤ A)
    (hs : ∀ d > (0:ℝ), ∀ ε > (0:ℝ), ∀ᶠ h in 𝓝[>] (0:ℝ),
      ProbeSubsolution a b B Q d A ε (heatGap c (smoothHeat h u) f))
    (ht : t ∈ Ioc a b) (hx : 0 < x) : c*u t x ≤ f t x := by
  by_contra! hn
  let C := A+L+4
  have hM := hu.nonneg hb.lt
  have hC : 0 ≤ C := by have := hb.nonneg; unfold C; positivity
  let z := heatGap c u f
  have hz : JointOn a b z := (continuousOn_const.mul hu.cont).sub hf
  have hp : 0 < z t x := sub_pos.mpr hn
  obtain ⟨ε,he,he'⟩ := exists_between (div_pos hp (probeBarrier_pos a C t x))
  rw [lt_div_iff₀ (probeBarrier_pos _ _ _ _)] at he'
  have he₂ := half_pos he
  obtain ⟨τ,ht₀,hτ⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT ht.1)).and (hi _ he₂)).exists
  obtain ⟨d,hd₀,hd'⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hx)).and (hz.boundary hd ht₀.1 he₂)).exists
  obtain ⟨R,hRR⟩ := exists_gt (max x (Real.sqrt ((|c| * M+N)/ε)))
  obtain ⟨hR,hR'⟩ := max_lt_iff.mp hRR
  have hR₀ : |c| * M+N < ε*(R^2+1) := by
    rw [← div_lt_iff₀' he]
    exact ((Real.sqrt_lt' (hx.trans hR)).mp hR').trans (lt_add_one _)
  have hsub : Icc τ b ×ˢ Icc d R ⊆ Ioc a b ×ˢ (univ : Set ℝ) :=
    fun _ h => ⟨⟨ht₀.1.trans_le h.1.1,h.1.2⟩,mem_univ _⟩
  have hsm := hu.compact_smooth (isCompact_Icc.prod isCompact_Icc) hsub c he₂
  have ht' : t ∈ Icc τ b := ⟨ht₀.2.le,ht.2⟩
  have hx' : x ∈ Icc d R := ⟨hd₀.2.le,hR.le⟩
  have hab := ht'.1.trans ht'.2
  have hdx := hx'.1.trans hx'.2
  have hlim : Tendsto (fun h => c*smoothHeat h u t x - f t x) (𝓝[>] (0:ℝ)) (𝓝 (z t x)) :=
    ((hu.approx ht tendsto_id tendsto_const_nhds tendsto_const_nhds
      (Eventually.of_forall fun _ => ht)).const_mul c).sub_const _
  apply he'.not_ge
  refine le_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin,hsm,hs d hd₀.1 ε he] with h hh hj hk
  have h₁ := hu.smooth (show 0 < h from hh)
  have h₂ : JointOn a b (heatGap c (smoothHeat h u) f) :=
    (continuousOn_const.mul h₁.cont).sub hf
  have heq (r y : ℝ) (hr : r ∈ Icc τ b) (hy : y ∈ Icc d R)
      (h₃ : z r y < ε/2) : heatGap c (smoothHeat h u) f r y < ε := by
    have h₄ : c*smoothHeat h u r y - c*u r y < ε/2 :=
      (le_abs_self _).trans_lt (hj (r,y) ⟨hr,hy⟩)
    unfold z heatGap at *
    linarith only [h₄,h₃]
  refine (hk.rectangle hb hA he ht₀.1 hd₀.1.le (ContinuousOn.mono h₂ hsub)
    (fun y hy => heq _ _ (left_mem_Icc.mpr hab) hy (hτ _ (hd₀.1.le.trans hy.1)))
    (fun r hr => heq _ _ hr (left_mem_Icc.mpr hdx) (hd' r hr)) ?_ ht' hx').le
  intro r hr
  have hr' : r ∈ Ioc a b := ⟨ht₀.1.trans_le hr.1,hr.2⟩
  have h₃ := mul_le_mul_of_nonneg_left (h₁.bound _ hr' R) (abs_nonneg c)
  rw [← abs_mul] at h₃
  unfold heatGap
  linarith only [hl r hr' R (hx.trans hR).le,(le_abs_self _).trans h₃,hR₀]

end FrontSelection
