module

public import Solutions.Support.PushedTrial
public import Solutions.Support.LinearStart
public import Solutions.Support.ExpandingSeed

/-! # Choosing a compactly supported leading edge throughout a neighborhood of slow times -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {S s r b v c ε δ p N C : ℝ} {g : Medium} {V : Scalar}

structure FrontTest (V : Scalar) : Prop where
  cont : Continuous V
  bound : ∃ z < (1:ℝ), ∀ x, V x ∈ Icc 0 z
  pos : ∃ x ≥ (0:ℝ), 0 < V x
  cutoff : ∀ᶠ x in atTop, V x = 0

def Slower (g : Medium) (s v : ℝ) (V : Scalar) :=
  ∀ x, 0 < V x → ContDiffAt ℝ 2 V x ∧
    0 ≤ deriv (deriv V) x + v*deriv V x + reaction g s (V x)

lemma sine_front (hv : 0 < v) (hN : 0 < N) (hδ : δ ∈ Ioo (0:ℝ) 1) :
    FrontTest (fun x => δ*sineProfile v N x) := by
  refine ⟨continuous_const.mul (sine_cont v hN),
    ⟨δ,hδ.2,fun x => ⟨mul_nonneg hδ.1.le (sine_unit hv.le _ _).1,
      mul_le_of_le_one_right hδ.1.le (sine_unit hv.le _ _).2⟩⟩,
    ⟨N/2,(half_pos hN).le,mul_pos hδ.1 (sine_pos v ⟨half_pos hN,half_lt_self hN⟩)⟩,?_⟩
  filter_upwards [eventually_ge_atTop N] with x hx
  rw [sineProfile,ite_eq_right (fun h => hx.not_gt h.2),mul_zero]

lemma sine_slower (h : LinearRemainder S g C) (hC : 0 < C) (hs : s ∈ Icc 0 S)
    (hp : p^2 ≤ growth g s) (hv : 0 < v) (hδ : δ ∈ Ioc 0 1)
    (he : v^2/4 + Real.pi^2/N^2 + C*δ - p^2 ≤ 0) :
    Slower g s v (fun x => δ*sineProfile v N x) := by
  intro x hx
  have hp' := pos_of_mul_pos_right hx hδ.1.le
  obtain ⟨hc,hd⟩ := sine_jets v (sine_mem hp')
  refine ⟨contDiffAt_const.mul hc,?_⟩
  rw [scale_second hc,deriv_const_mul_field]
  have h₁ := h.lower hC hs (show δ*sineProfile v N x ∈ Icc 0 δ from
    ⟨hx.le,mul_le_of_le_one_right hδ.1.le (sine_unit hv.le _ _).2⟩) hδ.2
  linarith only [h₁,congrArg (δ * ·) hd,mul_nonpos_of_nonpos_of_nonneg he hx.le,
    mul_le_mul_of_nonneg_right hp hx.le]

lemma Admissible.local_profile (hg : Admissible S g) (hs : s ∈ Icc 0 S) (hε : 0 < ε) :
    ∃ v ∈ Ioo (max 0 (leastSpeed g s - ε)) (leastSpeed g s), ∃ V, FrontTest V ∧
      ∀ᶠ t in 𝓝[Icc 0 S] s, Slower g t v V := by
  have h := hg.frozen hs
  rcases h.least_lower.eq_or_lt with he|he
  · obtain ⟨v,hv,hv'⟩ := exists_between (max_lt h.least_pos
      (sub_lt_self _ hε))
    have hv₀ := (max_lt_iff.mp hv).1
    obtain ⟨p,hp,hp'⟩ := exists_between (show v/2 < Real.sqrt (growth g s) by linarith)
    have ha := (Real.lt_sqrt (show 0 ≤ p by linarith)).mp hp'
    obtain ⟨C,hC,hc⟩ := hg.linear_error
    obtain ⟨N,hN,hd⟩ := (sine_parameters
      (show v ∈ Ioo 0 (2*p) from ⟨hv₀,by linarith⟩) C).exists
    obtain ⟨δ,⟨hδ,hδ'⟩,hδ''⟩ := (hd.and (eventually_mem_set.mpr (Ioo_mem_nhdsGT zero_lt_one))).exists
    refine ⟨v,⟨hv,hv'⟩,_,sine_front hv₀ hN hδ'',?_⟩
    filter_upwards [self_mem_nhdsWithin,
      (hg.growth_continuous s hs).tendsto.eventually_const_lt ha] with t ht h'
    exact sine_slower hc hC ht h'.le hv₀ hδ hδ'
  obtain ⟨v,hv,ψ,hψ,_,_,_,hδ⟩ := pushed_estimate_proof S g hg s hs he ε hε
  obtain ⟨δ,h₀,hb,hcut,ht⟩ := hδ.exists
  have hw := h.profile_wave (c := leastSpeed g s) le_rfl
  refine ⟨v,hv,_,⟨(hw.2.diff.continuous.sub (continuous_const.mul hψ.continuous)).max
    continuous_const,hb,⟨0,le_rfl,h₀⟩,hcut⟩,?_⟩
  filter_upwards [ht] with t h x hx
  exact ⟨(h x hx).1,(h x hx).2.le⟩

lemma Admissible.local_slower (hg : Admissible S g) (hs : s ∈ Icc 0 S) (hε : 0 < ε) :
    ∃ v > (0:ℝ), ∃ V, FrontTest V ∧
      ∀ᶠ t in 𝓝[Icc 0 S] s, Slower g t v V ∧ |v-leastSpeed g t| ≤ ε := by
  obtain ⟨v,hv,V,hV,h⟩ := hg.local_profile hs hε
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hv.1
  have ht := ((hg.speed_cont _ hs).tendsto.const_sub v).abs
  have hb : |v-leastSpeed g s| < ε := by
    rw [abs_of_nonpos (sub_nonpos.mpr hv.2.le)]
    linarith
  exact ⟨v,h₁,V,hV,h.and ((ht.eventually (gt_mem_nhds hb)).mono fun _ h' => h'.le)⟩

end FrontSelection
