module

public import Solutions.Support.WaveCharacterization

/-! # Stability of the phase equation in the reaction and speed -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {g k : Medium} {S s r c d t δ M : ℝ}

lemma phase_force_error (he : ∀ u ∈ unitI, |k r u - g s u| ≤ δ) (ht : t ∈ unitI) :
    |phaseForce k r t - phaseForce g s t| ≤ 2*δ := by
  have hu := unit_flip ht
  unfold phaseForce reaction
  rw [← mul_sub,← mul_sub,abs_mul,abs_mul,
    abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num),
    abs_of_nonneg (mul_nonneg hu.1 (sub_nonneg.mpr hu.2))]
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  exact (mul_le_of_le_one_left (abs_nonneg _) ((mul_le_of_le_one_right hu.1 (sub_le_self _ hu.1)).trans hu.2)).trans (he _ hu)

lemma phase_error (hg : Frozen g s) (hk : Frozen k r)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (he : ∀ u ∈ unitI, |k r u - g s u| ≤ δ)
    (hb : ∀ x ∈ unitI, flux g s c x ≤ M) (ht : t ∈ unitI) :
    |phase k r d t - phase g s c t| ≤ 2*δ + 2*|d-c| * M := by
  have hδ := (abs_nonneg _).trans (he 0 (left_mem_Icc.mpr zero_le_one))
  have hM := (Real.sqrt_nonneg _).trans (hb 0 (left_mem_Icc.mpr zero_le_one))
  let L := 2*δ + 2*|d-c| * M
  have hl : 0 ≤ L := by unfold L; positivity
  have hlt : L*(t-0) ≤ L := mul_le_of_le_one_right hl (by simpa using ht.2)
  have ha (x : ℝ) (hx : x ∈ unitI) :
      |phaseForce k r x - phaseForce g s x - 2*(d-c)*flux g s c x| ≤ L := by
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num),
      abs_of_nonneg (show 0 ≤ flux g s c x from Real.sqrt_nonneg _)]
    exact add_le_add (phase_force_error he hx)
      (mul_le_mul_of_nonneg_left (hb _ hx) (by positivity))
  rw [abs_le]
  constructor
  · have hle := scalar_error (hg.sol hc).cont (hk.sol hd).cont
      ((hg.phase_zero hc).trans_le (hk.phase_zero hd).ge) hl (fun x hx he' => by
        refine ⟨_,_,hg.phase_deriv hc hx,hk.phase_deriv hd hx,?_⟩
        have hb' : flux k r d x ≤ flux g s c x := Real.sqrt_le_sqrt he'.le
        linarith only [(abs_le.mp (ha x (Ioo_subset_Icc_self hx))).1,
          mul_le_mul_of_nonneg_left hb' hd]) ht
    change -L ≤ _
    linarith only [hle,hlt]
  have hle := scalar_error (hk.sol hd).cont (hg.sol hc).cont
    ((hk.phase_zero hd).trans_le (hg.phase_zero hc).ge) hl (fun x hx he' => by
      refine ⟨_,_,hk.phase_deriv hd hx,hg.phase_deriv hc hx,?_⟩
      have hb' : flux g s c x ≤ flux k r d x := Real.sqrt_le_sqrt he'.le
      linarith only [(abs_le.mp (ha x (Ioo_subset_Icc_self hx))).2,
        mul_le_mul_of_nonneg_left hb' hd]) ht
  change _ ≤ L
  linarith only [hle,hlt]

variable {ι : Type*} {l : Filter ι} {G : ι → Medium} {R D U E : ι → ℝ}

lemma tendsto_flux (hg : Frozen g s) (hc : 0 ≤ c) (ht : t ∈ unitI)
    (hk : ∀ᶠ i in l, Frozen (G i) (R i)) (hd : Tendsto D l (𝓝 c)) (h₀ : ∀ᶠ i in l, 0 ≤ D i)
    (hu : Tendsto U l (𝓝[unitI] t)) (he : Tendsto E l (𝓝 0))
    (hb : ∀ᶠ i in l, ∀ u ∈ unitI, |G i (R i) u - g s u| ≤ E i) :
    Tendsto (fun i => flux (G i) (R i) (D i) (U i)) l (𝓝 (flux g s c t)) := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg.flux_cont hc)
  have hM' (x : ℝ) (hx : x ∈ unitI) : flux g s c x ≤ M :=
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM x hx)
  apply Tendsto.sqrt
  have hf := ((hg.sol hc).cont t ht).tendsto.comp hu
  have hlim : Tendsto (fun i => 2*E i + 2*|D i-c| * M) l (𝓝 0) := by
    simpa using (he.const_mul 2).add ((((hd.sub_const c).abs).const_mul 2).mul_const M)
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    (show Tendsto (fun i => 2*E i + 2*|D i-c| * M + dist (phase g s c (U i)) (phase g s c t))
      l (𝓝 0) from by simpa using! hlim.add (tendsto_iff_dist_tendsto_zero.mp hf))
  · filter_upwards [hk,h₀,hb,hu.eventually self_mem_nhdsWithin] with i hi hi₀ he' hu'
    apply (dist_triangle _ (phase g s c (U i)) _).trans
    have hb' := phase_error hg hi hc hi₀ he' hM' hu'
    rw [← Real.dist_eq] at hb'
    exact add_le_add hb' (le_refl _)

lemma Admissible.g_error (hg : Admissible S g) (hs : s ∈ Icc 0 S)
    (hr : Tendsto R l (𝓝[Icc 0 S] s)) :
    ∃ E : ι → ℝ, Tendsto E l (𝓝 0) ∧ ∀ᶠ i in l, ∀ u ∈ unitI, |g (R i) u - g s u| ≤ E i := by
  obtain ⟨ζ,hζ,C,_,h⟩ := hg.2.2
  refine ⟨fun i => C*|R i - s|^ζ,?_,?_⟩
  · simpa [Real.zero_rpow hζ.1.ne'] using
      (((hr.mono_right nhdsWithin_le_nhds).sub_const s).abs.rpow_const
        (Or.inr hζ.1.le)).const_mul C
  filter_upwards [hr.eventually self_mem_nhdsWithin] with i hi
  intro u hu
  simpa [jet] using h _ hi _ hs 0 (by decide) u hu

end FrontSelection
