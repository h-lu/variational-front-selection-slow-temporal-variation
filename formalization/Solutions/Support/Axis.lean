module

public import Solutions.Support.NonlinearRegularity

/-! # Gluing compatible finite-time evolutions along the whole physical axis -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {S R T : ℝ} {g F : Medium} {w z : Field} {v : Scalar}

lemma Mild.shorten (h : Mild S T F v w) (hle : R*T ≤ S*T) : Mild R T F v w := by
  obtain ⟨M,hm⟩ := h.2.1
  exact ⟨h.1,⟨M,fun _ ht => hm _ (Icc_subset_Icc_right hle ht)⟩,
    fun _ ht => h.2.2.1 _ (Icc_subset_Icc_right hle ht),
    fun _ ht => h.2.2.2 _ (Ioc_subset_Ioc_right hle ht)⟩

lemma Mild.same_strip (h : Mild S T F v w) (he : EqOn z w (Icc 0 (S*T))) (hp : 0 ≤ S*T) :
    Mild S T F v z := by
  obtain ⟨M,hm⟩ := h.2.1
  refine ⟨(he (left_mem_Icc.mpr hp)).trans h.1,⟨M,fun t ht => by rw [he ht]; exact hm _ ht⟩,
    fun t ht => by rw [he ht]; exact h.2.2.1 _ ht,?_⟩
  intro t ht x
  obtain ⟨hi,hj,hk,hq⟩ := h.2.2.2 t ht x
  have he' (r) (hr : r ∈ Ioo 0 t) := he (Ioc_subset_Icc_self (open_time ht hr))
  have hh : EqOn (source F T z t x) (source F T w t x) (Ioo 0 t) := by
    intro r hr
    unfold source
    rw [he' r hr]
  refine ⟨hi,fun r hr => ?_,hk.congr_fun hh.symm measurableSet_Ioo,?_⟩
  · rw [he' r hr]
    exact hj r hr
  rwa [he (Ioc_subset_Icc_self ht),setIntegral_congr_fun measurableSet_Ioo hh]

lemma Solves.same_strip (h : Solves S T g v w) (hg : Admissible S g)
    (hT : 0 < T) (hv : Trace v) (he : EqOn z w (Icc 0 (S*T))) : Solves S T g v z := by
  have hz : JointOn 0 (S*T) z := h.joint.congr (fun p hp =>
    congrFun (he (Ioc_subset_Icc_self hp.1)) p.2)
  have hr : InRange S T z := fun t ht => by rw [he ht]; exact h.2.1 _ ht
  exact Parabolic.solves ⟨hg,hT,hv,h.1.same_strip he (mul_pos hg.1 hT).le,hr,hz⟩

lemma GlobalMedium.compatible (hg : GlobalMedium g) (hS : 0 < S) (hR : 0 < R)
    (hT : 0 < T) (hw : Solves S T g v w) (hz : Solves R T g v z) :
    EqOn w z (Icc 0 (min S R*T)) := by
  obtain ⟨L,hL⟩ := (hg _ (lt_min hS hR)).extension
  have h₁ := (hw.1.extended hw.2.1).shorten (mul_le_mul_of_nonneg_right (min_le_left S R) hT.le)
  have h₂ := (hz.1.extended hz.2.1).shorten (mul_le_mul_of_nonneg_right (min_le_right S R) hT.le)
  intro t ht
  rcases ht.1.eq_or_lt with rfl|hh
  · exact hw.1.1.trans hz.1.1.symm
  exact h₁.unique h₂ hL hT EventuallyEq.rfl ⟨hh,ht.2⟩

lemma GlobalMedium.on_axis {v : Traces} {P : Fields → Prop} (hg : GlobalMedium g)
    (hv : ∀ T > (0:ℝ), Trace (v T))
    (h : ∀ u, (∀ S > (0:ℝ), Evolves S g v u) → P u) : OnAxis g v P := by
  have hw (S : ℝ) (hS : 0 < S) (T : ℝ) (hT : 0 < T) :=
    (hg S hS).well_posed hT (hv T hT)
  refine ⟨hw,?_,h⟩
  choose! U hU _ using hw
  refine ⟨fun T t => U (t/T+1) T t,?_⟩
  intro S hS T hT
  refine (hU _ hS _ hT).same_strip (hg _ hS) hT (hv _ hT) ?_
  intro t ht
  have h₁ : 0 < t/T+1 := add_pos_of_nonneg_of_pos (div_nonneg ht.1 hT.le) one_pos
  exact hg.compatible h₁ hS hT (hU _ h₁ _ hT) (hU _ hS _ hT)
    ⟨ht.1,(div_le_iff₀ hT).mp (le_min (le_add_of_nonneg_right one_pos.le)
      ((div_le_iff₀ hT).mpr ht.2))⟩

end FrontSelection
