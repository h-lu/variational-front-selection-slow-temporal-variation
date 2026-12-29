module

public import Solutions.Support.TravelProfile

/-! # Propagation from a bounded seed over one slow-time interval -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {S T v r b x x₀ t a D R m : ℝ} {g : Medium} {V w : Scalar} {u : Field}

namespace FrontTest

variable (h : FrontTest V)
include h

lemma lower (hT : 0 < T) (ha : r*T ≤ a)
    (he : ∀ s ∈ Icc r b, Slower g s v V) (x₀ : ℝ) :
    LowerSolution g T a (b*T) (travel (fun _ => 1) V (originAt v x₀ a)) := by
  obtain ⟨z,hz,hb⟩ := h.bound
  refine ⟨travel_joint continuousOn_const h.cont (origin_cont _ _ _),fun t _ x => ?_,?_⟩
  · rw [travel,one_mul]
    exact (hb _).2.trans hz.le
  intro t ht x hx
  rw [travel,one_mul] at hx
  have hm := physical_closed hT (Icc_subset_Icc_left ha (Ioo_subset_Icc_self ht))
  obtain ⟨hc,hd⟩ := he _ hm _ hx
  refine ⟨travel_smooth _ _ hc,_,travel_time (hasDerivAt_const t (1:ℝ))
    (origin_deriv v x₀ a t) hc,?_⟩
  rw [travel_second _ _ hc,travel,one_mul,one_mul,one_mul]
  linarith only [hd]

lemma ready (hg : Admissible S g) (hR : 0 < R) (hm : 0 < m) :
    ∃ D > (0:ℝ), ∀ T w u, Parabolic S T g w u → ∀ t ∈ Icc 0 (S*T), ∀ x₀,
      Seed u t x₀ R m → ∀ a ∈ Icc (t+D) (S*T),
        (∀ y ≥ x₀, V (y-x₀) ≤ u a y) ∧ (∀ y, V y ≤ u a x₀) := by
  obtain ⟨z,hz,hb⟩ := h.bound
  obtain ⟨N,hcut⟩ := h.cutoff.exists_forall_of_atTop
  obtain ⟨c,hc,L,hL,hf⟩ := hg.seed_speed hR hm
    (show (1+z)/2 ∈ Ioo (0:ℝ) 1 by
      have h₀ := (hb 0).1.trans (hb 0).2
      constructor <;> linarith)
  refine ⟨L+|N|/c,by positivity,fun T w u p t ht x₀ hi a ha => ?_⟩
  have h₁ := ha.1
  have h₂ : |N|/c ≤ a-t := by linarith
  rw [div_le_iff₀' hc] at h₂
  have h₃ := hf T w u p t ht x₀ hi a
    ⟨by linarith [show 0 ≤ |N|/c by positivity],ha.2⟩
  have h₄ : z ≤ (1+z)/2 := by linarith
  constructor
  · intro y hy
    rcases le_total N (y-x₀) with he|he
    · rw [hcut _ he]
      exact (p.range _ ⟨by linarith [ht.1,show 0 ≤ |N|/c by positivity],ha.2⟩ y).1
    exact (hb _).2.trans (h₄.trans (h₃ y (by
      rw [abs_of_nonneg (sub_nonneg.mpr hy)]
      exact he.trans ((le_abs_self _).trans h₂))))
  intro y
  exact (hb _).2.trans (h₄.trans (h₃ x₀ (by simpa using (abs_nonneg _).trans h₂)))

lemma propagate (hg : Admissible S g) (hr : 0 ≤ r) (hb : b ≤ S)
    (hv : 0 < v) (he : ∀ s ∈ Icc r b, Slower g s v V) (hR : 0 < R) (hm : 0 < m) :
    ∃ D > (0:ℝ), ∃ N > (0:ℝ), ∃ m' > (0:ℝ), ∀ T w u, Parabolic S T g w u →
      r*T+D ≤ b*T → ∀ x₀, Seed u (r*T) x₀ R m →
        Seed u (b*T) (x₀+v*(b*T-(r*T+D))) N m' := by
  obtain ⟨D,hD,hready⟩ := h.ready hg hR hm
  obtain ⟨y,hy,hy'⟩ := h.pos
  have hN := add_pos_of_nonneg_of_pos hy one_pos
  have hm' : 0 < ∫ z in (0:ℝ)..y+1, V z :=
    intervalIntegral.integral_pos hN h.cont.continuousOn
      (fun z _ => (h.bound.choose_spec.2 z).1) ⟨y,⟨hy,(lt_add_one _).le⟩,hy'⟩
  refine ⟨D,hD,_,hN,_,hm',fun T w u p ht x₀ hi => ?_⟩
  let a := r*T+D
  have h₁ : 0 ≤ r*T := mul_nonneg hr p.scale.le
  have h₂ : r*T ≤ a := le_add_of_nonneg_right hD.le
  have h₃ := mul_le_mul_of_nonneg_right hb p.scale.le
  have h₄ := hready T w u p (r*T) ⟨h₁,h₂.trans (ht.trans h₃)⟩ x₀ hi
  have hl := h.lower p.scale h₂ he x₀
  have hinit : ∀ z ≥ x₀, travel (fun _ => 1) V (originAt v x₀ a) a z ≤ u a z := by
    intro z hz
    simpa [travel,originAt] using (h₄ a ⟨le_rfl,ht.trans h₃⟩).1 z hz
  have hbdy (t : ℝ) (ht : t ∈ Icc a (b*T)) :
      travel (fun _ => 1) V (originAt v x₀ a) t x₀ ≤ u t x₀ := by
    rw [travel,one_mul]
    exact (h₄ t ⟨ht.1,ht.2.trans h₃⟩).2 _
  apply (p.trace ⟨h₁.trans (h₂.trans ht),h₃⟩).seed_from_profile h.cont hN
  intro z hz
  have hx := (le_add_of_nonneg_right (mul_nonneg hv.le (sub_nonneg.mpr ht))).trans hz.1
  simpa only [travel,one_mul,originAt,a] using
    hl.compare_right p (add_pos_of_nonneg_of_pos h₁ hD) h₃ hinit hbdy
      (right_mem_Icc.mpr ht) hx

end FrontTest

end FrontSelection
