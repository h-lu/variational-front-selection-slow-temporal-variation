module

public import Solutions.Support.ObservedPosition

/-! # The normalized profile in physical space through order two -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

lemma Admissible.profile_lip {S : ℝ} {g : Medium} (hg : Admissible S g) :
    ∃ L > (0:ℝ), ∀ {T t : ℝ} {w : Field} {v : Scalar}, Parabolic S T g v w →
      t ∈ Icc 3 (S*T) → ∀ j : ℕ, j ≤ 2 → ∀ z x : ℝ,
      |iteratedDeriv j (centered w t) z-iteratedDeriv j (centered w t) x| ≤ L*|z-x| := by
  obtain ⟨M,hM,h₁⟩ := hg.third_bound
  obtain ⟨A,_,h₂⟩ := field_bound hg.react_cont
  obtain ⟨B,_,h₃⟩ := field_bound hg.reactD_cont
  let C := spaceBound (1/2) 1 A
  let L := |C| + M
  have hm : M ≤ L := le_add_of_nonneg_left (abs_nonneg C)
  refine ⟨L,by unfold L; positivity,?_⟩
  intro T t w v p ht j hj z x
  have ht' : t ∈ Ioc 0 (S*T) := ⟨by linarith [ht.1],ht.2⟩
  have hd (y : ℝ) : DifferentiableAt ℝ (iteratedDeriv j (w t)) y ∧
      |deriv (iteratedDeriv j (w t)) y| ≤ L := by
    interval_cases j
    · rw [iteratedDeriv_zero]
      exact ⟨p.path.diff ht' y,((p.space_bounds h₂ h₃).1 t ⟨by linarith [ht.1],ht.2⟩ y).trans
        ((le_abs_self C).trans (le_add_of_nonneg_right hM.le))⟩
    · rw [iteratedDeriv_one]
      exact ⟨p.first.diff ht' y,(h₁ p ht y).1.trans hm⟩
    rw [show 2 = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one]
    exact ⟨p.second.diff ht' y,(h₁ p ht y).2.trans hm⟩
  let a := level w (1/2) t
  have h := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun y _ => (hd y).1) (fun y _ => (Real.norm_eq_abs _).trans_le (hd y).2)
    (mem_univ (a+x)) (mem_univ (a+z))
  simpa only [centered_iterate,Real.norm_eq_abs,add_sub_add_left_eq_sub] using h

variable {S s γ D m C K ε d c Y ρ : ℝ} {g : Medium} {v : Traces} {u : Fields}
    {T t : ℕ → ℝ} {Q : Scalar} {one plus : Bool}
local notation "X" => upperPath g v
local notation "c₀" => deriv X s
local notation "P₀" => frozenSlope g s c₀
local notation "p₀" => fun i => rightSlope (u (T i))
local notation "W₀" => profile g s c₀
local notation "x₀" => fun i => rightInverse (u (T i))
local notation "v₀" => fun i => heightSpeed g (T i) (p₀ i) (t i)

namespace ObservedStrip
variable (h : ObservedStrip S g v u T t s γ D m C)
include h

lemma regular_time : ∀ᶠ i in atTop, Parabolic S (T i) g (v (T i)) (u (T i)) ∧
    t i ∈ Icc 3 (S*T i) := by
  filter_upwards [h.obs.1.eventually (eventually_gt_atTop 0),h.time,
    h.late.eventually (eventually_ge_atTop 3)] with j hj ht h₁
  exact ⟨h.path.pde hj,h₁,ht.2.le⟩

lemma regular : ∀ᶠ i in atTop, ContDiff ℝ 2 (centered (u (T i)) (t i)) := by
  filter_upwards [h.regular_time] with i hi
  have ht : t i ∈ Ioc 0 (S*T i) := ⟨by linarith [hi.2.1],hi.2.2⟩
  exact ((hi.1.classical.2 _ ht).1).comp (contDiff_const.add contDiff_id)

lemma profile_at {ι : Type*} {l : Filter ι} {i : ι → ℕ} {x : ι → ℝ}
    {z : ℝ} {j : ℕ} (hj : j ≤ 2) (hi : Tendsto i l atTop) (hx : Tendsto x l (𝓝 z)) :
    Tendsto (fun a => iteratedDeriv j (centered (u (T (i a))) (t (i a))) (x a))
      l (𝓝 (iteratedDeriv j W₀ z)) := by
  obtain ⟨y,rfl⟩ := spatial_surj h.ode.cont h.ode.1 z
  obtain ⟨L,_,hL⟩ := h.path.1.profile_lip
  let f := fun a => iteratedDeriv j (centered (u (T (i a))) (t (i a)))
  let r := fun a => displacement (u (T (i a))) (t (i a)) y
  have hr : Tendsto r l (𝓝 (spatial P₀ y)) := (h.inverse_limit y).comp hi
  have ht : Tendsto (fun a => f a (r a)) l (𝓝 (iteratedDeriv j W₀ (spatial P₀ y))) :=
    (h.at_displacement hj y).comp hi
  have hd : Tendsto (fun a => f a (x a)-f a (r a)) l (𝓝 0) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [Real.dist_eq,sub_zero]
    have hh := (hx.sub hr).abs.const_mul L
    rw [sub_self,abs_zero,mul_zero] at hh
    apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ hh
    filter_upwards [hi.eventually h.regular_time] with a ha using hL ha.1 ha.2 j hj _ _
  simpa using! hd.add ht

lemma profile_limit {j : ℕ} (hj : j ≤ 2) (K : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ z ∈ Icc (-K) K, |iteratedDeriv j (centered (u (T i)) (t i)) z -
      iteratedDeriv j W₀ z| < ε := by
  refine compact_uniform (u := fun i => iteratedDeriv j (centered (u (T i)) (t i))) isCompact_Icc
    (h.wave.2.1.continuous_iteratedDeriv j (by exact_mod_cast hj)).continuousOn ?_ hε
  exact fun _ _ => h.profile_at hj tendsto_fst (tendsto_snd.mono_right nhdsWithin_le_nhds)

end ObservedStrip


lemma CommonPath.instant (hc : CommonPath S g v u) (hs : s ∈ Ioo 0 S)
    (hd : DifferentiableAt ℝ X s) : Instant u s c₀ W₀ := by
  intro T t ho
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro a b hab ε hε
    exact hc.of_observed hs hd ho (P := fun R τ => ∀ θ ∈ Icc a b,
      ∃ w : ℝ, LevelSpeed (u R) θ τ w ∧ |w-c₀| < ε) (fun h => h.velocity a b hab hε)
  · exact hc.of_observed hs hd ho (P := fun R τ => Crosses (u R) (1/2) τ) (fun h => h.cross)
  · exact (hc.1.frozen (Ioo_subset_Icc_self hs) |>.profile_wave (hc.speed_lower hs hd)).2.1
  · exact hc.of_observed hs hd ho (P := fun R τ => ContDiff ℝ 2 (centered (u R) τ))
      (fun h => h.regular)
  intro j hj R _ ε hε
  exact hc.of_observed hs hd ho (P := fun B τ => ∀ z ∈ Icc (-R) R,
    |iteratedDeriv j (centered (u B) τ) z-iteratedDeriv j W₀ z| < ε)
    (fun h => h.profile_limit hj R hε)

lemma CommonPath.selects (hc : CommonPath S g v u) : SelectsWave g u X (Ioo 0 S) := by
  intro s hs hd c
  have hf := hc.1.frozen (Ioo_subset_Icc_self hs)
  have hv := hc.speed_lower hs hd
  have hw := hf.profile_wave hv
  exact ⟨hv,hw,⟨_,hw,fun _ h => h.unique hf hw⟩,hc.instant hs hd⟩

end FrontSelection
