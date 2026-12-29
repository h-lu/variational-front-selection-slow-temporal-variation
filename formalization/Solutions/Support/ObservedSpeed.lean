module

public import Solutions.Support.SlopeUpgrade

/-! # Convergence of the actual physical velocities of the rightmost levels -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

lemma joint_of_uniform {ι : Type*} {l : Filter ι} {i : ι → ℕ} {y : ι → ℝ}
    {q : ℕ → Scalar} {f : Scalar} {z : ℝ} (hc : Continuous f)
    (h : ∀ K > (0:ℝ), ∀ ε > (0:ℝ), ∀ᶠ i in atTop,
      ∀ x ∈ Icc (-K) K, |q i x-f x| < ε)
    (hi : Tendsto i l atTop) (hy : Tendsto y l (𝓝 z)) :
    Tendsto (fun a => q (i a) (y a)) l (𝓝 (f z)) := by
  have hK := lt_add_one |z|
  have hh : Tendsto (fun a => q (i a) (y a)-f (y a)) l (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hi.eventually (h (|z|+1) (by positivity) ε hε),
      hy.eventually (Icc_mem_nhds (abs_lt.mp hK).1 (abs_lt.mp hK).2)] with a ha ha'
    rw [Real.dist_eq,sub_zero]
    exact ha _ ha'
  simpa using! hh.add (hc.continuousAt.tendsto.comp hy)

lemma Heights.height_box {a b : ℝ} (h : Heights a b) :
    ∃ K > (0:ℝ), ∀ θ ∈ Icc a b, ∃ y ∈ Icc (-K) K, logistic y = θ := by
  have ha : a ∈ Ioo (0:ℝ) 1 := ⟨h.1,h.2.1.trans_lt h.2.2⟩
  have hb : b ∈ Ioo (0:ℝ) 1 := ⟨h.1.trans_le h.2.1,h.2.2⟩
  refine ⟨|height a|+|height b|+1,by positivity,fun θ hθ => ?_⟩
  have hθ' : θ ∈ Ioo (0:ℝ) 1 := ⟨h.1.trans_le hθ.1,hθ.2.trans_lt h.2.2⟩
  refine ⟨height θ,⟨?_,?_⟩,logistic_height hθ'⟩
  · exact le_trans (by linarith only [neg_abs_le (height b),abs_nonneg (height a)])
      (height_anti.antitoneOn hθ' hb hθ.2)
  exact (height_anti.antitoneOn ha hθ' hθ.1).trans
    (by linarith only [le_abs_self (height a),abs_nonneg (height b)])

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

lemma ode : SlopeODE g s c₀ P₀ := h.frozen.slope h.speed

lemma wave : Wave g s c₀ W₀ := h.frozen.profile_wave h.speed

variable {ι : Type*} {l : Filter ι} {i : ι → ℕ} {y : ι → ℝ} {z : ℝ}

lemma slope_at (hi : Tendsto i l atTop) (hy : Tendsto y l (𝓝 z)) :
    Tendsto (fun a => p₀ (i a) (t (i a)) (y a)) l (𝓝 (P₀ z)) :=
  joint_of_uniform (q := fun i => p₀ i (t i)) h.ode.cont
    (fun _ hK _ hε => h.limit hK hε) hi hy

lemma slope_deriv_at (hi : Tendsto i l atTop) (hy : Tendsto y l (𝓝 z)) :
    Tendsto (fun a => deriv (p₀ (i a) (t (i a))) (y a)) l (𝓝 (deriv P₀ z)) := by
  refine joint_of_uniform (q := fun i => deriv (p₀ i (t i)))
    ((h.ode.c1 h.frozen).continuous_deriv le_rfl) ?_ hi hy
  intro K hK ε hε
  filter_upwards [h.c1_limit hK hε] with j hj x hx
  exact (le_add_of_nonneg_left (abs_nonneg _)).trans_lt (hj x hx).2.2

lemma speed_at (hi : Tendsto i l atTop) (hy : Tendsto y l (𝓝 z)) :
    Tendsto (fun a => v₀ (i a) (y a)) l (𝓝 c₀) := by
  have ht := h.obs.2.comp hi
  have hg : Tendsto (fun a => g (t (i a)/T (i a)) (logistic (y a))) l (𝓝 (g s (logistic z))) := by
    apply (h.path.1.continuous (s,logistic z) ⟨Ioo_subset_Icc_self h.slow,logistic_unit _⟩).tendsto.comp
      (f := fun a => (t (i a)/T (i a),logistic (y a)))
    exact tendsto_nhdsWithin_iff.mpr ⟨ht.prodMk_nhds (logistic_continuous.continuousAt.tendsto.comp hy),
      (ht.eventually (Icc_mem_nhds h.slow.1 h.slow.2)).mono fun _ ha => ⟨ha,logistic_unit _⟩⟩
  have hp := h.slope_at hi hy
  have hd := h.slope_deriv_at hi hy
  have he : -deriv P₀ z+skew z*P₀ z+g s (logistic z)/P₀ z = c₀ := by
    rw [(h.ode.2 z).deriv]
    ring
  have ht' := (hd.neg.add ((skew_continuous.continuousAt.tendsto.comp hy).mul hp)).add
    (hg.div hp (h.ode.pos z).ne')
  rw [he] at ht'
  exact ht'


lemma physical (_hK : 0 < K) (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ y ∈ Icc (-K) K,
      LevelSpeed (u (T i)) (logistic y) (t i) (v₀ i y) ∧ |v₀ i y-c₀| < ε := by
  have hu : ∀ᶠ i in atTop, ∀ y ∈ Icc (-K) K, |v₀ i y-c₀| < ε :=
    compact_uniform (u := v₀) (f := fun _ => c₀) isCompact_Icc continuousOn_const
      (fun _ _ => h.speed_at tendsto_fst (tendsto_snd.mono_right nhdsWithin_le_nhds)) hε
  filter_upwards [hu,h.strips,h.rect K] with j hj hw hr y hy
  have h₁ := (hr.2 y hy).1
  refine ⟨⟨?_,hr.1.x_time h₁⟩,hj _ hy⟩
  filter_upwards [Icc_mem_nhds h₁.1.1 h₁.1.2] with τ hτ
  exact (hw.level _ hτ _ (Ioo_subset_Icc_self h₁.2)).1.1

lemma velocity (a b : ℝ) (hab : Heights a b) (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ θ ∈ Icc a b,
      ∃ w : ℝ, LevelSpeed (u (T i)) θ (t i) w ∧ |w-c₀| < ε := by
  obtain ⟨K,hK,hh⟩ := hab.height_box
  filter_upwards [h.physical hK hε] with j hj θ hθ
  obtain ⟨y,hy,rfl⟩ := hh _ hθ
  exact ⟨_,hj _ hy⟩

lemma cross : ∀ᶠ i in atTop, Crosses (u (T i)) (1/2) (t i) := by
  filter_upwards [h.rect 0] with j hj
  simpa using (hj.2 0 (by simp)).2.1.1

end ObservedStrip

end FrontSelection
