module

public import Solutions.Support.ObservedSpeed

/-! # Inverse displacements from the rightmost half-height -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

def displacement (u : Field) (t y : ℝ) := rightInverse u t y - level u (1/2) t

@[simp] lemma displacement_zero (u : Field) (t : ℝ) : displacement u t 0 = 0 := by
  simp [displacement,rightInverse]

lemma centered_iterate (j : ℕ) (u : Field) (t z : ℝ) :
    iteratedDeriv j (centered u t) z = iteratedDeriv j (u t) (level u (1/2) t+z) :=
  congrFun (iteratedDeriv_comp_const_add j (u t) (level u (1/2) t)) z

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

lemma inverse_limit (y : ℝ) :
    Tendsto (fun i => displacement (u (T i)) (t i) y) atTop (𝓝 (spatial P₀ y)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let K := |y|+1
  have hK : 0 < K := by unfold K; positivity
  have hz : (0:ℝ) ∈ Icc (-K) K := ⟨neg_nonpos.mpr hK.le,hK.le⟩
  have hy : y ∈ Icc (-K) K := abs_le.mp (lt_add_one |y|).le
  have hc : Continuous (fun z => (P₀ z)⁻¹) := h.ode.cont.inv₀ (fun z => (h.ode.pos z).ne')
  have hu := compact_uniform (u := fun i z => (p₀ i (t i) z)⁻¹) isCompact_Icc
    (hc.continuousOn (s := Icc (-K) K))
    (fun z _ => (h.slope_at tendsto_fst
      (tendsto_snd.mono_right nhdsWithin_le_nhds)).inv₀ (h.ode.pos z).ne') (div_pos hε hK)
  filter_upwards [h.rect K,hu] with i hi hj
  let f := fun z => displacement (u (T i)) (t i) z - spatial P₀ z
  have hf (z) (hz : z ∈ Icc (-K) K) : HasDerivAt f
      ((p₀ i (t i) z)⁻¹-(P₀ z)⁻¹) z :=
    ((hi.1.derivative (hi.2 z hz).1).sub_const _).fun_sub (spatial_deriv h.ode.cont h.ode.pos z)
  have h₁ := scalar_lip (f := f) (D := ε/K) (fun z hz =>
    ⟨(hf _ hz).differentiableAt,by rw [(hf _ hz).deriv]; exact (hj z hz).le⟩) hz hy
  have h₂ := mul_lt_mul_of_pos_left (lt_add_one |y|) (div_pos hε hK)
  change ε/K*|y| < ε/K*K at h₂
  rw [div_mul_cancel₀ _ hK.ne'] at h₂
  simpa [Real.dist_eq,f] using h₁.trans_lt (by simpa using h₂)

lemma inverse_value (y : ℝ) : W₀ (spatial P₀ y) = logistic y := by
  obtain ⟨w,hw,he⟩ := h.ode.reconstruct h.path.1 (Ioo_subset_Icc_self h.slow)
  rw [h.wave.unique h.frozen hw,he]

lemma inverse_slope (y : ℝ) : deriv W₀ (spatial P₀ y) = -jac y*P₀ y := by
  have h₁ := ((h.wave.2.diff _).hasDerivAt.comp y (spatial_deriv h.ode.cont h.ode.pos y))
  rw [show W₀ ∘ spatial P₀ = logistic from funext h.inverse_value] at h₁
  have h₂ := h₁.unique (logistic_deriv y)
  rw [← div_eq_mul_inv] at h₂
  exact (div_eq_iff (h.ode.pos y).ne').mp h₂


lemma derivative_limit (y : ℝ) :
    Tendsto (fun i => dx (u (T i)) (t i) (x₀ i (t i) y))
      atTop (𝓝 (deriv W₀ (spatial P₀ y))) := by
  rw [h.inverse_slope]
  refine ((h.slope_at tendsto_id (tendsto_const_nhds (x := y))).const_mul (-jac y)).congr' ?_
  filter_upwards with i
  simp only [id,rightSlope,branchSlope,slopeAt]
  have hj := jac_pos y
  field_simp

lemma second_limit (y : ℝ) :
    Tendsto (fun i => dxx (u (T i)) (t i) (x₀ i (t i) y))
      atTop (𝓝 (deriv (deriv W₀) (spatial P₀ y))) := by
  rw [(h.wave.2.ode _).deriv,h.inverse_value]
  have hr : Tendsto (fun i => reaction g (t i/T i) (logistic y)) atTop
      (𝓝 (reaction g s (logistic y))) := by
    apply (h.path.1.react_cont (s,logistic y)
      ⟨Ioo_subset_Icc_self h.slow,logistic_unit _⟩).tendsto.comp
      (f := fun i => (t i/T i,logistic y))
    exact tendsto_nhdsWithin_iff.mpr ⟨h.obs.2.prodMk_nhds tendsto_const_nhds,
      (h.obs.2.eventually (Icc_mem_nhds h.slow.1 h.slow.2)).mono fun _ ha => ⟨ha,logistic_unit _⟩⟩
  have hv := h.speed_at tendsto_id (tendsto_const_nhds (x := y))
  refine ((hv.neg.mul (h.derivative_limit y)).sub hr).congr' ?_
  filter_upwards [h.rect |y|] with i hi
  have hu := (hi.2 y (abs_le.mp le_rfl)).1
  have hx := (hi.1.neg hu).ne
  change -heightSpeed g (T i) (branchSlope _ _) (t i) y * _ - _ = _
  rw [id_eq,hi.1.speed_eq hu]
  field_simp
  ring

lemma at_displacement {j : ℕ} (hj : j ≤ 2) (y : ℝ) :
    Tendsto (fun i => iteratedDeriv j (centered (u (T i)) (t i))
      (displacement (u (T i)) (t i) y)) atTop
        (𝓝 (iteratedDeriv j W₀ (spatial P₀ y))) := by
  simp only [centered_iterate,displacement,add_sub_cancel]
  interval_cases j
  · rw [iteratedDeriv_zero,h.inverse_value]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h.rect |y|] with i hi
    exact (hi.1.value (hi.2 y (abs_le.mp le_rfl)).1).symm
  · simpa only [iteratedDeriv_one] using! h.derivative_limit y
  simpa only [show (2:ℕ) = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_zero] using! h.second_limit y

end ObservedStrip

end FrontSelection
