module

public import Solutions.Support.SlowFreeze
public import Solutions.Support.Autonomous
public import Solutions.Support.SlopeEnds

/-! # The late normalized slope estimate at every occurrence of a height -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {S s R ε : ℝ} {g : Medium} {P : Scalar}

lemma height_perturb (hp : Continuous P) (R : ℝ) (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ y ∈ Icc (-R) R, ∀ z d : ℝ, |z-logistic y| < δ → |d| < δ →
      z ∈ Ioo (0:ℝ) 1 ∧ height z ∈ Icc (-(R+1)) (R+1) ∧
        jac (height z)*(P (height z) + ε/2) + d < jac y*(P y + ε) := by
  let f := fun (e : ℝ × ℝ) y => logistic y + e.1
  have he : ∀ᶠ e in 𝓝 ((0,0) : ℝ × ℝ), ∀ y ∈ Icc (-R) R, f e y ∈ Ioo (0:ℝ) 1 ∧
      height (f e y) ∈ Icc (-(R+1)) (R+1) ∧
      jac (height (f e y))*(P (height (f e y)) + ε/2) + e.2 < jac y*(P y + ε) := by
    apply compact_eventually isCompact_Icc
    intro y hy
    let l := 𝓝 ((0,0) : ℝ × ℝ) ×ˢ 𝓝[Icc (-R) R] y
    have hy' : Tendsto (fun z : (ℝ × ℝ) × ℝ => z.2) l (𝓝 y) :=
      tendsto_snd.mono_right nhdsWithin_le_nhds
    have h₁ : Tendsto (fun z : (ℝ × ℝ) × ℝ => z.1.1) l (𝓝 0) :=
      continuous_fst.continuousAt.tendsto.comp tendsto_fst
    have h₂ : Tendsto (fun z : (ℝ × ℝ) × ℝ => z.1.2) l (𝓝 0) :=
      continuous_snd.continuousAt.tendsto.comp tendsto_fst
    have ht : Tendsto (fun z => f z.1 z.2) l (𝓝 (logistic y)) := by
      simpa using! (logistic_continuous.continuousAt.tendsto.comp hy').add h₁
    have hh : Tendsto (fun z => height (f z.1 z.2)) l (𝓝 y) := by
      simpa using! (height_deriv (logistic_mem y)).continuousAt.tendsto.comp ht
    have hl := ((jac_continuous.continuousAt.tendsto.comp hh).mul
      ((hp.continuousAt.tendsto.comp hh).add_const (ε/2))).add h₂
    have hr := (jac_continuous.continuousAt.tendsto.comp hy').mul
      ((hp.continuousAt.tendsto.comp hy').add_const ε)
    exact (ht.eventually (Ioo_mem_nhds (logistic_pos y) (logistic_lt y))).and
      ((hh.eventually (Icc_mem_nhds (show -(R+1) < y by linarith [hy.1])
        (show y < R+1 by linarith [hy.2]))).and (hl.eventually_lt hr (by
          rw [add_zero]; exact mul_lt_mul_of_pos_left
            (add_lt_add_right (half_lt_self hε) _) (jac_pos y))))
  obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨δ,hδ,fun y hy z d hz hd => ?_⟩
  have hm : (z-logistic y,d) ∈ Metric.ball ((0,0) : ℝ × ℝ) δ := by
    simpa [Metric.mem_ball,Prod.dist_eq,Real.dist_eq] using And.intro hz hd
  simpa only [f,add_sub_cancel] using h hm y hy

lemma Admissible.late_slope (hg : Admissible S g) : LateSlopeBound S g := by
  intro s hs T t ho ht R hR ε hε
  have hs' := Ioc_subset_Icc_self hs
  obtain ⟨δ,hδ,hp⟩ := height_perturb (hg.frozen hs').star.cont R hε
  obtain ⟨m,_,h⟩ := hg.static_estimate
  obtain ⟨H,hH,hb⟩ := h _ hs' (R+1) (by positivity) _ (half_pos hε)
  filter_upwards [hg.freeze_c1 hs ho ht (by linarith : 0 < H) hδ] with i hi v u hv hu y hy x hx
  obtain ⟨w,hw,he⟩ := hi v u hv hu
  obtain ⟨hu',hd⟩ := he x
  rw [hx,abs_sub_comm] at hu'
  rw [abs_sub_comm] at hd
  obtain ⟨hz,hz',hne⟩ := hp y hy _ _ hu' hd
  have h₁ := (hb _ hz').2 _ _ hw x (logistic_height hz).symm
  rw [slopeAt,div_le_iff₀ (jac_pos _)] at h₁
  rw [slopeAt,div_le_iff₀ (jac_pos _)]
  linarith only [hne,h₁]

end FrontSelection
