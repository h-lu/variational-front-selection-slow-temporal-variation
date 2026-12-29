module

public import Solutions.Support.MovingLevel
public import Solutions.Support.Logistic

/-! # Regularity of a continuously chosen decreasing branch -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

lemma logistic_smooth (n : ℕ∞ω) : ContDiff ℝ n logistic :=
  contDiff_const.div (contDiff_const.add Real.contDiff_exp) (fun _ => by dsimp; positivity)

lemma jac_smooth (n : ℕ∞ω) : ContDiff ℝ n jac :=
  (logistic_smooth n).mul (contDiff_const.sub (logistic_smooth n))

structure OpenBranch (S T : ℝ) (g : Medium) (v : Scalar) (u X : Field)
    (D : Set (ℝ × ℝ)) : Prop where
  pde : Parabolic S T g v u
  dom : IsOpen D
  sub : D ⊆ Ioo 0 (S*T) ×ˢ univ
  inv : InverseOn u X D

namespace OpenBranch

variable {S T t y : ℝ} {g : Medium} {v : Scalar} {u X : Field} {D : Set (ℝ × ℝ)}
    (h : OpenBranch S T g v u X D)
include h

lemma time (hd : (t,y) ∈ D) : t ∈ Ioo 0 (S*T) := (h.sub hd).1
lemma value (hd : (t,y) ∈ D) : u t (X t y) = logistic y := (h.inv.2 _ hd).1
lemma neg (hd : (t,y) ∈ D) : dx u t (X t y) < 0 := (h.inv.2 _ hd).2
lemma pos (hd : (t,y) ∈ D) : 0 < branchSlope u X t y :=
  div_pos (neg_pos.mpr (h.neg hd)) (jac_pos _)

lemma cont (hd : (t,y) ∈ D) : ContinuousAt (Function.uncurry X) (t,y) :=
  h.inv.1.continuousAt (h.dom.mem_nhds hd)

lemma section_open (t : ℝ) : IsOpen {z | (t,z) ∈ D} :=
  h.dom.preimage (continuous_const.prodMk continuous_id)

lemma section_mem (hd : (t,y) ∈ D) : ∀ᶠ z in 𝓝 y, (t,z) ∈ D :=
  (h.section_open t).mem_nhds hd

lemma derivative (hd : (t,y) ∈ D) : HasDerivAt (X t) (branchSlope u X t y)⁻¹ y := by
  have ht := Ioo_subset_Ioc_self (h.time hd)
  have hu : HasDerivAt (u t) (dx u t (X t y)) (X t y) :=
    (h.pde.path.diff ht _).hasDerivAt
  have hx : ContinuousAt (X t) y :=
    (h.cont hd).tendsto.comp (tendsto_const_nhds.prodMk_nhds tendsto_id)
  have he : HasDerivAt (height ∘ u t) (branchSlope u X t y) (X t y) := by
    convert! (height_deriv (logistic_mem y)).comp_of_eq (X t y) hu (h.value hd).symm using 1
    rw [branchSlope,slopeAt,jac]
    ring
  refine HasDerivAt.of_local_left_inverse hx he (h.pos hd).ne' ?_
  filter_upwards [h.section_mem hd] with z hz
  rw [Function.comp_apply,h.value hz,height_logistic]

lemma smooth (hd : (t,y) ∈ D) : ContDiffAt ℝ 2 (branchSlope u X t) y := by
  let U := {z | (t,z) ∈ D}
  have ho : IsOpen U := h.section_open t
  have ht := Ioo_subset_Ioc_self (h.time hd)
  have h₁ : DifferentiableOn ℝ (X t) U :=
    fun _ hz => (h.derivative hz).differentiableAt.differentiableWithinAt
  have h₂ : ∀ n : ℕ∞ω, n ≤ 2 → ContDiffOn ℝ n (X t) U →
      ContDiffOn ℝ n (branchSlope u X t) U :=
    fun n hn hx => ((((h.pde.first.c2 h.pde.second ht).of_le hn).comp_contDiffOn hx).neg).div
      (jac_smooth n).contDiffOn (fun _ _ => (jac_pos _).ne')
  have step (n : ℕ∞ω) (hn : n ≤ 2) (hn' : n ≠ ω)
      (hx : ContDiffOn ℝ n (X t) U) : ContDiffOn ℝ (n+1) (X t) U :=
    (contDiffOn_succ_iff_deriv_of_isOpen ho).mpr ⟨h₁,fun he => (hn' he).elim,
      ((h₂ n hn hx).inv (fun _ hz => (h.pos hz).ne')).congr
        (fun _ hz => (h.derivative hz).deriv)⟩
  have hx := step 0 (by norm_num) (by simp) (contDiffOn_zero.mpr h₁.continuousOn)
  exact (h₂ 2 le_rfl (step 1 (by norm_num) (by simp) hx)).contDiffAt (ho.mem_nhds hd)

lemma velocity (hd : (t,y) ∈ D) :
    HasDerivAt (fun r => X r y) ((dxx u t (X t y) +
      reaction g (t/T) (logistic y)) / (-dx u t (X t y))) t := by
  have hx : ContinuousAt (fun r => X r y) t :=
    (h.cont hd).tendsto.comp (tendsto_id.prodMk_nhds tendsto_const_nhds)
  rw [← h.value hd]
  refine moving_level (fun _ hs => h.pde.path.diff hs) h.pde.first.data.cont
    (h.time hd) hx (h.pde.time (h.time hd) _) (h.neg hd).ne ?_
  have he : ∀ᶠ r in 𝓝 t, (r,y) ∈ D :=
    (continuous_id.prodMk continuous_const).continuousAt (h.dom.mem_nhds hd)
  exact he.mono fun _ hr => (h.value hr).trans (h.value hd).symm

end OpenBranch

end FrontSelection
