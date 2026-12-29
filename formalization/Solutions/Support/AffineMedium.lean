module

public import Solutions.Support.Cubic

/-! # Admissibility for media affine in the amplitude -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

lemma affine_amp_deriv {a b u : ℝ} (hu : u ∈ unitI) :
    derivWithin (fun x => a + b*x) unitI u = b := by
  simpa only [mul_one,unitI] using (((hasDerivAt_id' u).const_mul b).const_add a).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc zero_lt_one u hu)

lemma affine_amp_second {a b u : ℝ} (hu : u ∈ unitI) :
    jet 2 (fun x => a + b*x) u = 0 := by
  rw [jet,iteratedDerivWithin_succ,iteratedDerivWithin_one]
  exact (derivWithin_congr (f := fun _ => b) (fun _ hx => affine_amp_deriv hx)
    (affine_amp_deriv hu)).trans (congrFun (derivWithin_const unitI b) u)

lemma affine_admissible {S ζ L : ℝ} {a b : Scalar} (hS : 0 < S)
    (ha : ∀ s ∈ Icc 0 S, 0 ≤ a s) (hb : ∀ s ∈ Icc 0 S, 0 < b s)
    (hζ : ζ ∈ Ioc (0:ℝ) 1) (hL : 0 < L)
    (h : ∀ s ∈ Icc 0 S, ∀ r ∈ Icc 0 S, |a s - a r| + |b s - b r| ≤ L*|s-r|^ζ) :
    Admissible S (fun s u => a s + b s*u) := by
  refine ⟨hS,fun s hs => ⟨by fun_prop,fun u hu =>
    add_pos_of_nonneg_of_pos (ha _ hs) (mul_pos (hb _ hs) hu.1),
    by simpa [growth] using ha _ hs,fun _ => ?_⟩,ζ,hζ,L,hL,?_⟩
  · rw [affine_amp_deriv (left_mem_Icc.mpr zero_le_one)]
    exact hb _ hs
  intro s hs r hr j hj u hu
  refine le_trans ?_ (h _ hs _ hr)
  interval_cases j
  · simp only [jet,iteratedDerivWithin_zero]
    rw [show a s+b s*u-(a r+b r*u) = (a s-a r)+(b s-b r)*u by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg hu.1]
    exact add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg _) hu.2)
  · simp only [jet,iteratedDerivWithin_one,affine_amp_deriv hu]
    exact le_add_of_nonneg_left (abs_nonneg _)
  rw [affine_amp_second hu,affine_amp_second hu,sub_self,abs_zero]
  positivity

lemma GlobalMedium.frozen_at {g : Medium} (hg : GlobalMedium g) {s : ℝ} (hs : 0 ≤ s) :
    Frozen g s :=
  (hg (s+1) (by linarith)).frozen ⟨hs,by linarith⟩

end FrontSelection
