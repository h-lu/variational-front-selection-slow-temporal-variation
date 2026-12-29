module

public import Solutions.Support.Travel

/-! # Compact polynomial profiles adapted to degenerate growth -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {k v x d A θ κ y : ℝ}

def polyCap (k x : ℝ) := (max 0 (1-(k*x)^2))^2

@[fun_prop] lemma cap_cont (k : ℝ) : Continuous (polyCap k) := by unfold polyCap; fun_prop

lemma cap_unit (k x : ℝ) : polyCap k x ∈ unitI :=
  ⟨sq_nonneg _,pow_le_one₀ (le_max_left _ _) (max_le zero_le_one
    (sub_le_self _ (sq_nonneg _)))⟩

lemma cap_pos (h : 0 < polyCap k x) : (k*x)^2 < 1 := by
  by_contra! h'
  simp [polyCap,max_eq_left (sub_nonpos.mpr h')] at h

lemma cap_jets (h : 0 < polyCap k x) :
    ContDiffAt ℝ 2 (polyCap k) x ∧
      polyCap k x = (1-(k*x)^2)^2 ∧
      deriv (polyCap k) x = -4*k*(k*x)*(1-(k*x)^2) ∧
      deriv (deriv (polyCap k)) x = k^2*(12*(k*x)^2-4) := by
  let p := fun z : ℝ => (1-(k*z)^2)^2
  have hc : ContDiff ℝ 2 p := by unfold p; fun_prop
  have he : polyCap k =ᶠ[𝓝 x] p := by
    have ht : Continuous (fun z : ℝ => (k*z)^2) := by fun_prop
    filter_upwards [ht.continuousAt.eventually (gt_mem_nhds (cap_pos h))] with z hz
    rw [polyCap,max_eq_right (sub_nonneg.mpr hz.le)]
  have hd : deriv p = fun z => -4*k*(k*z)*(1-(k*z)^2) := by
    funext z
    convert! (((((hasDerivAt_id' z).const_mul k).pow 2).const_sub 1).pow 2).deriv using 1
    simp only [Pi.pow_apply]
    ring
  refine ⟨hc.contDiffAt.congr_of_eventuallyEq he,he.eq_of_nhds,he.deriv_eq.trans
    (congrFun hd _),he.deriv.deriv_eq.trans ?_⟩
  rw [hd]
  have hk := (hasDerivAt_id' x).const_mul k
  convert! (((hk.const_mul (-4*k)).mul ((hk.pow 2).const_sub 1))).deriv using 1
  simp only [Pi.pow_apply]
  ring

lemma cap_grad (hk : 0 < k) (h : 0 < polyCap k x) : |deriv (polyCap k) x| ≤ 4*k := by
  have hx := cap_pos h
  rw [(cap_jets h).2.2.1,abs_mul,abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<4),
    abs_of_pos hk,abs_of_pos (sub_pos.mpr hx)]
  have h₁ : |k*x| ≤ 1 := by simpa using sq_le_sq.mp (show (k*x)^2 ≤ (1:ℝ)^2 by simpa using hx.le)
  exact (mul_le_of_le_one_right (by positivity) (sub_le_self _ (sq_nonneg _))).trans
    (mul_le_of_le_one_right (by positivity) h₁)

lemma cap_reaction (hk : 0 < k) (hκ : 0 < κ) (hA : 0 < A) (hA' : A ≤ θ) (hθ : θ < 1)
    (hb : 128*k^2 ≤ κ*(1-θ)*A) (h : 0 < polyCap k x) :
    A*k^2 ≤ A*deriv (deriv (polyCap k)) x + κ*(A*polyCap k x)^2*(1-A*polyCap k x) := by
  have he := (cap_jets h).2.2.2
  have ht := (mul_le_of_le_one_right hA.le (cap_unit k x).2).trans hA'
  have hn : 0 ≤ 1-A*polyCap k x := sub_nonneg.mpr (ht.trans hθ.le)
  rw [he]
  by_cases hs : 1/2 ≤ (k*x)^2
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [← mul_assoc]
    exact le_mul_of_one_le_right (by positivity) (by linarith)
  have hh : 1/4 ≤ polyCap k x := by
    rw [(cap_jets h).2.1]
    nlinarith only [sq_nonneg (1/2-(k*x)^2),hs]
  have hx : 8*(A*k^2) ≤ κ*(A*polyCap k x)^2*(1-A*polyCap k x) := by
    calc
      _ ≤ (κ*(1-θ)*A)*(A/16) := by linarith only [mul_le_mul_of_nonneg_right hb hA.le]
      _ = κ*(A*(1/4))^2*(1-θ) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hh hA.le) 2) hκ.le)
        (sub_le_sub_left ht _) (sub_nonneg.mpr hθ.le) (by positivity)
  have h₀ := mul_nonneg (mul_pos hA (sq_pos_of_pos hk)).le (sq_nonneg (k*x))
  linarith only [hx,h₀,mul_pos hA (sq_pos_of_pos hk)]

lemma cap_inequality (hk : 0 < k) (hκ : 0 < κ) (hA : 0 < A) (hA' : A ≤ θ)
    (hθ : θ < 1) (hb : 128*k^2 ≤ κ*(1-θ)*A) (h : 0 < polyCap k x)
    (hv : |v| ≤ k/8) (hd : d ≤ A*k^2/2) :
    d*polyCap k x - A*v*deriv (polyCap k) x ≤ A*deriv (deriv (polyCap k)) x +
      κ*(A*polyCap k x)^2*(1-A*polyCap k x) := by
  have h₁ := (mul_le_mul_of_nonneg_right hd (cap_unit k x).1).trans
    (mul_le_of_le_one_right (by positivity) (cap_unit k x).2)
  have h₂ := mul_le_mul_of_nonneg_left
    (mul_le_mul hv (cap_grad hk h) (abs_nonneg _) (by positivity)) hA.le
  rw [← abs_mul] at h₂
  have h₃ := (mul_le_mul_of_nonneg_left (neg_le_abs (v*deriv (polyCap k) x)) hA.le).trans h₂
  exact le_trans (by linarith only [h₁,h₃]) (cap_reaction hk hκ hA hA' hθ hb h)

end FrontSelection
