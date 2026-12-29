module

public import Solutions.Support.ProfileCoordinate

/-! # A global normalized wave from the frozen slope equation -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {S s c : ℝ} {g : Medium} {P W : Scalar}

lemma Admissible.reaction_cont (hg : Admissible S g) (hs : s ∈ Icc 0 S) :
    ContinuousOn (reaction g s) unitI :=
  (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).mul (hg.2.1 _ hs).1.continuousOn

lemma Admissible.reaction_pos (hg : Admissible S g) (hs : s ∈ Icc 0 S)
    {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) : 0 < reaction g s u :=
  mul_pos (mul_pos hu.1 (sub_pos.mpr hu.2)) ((hg.2.1 _ hs).2.1 _ (Ioo_subset_Ioc_self hu))

lemma wave_smooth (hd : Differentiable ℝ W) (he : ∀ x, HasDerivAt (deriv W)
    (-c * deriv W x - reaction g s (W x)) x) (hc : Continuous (fun x => reaction g s (W x))) :
    ContDiff ℝ 2 W := by
  have h₂ : Differentiable ℝ (deriv W) := fun x => (he x).differentiableAt
  change ContDiff ℝ (1+1) W
  rw [contDiff_succ_iff_deriv,contDiff_one_iff_deriv]
  refine ⟨hd,by norm_num,h₂,?_⟩
  rw [show deriv (deriv W) = _ from funext (fun x => (he x).deriv)]
  exact (continuous_const.mul h₂.continuous).sub hc

lemma SlopeODE.reconstruct (h : SlopeODE g s c P) (hg : Admissible S g) (hs : s ∈ Icc 0 S) :
    ∃ W, Wave g s c W ∧ ∀ y, W (spatial P y) = logistic y := by
  obtain ⟨e,he,he'⟩ := h.inverse
  let W := logistic ∘ e
  have he₀ : e 0 = 0 := by simpa using he 0
  have hd (x : ℝ) : HasDerivAt W (-jac (e x) * P (e x)) x :=
    (logistic_deriv (e x)).comp x (he' x)
  have hd' : deriv W = fun x => -jac (e x) * P (e x) := funext fun x => (hd x).deriv
  have h₂ (x : ℝ) : HasDerivAt (deriv W) (-c * deriv W x - reaction g s (W x)) x := by
    rw [hd']
    convert! (((jac_deriv (e x)).neg.mul (h.2 (e x))).comp x (he' x)) using 1
    change -c * (-jac (e x) * P (e x)) - jac (e x) * g s (logistic (e x)) = _
    have hp := h.pos (e x)
    simp only [Pi.neg_apply]
    field_simp
    ring
  have hC := wave_smooth (fun x => (hd x).differentiableAt) h₂
    ((hg.reaction_cont hs).comp_continuous (logistic_continuous.comp e.continuous)
      fun _ => logistic_unit _)
  refine ⟨W,⟨logistic_anti.comp_strictMono e.strictMono,hC,?_,
    logistic_bot.comp e.tendsto_atBot,logistic_top.comp e.tendsto_atTop,?_⟩,?_⟩
  · simp [W,he₀]
  · intro x
    rw [(h₂ x).deriv]
    ring
  intro y
  exact congrArg logistic (he y)

lemma SlopeODE.speed (h : SlopeODE g s c P) (hg : Admissible S g) (hs : s ∈ Icc 0 S) :
    c ∈ speeds g s := by
  obtain ⟨W,hw,_⟩ := h.reconstruct hg hs
  exact ⟨W,hw⟩

end FrontSelection
