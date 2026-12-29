module

public import Solutions.Support.ClosedBranch
public import Solutions.Support.Reciprocal

/-! # Joint regularity of the rate of change of reciprocal slopes -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {S T a b l r t y : ℝ} {g : Medium} {v Q : Scalar} {u X : Field} {D : Set (ℝ × ℝ)}

def invRate (g : Medium) (T : ℝ) (p : Field) (t y : ℝ) := deriv (heightSpeed g T p t) y

def ratioDrift (g : Medium) (T : ℝ) (p : Field) (Q : Scalar) (t y : ℝ) :=
  heightDrift g T p Q t y / heightDiffusion p Q t y

namespace OpenBranch

variable (h : OpenBranch S T g v u X D)
include h

lemma inv_time (hd : (t,y) ∈ D) (Q : Scalar) :
    HasDerivAt (fun s => reciprocal (branchSlope u X) Q s y)
      (invRate g T (branchSlope u X) t y) t := by
  have he := derivative_speed h.pde.adm h.pde.scale (Ioo_subset_Ioc_self (h.time hd))
    (h.smooth hd) (h.pos hd)
  unfold invRate
  rw [he.deriv]
  exact ((h.slope_time hd).inv (h.pos hd).ne').sub_const _

lemma along {F : Field} (hc : JointOn 0 (S*T) F) :
    ContinuousOn (fun z => F z.1 (X z.1 z.2)) D :=
  hc.comp (continuous_fst.continuousOn.prodMk h.inv.1)
    (fun _ hz => ⟨Ioo_subset_Ioc_self (h.sub hz).1,mem_univ _⟩)

lemma speed_cont : ContinuousOn (Function.uncurry (heightSpeed g T (branchSlope u X))) D := by
  have hd := h.along h.pde.first.gradient.cont
  have hf := h.along h.pde.path.force.cont
  refine ((hd.add hf).div (h.along h.pde.first.data.cont).neg
    (fun z hz => (neg_pos.mpr (h.neg hz)).ne')).congr ?_
  rintro ⟨t,y⟩ hz
  change heightSpeed _ _ _ t y = (dxx u t (X t y) + reaction g (t/T) (u t (X t y))) / (-dx u t (X t y))
  rw [h.value hz,h.speed_eq hz]

lemma rhs_cont : ContinuousOn (Function.uncurry (slopeRHS g T (branchSlope u X))) D := by
  have hd := h.along h.pde.second.gradient.cont
  have hf := h.along h.pde.first.force.cont
  have hv := h.along h.pde.first.gradient.cont
  have hj := (jac_continuous.comp continuous_snd).continuousOn (s := D)
  refine (((hd.add hf).add (hv.mul h.speed_cont)).neg.div hj
    (fun _ _ => (jac_pos _).ne')).congr ?_
  rintro ⟨t,y⟩ hz
  have he := moving_value (u := dx u) (fun _ hr => h.pde.first.diff hr)
    h.pde.first.gradient.cont (h.time hz) (h.x_time hz) (h.pde.time_dx (h.time hz) (X t y))
  have h₁ := (h.slope_time hz).unique (he.neg.div_const (jac y))
  have h₂ := (h.pde.force_deriv (Ioo_subset_Ioc_self (h.time hz)) (X t y)).deriv
  unfold forcing at h₂
  rw [← h₂] at h₁
  exact h₁

lemma invRate_cont : ContinuousOn (Function.uncurry (invRate g T (branchSlope u X))) D := by
  have hc := h.inv.slope_cont h.pde (fun _ hz => Ioo_subset_Ioc_self (h.sub hz).1)
  refine (h.rhs_cont.neg.div (hc.pow 2) (fun _ hz => (sq_pos_of_pos (h.pos hz)).ne')).congr ?_
  exact fun _ hz => (derivative_speed h.pde.adm h.pde.scale (Ioo_subset_Ioc_self (h.time hz))
    (h.smooth hz) (h.pos hz)).deriv


lemma drift_smooth (hQ : ContDiff ℝ 2 Q) (hq : 0 < Q y) (hd : (t,y) ∈ D) :
    ContDiffAt ℝ 1 (ratioDrift g T (branchSlope u X) Q t) y := by
  have hr := div_mem_window h.pde.scale (Ioo_subset_Icc_self (h.time hd))
  have hc := ((h.pde.adm.2.1 _ hr).1.contDiffAt
    (Icc_mem_nhds (logistic_pos y) (logistic_lt y))).of_le (by decide : (1 : ℕ∞ω) ≤ 2)
  have hj := (logistic_smooth 1).contDiffAt (x := y)
  have hs : ContDiffAt ℝ 1 skew y := contDiffAt_const.sub (contDiffAt_const.mul hj)
  have hb := ((h.smooth hd).mul hQ.contDiffAt).of_le (by decide : (1 : ℕ∞ω) ≤ 2)
  exact ((hc.comp _ hj).sub (hs.mul hb)).div hb (mul_pos (h.pos hd) hq).ne'

end OpenBranch


lemma ratioDrift_eq {p : Field} (hp : 0 < p t y) (hq : 0 < Q y) :
    ratioDrift g T p Q t y = g (t/T) (logistic y)/(p t y*Q y) - skew y := by
  rw [ratioDrift,heightDrift,heightDiffusion,sub_div,mul_div_cancel_right₀ _ (mul_pos hp hq).ne']

lemma Admissible.source_formula (hg : Admissible S g) (hT : 0 < T) (ht : t ∈ Ioc 0 (S*T))
    (hQ : ContDiff ℝ 2 Q) (hq : 0 < Q y) :
    slopeSource g T Q t y = -deriv (deriv Q) y + (2 * jac y * Q y + skew y*deriv Q y) +
      ((derivWithin (g (t/T)) unitI (logistic y)*(-jac y))*Q y -
        g (t/T) (logistic y)*deriv Q y)/(Q y)^2 := by
  have h₁ := (hg.amp_deriv (div_mem_window hT (Ioc_subset_Icc_self ht))
    (logistic_unit y)).hasDerivAt (Icc_mem_nhds (FrontSelection.logistic_pos y) (logistic_lt y))
  have h₂ := has_first (hQ.contDiffAt (x := y))
  have h₃ := ((has_second (hQ.contDiffAt (x := y))).neg.fun_add
    ((skew_deriv y).fun_mul h₂)).fun_add ((h₁.comp y (logistic_deriv y)).div h₂ hq.ne')
  exact h₃.deriv

lemma Admissible.source_cont (hg : Admissible S g) (hT : 0 < T) (ha : 0 < a)
    (hb : b ≤ S*T) (hQ : ContDiff ℝ 2 Q) (hq : ∀ y ∈ Icc l r, 0 < Q y) :
    ContinuousOn (Function.uncurry (slopeSource g T Q)) (Icc a b ×ˢ Icc l r) := by
  let E := Icc a b ×ˢ Icc l r
  have ht (z : ℝ × ℝ) (hz : z ∈ E) : z.1 ∈ Ioc 0 (S*T) :=
    ⟨ha.trans_le hz.1.1,hz.1.2.trans hb⟩
  have hc : ContinuousOn (fun z : ℝ × ℝ => (z.1/T,logistic z.2)) E :=
    (continuous_fst.continuousOn.div_const _).prodMk (logistic_continuous.comp continuous_snd).continuousOn
  have hsub : MapsTo (fun z : ℝ × ℝ => (z.1/T,logistic z.2)) E (Icc 0 S ×ˢ unitI) :=
    fun _ hz => ⟨div_mem_window hT (Ioc_subset_Icc_self (ht _ hz)),logistic_unit _⟩
  have hg' := hg.deriv_continuous.comp hc hsub
  have h₀ := (hQ.continuous.comp continuous_snd).continuousOn (s := E)
  have h₁ := ((hQ.continuous_deriv (by decide)).comp continuous_snd).continuousOn (s := E)
  have h₂ := (((hQ.deriv' (n := 1)).continuous_deriv le_rfl).comp continuous_snd).continuousOn (s := E)
  have hj := (jac_continuous.comp continuous_snd).continuousOn (s := E)
  have hs := (skew_continuous.comp continuous_snd).continuousOn (s := E)
  refine ((h₂.neg.add ((((continuousOn_const (c := 2)).mul hj).mul h₀).add (hs.mul h₁))).add
    ((((hg'.mul hj.neg).mul h₀).sub ((hg.continuous.comp hc hsub).mul h₁)).div
      (h₀.pow 2) (fun _ hz => (sq_pos_of_pos (hq _ hz.2)).ne'))).congr ?_
  exact fun z hz => hg.source_formula hT (ht z hz) hQ (hq _ hz.2)


lemma OpenBranch.signed_divergence (h : OpenBranch S T g v u X D)
    (hQ : ContDiff ℝ 2 Q) (hq : 0 < Q y) (hd : (t,y) ∈ D) (k : ℝ) :
    let p := branchSlope u X
    let R := ratioDrift g T p Q t
    let Z := fun z => k*(Q z-p t z)
    k*invRate g T p t y = deriv (deriv Z) y + deriv (fun z => R z*Z z) y +
      k*slopeSource g T Q t y := by
  intro p R Z
  have he : (fun z => k*heightSpeed g T p t z) =ᶠ[𝓝 y] (fun z =>
      deriv Z z + R z*Z z + k*heightSpeedAt g (t/T) Q z) := by
    filter_upwards [h.section_mem hd,hQ.continuous.continuousAt.eventually (lt_mem_nhds hq)]
      with z hz hz'
    have hp : 0 < p t z := h.pos hz
    have hi : 0 < Q z := hz'
    have hc : HasDerivAt Z (k*(deriv Q z-deriv (p t) z)) z :=
      ((has_first hQ.contDiffAt).fun_sub (has_first (h.smooth hz))).const_mul k
    rw [hc.deriv,show R z = _ from ratioDrift_eq (g := g) (T := T) hp hi]
    unfold Z heightSpeed heightSpeedAt
    field_simp
    ring
  have hz : ContDiffAt ℝ 2 Z y := contDiffAt_const.mul (hQ.contDiffAt.sub (h.smooth hd))
  have hr : DifferentiableAt ℝ R y := (h.drift_smooth hQ hq hd).differentiableAt one_ne_zero
  have hu := derivative_speed (P := fun _ => Q) h.pde.adm h.pde.scale
    (Ioo_subset_Ioc_self (h.time hd)) hQ.contDiffAt hq
  have hu' : HasDerivAt (heightSpeedAt g (t/T) Q) (slopeSource g T Q t y) y :=
    hu.differentiableAt.hasDerivAt
  unfold invRate
  rw [← deriv_const_mul_field,he.deriv_eq]
  exact (((has_second hz).fun_add (hr.mul (has_first hz).differentiableAt).hasDerivAt).fun_add
    (hu'.const_mul k)).deriv

end FrontSelection
