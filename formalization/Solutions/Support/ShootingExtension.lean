module

public import Solutions.Support.ShootingJets
public import Solutions.Support.ShootingLinear
public import Solutions.Support.SmoothFixedPoint
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Analytic extension of the nonlinear problem at a fixed reference exponent -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

namespace Shooting

def U : Func := BoundedContinuousFunction.ofNormedAddCommGroup logistic
  logistic_continuous 1 (fun y => by
    rw [Real.norm_eq_abs,abs_of_pos (logistic_pos y)]
    exact (logistic_lt y).le)

lemma U_apply (y : ℝ) : U y = logistic y := rfl

def den (x : Space) : Func := 1+U*x.2
def eta (p : Parameters) := p.1/p.2.1^2
def gamma (p : Parameters) := 2-eta p
def flatPart (p : Parameters) : Func := (p.2.1^2)⁻¹ • quotientMap p.2.2

def forceExt (p : Parameters) (x : Space) : Func :=
  flatPart p + U*x.2 * Ring.inverse (den x) *
    ((eta p • (1:Func) + (2:ℝ) • U)*x.2 - x.1 • (1:Func) - flatPart p)

/-- Move the variation of γ to the forcing, so only one bounded linear
inverse occurs in the implicit function argument. -/
def shiftedForce (γ : ℝ) (p : Parameters) (x : Space) : Func :=
  forceExt p x + (gamma p - γ) • x.2

def mapExt {γ : ℝ} (hγ : γ ∈ Ioc (0:ℝ) 2) (z : Parameters × Space) :=
  inverseOp hγ (shiftedForce γ z.1 z.2)

def output (p : Parameters) (x : Space) : CorrectionSpace :=
  (p.2.1 * Real.sqrt (1 + x.1/2), x.2,
    gamma p • x.2 - (5:ℝ) • (U*x.2) + x.1 • (1:Func) + forceExt p x)

variable {x : Space} {p : Parameters} {γ a b : ℝ} {J : JetSpace} {h : Scalar}

lemma den_unit (hx : x ∈ disk) : IsUnit (den x) := by
  have hn : ‖-(U*x.2)‖ < 1 := by
    rw [norm_neg]
    apply lt_of_le_of_lt _ (by norm_num : (3:ℝ)/100 < 1)
    apply (BoundedContinuousFunction.norm_le (by norm_num)).mpr
    intro y
    change ‖logistic y * x.2 y‖ ≤ _
    rw [norm_mul,Real.norm_eq_abs,abs_of_pos (logistic_pos _),Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (abs_nonneg _) (logistic_lt _).le).trans
      ((disk_iff.mp hx).2.2 y)
  exact ⟨Units.oneSub _ hn,by rw [Units.val_oneSub,sub_neg_eq_add,den]⟩

lemma den_eval (hx : x ∈ disk) (y : ℝ) :
    Ring.inverse (den x) y = (1+logistic y*x.2 y)⁻¹ := by
  have hi := congrArg (fun v : Func => v y) (Ring.inverse_mul_cancel _ (den_unit hx))
  change Ring.inverse (den x) y * (1+logistic y*x.2 y) = 1 at hi
  exact eq_inv_of_mul_eq_one_left hi

lemma flat_eval (H : Perturbation a b h) (hj : Represents J h) (y : ℝ) :
    flatPart (a,b,J) y = base b h y := by
  change (b^2)⁻¹ * quotientMap J y = _
  rw [quotient_eval H hj,base]
  ring

lemma force_eval (H : Perturbation a b h) (hj : Represents J h) (hx : x ∈ disk) (y : ℝ) :
    forceExt (a,b,J) x y = shootingForce a b h (raw x) y := by
  change flatPart (a,b,J) y + logistic y * x.2 y * Ring.inverse (den x) y *
    ((a/b^2 * 1 + 2*logistic y)*x.2 y-x.1*1-flatPart (a,b,J) y) = _
  rw [flat_eval H hj,den_eval hx,mul_one,mul_one,← div_eq_mul_inv]
  rfl

lemma map_eval (H : Perturbation a b h) (hj : Represents J h) (hx : x ∈ disk) :
    raw (mapExt H.ratio ((a,b,J),x)) = shootingMap a b h (raw x) := by
  have he : (shiftedForce (2-a/b^2) (a,b,J) x : Scalar) = shootingForce a b h (raw x) := by
    simp only [shiftedForce,gamma,eta,sub_self,zero_smul,add_zero]
    exact funext (force_eval H hj hx)
  rw [mapExt,inverse_eq,he]
  rfl

lemma eta_smooth (hb : p.2.1 ≠ 0) : ContDiffAt ℝ ω eta p :=
  contDiffAt_fst.div (contDiffAt_snd.fst.pow 2) (pow_ne_zero _ hb)

lemma gamma_smooth (hb : p.2.1 ≠ 0) : ContDiffAt ℝ ω gamma p :=
  contDiffAt_const.sub (eta_smooth hb)

lemma flat_smooth (hb : p.2.1 ≠ 0) : ContDiffAt ℝ ω flatPart p :=
  ((contDiffAt_snd.fst.pow 2).inv (pow_ne_zero _ hb)).smul
    (quotientMap.contDiff.contDiffAt.comp _ contDiffAt_snd.snd)

lemma force_smooth (hb : p.2.1 ≠ 0) (hx : x ∈ disk) :
    ContDiffAt ℝ ω (fun z : Parameters × Space => forceExt z.1 z.2) (p,x) := by
  have hd : ContDiffAt ℝ ω Ring.inverse (den x) := by
    obtain ⟨u,hu⟩ := den_unit hx
    rw [← hu]
    exact contDiffAt_ringInverse ℝ u
  have hv : ContDiffAt ℝ ω (fun z : Parameters × Space => Ring.inverse (den z.2)) (p,x) :=
    hd.comp (p,x) (f := fun z : Parameters × Space => den z.2) (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_snd.snd))
  have hf := (flat_smooth hb).comp (p,x) (contDiffAt_fst)
  have he := (eta_smooth hb).comp (p,x) (contDiffAt_fst)
  exact hf.add (((contDiffAt_const.mul contDiffAt_snd.snd).mul hv).mul
    (((((he.smul contDiffAt_const).add contDiffAt_const).mul contDiffAt_snd.snd).sub
      (contDiffAt_snd.fst.smul contDiffAt_const)).sub hf))

lemma map_smooth (hγ : γ ∈ Ioc (0:ℝ) 2) (hb : p.2.1 ≠ 0) (hx : x ∈ disk) :
    ContDiffAt ℝ ω (mapExt hγ) (p,x) :=
  (inverseOp hγ).contDiff.contDiffAt.comp (p,x) ((force_smooth hb hx).add
    ((((gamma_smooth hb).comp (p,x) contDiffAt_fst).sub contDiffAt_const).smul contDiffAt_snd.snd))


lemma output_smooth (hb : p.2.1 ≠ 0) (hx : x ∈ disk) :
    ContDiffAt ℝ ω (fun z : Parameters × Space => output z.1 z.2) (p,x) := by
  have hc := (gamma_smooth hb).comp (p,x) contDiffAt_fst
  have hs : 0 < 1+x.1/2 := by
    have hh : |x.1| ≤ 3/100 := (disk_iff.mp hx).1
    linarith [(abs_le.mp hh).1]
  have hd : ContDiffAt ℝ ω (fun z : Parameters × Space => 1+z.2.1/2) (p,x) :=
    contDiffAt_const.add (contDiffAt_snd.fst.div_const _)
  have hB : ContDiffAt ℝ ω (fun z : Parameters × Space => z.1.2.1 * Real.sqrt (1+z.2.1/2))
      (p,x) := contDiffAt_fst.snd.fst.mul (hd.sqrt hs.ne')
  have h₁ : ContDiffAt ℝ ω (fun z : Parameters × Space => (5:ℝ) • (U*z.2.2)) (p,x) :=
    (contDiffAt_const (c := (5:ℝ))).smul (contDiffAt_const.mul contDiffAt_snd.snd)
  have h₂ : ContDiffAt ℝ ω (fun z : Parameters × Space => z.2.1 • (1:Func)) (p,x) :=
    contDiffAt_snd.fst.smul contDiffAt_const
  exact hB.prodMk (contDiffAt_snd.snd.prodMk ((((hc.smul contDiffAt_snd.snd).sub
    h₁).add h₂).add (force_smooth hb hx)))

lemma ext_solution (hγ : γ ∈ Ioc (0:ℝ) 2)
    (H : Perturbation a b h) (hj : Represents J h) (hx : x ∈ disk)
    (he : mapExt hγ ((a,b,J),x) = x) :
    RapidPair a b h (recoverPair b (raw x)) ∧
      ∀ y, HasDerivAt (x.2 : Scalar) ((output (a,b,J) x).2.2 y) y := by
  have hi := inverse_ode hγ (shiftedForce γ (a,b,J) x)
  change BoundedCorrection γ _ (raw (mapExt hγ ((a,b,J),x))) at hi
  rw [he] at hi
  have hd (y) : HasDerivAt (x.2 : Scalar) (rhs a b h (raw x) y) y := by
    have hg := hi.2 y
    change HasDerivAt (x.2 : Scalar) ((γ-5*logistic y)*x.2 y+x.1+
      (forceExt (a,b,J) x y+(2-a/b^2-γ)*x.2 y)) y at hg
    rw [force_eval H hj hx] at hg
    convert! hg using 1
    unfold rhs
    dsimp only [raw]
    ring
  refine ⟨recovered_rapid H.1 (disk_iff.mp hx) hd,fun y => ?_⟩
  change HasDerivAt (x.2 : Scalar) ((2-a/b^2)*x.2 y-5*(logistic y*x.2 y)+
    x.1*1+forceExt (a,b,J) x y) y
  rw [force_eval H hj hx]
  convert! hd y using 1
  unfold rhs
  dsimp only [raw]
  ring

end Shooting

end FrontSelection
