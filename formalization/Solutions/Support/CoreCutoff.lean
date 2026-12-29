module

public import Solutions.Support.ContactReaction
public import Solutions.Support.GraphProbe

/-! # Spatial cutoff for the upper profile -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

def gate (x : ℝ) := Real.smoothTransition (2-3*x)

def cutCore (Φ : Field) (γ R B T : ℝ) : Field :=
  fun t x => coreProfile Φ γ (t/T) (x-B) * gate (x-B-R)

variable {S γ R B T t x y z s c α L M K C β κ η : ℝ} {Φ P : Field} {g : Medium}

lemma gate_range (x : ℝ) : gate x ∈ unitI :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

lemma gate_one (hx : x ≤ 1/3) : gate x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma gate_zero (hx : 2/3 ≤ x) : gate x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma gate_smooth : ContDiff ℝ 2 gate :=
  (Real.smoothTransition.contDiff (n := 2)).comp (by fun_prop)

lemma gate_bounded : ∃ M > (0:ℝ), ∀ x ∈ Icc (1/3:ℝ) (2/3),
    |deriv gate x| ≤ M ∧ |deriv (deriv gate) x| ≤ M := by
  have h := ContDiff.deriv' (n := 1) gate_smooth
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (1/3:ℝ) (2/3)) h.continuous.continuousOn
  obtain ⟨L,hL⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (1/3:ℝ) (2/3)) (h.continuous_deriv le_rfl).continuousOn
  refine ⟨|K|+|L|+1,by positivity,fun x hx => ?_⟩
  simp only [Real.norm_eq_abs] at hK hL
  constructor <;> linarith [hK _ hx,hL _ hx,le_abs_self K,le_abs_self L,abs_nonneg K,abs_nonneg L]

lemma cutCore_cont (hp : SlopeFamily P) (γ R B T : ℝ) :
    Continuous (Function.uncurry (cutCore (blendProfile P) γ R B T)) :=
  (continuous_const.min (continuous_const.mul
    (hp.profile_cont.comp ((continuous_fst.div_const T).prodMk
      (continuous_snd.sub continuous_const))))).mul (gate_smooth.continuous.comp
        ((continuous_snd.sub continuous_const).sub continuous_const))

lemma cutCore_mem (P : Field) (hg : 0 < γ) (R B T t x : ℝ) :
    cutCore (blendProfile P) γ R B T t x ∈ unitI := by
  have hu : coreProfile (blendProfile P) γ (t/T) (x-B) ∈ unitI :=
    ⟨le_min zero_le_one (mul_nonneg (by positivity) (logistic_pos _).le),min_le_left _ _⟩
  exact ⟨mul_nonneg hu.1 (gate_range _).1,
    (mul_le_of_le_one_right hu.1 (gate_range _).2).trans hu.2⟩

lemma cutCore_left (hR : 1 ≤ R) (hB : 1 ≤ B)
    (h : ∀ s z, z ≤ -(B-1) → coreProfile Φ γ s z = 1) (hx : x ≤ 1) (T t : ℝ) :
    cutCore Φ γ R B T t x = 1 := by
  rw [cutCore,h _ _ (by linarith),gate_one (by linarith),mul_one]

lemma cutCore_right (hx : 2/3 ≤ x-B-R) (Φ : Field) (γ T t : ℝ) :
    cutCore Φ γ R B T t x = 0 := by rw [cutCore,gate_zero hx,mul_zero]

lemma cutCore_strict (hp : SlopeFamily P) (hγ : γ ∈ Ioo (0:ℝ) 1) (hR : 0 ≤ R)
    (h : cutCore (blendProfile P) γ R B T t x < 1) :
    coreProfile (blendProfile P) γ (t/T) (x-B) < 1 := by
  rcases le_or_gt (x-B-R) (1/3) with he|he
  · rwa [cutCore,gate_one he,mul_one] at h
  obtain ⟨m,hm,C,_,hb⟩ := hp.bounds
  have hz : 0 ≤ x-B := by linarith
  have hi : 0 ≤ invCoord P (t/T) (x-B) := by
    have h₁ := (hp.inv_secant (fun s y => (hb s y).1) (t/T) hz).1
    rw [hp.inverse_zero,sub_zero,sub_zero] at h₁
    exact (mul_nonneg hm.le hz).trans h₁
  apply lt_of_le_of_lt (min_le_right _ _)
  have h₁ := logistic_anti.antitone hi
  rw [logistic_zero] at h₁
  exact (mul_le_mul_of_nonneg_left h₁ (by linarith [hγ.1] : 0 ≤ 1+γ)).trans_lt
    (by linarith [hγ.2])

lemma shift_jet {f : Scalar} (hd : ContDiffAt ℝ 2 f (x-B)) :
    ContDiffAt ℝ 2 (fun y => f (y-B)) x ∧
    deriv (fun y => f (y-B)) x = deriv f (x-B) ∧
    deriv (deriv (fun y => f (y-B))) x = deriv (deriv f) (x-B) := by
  refine ⟨hd.comp x (f := fun y => y-B) (by fun_prop),?_,?_⟩
  · simpa using! ((has_first hd).comp x (h := fun y => y-B)
      ((hasDerivAt_id' x).sub_const B)).deriv
  simp only [sub_eq_add_neg] at hd ⊢
  exact translated_second hd

lemma cutCore_jet (hd : ContDiffAt ℝ 2 (coreProfile Φ γ (t/T)) (x-B)) (R : ℝ) :
    let W := cutCore Φ γ R B T
    let Ψ := coreProfile Φ γ
    let z := x-B
    let s := t/T
    let y := z-R
    ContDiffAt ℝ 2 (W t) x ∧
    dx W t x = dx Ψ s z * gate y + Ψ s z * deriv gate y ∧
    dxx W t x = dxx Ψ s z * gate y + 2*dx Ψ s z * deriv gate y +
      Ψ s z * deriv (deriv gate) y := by
  intro W Ψ z s y
  have h := shift_jet hd
  have h₁ := shift_jet (x := x) (B := B+R) gate_smooth.contDiffAt
  simp only [← sub_sub] at h₁
  refine ⟨h.1.mul h₁.1,?_,?_⟩
  · exact ((has_first h.1).mul (has_first h₁.1)).deriv.trans
      (by rw [h.2.1,h₁.2.1]; rfl)
  exact (second_mul h.1 h₁.1).trans (by rw [h.2.1,h₁.2.1,h.2.2,h₁.2.2]; rfl)

def gateCharge (x R B A : ℝ) := if x-B ∈ Icc (R+1/3) (R+2/3) then A else 0

def gateConstant (L M K : ℝ) := L+3*M+K*M

lemma gate_error (hg : Admissible S g) (hl : ReactionLip S g L)
    (hs : s ∈ Icc 0 S) (hL : 0 < L) (hM : 0 < M) (hK : 0 ≤ K)
    (hm : ∀ y ∈ Icc (1/3:ℝ) (2/3), |deriv gate y| ≤ M ∧ |deriv (deriv gate) y| ≤ M)
    (hb : |β| ≤ K) {v d A : ℝ} (hv : v ∈ unitI)
    (h : x-B ∈ Icc (R+1/3) (R+2/3) → v + |d| ≤ A) :
    let y := x-B-R
    reaction g s (v * gate y) - reaction g s v * gate y +
      (2*d*deriv gate y + v*deriv (deriv gate) y) + β*(v*deriv gate y) ≤
        gateCharge x R B (gateConstant L M K * A) := by
  intro y
  unfold gateCharge
  split
  next he =>
    obtain ⟨h₁,h₂⟩ := hm y ⟨by unfold y; linarith [he.1],by unfold y; linarith [he.2]⟩
    have hv₁ : v ≤ A := (le_add_of_nonneg_right (abs_nonneg d)).trans (h he)
    have hd := (le_add_of_nonneg_left hv.1).trans (h he)
    have hw := (mul_le_of_le_one_right hv.1 (gate_range y).2)
    have hr := hl.upper hs (show v*gate y ∈ unitI from
      ⟨mul_nonneg hv.1 (gate_range y).1,hw.trans hv.2⟩)
    have h₃ : d*deriv gate y ≤ A*M := (le_abs_self _).trans (by
      rw [abs_mul]; exact mul_le_mul hd h₁ (abs_nonneg _) (hv.1.trans hv₁))
    have h₄ := (mul_le_mul_of_nonneg_left ((le_abs_self _).trans h₂) hv.1).trans
      (mul_le_mul_of_nonneg_right hv₁ hM.le)
    have h₅ : β*(v*deriv gate y) ≤ K*(A*M) := (le_abs_self _).trans (by
      rw [abs_mul,abs_mul,abs_of_nonneg hv.1]
      exact mul_le_mul hb (mul_le_mul hv₁ h₁ (abs_nonneg _) (hv.1.trans hv₁))
        (mul_nonneg hv.1 (abs_nonneg _)) hK)
    unfold gateConstant
    linarith only [h₃,h₄,h₅,mul_nonneg (hg.react_nonneg hs hv) (gate_range y).1,
      hr.trans (mul_le_mul_of_nonneg_left (hw.trans hv₁) hL.le)]
  next he =>
    have h₁ : ∃ a : ℝ, gate =ᶠ[𝓝 y] (fun _ => a) ∧ (a = 0 ∨ a = 1) := by
      rcases not_and_or.mp (show ¬ (R+1/3 ≤ x-B ∧ x-B ≤ R+2/3) from he) with hh|hh
      · exact ⟨1,(gt_mem_nhds (show y < 1/3 by unfold y; linarith)).mono
          (fun _ h => gate_one (le_of_lt h)),Or.inr rfl⟩
      exact ⟨0,(lt_mem_nhds (show 2/3 < y by unfold y; linarith)).mono
        (fun _ h => gate_zero (le_of_lt h)),Or.inl rfl⟩
    obtain ⟨a,ha,ha'⟩ := h₁
    rw [ha.eq_of_nhds,ha.deriv_eq,ha.deriv.deriv_eq]
    rcases ha' with rfl|rfl <;> simp

end FrontSelection
