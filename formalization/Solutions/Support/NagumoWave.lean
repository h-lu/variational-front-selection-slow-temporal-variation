module

public import Solutions.Support.AffineMedium
public import Solutions.Support.ClosedEvolution

/-! # Exact Nagumo wave in physical coordinates -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

namespace Nagumo

lemma pos : 0 < qN := by unfold qN; positivity
lemma square : qN^2 = 1/2 := by norm_num [qN,div_pow]
lemma twice : 2*qN^2 = 1 := by rw [square]; norm_num
lemma reciprocal : 1/qN = 2*qN := by
  rw [div_eq_iff pos.ne']
  nlinarith [square]

@[simp] lemma growth_eq : growth nagumo = fun s => s := by ext; simp [growth,nagumo]

lemma medium : GlobalMedium nagumo := by
  intro S hS
  have he : nagumo = (fun s u => s + 1*u) := by ext; simp [nagumo]
  rw [he]
  exact affine_admissible (a := id) (b := fun _ => 1) hS (fun _ hs => hs.1)
    (fun _ _ => one_pos) (right_mem_Ioc.mpr zero_lt_one) one_pos
    (fun s _ r _ => by simp)

variable {S s T : ℝ}

lemma cubic (hs : 0 ≤ s) : BranchAt nagumo s qN ∧ Wave nagumo s (qN+s/qN) nagumoWave := by
  obtain ⟨h₁,h₂,_⟩ := (medium.frozen_at hs).cubic pos (a := s)
    (fun _ _ => by simp [nagumo,twice])
  exact ⟨h₁,h₂⟩

lemma branch (S : ℝ) : Branch S nagumo (fun _ => qN) :=
  ⟨continuousOn_const,fun _ hs => (cubic hs.1).1⟩

lemma crossing (hS : 1/2 < S) : FrozenCrossing S (growth nagumo) (fun _ => qN) (1/2) := by
  rw [growth_eq]
  exact ⟨⟨by norm_num,hS⟩,square.symm,fun _ hs => hs.2.trans_eq square.symm,
    fun _ hs => square.trans_lt hs.1⟩

lemma derivC (s : ℝ) : HasDerivAt nagumoC (qN + s/qN) s := by
  have := pos
  convert! ((hasDerivAt_id' s).const_mul qN).add
    (((hasDerivAt_id' s).pow 2).div_const (2*qN)) using 1
  field_simp
  ring

lemma wave_cont : Continuous nagumoWave := (cubic (le_refl 0)).2.2.1.continuous

lemma translates (hS : 0 < S) (hT : 0 < T) :
    Solves S T nagumo nagumoWave (translating T) := by
  have hw : Trace nagumoWave := ⟨wave_cont.aemeasurable,fun _ => logistic_unit _⟩
  have hi : translating T 0 = nagumoWave := by ext; simp [translating,nagumoC]
  refine ClosedEvolution.solves ⟨?_,fun _ _ _ => logistic_unit _,?_,?_⟩
    (medium _ hS) hT hi hw wave_cont
  · have hc : Continuous nagumoC := continuous_iff_continuousAt.mpr
      fun _ => (derivC _).continuousAt
    exact (wave_cont.comp (continuous_snd.sub (continuous_const.mul
      (hc.comp (continuous_fst.div_const T))))).continuousOn
  · intro t ht
    exact (cubic (div_nonneg ht.1.le hT.le)).2.2.1.comp (contDiff_id.sub contDiff_const)
  intro t ht x
  let z := x - T*nagumoC (t/T)
  have hf := (cubic (div_nonneg ht.1.le hT.le)).2
  have hd : HasDerivAt (fun t => x - T*nagumoC (t/T)) (-(qN+(t/T)/qN)) t := by
    convert! (((derivC (t/T)).comp t ((hasDerivAt_id' t).div_const T)).const_mul T).const_sub x
      using 1
    field_simp
  have he : dxx (translating T) t x = deriv (deriv nagumoWave) z := by
    unfold dxx dx translating
    simp only [deriv_comp_sub_const,z]
  rw [he]
  convert! (has_first (hf.2.1.contDiffAt (x := z))).comp t hd using 1
  change deriv (deriv nagumoWave) z + reaction nagumo (t/T) (nagumoWave z) = _
  linarith only [hf.2.2.2.2.2 z]

end Nagumo

end FrontSelection
