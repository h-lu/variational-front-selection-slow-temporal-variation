module

public import Solutions.Support.ExteriorTrial
public import Solutions.Support.HeatMultiplier

/-! # The exact inhomogeneous remainder after the last linear heat evolution -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {S T s t h M C : ℝ} {A v : Scalar} {u : Field} {g : Medium}

lemma growth_extension (hS : 0 < S) (h : ContinuousOn A (Icc 0 S)) :
    ∃ a : Scalar, Continuous a ∧ EqOn a A (Icc 0 S) ∧
      EqOn (primitive a) (primitive A) (Icc 0 S) := by
  let a := fun t => A (max 0 (min S t))
  have he : EqOn a A (Icc 0 S) := by
    intro t ht
    unfold a
    rw [min_eq_right ht.2,max_eq_right ht.1]
  refine ⟨a,h.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
    (fun _ => ⟨le_max_left _ _,max_le hS.le (min_le_left _ _)⟩),he,?_⟩
  exact fun t ht => integral_congr_inside ht.1 (fun _ hz =>
    he (Icc_subset_Icc_right ht.2 (Ioo_subset_Icc_self hz)))

lemma growth_factor (hT : 0 < T) (hS : 0 < S) (ha : ContinuousOn A (Icc 0 S)) (s : ℝ) :
    ∃ m m' : Scalar, (∀ t, HasDerivAt m (m' t) t) ∧ ∀ t ∈ Icc 0 (S*T),
      m t = Real.exp (T*(primitive A s-primitive A (t/T))) ∧ m' t = -A (t/T)*m t := by
  obtain ⟨a,hc,he,hi⟩ := growth_extension hS ha
  let m := fun t => Real.exp (T*(primitive A s-primitive a (t/T)))
  refine ⟨m,fun t => -a (t/T)*m t,?_,?_⟩
  · intro t
    have hd : HasDerivAt (primitive a) (a (t/T)) (t/T) :=
      intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
        (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
    convert! (((hd.comp t ((hasDerivAt_id' t).div_const T)).const_sub
      (primitive A s)).const_mul T).exp using 1
    simp only [Function.comp_apply,m]
    field_simp
  intro t ht
  exact ⟨by unfold m; rw [hi (div_mem_window hT ht)],by dsimp only; rw [he (div_mem_window hT ht)]⟩

lemma prim_increment {q : ℝ} (ha : ContinuousOn A (Icc 0 S))
    (hb : ∀ z ∈ Icc 0 S, A z ≤ M)
    (hs : s ∈ Icc 0 S) (hq : q ∈ Icc 0 s) :
    primitive A s - primitive A q ≤ M*(s-q) := by
  have hq' := Icc_subset_Icc_right hs.2 hq
  have he := intervalIntegral.integral_mono_on hq.2 (window_integrable ha hq' hs)
    (intervalIntegrable_const (c := M)) (fun z hz => hb _ (Icc_subset_Icc hq.1 hs.2 hz))
  rwa [intervalIntegral.integral_const,smul_eq_mul,mul_comm,
    ← primitive_sub ha hq' hs] at he

namespace Parabolic

variable (p : Parabolic S T g v u)
include p

lemma final_remainder (hs : s ∈ Ioc 0 S) (hh : h ∈ Ioo 0 s)
    (hm : 0 ≤ M) (hM : ∀ z ∈ Icc 0 S, growth g z ≤ M)
    (hr : LinearRemainder S g C) :
    let a := (s-h)*T
    let b := s*T
    ∃ w N, StripData a b N w ∧
      (∀ t ∈ Ioc a b, ∀ x, |w t x| ≤ Real.exp (T*(M*h))*(C*(u t x)^2)) ∧
      ∀ x, DifferentiableAt ℝ (lastHeat (growth g) u T s h) x ∧
        u b x - lastHeat (growth g) u T s h x = potential kernel a w b x ∧
        dx u b x - deriv (lastHeat (growth g) u T s h) x = potential (dx kernel) a w b x := by
  intro a b
  have hT := p.scale
  have ha : 0 < a := mul_pos (sub_pos.mpr hh.2) hT
  have hab : a < b := mul_lt_mul_of_pos_right (sub_lt_self _ hh.1) hT
  have hb : b ≤ S*T := mul_le_mul_of_nonneg_right hs.2 hT.le
  have ha' : a ∈ Ioo 0 (S*T) := ⟨ha,hab.trans_le hb⟩
  have hab' : b ∈ Ioc a b := right_mem_Ioc.mpr hab
  have hsub : Ioc a b ⊆ Icc 0 (S*T) := fun _ ht => ⟨ha.le.trans ht.1.le,ht.2.trans hb⟩
  have hcont := p.adm.growth_continuous
  obtain ⟨m,m',hd,he⟩ := growth_factor hT p.adm.1 hcont s
  have hmc := continuous_iff_continuousAt.mpr (fun t => (hd t).continuousAt)
  let w := fun t x => m t*(reaction g (t/T) (u t x) - growth g (t/T)*u t x)
  have hw (t) (ht : t ∈ Ioc a b) (x) :
      |w t x| ≤ Real.exp (T*(M*h))*(C*(u t x)^2) := by
    have hi := physical_closed hT (Ioc_subset_Icc_self ht)
    have hj := div_mem_window hT (hsub ht)
    have hk := prim_increment hcont hM (Ioc_subset_Icc_self hs) (show t/T ∈ Icc 0 s from ⟨hj.1,hi.2⟩)
    unfold w
    rw [abs_mul,(he _ (hsub ht)).1,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hk.trans
      (mul_le_mul_of_nonneg_left (by linarith only [hi.1]) hm)) hT.le))
      (hr _ hj _ (p.range _ (hsub ht) _)) (abs_nonneg _) (Real.exp_pos _).le
  obtain ⟨N,hN⟩ := p.path.force a ha'
  have hF : StripData a b N (forcing (reaction g) T u) :=
    ⟨ContinuousOn.mono hN.cont (prod_mono (Ioc_subset_Ioc_right hb) Subset.rfl),
      fun t ht => hN.bound t (Ioc_subset_Ioc_right hb ht)⟩
  have hW : StripData a b (Real.exp (T*(M*h))*|C|) w := by
    have hc : JointOn a b u := ContinuousOn.mono p.joint (prod_mono (Ioc_subset_Ioc ha.le hb) Subset.rfl)
    have hc' : JointOn a b (fun t _ => growth g (t/T)) :=
      hcont.comp (continuous_fst.continuousOn.div_const _) (fun _ ht => div_mem_window hT (hsub ht.1))
    refine ⟨(hmc.comp continuous_fst).continuousOn.mul
      (ContinuousOn.sub hF.cont (ContinuousOn.mul hc' hc)),fun t ht x => (hw t ht x).trans ?_⟩
    have hx := p.range _ (hsub ht) x
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)).trans
      (mul_le_of_le_one_right (abs_nonneg _) (by nlinarith [hx.1,hx.2]))) (Real.exp_pos _).le
  have hflow : HeatFlow a b (u a) (forcing (reaction g) T u) u :=
    fun _ ht => p.path.start a ha' _ (Ioc_subset_Ioc_right hb ht)
  have hv := (p.trace (Ioo_subset_Icc_self ha')).bdd
  have hf := hflow.multiplier hv hF hd hW (fun t ht x => by
    rw [(he t (hsub ht)).2]; unfold w forcing; ring)
  refine ⟨w,_,hW,hw,fun x => ?_⟩
  have hlag : b-a = h*T := by unfold a b; ring
  have hE : u b = fun y => lastHeat (growth g) u T s h y + potential kernel a w b y := by
    funext y
    have hh' := hf _ hab' y
    dsimp only at hh'
    rw [(he b (hsub hab')).1,(he a (Ioo_subset_Icc_self ha')).1,heat_smul,hlag] at hh'
    simpa only [b,a,mul_div_cancel_right₀ _ hT.ne',sub_self,mul_zero,Real.exp_zero,one_mul]
      using! hh'
  have hL := (hv.heat_dx (mul_pos hh.1 hT) x).const_mul
    (Real.exp (T*(primitive (growth g) s - primitive (growth g) (s-h))))
  have hL' : DifferentiableAt ℝ (lastHeat (growth g) u T s h) x := hL.differentiableAt
  refine ⟨hL',by rw [hE]; simp,?_⟩
  rw [dx,hE]
  exact sub_eq_iff_eq_add'.mpr (hL'.hasDerivAt.add (potential_dx hW hab' x)).deriv

end Parabolic

end FrontSelection
