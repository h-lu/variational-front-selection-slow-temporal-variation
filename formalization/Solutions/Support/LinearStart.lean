module

public import Solutions.Support.SineResidual

/-! # Initializing a moving sine trial from rough data -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {S T r b h h' m p v R N δ x₀ x M t : ℝ} {g : Medium} {w f : Scalar} {u : Field}

lemma Trace.seed_from_profile (hv : Trace (u t)) (hc : Continuous f) (hR : 0 < R)
    (h : ∀ z ∈ Icc x (x+R), f (z-x) ≤ u t z) :
    Seed u t x R (∫ z in (0:ℝ)..R, f z) := by
  have hl : x ≤ x+R := le_add_of_nonneg_right hR.le
  have hi : Continuous (fun z => f (z-x)) := hc.comp (continuous_id.sub continuous_const)
  have h₁ := intervalIntegral.integral_mono_on hl (hi.intervalIntegrable _ _)
    (hv.intervalIntegrable _ _) h
  rw [intervalIntegral.integral_comp_sub_right,sub_self,add_sub_cancel_left] at h₁
  exact h₁.trans (intervalIntegral.integral_mono_interval (sub_le_self _ hR.le) hl le_rfl
    (Eventually.of_forall fun z => (hv.2 z).1) (hv.intervalIntegrable _ _))

lemma LowerSolution.later {a : ℝ} (hl : LowerSolution g T r b u) (h : r ≤ a) :
    LowerSolution g T a b u :=
  ⟨hl.joint.mono (prod_mono (Icc_subset_Icc_left h) Subset.rfl),
    fun _ ht => hl.upper _ (Icc_subset_Icc_left h ht),
    fun _ ht => hl.local_pde _ (Ioo_subset_Ioo_left h ht)⟩

lemma amp_first (hg : Admissible S g) (hT : 0 < T) (ht : 1 ≤ S*T)
    (hM : ∀ s ∈ Icc 0 S, growth g s ≤ M) (hh : h' < h) (hδ : 0 < δ) (p : ℝ) :
    chordAmp (growth g) T 0 h p δ 1 ≤ δ*Real.exp M*Real.exp (-T*h') := by
  have h₁ := div_mem_window hT (show (1:ℝ) ∈ Icc 0 (S*T) from ⟨zero_le_one,ht⟩)
  have hi := window_integrable hg.growth_continuous (left_mem_Icc.mpr hg.1.le) h₁
  have h₂ := intervalIntegral.integral_mono_on h₁.1 hi (intervalIntegrable_const (c := M))
    (fun s hs => hM s (Icc_subset_Icc_right h₁.2 hs))
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero] at h₂
  have h₃ : T*primitive (growth g) (1/T) ≤ M :=
    (mul_le_mul_of_nonneg_left h₂ hT.le).trans_eq (by field_simp)
  rw [chordAmp,mul_assoc,← Real.exp_add,primitive_zero,sub_zero,sub_zero]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
    linarith only [h₃,mul_lt_mul_of_pos_left hh hT,
      mul_nonneg hT.le (mul_nonneg (sq_nonneg p) h₁.1)])) hδ.le

def startRadius (v N R : ℝ) := v + N + R + 1

lemma Parabolic.sine_start (q : Parabolic S T g w u)
    (hr : 0 ≤ r) (hb : b ≤ S) (ht : r*T+1 ≤ b*T)
    (hh : 0 ≤ h) (hp : Chord (growth g) r b h p) (hv : 0 < v)
    (hR : 0 < R) (hδ : 0 < δ)
    (h₁ : δ ≤ kernel 1 (startRadius v N R)*m)
    (hM : ∀ s ∈ Icc 0 S, growth g s ≤ M)
    (h₂ : δ*Real.exp M ≤ kernel 1 (startRadius v N R))
    (hi : (h = 0 ∧ Seed u (r*T) x₀ R m) ∨
      (r = 0 ∧ h' < h ∧ Real.exp (-T*h') ≤ ∫ x in x₀..(x₀+1), w x)) (x : ℝ) :
    sineTrial (growth g) T r h p v N δ x₀ (r*T+1) x ≤ u (r*T+1) x := by
  have hT := q.scale
  have ha : r*T+1 ∈ Ioc (r*T) (S*T) :=
    ⟨lt_add_one _,ht.trans (mul_le_mul_of_nonneg_right hb hT.le)⟩
  have hr' : r*T ∈ Icc 0 (S*T) := ⟨mul_nonneg hr hT.le,ha.1.le.trans ha.2⟩
  have h₀ := q.range (r*T+1) ⟨hr'.1.trans ha.1.le,ha.2⟩ x
  rw [sine_travel,travel]
  have hA := hp.amp_range hT hh hδ ⟨ha.1.le,ht⟩
  by_cases hz : x-originAt v x₀ (r*T) (r*T+1) ∈ Ioo 0 N
  case neg =>
    rw [sineProfile,ite_eq_right hz,mul_zero]
    exact h₀.1
  apply le_trans (mul_le_of_le_one_right hA.1.le (sine_unit hv.le N _).2)
  simp only [originAt,add_sub_cancel_left,mul_one] at hz
  rcases hi with hi|⟨rfl,hg,hi⟩
  · have he := q.seed_le hr' ha (by linarith) hi.2 (D := startRadius v N R) (x := x)
      (fun z hz' => abs_le.mpr (by
        unfold startRadius
        constructor <;> linarith only [hz.1,hz.2,hz'.1,hz'.2,hv,hR]))
    rw [add_sub_cancel_left] at he
    exact hA.2.trans (h₁.trans he)
  simp only [zero_mul,zero_add] at ha ⊢
  have he := q.seed_le (left_mem_Icc.mpr (zero_le_one.trans ha.2)) ha
    (show x₀ ≤ x₀+1 by linarith) (by rw [q.mild.1]; exact hi : Real.exp (-T*h') ≤ _)
    (D := startRadius v N R) (x := x)
    (fun z hz' => abs_le.mpr (by
      unfold startRadius
      constructor <;> linarith only [hz.1,hz.2,hz'.1,hz'.2,hv,hR]))
  rw [sub_zero] at he
  exact (amp_first q.adm hT ha.2 hM hg hδ p).trans
    ((mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le).trans he)

lemma linear_seed_proof : LinearSeed := by
  intro S g hg r hr b hb h hh p hp v hv R hR m hm h'
  obtain ⟨C,hC,hc'⟩ := hg.linear_error
  obtain ⟨N,hN,hn⟩ := (sine_parameters hv C).exists
  obtain ⟨M,_,hM⟩ := field_bound hg.continuous
  have hM' (s : ℝ) (hs : s ∈ Icc 0 S) : growth g s ≤ M :=
    (le_abs_self _).trans (hM s hs 0 (left_mem_Icc.mpr zero_le_one))
  have hk := kernel_pos zero_lt_one (startRadius v N R)
  obtain ⟨δ,⟨hδ,he⟩,_,hd⟩ := (hn.and (eventually_mem_set.mpr
    (Ioo_mem_nhdsGT (lt_min (mul_pos hk hm) (div_pos hk (Real.exp_pos M)))))).exists
  obtain ⟨hd₁,hd₂⟩ := lt_min_iff.mp hd
  let f := fun z => δ*sineProfile v N z
  have hc : Continuous f := continuous_const.mul (sine_cont v hN)
  have hm' : 0 < ∫ z in (0:ℝ)..N, f z :=
    intervalIntegral.integral_pos hN hc.continuousOn
      (fun z _ => mul_nonneg hδ.1.le (sine_unit hv.1.le N z).1)
      ⟨N/2,⟨(half_pos hN).le,(half_lt_self hN).le⟩,
        mul_pos hδ.1 (sine_pos v ⟨half_pos hN,half_lt_self hN⟩)⟩
  refine ⟨N,hN,_,hm',?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (1/(b-r))] with T hT ht
    w u hw hu x₀ hi
  have q := hu.regular hg hT hw
  rw [div_le_iff₀' (sub_pos.mpr hb.1)] at ht
  have ht' : r*T+1 ≤ b*T := by linarith only [ht]
  have hd' := q.sine_start hr.1 hb.2 ht' hh hp hv.1 hR hδ.1 hd₁.le hM'
    ((le_div_iff₀ (Real.exp_pos _)).mp hd₂.le) hi
  have hu' := (sine_lower hg hc' hC hT hr.1 hb.2 hh hp hv.1 hN hδ he x₀).later
    (show r*T ≤ r*T+1 from (lt_add_one _).le)
  have hb' : b*T ≤ S*T := mul_le_mul_of_nonneg_right hb.2 hT.le
  have hpos := mul_nonneg hr.1 hT.le
  apply (q.trace ⟨(add_nonneg hpos zero_le_one).trans ht',hb'⟩).seed_from_profile hc hN
  intro z _
  have hle := hu'.compare q (add_pos_of_nonneg_of_pos hpos one_pos) hb' hd'
    (right_mem_Icc.mpr ht') z
  rw [sine_travel,travel,hp.amp_last hT,originAt,
    show v*(b*T-r*T) = v*T*(b-r) by ring] at hle
  exact hle

end FrontSelection
