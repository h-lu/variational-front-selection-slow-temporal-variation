module

public import Solutions.Support.PicardStrip

/-! # Exponential comparison for the nonlinear heat equation -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {S T L M N t b : ℝ} {F g : Medium} {u w : Field} {v z : Scalar}

def weighted (L : ℝ) (u : Field) : Field := fun t x => Real.exp (L*t)*u t x
def shiftedForce (L T : ℝ) (F : Medium) (u : Field) : Field :=
  weighted L fun t x => L*u t x + F (t/T) (u t x)

lemma StripData.weighted (hu : StripData 0 b M u) (hL : 0 < L) :
    StripData 0 b (Real.exp (L*b)*M) (FrontSelection.weighted L u) := by
  refine ⟨(continuousOn_const.mul continuous_fst.continuousOn).rexp.mul hu.cont,fun t ht x => ?_⟩
  rw [FrontSelection.weighted,abs_mul,abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hL.le))
    (hu.bound _ ht _) (abs_nonneg _) (Real.exp_pos _).le

lemma ReactionLaw.shifted (hF : ReactionLaw S L F) (hT : 0 < T) (hu : StripData 0 (S*T) M u) :
    StripData 0 (S*T) (Real.exp (L*(S*T))*(|L| * M+L)) (shiftedForce L T F u) :=
  ((hu.smul L).add (hF.strip hT hu.cont)).weighted hF.pos

lemma Mild.strip (hu : Mild S T F v u) (hc : JointOn 0 (S*T) u) :
    ∃ M, StripData 0 (S*T) M u := by
  obtain ⟨M,hM⟩ := hu.2.1
  exact ⟨M,hc,fun _ ht => hM _ (Ioc_subset_Icc_self ht)⟩

lemma Mild.weighted_flow (hu : Mild S T F v u) (hc : JointOn 0 (S*T) u)
    (hv : BoundedData M v) (hF : ReactionLaw S L F) (hT : 0 < T) :
    HeatFlow 0 (S*T) v (shiftedForce L T F u) (weighted L u) := by
  obtain ⟨N,hN⟩ := hu.strip hc
  have hm (r : ℝ) : HasDerivAt (fun s => Real.exp (L*s)) (Real.exp (L*r)*L) r := by
    simpa using ((hasDerivAt_id' r).const_mul L).exp
  have he := hu.law.multiplier hv (hF.strip hT hc) hm (hF.shifted hT hN)
    (fun r _ x => by unfold shiftedForce weighted forcing; ring)
  simpa using! he

lemma ReactionLaw.force_le (hF : ReactionLaw S L F) (hT : 0 < T)
    (ht : t ∈ Ioc 0 (S*T)) (x : ℝ) {D : ℝ} (hD : 0 ≤ D)
    (h : weighted L u t x - weighted L w t x ≤ D) :
    shiftedForce L T F u t x - shiftedForce L T F w t x ≤ (2*L)*D := by
  have hs := div_mem_window hT (Ioc_subset_Icc_self ht)
  have he := Real.exp_pos (L*t)
  unfold shiftedForce weighted
  rw [← mul_sub]
  rcases le_total (u t x) (w t x) with hl|hl
  · exact (mul_nonpos_of_nonneg_of_nonpos he.le
      (sub_nonpos.mpr (hF.shifted_mono hs hl))).trans
      (mul_nonneg (mul_pos two_pos hF.pos).le hD)
  have hi := (le_abs_self _).trans (hF.shifted_lip hs (u t x) (w t x))
  rw [abs_of_nonneg (sub_nonneg.mpr hl)] at hi
  apply le_trans (mul_le_mul_of_nonneg_left hi he.le)
  unfold weighted at h
  rw [← mul_sub] at h
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left h (mul_pos two_pos hF.pos).le

lemma Mild.order (hu : Mild S T F v u) (hw : Mild S T F z w)
    (hc : JointOn 0 (S*T) u) (hd : JointOn 0 (S*T) w)
    (hv : BoundedData M v) (hz : BoundedData N z)
    (hF : ReactionLaw S L F) (hT : 0 < T) (hle : ∀ y, v y ≤ z y) :
    ∀ t ∈ Ioc 0 (S*T), ∀ x, u t x ≤ w t x := by
  obtain ⟨A,hA⟩ := hu.strip hc
  obtain ⟨B,hB⟩ := hw.strip hd
  have ha := hF.shifted hT hA
  have hb := hF.shifted hT hB
  have hi : ∀ t ∈ Ioc 0 (S*T), ∀ x, weighted L u t x - weighted L w t x ≤
      |Real.exp (L*(S*T))*A| + |Real.exp (L*(S*T))*B| :=
    fun _ ht x => (le_abs_self _).trans ((abs_sub _ _).trans (add_le_add
      (((hA.weighted hF.pos).bound _ ht x).trans (le_abs_self _))
      (((hB.weighted hF.pos).bound _ ht x).trans (le_abs_self _))))
  have hh : ∀ t ∈ Ioc 0 (S*T), ∀ x, weighted L u t x - weighted L w t x ≤ 0 := by
    refine volterra_zero (u := fun t x => weighted L u t x - weighted L w t x)
      (mul_pos two_pos hF.pos) (add_nonneg (abs_nonneg _) (abs_nonneg _)) hi ?_
    intro D hD he t ht x
    rw [hu.weighted_flow hc hv hF hT _ ht,hw.weighted_flow hd hz hF hT _ ht,
      add_sub_add_comm]
    apply add_le_of_nonpos_of_le (sub_nonpos.mpr
      (hv.heat_mono hz (sub_pos.mpr ht.1) hle x))
    refine potential_cmp ht.1 x (mul_pos two_pos hF.pos) hD
      (fun _ hr => ha.data (open_time ht hr)) (fun _ hr => hb.data (open_time ht hr))
      (gaussian_bound.time_int constant_lag ha ht x) (gaussian_bound.time_int constant_lag hb ht x) ?_
    exact fun _ hr y => hF.force_le hT (open_time ht hr) y (by positivity)
      (he _ (open_time ht hr) y)
  exact fun t ht x => le_of_mul_le_mul_left (sub_nonpos.mp (hh t ht x)) (Real.exp_pos (L*t))

lemma constant_mild (S T : ℝ) (F : Medium) {c : ℝ} (he : ∀ s, F s c = 0) :
    Mild S T F (fun _ => c) (fun _ _ => c) := by
  refine ⟨rfl,⟨|c|,fun _ _ _ => le_rfl⟩,fun _ _ => aemeasurable_const,?_⟩
  intro t ht x
  have hz : source F T (fun _ _ => c) t x = fun _ => 0 := by
    funext r; simp [source,he,heat,heatTerm]
  rw [hz,heat_const ht.1,integral_zero,add_zero]
  exact ⟨(const_data c).heat_int ht.1 _,fun r hr =>
    (const_data (F (r/T) c)).heat_int (sub_pos.mpr hr.2) x,integrable_zero _ _ _,rfl⟩

lemma Mild.range (hu : Mild S T (extendedReaction g) v u)
    (hc : JointOn 0 (S*T) u) (hg : Admissible S g) (hT : 0 < T) (hv : Trace v) :
    InRange S T u := by
  obtain ⟨L,hF⟩ := hg.extension
  intro t ht x
  rcases ht.1.eq_or_lt with h|h
  · subst t; rw [hu.1]; exact hv.2 _
  have ht' : t ∈ Ioc 0 (S*T) := ⟨h,ht.2⟩
  have h₀ := constant_mild S T (extendedReaction g) (c := 0)
    (fun _ => by simp [extendedReaction])
  have h₁ := constant_mild S T (extendedReaction g) (c := 1)
    (fun _ => by simp [extendedReaction])
  exact ⟨h₀.order hu continuousOn_const hc (const_data _) hv.bdd hF hT (fun y => (hv.2 y).1) _ ht' x,
    hu.order h₁ hc continuousOn_const hv.bdd (const_data _) hF hT (fun y => (hv.2 y).2) _ ht' x⟩

lemma Admissible.mild (hg : Admissible S g) (hT : 0 < T) (hv : Trace v) :
    ∃ u, Mild S T (reaction g) v u ∧ InRange S T u ∧ JointOn 0 (S*T) u := by
  obtain ⟨L,hF⟩ := hg.extension
  obtain ⟨u,hu,hc⟩ := Picard.exists_mild hv hF hT
  have hr := hu.range hc hg hT hv
  exact ⟨u,hu.original hr,hr,hc⟩

end FrontSelection
