module

public import Solutions.Support.InteriorBounds

/-! # One-sided comparison with heat evolution over each lag -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {a b M N L K r t : ℝ} {u w z f : Field} {v V : Scalar}

lemma StripData.sub (hu : StripData a b M u) (hw : StripData a b N w) :
    StripData a b (M+N) (fun s y => u s y - w s y) :=
  ⟨ContinuousOn.sub hu.cont hw.cont,fun _ ht => ((hu.data ht).sub (hw.data ht)).bound⟩

lemma HeatFlow.sub (hu : HeatFlow a b v f u) (hz : HeatFlow a b V w z)
    (hv : BoundedData M v) (hV : BoundedData N V)
    (hf : StripData a b L f) (hw : StripData a b K w) :
    HeatFlow a b (fun x => v x - V x) (fun s y => f s y - w s y) (fun t x => u t x - z t x) := by
  intro t ht x
  have hi := gaussian_bound.time_int constant_lag hf ht x
  have hj := gaussian_bound.time_int constant_lag hw ht x
  dsimp only
  rw [hu _ ht,hz _ ht,hv.heat_sub hV (sub_pos.mpr ht.1),add_sub_add_comm]
  unfold potential
  rw [← integral_sub hi hj]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  exact ((hf.data (open_time ht hr)).heat_sub (hw.data (open_time ht hr))
    (sub_pos.mpr hr.2) x).symm

lemma potential_nonneg (k : Field) (a t : ℝ) (x : ℝ)
    (hk : ∀ s > 0, ∀ y, 0 ≤ k s y)
    (hw : ∀ r ∈ Ioo a t, ∀ y, 0 ≤ w r y) : 0 ≤ potential k a w t x := by
  apply setIntegral_nonneg measurableSet_Ioo
  exact fun _ hr => integral_nonneg fun y =>
    mul_nonneg (hk _ (sub_pos.mpr hr.2) _) (hw _ hr _)

lemma potential_sign (a t : ℝ) (x : ℝ)
    (hw : ∀ r ∈ Ioo a t, ∀ y, w r y ≤ 0) : potential kernel a w t x ≤ 0 := by
  apply integral_nonpos_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  exact integral_nonpos fun y => mul_nonpos_of_nonneg_of_nonpos (kernel_nonneg _ _) (hw _ hr _)

lemma StripData.exponential (hu : StripData a b M u) (ha : 0 ≤ a) (L : ℝ) :
    StripData a b (Real.exp (|L| * b)*M) (FrontSelection.weighted L u) := by
  refine ⟨(continuousOn_const.mul continuous_fst.continuousOn).rexp.mul hu.cont,fun t ht x => ?_⟩
  rw [FrontSelection.weighted,abs_mul,abs_of_pos (Real.exp_pos _)]
  apply mul_le_mul _ (hu.bound _ ht _) (abs_nonneg _) (Real.exp_pos _).le
  exact Real.exp_le_exp.mpr (mul_le_mul (le_abs_self _) ht.2
    (ha.trans ht.1.le) (abs_nonneg _))

lemma HeatFlow.exp (hu : HeatFlow a b v w u)
    (hv : BoundedData M v) (hw : StripData a b N w)
    (hc : StripData a b K u) (ha : 0 ≤ a) (L : ℝ) :
    HeatFlow a b (fun y => Real.exp (L*a)*v y)
      (weighted L (fun s y => L*u s y + w s y)) (weighted L u) := by
  have hm (r : ℝ) : HasDerivAt (fun s => Real.exp (L*s)) (Real.exp (L*r)*L) r := by
    simpa using ((hasDerivAt_id' r).const_mul L).exp
  exact hu.multiplier hv hw hm (((hc.smul L).add hw).exponential ha L)
    (fun r _ x => by unfold weighted; ring)

/-- A bounded solution controlled by a linear growth bound relative to itself. -/
structure RelativeFlow (b L : ℝ) (w u : Field) : Prop where
  pos : 0 < L
  joint : JointOn 0 b u
  trace : ∀ r ∈ Icc 0 b, Trace (u r)
  force : StripData 0 b L w
  rel : ∀ r ∈ Ioc 0 b, ∀ y, |w r y| ≤ L*u r y
  law : HeatFlow 0 b (u 0) w u

namespace RelativeFlow

variable (h : RelativeFlow b L w u)
include h

lemma data : StripData 0 b 1 u :=
  ⟨h.joint,fun _ ht => (h.trace _ (Ioc_subset_Icc_self ht)).bdd.bound⟩

lemma start (hr : r ∈ Icc 0 b) : HeatFlow r b (u r) w u := by
  rcases hr.1.eq_or_lt with h₀|h₀
  · subst r; exact h.law
  exact h.law.restart (h.trace _ ⟨le_rfl,h₀.le.trans hr.2⟩).bdd h.force ⟨h₀,hr.2⟩

lemma lower (hr : 0 ≤ r) (ht : t ∈ Ioc r b) (x : ℝ) :
    heat (t-r) (u r) x ≤ Real.exp (L*(t-r))*u t x := by
  have hr' : r ∈ Icc 0 b := ⟨hr,ht.1.le.trans ht.2⟩
  have hf := (h.start hr').exp (h.trace _ hr').bdd (h.force.mono hr) (h.data.mono hr) hr L
  have he := hf t ht x
  rw [weighted,heat_smul] at he
  rw [mul_sub,Real.exp_sub,div_mul_eq_mul_div,le_div_iff₀ (Real.exp_pos _),mul_comm,he]
  apply le_add_of_nonneg_right
  apply potential_nonneg _ _ _ _ (fun _ _ => kernel_nonneg _)
  intro s hs y
  have hi := h.rel s ⟨hr.trans_lt hs.1,hs.2.le.trans ht.2⟩ y
  exact mul_nonneg (Real.exp_pos _).le (by linarith [neg_le_abs (w s y)])

lemma upper (hr : 0 ≤ r) (ht : t ∈ Ioc r b) (x : ℝ) :
    u t x ≤ Real.exp (L*(t-r))*heat (t-r) (u r) x := by
  have hr' : r ∈ Icc 0 b := ⟨hr,ht.1.le.trans ht.2⟩
  have hf := (h.start hr').exp (h.trace _ hr').bdd (h.force.mono hr) (h.data.mono hr) hr (-L)
  have he := hf t ht x
  rw [weighted,heat_smul] at he
  rw [show L*(t-r) = -L*r-(-L*t) by ring,Real.exp_sub,div_mul_eq_mul_div,
    le_div_iff₀ (Real.exp_pos _),mul_comm,he]
  apply add_le_of_nonpos_right
  apply potential_sign
  intro s hs y
  have hi := h.rel s ⟨hr.trans_lt hs.1,hs.2.le.trans ht.2⟩ y
  exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [le_abs_self (w s y)])

end RelativeFlow

variable {S T : ℝ} {g : Medium}

lemma Parabolic.trace (h : Parabolic S T g v u) (ht : t ∈ Icc 0 (S*T)) : Trace (u t) :=
  ⟨h.mild.2.2.1 t ht,h.range t ht⟩

lemma Parabolic.ext_force (h : Parabolic S T g v u) (hF : ReactionLaw S L (extendedReaction g)) :
    StripData 0 (S*T) L (forcing (reaction g) T u) := by
  have he : ∀ t ∈ Ioc 0 (S*T), ∀ x,
      forcing (reaction g) T u t x = forcing (extendedReaction g) T u t x :=
    fun _ ht x => (extended_eq g _ (h.range _ (Ioc_subset_Icc_self ht) x)).symm
  have hw := hF.strip h.scale h.joint
  refine ⟨ContinuousOn.congr hw.cont (fun _ hp => he _ hp.1 _),fun t ht x => ?_⟩
  rw [he _ ht]
  exact hw.bound _ ht _

lemma Parabolic.difference (p : Parabolic S T g v u) (q : Parabolic S T g V z)
    (hF : ReactionLaw S L (extendedReaction g)) (hle : ∀ x, V x ≤ v x) :
    RelativeFlow (S*T) L (fun s y => forcing (reaction g) T u s y - forcing (reaction g) T z s y)
      (fun s y => u s y - z s y) := by
  have ho (r : ℝ) (hr : r ∈ Icc 0 (S*T)) (x : ℝ) : z r x ≤ u r x := by
    rcases hr.1.eq_or_lt with h|h
    · subst r; rw [p.mild.1,q.mild.1]; exact hle x
    exact (q.mild.extended q.range).order (p.mild.extended p.range)
      q.joint p.joint q.initial.bdd p.initial.bdd hF p.scale hle r ⟨h,hr.2⟩ x
  have hi : ∀ r ∈ Ioc 0 (S*T), ∀ y,
      |forcing (reaction g) T u r y - forcing (reaction g) T z r y| ≤ L*(u r y - z r y) := by
    intro r hr y
    have hr' := Ioc_subset_Icc_self hr
    have hl := hF.lip _ (div_mem_window p.scale hr') (u r y) (z r y)
    rw [extended_eq _ _ (p.range _ hr' _),extended_eq _ _ (q.range _ hr' _),
      abs_of_nonneg (sub_nonneg.mpr (ho _ hr' y))] at hl
    exact hl
  have htr (r : ℝ) (hr : r ∈ Icc 0 (S*T)) : Trace (fun x => u r x-z r x) :=
    ⟨(p.trace hr).1.sub (q.trace hr).1,fun x => ⟨sub_nonneg.mpr (ho _ hr x),
      (sub_le_self _ (q.range r hr x).1).trans (p.range r hr x).2⟩⟩
  refine ⟨hF.pos,ContinuousOn.sub p.joint q.joint,htr,
    ⟨((p.ext_force hF).sub (q.ext_force hF)).cont,fun r hr y => ?_⟩,hi,?_⟩
  · exact (hi _ hr _).trans (mul_le_of_le_one_right hF.pos.le
      ((htr _ (Ioc_subset_Icc_self hr)).2 y).2)
  simp only [p.mild.1,q.mild.1]
  exact p.mild.law.sub q.mild.law p.initial.bdd q.initial.bdd (p.ext_force hF) (q.ext_force hF)

lemma Parabolic.constant (hg : Admissible S g) (hT : 0 < T) {c : ℝ} (hc : c ∈ unitI)
    (he : ∀ s, reaction g s c = 0) :
    Parabolic S T g (fun _ => c) (fun _ _ => c) :=
  ⟨hg,hT,⟨aemeasurable_const,fun _ => hc⟩,constant_mild S T _ he,fun _ _ _ => hc,continuousOn_const⟩

lemma Parabolic.relative (p : Parabolic S T g v u) (hF : ReactionLaw S L (extendedReaction g)) :
    RelativeFlow (S*T) L (forcing (reaction g) T u) u := by
  have q := Parabolic.constant p.adm p.scale (left_mem_Icc.mpr zero_le_one) (reaction_zero g)
  simpa [forcing] using! p.difference q hF (fun x => (p.initial.2 x).1)

lemma Parabolic.complement (p : Parabolic S T g v u) (hF : ReactionLaw S L (extendedReaction g)) :
    RelativeFlow (S*T) L (fun s y => -reaction g (s/T) (u s y)) (fun s y => 1-u s y) := by
  have q := Parabolic.constant p.adm p.scale (right_mem_Icc.mpr zero_le_one) (reaction_one g)
  simpa [forcing] using! q.difference p hF (fun x => (p.initial.2 x).2)

end FrontSelection
