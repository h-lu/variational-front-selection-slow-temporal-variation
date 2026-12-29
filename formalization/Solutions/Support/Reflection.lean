module

public import Solutions.Support.MeasuredPotential

/-! # Odd and even reflection for measurable Dirichlet data -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

def oddPart (v : Scalar) (x : ℝ) :=
  (Ioi 0).indicator v x - (Ioi 0).indicator v (-x)

def evenPart (v : Scalar) (x : ℝ) := v |x|

structure HalfData (M : ℝ) (v : Scalar) : Prop where
  meas : AEMeasurable v (volume.restrict (Ioi 0))
  bound : ∀ x > 0, |v x| ≤ M

variable {a b M N t x : ℝ} {u w : Field} {v f g : Scalar}

lemma oddPart_pos (v : Scalar) (hx : 0 < x) : oddPart v x = v x := by
  simp [oddPart,hx,not_lt.mpr hx.le]

@[simp] lemma oddPart_neg (v : Scalar) (x : ℝ) : oddPart v (-x) = -oddPart v x := by
  simp [oddPart]

@[simp] lemma oddPart_zero (v : Scalar) : oddPart v 0 = 0 := by simp [oddPart]

lemma evenPart_pos (v : Scalar) (hx : 0 < x) : evenPart v x = v x := by
  rw [evenPart,abs_of_pos hx]

@[simp] lemma evenPart_neg (v : Scalar) (x : ℝ) : evenPart v (-x) = evenPart v x := by
  simp [evenPart]

lemma reflected_bound (h : ∀ x > 0, |f x| ≤ M) : ∀ x, |oddPart f x| ≤ M := by
  intro x
  rcases lt_trichotomy x 0 with hx|hx|hx
  · rw [← neg_neg x,oddPart_neg,oddPart_pos _ (neg_pos.mpr hx),abs_neg]
    exact h _ (neg_pos.mpr hx)
  · rw [hx,oddPart_zero,abs_zero]
    exact (abs_nonneg _).trans (h _ one_pos)
  rw [oddPart_pos _ hx]
  exact h _ hx

lemma HalfData.odd (hv : HalfData M v) : BoundedData M (oddPart v) := by
  have hm := (aemeasurable_indicator_iff measurableSet_Ioi).mpr hv.meas
  exact ⟨hm.sub (hm.comp_quasiMeasurePreserving
    (Measure.measurePreserving_neg _).quasiMeasurePreserving),reflected_bound hv.bound⟩

lemma MeasStrip.odd (hw : MeasStrip a b M w) :
    MeasStrip a b M (fun t => oddPart (w t)) := by
  refine ⟨?_,fun t ht => reflected_bound fun x _ => hw.bound _ ht x⟩
  obtain ⟨v,hv,h⟩ := hw.meas
  have hm : Measurable (fun p : ℝ × ℝ => (Ioi 0).indicator (v p.1) p.2) :=
    hv.indicator (measurable_snd measurableSet_Ioi)
  refine ⟨fun t => oddPart (v t),hm.sub (hm.comp (measurable_fst.prodMk measurable_snd.neg)),?_⟩
  exact fun _ ht => congrArg oddPart (h ht)

lemma MeasStrip.even (hw : MeasStrip a b M w) :
    MeasStrip a b M (fun t => evenPart (w t)) := by
  obtain ⟨v,hv,h⟩ := hw.meas
  exact ⟨⟨fun t => evenPart (v t),hv.comp (measurable_fst.prodMk continuous_snd.abs.measurable),
    fun _ ht => congrArg evenPart (h ht)⟩,fun t ht x => hw.bound _ ht _⟩

lemma reflect_integral (hf : Integrable f) (he : ∀ y > 0, f y + f (-y) = g y) :
    IntegrableOn g (Ioi 0) ∧ (∫ y, f y) = ∫ y in Ioi 0, g y := by
  have hh : EqOn (fun y => f y + f (-y)) g (Ioi 0) := fun _ hy => he _ hy
  refine ⟨IntegrableOn.congr_fun (hf.add hf.comp_neg).integrableOn hh measurableSet_Ioi,?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi hh,integral_add hf.integrableOn hf.comp_neg.integrableOn,
    integral_comp_neg_Ioi,neg_zero,← compl_Ioi]
  exact (integral_add_compl measurableSet_Ioi hf).symm

lemma heat_odd (hv : HalfData M v) (ht : 0 < t) (x : ℝ) :
    IntegrableOn (fun y => dirichlet t x y * v y) (Ioi 0) ∧
    heat t (oddPart v) x = ∫ y in Ioi 0, dirichlet t x y * v y := by
  refine reflect_integral (hv.odd.heat_int ht x) (fun y hy => ?_)
  rw [heatTerm,heatTerm,oddPart_neg,oddPart_pos _ hy,dirichlet,sub_neg_eq_add]
  ring

lemma dirichlet_deriv (t x y : ℝ) :
    deriv (dirichlet t x) y = -(dx kernel t (x-y) + dx kernel t (x+y)) := by
  have h (z : ℝ) : HasDerivAt (kernel t) (dx kernel t z) z :=
    (kernel_deriv t z).differentiableAt.hasDerivAt
  have hp := ((h (x-y)).comp y ((hasDerivAt_id' y).const_sub x)).sub
    ((h (x+y)).comp y ((hasDerivAt_id' y).const_add x))
  exact hp.deriv.trans (by ring)

lemma dx_kernel_neg (t x : ℝ) : dx kernel t (-x) = -(dx kernel t x) := by
  unfold dx
  rw [kernel_deriv_eq,kernel_deriv_eq,kernel_neg]
  ring

lemma heat_odd_neg (v : Scalar) (t x : ℝ) :
    heat t (oddPart v) (-x) = -heat t (oddPart v) x := by
  rw [heat,← integral_neg_eq_self (heatTerm t (oddPart v) (-x)),heat,← integral_neg]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    dsimp only
    rw [heatTerm,heatTerm,show -x - -y = -(x-y) by ring,kernel_neg,oddPart_neg,mul_neg]

lemma dx_even_neg (v : Scalar) (t x : ℝ) :
    convolve (dx kernel) t (evenPart v) (-x) = -convolve (dx kernel) t (evenPart v) x := by
  rw [convolve,← integral_neg_eq_self (fun y => dx kernel t (-x-y) * evenPart v y),
    convolve,← integral_neg]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    dsimp only
    rw [show -x - -y = -(x-y) by ring,dx_kernel_neg,evenPart_neg,neg_mul]

end FrontSelection
