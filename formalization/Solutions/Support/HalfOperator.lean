module

public import Solutions.Support.WeightedLag

/-! # Reflected mild equation with measurable drift and reaction coefficients -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

/-- Physical time coefficients of the extended equation. -/
structure DriftBounds (a b L : ℝ) (B Q : Scalar) : Prop where
  lt : a < b
  drift : MeasStrip a b L (fun t _ => B t)
  rate : MeasStrip a b L (fun t _ => Q t)

def massSource (Q : Scalar) (w u : Field) (t : ℝ) : Scalar :=
  oddPart (fun y => Q t * u t y + w t y)

def driftSource (B : Scalar) (u : Field) (t : ℝ) : Scalar :=
  evenPart (fun y => B t * u t y)

def halfStep (a : ℝ) (B Q v : Scalar) (w u : Field) (t x : ℝ) :=
  heat (t-a) (oddPart v) x + potential kernel a (massSource Q w u) t x +
    potential (dx kernel) a (driftSource B u) t x

structure Reflected (a b : ℝ) (B Q v : Scalar) (w u : Field) : Prop where
  start : u a = oddPart v
  strip : ∃ M, StripData a b M u
  eq : ∀ t ∈ Ioc a b, ∀ x, u t x = halfStep a B Q v w u t x

variable {a b L M N K t : ℝ} {B Q v : Scalar} {u z w : Field}

lemma halfStep_neg (a : ℝ) (B Q v : Scalar) (w u : Field) (t x : ℝ) :
    halfStep a B Q v w u t (-x) = -halfStep a B Q v w u t x := by
  have h (f : Scalar) (r : ℝ) : convolve kernel r (oddPart f) (-x) =
      -convolve kernel r (oddPart f) x := heat_odd_neg _ _ _
  simp only [halfStep,potential,massSource,driftSource,heat_odd_neg,h,dx_even_neg,integral_neg]
  ring

namespace Reflected

variable (h : Reflected a b B Q v w u)
include h

lemma joint : JointOn a b u := h.strip.choose_spec.cont

lemma odd (ht : t ∈ Icc a b) (x : ℝ) : u t (-x) = -u t x := by
  rcases ht.1.eq_or_lt with e|e
  · rw [← e,h.start,oddPart_neg]
  rw [h.eq _ ⟨e,ht.2⟩,h.eq _ ⟨e,ht.2⟩,halfStep_neg]

lemma zero (ht : t ∈ Icc a b) : u t 0 = 0 := by
  have he := h.odd ht 0
  rw [neg_zero] at he
  linarith

lemma reflect (ht : t ∈ Icc a b) : oddPart (u t) = u t := by
  funext x
  rcases lt_trichotomy x 0 with hx|hx|hx
  · rw [← neg_neg x,oddPart_neg,oddPart_pos _ (neg_pos.mpr hx),h.odd ht,neg_neg,neg_neg]
  · rw [hx,oddPart_zero,h.zero ht]
  exact oddPart_pos _ hx

end Reflected

namespace DriftBounds

variable (h : DriftBounds a b L B Q)
include h

lemma nonneg : 0 ≤ L := (h.drift.data (right_mem_Ioc.mpr h.lt)).nonneg

lemma bdd (ht : t ∈ Ioc a b) : |B t| ≤ L := h.drift.bound _ ht 0

lemma qdd (ht : t ∈ Ioc a b) : |Q t| ≤ L := h.rate.bound _ ht 0

lemma mass (hw : MeasStrip a b K w) (hu : StripData a b M u) :
    MeasStrip a b (L*M+K) (massSource Q w u) :=
  ((h.rate.mul hu.measured).add hw).odd

lemma flux (hu : StripData a b M u) :
    MeasStrip a b (L*M) (driftSource B u) :=
  (h.drift.mul hu.measured).even

lemma step (hv : HalfData N v) (hw : MeasStrip a b K w) (hu : StripData a b M u) :
    StripData a b (N + lagMass (fun _ => 1) (b-a)*(L*M+K) + lagMass gradNorm (b-a)*(L*M))
      (halfStep a B Q v w u) := by
  have hi : StripData a b N (fun t => heat (t-a) (oddPart v)) :=
    ⟨fun _ hp => gaussian_bound.fixed hv.odd (sub_pos.mpr hp.1.1)
      (continuous_fst.continuousWithinAt.sub_const a) continuous_snd.continuousWithinAt,
      fun _ ht => hv.odd.abs_heat (sub_pos.mpr ht.1)⟩
  exact (hi.add (gaussian_bound.measured_data constant_lag (h.mass hw hu))).add
    (dx_gaussian.measured_data gradNorm_int (h.flux hu))

def factor (a b L P : ℝ) :=
  lagMass (discounted (fun _ => 1) P) (b-a)*L + lagMass (discounted gradNorm P) (b-a)*L

lemma discount : ∃ P > (0:ℝ), factor a b L P ≤ 1/2 := by
  have ha := (discounted_lim constant_lag gaussian_bound.nonneg
    (sub_nonneg.mpr h.lt.le)).mul_const L
  have hb := (discounted_lim gradNorm_int dx_gaussian.nonneg
    (sub_nonneg.mpr h.lt.le)).mul_const L
  have hc : Tendsto (factor a b L) atTop (𝓝 0) := by
    simpa only [zero_mul,add_zero] using! ha.add hb
  exact ((eventually_gt_atTop (0:ℝ)).and
    (hc.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)))).exists.imp
      (fun _ hp => ⟨hp.1,le_of_lt hp.2⟩)

lemma dist (v : Scalar) (hw : MeasStrip a b K w) (hu : StripData a b M u)
    (hz : StripData a b N z) {P D : ℝ} (hp : factor a b L P ≤ 1/2) (hd : 0 ≤ D)
    (he : ∀ r ∈ Ioc a b, ∀ y, |u r y - z r y| ≤ D*Real.exp (P*(r-a)))
    (ht : t ∈ Ioc a b) (x : ℝ) :
    |halfStep a B Q v w u t x - halfStep a B Q v w z t x| ≤
      1/2*D*Real.exp (P*(t-a)) := by
  have h₁ : ∀ r ∈ Ioc a b, ∀ y, |massSource Q w u r y - massSource Q w z r y| ≤
      L*(D*Real.exp (P*(r-a))) := by
    intro r hr y
    have hq : ∀ y, |Q r * u r y + w r y - (Q r * z r y + w r y)| ≤
        L*(D*Real.exp (P*(r-a))) := by
      intro x
      rw [add_sub_add_right_eq_sub,← mul_sub,abs_mul]
      exact mul_le_mul (h.qdd hr) (he _ hr _) (abs_nonneg _) h.nonneg
    unfold massSource
    rcases lt_trichotomy y 0 with hy|hy|hy
    · rw [← neg_neg y,oddPart_neg _ (-y),oddPart_neg _ (-y),neg_sub_neg,abs_sub_comm,oddPart_pos _ (neg_pos.mpr hy),
        oddPart_pos _ (neg_pos.mpr hy)]
      exact hq _
    · rw [hy,oddPart_zero,oddPart_zero,sub_zero,abs_zero]
      exact mul_nonneg h.nonneg (by positivity)
    rw [oddPart_pos _ hy,oddPart_pos _ hy]
    exact hq _
  have h₂ : ∀ r ∈ Ioc a b, ∀ y, |driftSource B u r y - driftSource B z r y| ≤
      L*(D*Real.exp (P*(r-a))) := by
    intro r hr y
    simp only [driftSource,evenPart,← mul_sub,abs_mul]
    exact mul_le_mul (h.bdd hr) (he _ hr _) (abs_nonneg _) h.nonneg
  rw [halfStep,halfStep,add_sub_add_comm,add_sub_add_left_eq_sub]
  refine (abs_add_le _ _).trans ((add_le_add
    (gaussian_bound.discounted_bound constant_lag (h.mass hw hu) (h.mass hw hz) _
      h.nonneg hd h₁ ht x)
    (dx_gaussian.discounted_bound gradNorm_int (h.flux hu) (h.flux hz) _
      h.nonneg hd h₂ ht x)).trans ?_)
  rw [← add_mul,mul_assoc (1/2)]
  exact mul_le_mul_of_nonneg_right hp (by positivity)

end DriftBounds

end FrontSelection
