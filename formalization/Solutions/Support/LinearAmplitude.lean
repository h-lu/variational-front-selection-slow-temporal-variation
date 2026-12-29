module

public import Solutions.Support.SineProfile
public import Solutions.Support.SlopeEnds

/-! # Small-amplitude growth and the exponential factor of a paid chord -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {g : Medium} {a : Scalar} {S r b T t h p v R δ x₀ C : ℝ}

def LinearRemainder (S : ℝ) (g : Medium) (C : ℝ) :=
  ∀ s ∈ Icc 0 S, ∀ z ∈ unitI, |reaction g s z - growth g s * z| ≤ C*z^2

lemma Admissible.linear_error (hg : Admissible S g) :
    ∃ C > (0:ℝ), LinearRemainder S g C := by
  obtain ⟨M,hM,hM'⟩ := field_bound hg.continuous
  obtain ⟨L,hL,hL'⟩ := hg.amp_lip
  refine ⟨L+M,by positivity,fun s hs z hz => ?_⟩
  have hh := hL' s hs z hz 0 (left_mem_Icc.mpr zero_le_one)
  rw [sub_zero,abs_of_nonneg hz.1] at hh
  rw [show reaction g s z - growth g s*z =
    z*(g s z-g s 0) - z^2 * g s z by unfold reaction growth; ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hz.1,abs_of_nonneg (sq_nonneg z)]
  exact (add_le_add (mul_le_mul_of_nonneg_left hh hz.1)
    (mul_le_mul_of_nonneg_left (hM' _ hs _ hz) (sq_nonneg _))).trans_eq (by ring)

lemma LinearRemainder.lower (hc : LinearRemainder S g C) (hC : 0 < C)
    {s z : ℝ} (hs : s ∈ Icc 0 S) (hz : z ∈ Icc 0 δ) (hδ : δ ≤ 1) :
    (growth g s - C*δ)*z ≤ reaction g s z := by
  have he := (abs_le.mp (hc s hs z ⟨hz.1,hz.2.trans hδ⟩)).1
  linarith only [he,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hz.2 hz.1) hC.le]

def chordAmp (a : Scalar) (T r h p δ t : ℝ) :=
  δ * Real.exp (T * (primitive a (t/T) - primitive a r - h - p^2*(t/T-r)))

lemma sine_travel (a : Scalar) (T r h p v R δ x₀ : ℝ) :
    sineTrial a T r h p v R δ x₀ =
    travel (chordAmp a T r h p δ) (sineProfile v R) (originAt v x₀ (r*T)) := by
  funext t x
  simp only [sineTrial,travel,chordAmp,sineProfile,sineCore,originAt,← sub_sub]
  split <;> ring

lemma physical_closed (hT : 0 < T) (ht : t ∈ Icc (r*T) (b*T)) :
    t/T ∈ Icc r b := ⟨(le_div_iff₀ hT).mpr ht.1,(div_le_iff₀ hT).mpr ht.2⟩

lemma physical_open (hT : 0 < T) (ht : t ∈ Ioo (r*T) (b*T)) :
    t/T ∈ Ioo r b := ⟨(lt_div_iff₀ hT).mpr ht.1,(div_lt_iff₀ hT).mpr ht.2⟩

lemma amp_cont (ha : ContinuousOn a (Icc 0 S)) (hr : 0 ≤ r) (hb : b ≤ S)
    (hT : 0 < T) (h p δ : ℝ) : ContinuousOn (chordAmp a T r h p δ) (Icc (r*T) (b*T)) := by
  have hd := continuousOn_id (s := Icc (r*T) (b*T)) |>.div_const T
  have hi := (primitive_continuous ha).comp hd
    (fun _ ht => Icc_subset_Icc hr hb (physical_closed hT ht))
  exact continuousOn_const.mul (continuousOn_const.mul (((hi.sub continuousOn_const).sub
    continuousOn_const).sub (continuousOn_const.mul (hd.sub continuousOn_const)))).rexp

lemma amp_deriv (ha : ContinuousOn a (Icc 0 S)) (hT : 0 < T) (ht : t/T ∈ Ioo 0 S)
    (r h p δ : ℝ) : HasDerivAt (chordAmp a T r h p δ) ((a (t/T)-p^2)*chordAmp a T r h p δ t) t := by
  have hd := (hasDerivAt_id' t).div_const T
  have hi := (primitive_deriv_interior ha ht).comp t hd
  convert! (((((hi.sub_const (primitive a r)).sub_const h).sub
    ((hd.sub_const r).const_mul (p^2))).const_mul T).exp).const_mul δ using 1
  simp only [Function.comp_apply,Pi.sub_apply,chordAmp]
  field_simp

lemma Chord.amp_last (hp : Chord a r b h p) (hT : 0 < T) (δ : ℝ) :
    chordAmp a T r h p δ (b*T) = δ := by
  simp [chordAmp,mul_div_cancel_right₀ _ hT.ne',hp.2.2.2.1]

lemma Chord.amp_range (hp : Chord a r b h p) (hT : 0 < T) (hh : 0 ≤ h)
    (hδ : 0 < δ) (ht : t ∈ Icc (r*T) (b*T)) : chordAmp a T r h p δ t ∈ Ioc 0 δ := by
  have hm := physical_closed hT ht
  have he : primitive a (t/T) - primitive a r - h ≤ p^2*(t/T-r) := by
    rcases hm.1.eq_or_lt with h₀|h₀
    · rw [← h₀]; simpa
    rcases hm.2.eq_or_lt with h₁|h₁
    · rw [h₁,hp.2.2.2.1]
    exact hp.2.2.2.2 _ ⟨h₀,h₁⟩
  exact ⟨mul_pos hδ (Real.exp_pos _),mul_le_of_le_one_right hδ.le
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hT.le (sub_nonpos.mpr he)))⟩

end FrontSelection
