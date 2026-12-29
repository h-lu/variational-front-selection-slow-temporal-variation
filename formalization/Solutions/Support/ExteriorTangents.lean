module

public import Solutions.Support.HeatRatios
public import Solutions.Support.ExteriorMinorant

/-! # Tangent inequalities at converging slow observation points -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {S s r l h ξ k L R : ℝ} {g : Medium} {v : Traces} {u : Fields} {T : ℕ → ℝ}
local notation "X" => upperPath g v
local notation "A" => growth g
local notation "H₀" => subCost v T
local notation "I" => exteriorRate A X H₀
local notation "K" => halfSlopes A X H₀

namespace ExteriorWindow

variable (E : ExteriorWindow S g v u T L R)

variable {ι : Type*} {f : Filter ι} {j : ι → ℕ} {b y : ι → ℝ}

/-- In each small direction, a convergent minorant for the observed slope
times the signed increment. The heat time is chosen before the increment. -/
lemma moving_tangents (hs : E.inside s ξ) (hz : ξ-X s < E.z)
    (hj : Tendsto j f atTop) (hb : Tendsto b f (𝓝 s)) (hy : Tendsto y f (𝓝 ξ))
    (hm : ∀ᶠ i in f, b i ∈ Icc 0 S) :
    ∃ h > (0:ℝ), ∀ᶠ d in 𝓝 (0:ℝ), ∃ a : ι → ℝ,
      Tendsto a f (𝓝 (I s (ξ+d)-I s ξ-d^2/(4*h))) ∧
      ∀ᶠ i in f, a i ≤ d*logSlope (u (T (j i))) (b i*T (j i)) (y i*T (j i)) := by
  obtain ⟨δ,hδ,η,hη,he⟩ := E.heat_ball hs
  obtain ⟨h,hh,h₁⟩ := ((eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)).and he).exists
  let W := fun i => lastHeat A (u (T (j i))) (T (j i)) (b i) h
  let P := fun d i => -Real.log (W i ((y i+d)*T (j i)))/T (j i)
  have h₂ : ∀ᶠ i in f, h ∈ Ioo 0 (b i) ∧ HeatAccurate A (u (T (j i))) (T (j i)) (b i) h (y i) η := by
    filter_upwards [hm,hj.eventually h₁,(hb.prodMk_nhds hy).eventually (Metric.ball_mem_nhds _ hδ)] with i hi hj hk
    exact hj _ hk hi.2
  obtain ⟨hpos,hq,hd,hlog⟩ := heat_ratios (F := fun i => W i (y i*T (j i)))
    (G := fun i => deriv (W i) (y i*T (j i))) (D := fun i => dx (u (T (j i))) (b i*T (j i)) (y i*T (j i)))
    (E.ht.1.comp hj) hη (E.log_limit hs hj hb hy hm)
    (h₂.mono fun _ hi => ⟨hi.2.1,hi.2.2.2⟩)
  have h₃ : Tendsto (fun d => ξ+d) (𝓝 (0:ℝ)) (𝓝 ξ) := by
    simpa using (tendsto_id (x := 𝓝 (0:ℝ))).const_add ξ
  refine ⟨h,hh,?_⟩
  filter_upwards [(h₃.sub_const (X s)).eventually (Ioc_mem_nhds hs.2.1 hz),
      (tendsto_const_nhds (x := s) |>.prodMk_nhds h₃).eventually (Metric.ball_mem_nhds _ hδ)]
    with d h₄ h₅
  have h₆ := (hb.prodMk_nhds (hy.add_const d)).eventually (Metric.isOpen_ball.eventually_mem h₅)
  have h₇ : ∀ᶠ i in f, HeatAccurate A (u (T (j i))) (T (j i)) (b i) h (y i+d) η := by
    filter_upwards [hm,hj.eventually h₁,h₆] with i hi hj hk using (hj _ hk hi.2).2
  have h₈ : Tendsto (P d) f (𝓝 (I s (ξ+d))) :=
    (heat_ratios (F := fun i => W i ((y i+d)*T (j i)))
      (G := fun i => deriv (W i) ((y i+d)*T (j i)))
      (D := fun i => dx (u (T (j i))) (b i*T (j i)) ((y i+d)*T (j i)))
      (E.ht.1.comp hj) hη (E.log_limit ⟨hs.1,h₄⟩ hj hb (hy.add_const d) hm)
      (h₇.mono fun _ hi => ⟨hi.1,hi.2.2⟩)).2.2.2
  have ha := (hq.mul ((h₈.sub hlog).sub_const (d^2/(4*h)))).add (hd.const_mul d)
  rw [one_mul,mul_zero,add_zero] at ha
  refine ⟨_,ha,?_⟩
  filter_upwards [hm,h₂,hpos,(E.ht.1.comp hj).eventually (eventually_gt_atTop (0:ℝ))]
    with i hi hj hp hT
  have hv := (E.hc.pde hT).trace (show (b i-h)*T (j i) ∈ Icc 0 (S*T (j i)) from
    ⟨mul_nonneg (sub_nonneg.mpr hj.1.2.le) hT.le,
      mul_le_mul_of_nonneg_right ((sub_le_self _ hj.1.1.le).trans hi.2) hT.le⟩)
  exact tangent_transfer hv hT hh hj.2.1 hp

lemma tangents {b y : ℕ → ℝ} (hs : E.inside s ξ) (hz : ξ-X s < E.z)
    (hb : Tendsto b atTop (𝓝 s)) (hy : Tendsto y atTop (𝓝 ξ))
    (hm : ∀ᶠ i in atTop, b i ∈ Icc 0 S) :
    ∃ h > (0:ℝ), ∀ᶠ d in 𝓝 (0:ℝ), ∃ a : ℕ → ℝ,
      Tendsto a atTop (𝓝 (I s (ξ+d)-I s ξ-d^2/(4*h))) ∧
      ∀ᶠ i in atTop, a i ≤ d*logSlope (u (T i)) (b i*T i) (y i*T i) :=
  E.moving_tangents hs hz tendsto_id hb hy hm

end ExteriorWindow


variable {V : ℕ → ℝ} {B μ : Scalar} {J : Set ℝ} {a : ℝ}

lemma signed_bounds (h : ∀ᶠ d in 𝓝 (0:ℝ), ∃ p : ℕ → ℝ,
    Tendsto p atTop (𝓝 (B d)) ∧ (∀ᶠ i in atTop, p i ≤ d*V i)) :
    ∃ C, ∀ i, |V i| ≤ C := by
  obtain ⟨d,hd,p,hp,h₁⟩ := ((eventually_mem_nhdsWithin (s := Ioi (0:ℝ)) (a := 0)).and
    (h.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨e,he,q,hq,h₂⟩ := ((eventually_mem_nhdsWithin (s := Iio (0:ℝ)) (a := 0)).and
    (h.filter_mono nhdsWithin_le_nhds)).exists
  let C := max |(B d-1)/d| |(B e-1)/e|
  have hh : ∀ᶠ i in atTop, |V i| ≤ C := by
    filter_upwards [h₁,h₂,hp.eventually (lt_mem_nhds (sub_lt_self _ one_pos)),
      hq.eventually (lt_mem_nhds (sub_lt_self _ one_pos))] with i hi hj hi' hj'
    have hl := (div_le_iff₀' (show 0 < d from hd)).mpr (hi'.le.trans hi)
    have hu := (le_div_iff_of_neg' (show e < 0 from he)).mpr (hj'.le.trans hj)
    exact abs_le.mpr ⟨le_trans (neg_le_neg ((neg_le_abs _).trans (le_max_left _ _)))
      (by simpa using hl),hu.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  obtain ⟨n,hn⟩ := eventually_atTop.mp hh
  obtain ⟨Z,hK,hK'⟩ := ((finite_Iio n).image (fun i => |V i|)).bddAbove.exists_ge C
  refine ⟨Z,fun i => ?_⟩
  rcases lt_or_ge i n with hi|hi
  · exact hK' _ ⟨i,hi,rfl⟩
  exact (hn _ hi).trans hK

lemma signed_interval {H : ℝ} (hc : IsCompact J) (hn : J.Nonempty)
    (hμ : Tendsto (fun d => Metric.infDist (μ d) J) (𝓝 0) (𝓝 0))
    (h : ∀ᶠ d in 𝓝 (0:ℝ), μ d*d ≤ a*d + d^2/(4*H)) :
    a ∈ Icc (sInf J) (sSup J) := by
  have hl (d : ℝ) : sInf J-μ d ≤ Metric.infDist (μ d) J :=
    (Metric.le_infDist hn).mpr fun y hy => by
      rw [Real.dist_eq,abs_sub_comm]
      exact (sub_le_sub_right (csInf_le hc.bddBelow hy) _).trans (le_abs_self _)
  have hu (d : ℝ) : μ d-sSup J ≤ Metric.infDist (μ d) J :=
    (Metric.le_infDist hn).mpr fun y hy => by
      rw [Real.dist_eq]
      exact (sub_le_sub_left (le_csSup hc.bddAbove hy) _).trans (le_abs_self _)
  have ht : Tendsto (fun d : ℝ => a+d/(4*H)) (𝓝 0) (𝓝 a) := by
    simpa using ((tendsto_id (x := 𝓝 (0:ℝ))).div_const (4*H)).const_add a
  have he (d : ℝ) : a*d+d^2/(4*H) = (a+d/(4*H))*d := by ring
  constructor
  · have hi := (ht.add hμ).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rw [add_zero] at hi
    refine ge_of_tendsto hi ?_
    filter_upwards [eventually_mem_nhdsWithin,h.filter_mono nhdsWithin_le_nhds] with d hd hd'
    have hb := le_of_mul_le_mul_right (hd'.trans_eq (he _)) (show 0 < d from hd)
    linarith only [hl d,hb]
  have hi := (ht.sub hμ).mono_left (nhdsWithin_le_nhds (s := Iio 0))
  rw [sub_zero] at hi
  refine le_of_tendsto hi ?_
  filter_upwards [eventually_mem_nhdsWithin,h.filter_mono nhdsWithin_le_nhds] with d hd hd'
  have hb : a+d/(4*H) ≤ μ d :=
    le_of_mul_le_mul_right (by simpa only [mul_neg,neg_le_neg_iff] using
      (hd'.trans_eq (he d)) : (a+d/(4*H))*(-d) ≤ μ d*(-d)) (neg_pos.mpr hd)
  linarith only [hu d,hb]

end FrontSelection
