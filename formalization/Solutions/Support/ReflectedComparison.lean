module

public import Solutions.Support.LimitComparison

/-! # Comparison tests against the reflected equation -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {a b L M N K h t x A c d ε : ℝ} {B Q v : Scalar} {u f w : Field}

lemma BoundedData.heat_c2 (hv : BoundedData M v) (hh : 0 < h) : ContDiff ℝ 2 (heat h v) := by
  refine (contDiff_succ_iff_deriv (n := 1)).mpr ⟨fun y => (hv.heat_dx hh y).differentiableAt,by simp,?_⟩
  rw [smooth_dx hv hh]
  refine contDiff_one_iff_deriv.mpr ⟨fun y => (hv.heat_dxx hh y).differentiableAt,?_⟩
  rw [show deriv (convolve (dx kernel) h v) = convolve (dxx kernel) h v from
    funext fun y => (hv.heat_dxx hh y).deriv]
  exact dxx_gaussian.conv_cont hv hh

def SourceCap (p : TimeProbe a b B Q t) (c h x : ℝ) (w : Field) (g : ℝ) : Prop :=
  ∃ G : ℕ → ℝ, Tendsto G atTop (𝓝 g) ∧
    ∀ᶠ n in atTop, c * meanOn (p.prev n) t (smoothSource h t x w) ≤ G n

/-- It suffices to test at points where the proposed comparison fails. -/
def ReflectedTest (a b : ℝ) (B Q : Scalar) (w u f : Field) (c A h ε : ℝ) : Prop :=
  ∀ t ∈ Ioc a b, ∀ x > 0, f t x < c*smoothHeat h u t x →
    ContDiffAt ℝ 2 (f t) x ∧ ∀ p : TimeProbe a b B Q t, ∃ m g,
      p.Slope (fun r => f r x) m ∧ SourceCap p c h x w g ∧
      dxx f t x + p.β*dx f t x + p.q*(c*smoothHeat h u t x) + g - m ≤
        A*(c*smoothHeat h u t x - f t x) + ε

namespace Reflected

variable (hu : Reflected a b B Q v w u)
    (hb : DriftBounds a b L B Q) (hv : HalfData N v) (hw : MeasStrip a b K w)

include hu hb hv hw

lemma subsolution (hm : StripData a b M u) (hd : 0 < d) (hh : 0 < h)
    (he : |c| * L * (128*Real.sqrt h/d^2 * (M+M)) ≤ ε/2)
    (htest : ReflectedTest a b B Q w u f c A h (ε/2)) :
    ProbeSubsolution a b B Q d A ε (heatGap c (smoothHeat h u) f) := by
  intro r hr y hy hp
  obtain ⟨hf,ht⟩ := htest r hr y (hd.trans_le hy) (sub_pos.mp hp)
  have h₁ : ContDiffAt ℝ 2 (smoothHeat h u r) y := ((hm.data hr).heat_c2 hh).contDiffAt
  have h₂ : ContDiffAt ℝ 2 (fun z => c * smoothHeat h u r z) y := contDiffAt_const.mul h₁
  refine ⟨h₂.sub hf,?_⟩
  intro p m g hg hg'
  obtain ⟨j,G,hj,⟨H,hH,hH'⟩,h₃⟩ := ht p
  have h₄ := (((hu.increment hb hv hw p hh y).const_mul c).add hH).sub
    (show Tendsto (p.delta (fun r => f r y)) atTop (𝓝 j) from hj)
  have h₅ : m ≤ c*(dxx (smoothHeat h u) r y + p.q * smoothHeat h u r y +
      p.β * convolve (dx kernel) h (evenPart (u r)) y) + G - j := by
    refine le_of_tendsto_of_tendsto hg h₄ ?_
    filter_upwards [hg',hH'] with n hn hn'
    refine hn.trans ?_
    simp only [heatGap,TimeProbe.delta,div_eq_mul_inv]
    linarith only [hn']
  have h₆ : c*p.β*(convolve (dx kernel) h (evenPart (u r)) y - dx (smoothHeat h u) r y) ≤ ε/2 := by
    apply le_trans (le_abs_self _)
    rw [abs_mul,abs_mul]
    refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left (p.beta_bound hb) (abs_nonneg c))
      ((hm.data hr).drift_error hh hd hy) (abs_nonneg _) (mul_nonneg (abs_nonneg _) hb.nonneg)) he
  have he₁ : dx (heatGap c (smoothHeat h u) f) r y =
      c * dx (smoothHeat h u) r y - dx f r y :=
    (((has_first h₁).const_mul c).sub (has_first hf)).deriv
  have he₂ : dxx (heatGap c (smoothHeat h u) f) r y =
      c * dxx (smoothHeat h u) r y - dxx f r y := by
    change deriv (deriv (fun z => c * smoothHeat h u r z - f r z)) y = _
    rw [second_sub h₂ hf,scale_second h₁]
    rfl
  rw [he₁,he₂,heatGap]
  linarith only [h₃,h₅,h₆]

lemma compare (hf : JointOn a b f) {P : ℝ} (hl : ∀ r ∈ Ioc a b, ∀ y ≥ 0, -P ≤ f r y)
    (hd : ∀ r ∈ Ioc a b, 0 ≤ f r 0)
    (hi : InitialOrder a (heatGap c u f)) (hA : 0 ≤ A)
    (hs : ∀ ε > (0:ℝ), ∀ᶠ h in 𝓝[>] (0:ℝ), ReflectedTest a b B Q w u f c A h ε)
    (ht : t ∈ Ioc a b) (hx : 0 < x) : c*u t x ≤ f t x := by
  obtain ⟨M,hm⟩ := hu.strip
  refine limit_comparison hb hm hf hl (fun r hr => ?_) hi hA ?_ ht hx
  · rw [heatGap,hu.zero (Ioc_subset_Icc_self hr),mul_zero]
    exact sub_nonpos.mpr (hd _ hr)
  intro d hd ε he
  have htend : Tendsto (fun h => |c| * L * (128*Real.sqrt h/d^2 * (M+M))) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (((((Real.continuous_sqrt.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto.const_mul 128
      ).div_const (d^2)).mul_const (M+M)).const_mul (|c| * L))
  filter_upwards [self_mem_nhdsWithin,htend.eventually (gt_mem_nhds (half_pos he)),
    hs _ (half_pos he)] with h hh h' h''
  exact hu.subsolution hb hv hw hm hd hh (le_of_lt h') h''

end Reflected

end FrontSelection
