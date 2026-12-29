module

public import Solutions.Support.InitialPlanes
public import Solutions.Support.ExteriorLower

/-! # Sharp exponential upper control on the whole exterior half-line -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {ι : Type*} {f : Filter ι} {b y : ι → ℝ} {j : ι → ℕ}
variable {S s r l h ξ k L R : ℝ} {g : Medium} {v : Traces} {u : Fields} {T : ℕ → ℝ}
local notation "X" => upperPath g v
local notation "A" => growth g
local notation "H₀" => subCost v T
local notation "I" => exteriorRate A X H₀
local notation "K" => halfSlopes A X H₀

namespace ExteriorWindow

variable (E : ExteriorWindow S g v u T L R)

variable {w : PlaneWeight S} {σ c d : ℝ}

lemma plane_decay (hs : E.inside s ξ) (ht : Tendsto j f atTop) (hb : Tendsto b f (𝓝 s))
    (hy : Tendsto y f (𝓝 ξ)) (hm : ∀ᶠ i in f, b i ∈ Icc 0 S)
    (hw : w.effective X A s ξ d) (hσ : c+σ*s ≤ d) :
    ∀ᶠ i in f, ∀ x ≥ y i*T (j i),
      w.bound X A (T (j i)) σ 0 0 (b i) x ≤ Real.exp (-T (j i)*c) := by
  obtain ⟨M,hM⟩ := E.hc.drift
  have hs' := Ioc_subset_Icc_self (E.window hs.1)
  have hx := upper_limit E.hc hb hm hs'
  have h₁ := ((w.phase_cont hM) _ hs').tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hb,hm⟩)
  have h₂ := (h₁.add (hb.const_mul σ)).sub ((hy.sub hx).const_mul (w.k s))
  have h₃ : w.phase X A s+σ*s-w.k s*(ξ-X s) < -c := by linarith only [hw.2,hσ]
  filter_upwards [h₂.eventually (gt_mem_nhds h₃),hm,(E.ht.1.comp ht).eventually
    (eventually_gt_atTop (0:ℝ)),hx.eventually_lt hy (E.top hs)] with i hi hi' hT hxy x h
  change 0 < T (j i) at hT
  change w.phase X A (b i)+σ*b i-w.k s*(y i-X (b i)) < -c at hi
  rw [PlaneWeight.bound,PlaneWeight.loss,zero_mul,zero_mul,add_zero,Real.exp_le_exp]
  have h₄ := mul_le_mul_of_nonneg_right (hw.1 _ hi') (mul_nonneg (sub_nonneg.mpr hxy.le) hT.le)
  linarith only [h₄,mul_lt_mul_of_pos_left hi hT,mul_le_mul_of_nonneg_left h (w.weight.2 _ hi')]

lemma upper_point (hs : E.inside s ξ) (ht : Tendsto j f atTop) (hb : Tendsto b f (𝓝 s))
    (hy : Tendsto y f (𝓝 ξ)) (hm : ∀ᶠ i in f, b i ∈ Icc 0 S) (hc : c < I s ξ) :
    ∀ᶠ i in f, farValue (u (T (j i))) (b i*T (j i)) (y i*T (j i)) ≤ Real.exp (-T (j i)*c) := by
  obtain ⟨d,hd,hd'⟩ := exists_between hc
  obtain ⟨e,he,he'⟩ := exists_between hd'
  have ht' := E.window hs.1
  let σ := (e-d)/s
  have hσ := div_pos (sub_pos.mpr he) ht'.1
  have hσ' : d+σ*s ≤ e := by unfold σ; rw [div_mul_cancel₀ _ ht'.1.ne']; linarith
  obtain ⟨F,hF,α,hα,hc⟩ := E.wall_family hs he'
  obtain ⟨G,hG,h₀⟩ := E.start_family hs he' hσ.le
  let P := F ∪ G
  have hP : ∀ w ∈ P, PlaneWeight.effective w X A s ξ e := by
    intro w hw
    exact (Finset.mem_union.mp hw).elim (hF w) (hG w)
  have hp := (eventually_all_finset P).mpr fun w hw => E.plane_decay hs ht hb hy hm (hP _ hw) hσ'
  have hT := E.ht.1.comp ht
  filter_upwards [hT.eventually (eventually_gt_atTop (0:ℝ)),hm,hb.eventually hc,ht.eventually h₀,
    hT.eventually (E.linear_region hα hσ),hp,hT.eventually (absorb_exp hd P.card),
    (hb.pos_mul_atTop ht'.1 hT).eventually (eventually_ge_atTop 1)]
    with i hi hi' hi₁ hi₂ hi₃ hi₄ hi₅ hi₆
  have hcov (r) (hr : r ∈ Icc 0 (b i)) : covers g v P α r := by
    obtain ⟨w,hw,hw'⟩ := hi₁ hi'.2 _ hr
    exact ⟨w,Finset.mem_union_left _ hw,hw'⟩
  have hin (x : ℝ) (hx : 0 ≤ x) : u (T (j i)) 1 x ≤
      ∑ w ∈ P, w.bound X A (T (j i)) σ 0 0 (1/T (j i)) x := by
    obtain ⟨w,hw,hw'⟩ := hi₂ _ hx
    exact hw'.trans (Finset.single_le_sum
      (f := fun w : PlaneWeight S => w.bound X A (T (j i)) σ 0 0 (1/T (j i)) x)
      (fun _ _ => (Real.exp_pos _).le)
      (Finset.mem_union_right F hw))
  have hh := E.plane_compare hi' hi hσ.le hα hi₆ hi₃ hcov hin
  refine ((E.hc.pde hi).far_lub ⟨mul_nonneg hi'.1 hi.le,mul_le_mul_of_nonneg_right hi'.2 hi.le⟩ _).2 ?_
  rintro _ ⟨x,hx,rfl⟩
  refine (hh x).trans ((Finset.sum_le_sum fun w hw => hi₄ w hw x hx).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul]
  exact hi₅

end ExteriorWindow

end FrontSelection
