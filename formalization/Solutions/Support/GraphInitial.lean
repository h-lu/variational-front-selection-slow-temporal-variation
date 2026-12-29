module

public import Solutions.Support.GraphProbe
public import Solutions.Support.LocalizedHeat

/-! # Initial comparison at physical time one -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {S T L M N K ε : ℝ} {F Q v : Scalar} {u D w W : Field} {g : Medium}

lemma Parabolic.along_initial (p : Parabolic S T g v u) (ht : 1 < S*T)
    (hF : ContinuousOn F (Icc 0 S)) (he : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (1:ℝ), ∀ x ≥ 1, alongGraph T F u t x -
      heat (t-1) (oddPart (alongGraph T F u 1)) x < ε := by
  let X := graphOffset T F
  have hi : (1:ℝ) ∈ Icc 0 (S*T) := ⟨zero_le_one,ht.le⟩
  obtain ⟨M,hm⟩ := p.path.gradient 1 ⟨zero_lt_one,ht⟩
  obtain ⟨N,hn⟩ := p.adm.extension
  have h₁ : Tendsto (fun t => X t) (𝓝[>] 1) (𝓝 (X 1)) :=
    ((graph_cont hF p.scale) _ hi).tendsto.mono_left
      (nhdsWithin_le_iff.mpr (by
        filter_upwards [Ioc_mem_nhdsGT ht] with r hr using ⟨zero_le_one.trans hr.1.le,hr.2⟩))
  have h₂ : Tendsto (fun t => t-1) (𝓝[>] 1) (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,eventually_mem_nhdsWithin.mono fun r hr => sub_pos.mpr hr⟩
    simpa using (continuousWithinAt_id (s := Ioi (1:ℝ)) (x := 1)).tendsto.sub_const 1
  have h₃ := (((h₁.sub_const (X 1)).abs.const_mul M).add
    ((tendsto_lagMass constant_lag 1).mul_const N)).add
      (((heatLoss_limit one_pos).comp h₂).mul_const (1+1))
  simp only [Function.comp_apply,sub_self,abs_zero,mul_zero,zero_mul,add_zero] at h₃
  filter_upwards [Ioc_mem_nhdsGT ht,h₃.eventually (gt_mem_nhds he)] with t ht' herr
  intro x hx
  have h₄ : |u t (x+X t)-u t (x+X 1)| ≤ M*|X t-X 1| := by
    have h := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun y _ => p.path.diff ⟨zero_lt_one.trans ht'.1,ht'.2⟩ y)
      (fun y _ => (Real.norm_eq_abs _).trans_le (hm.bound _ ht' y))
      (mem_univ (x+X 1)) (mem_univ (x+X t))
    simpa only [Real.norm_eq_abs,add_sub_add_left_eq_sub] using h
  have h₅ : |u t (x+X 1)-heat (t-1) (alongGraph T F u 1) x| ≤ lagMass (fun _ => 1) (t-1)*N := by
    change |u t (x+X 1)-heat (t-1) (translateData (X 1) (u 1)) x| ≤ _
    rw [heat_translate,p.restart hi _ ht',add_sub_cancel_left]
    exact gaussian_bound.measured_bound constant_lag ((p.ext_force hn).mono zero_le_one).measured ht' _
  have hv : BoundedData 1 (alongGraph T F u 1) := ((p.trace hi).translate (X 1)).bdd
  have h₆ := hv.heat_local hv.half.odd (sub_pos.mpr ht'.1) zero_le_one (x := x)
    (fun y hy => (oddPart_pos _ (by linarith [(abs_lt.mp hy).2])).symm)
  change u t (x+X t) - _ < _
  linarith only [herr,(abs_le.mp h₄).2,(abs_le.mp h₅).2,(abs_le.mp h₆).2]

lemma Reflected.smooth_small {a b h t x : ℝ} (hD : Reflected a b F Q v w D)
    (hh : 0 < h) (ht : t ∈ Ioc a b) (hx : 0 ≤ x)
    (hs : ∀ y > 0, D t y ∈ Icc 0 ε) : smoothHeat h D t x ∈ Icc 0 ε := by
  obtain ⟨M,hm⟩ := hD.strip
  have hd : HalfData ε (D t) :=
    ⟨(hm.data ht).half.meas,fun y hy => (abs_of_nonneg (hs y hy).1).trans_le (hs y hy).2⟩
  unfold smoothHeat
  rw [← hD.reflect (Ioc_subset_Icc_self ht)]
  exact ⟨hd.nonneg (fun y hy => (hs y hy).1) hh hx,(le_abs_self _).trans (hd.odd.abs_heat hh _)⟩

lemma Parabolic.initial_order (p : Parabolic S T g v u) (hF : ContinuousOn F (Icc 0 S))
    (hb : DriftBounds 1 (S*T) L (graphDrift F T) Q) (hw : MeasStrip 1 (S*T) K w)
    (hd : Reflected 1 (S*T) (graphDrift F T) Q (alongGraph T F u 1) w D)
    (hn : ∀ t ∈ Ioc 1 (S*T), ∀ x ≥ 0, 0 ≤ D t x)
    (hW : ∀ t ∈ Ioc 1 (S*T), ∀ x ≥ 0, 0 ≤ W t x)
    (hW' : ∀ t ∈ Ioc 1 (S*T), ∀ x ≤ 1, W t x = 1) :
    InitialOrder 1 (heatGap (-1) D (W-alongGraph T F u)) := by
  intro ε he
  filter_upwards [Ioc_mem_nhdsGT hb.lt,p.along_initial hb.lt hF (half_pos he),
    hd.initial_error hb hw (half_pos he)] with t ht h₁ h₂
  intro x hx
  simp only [heatGap,Pi.sub_apply]
  rcases le_total x 1 with hx'|hx'
  · rw [hW' _ ht _ hx']
    have h : alongGraph T F u t x ≤ 1 :=
      (p.range _ ⟨zero_le_one.trans ht.1.le,ht.2⟩ _).2
    linarith [hn _ ht _ hx]
  linarith only [(abs_lt.mp (h₂ x)).1,h₁ _ hx',hW _ ht _ hx]

end FrontSelection
