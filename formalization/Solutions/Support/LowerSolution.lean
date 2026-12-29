module

public import Solutions.Support.SeedHeat
public import Solutions.Support.SlopeCoercivity

/-! # Parabolic comparison for lower solutions, including a half-line boundary -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {S T a b t x : ℝ} {g : Medium} {u w : Field} {v φ : Scalar}

structure LowerSolution (g : Medium) (T a b : ℝ) (w : Field) : Prop where
  joint : ContinuousOn (Function.uncurry w) (Icc a b ×ˢ univ)
  upper : ∀ t ∈ Icc a b, ∀ x, w t x ≤ 1
  local_pde : ∀ t ∈ Ioo a b, ∀ x, 0 < w t x →
    ContDiffAt ℝ 2 (w t) x ∧
    ∃ d, HasDerivAt (fun r => w r x) d t ∧ d ≤ dxx w t x + reaction g (t/T) (w t x)

namespace LowerSolution

variable (h : LowerSolution g T a b w) (p : Parabolic S T g v u)
include h p

lemma compare_projection (ha : 0 < a) (hb : b ≤ S*T) (hc : Continuous φ)
    (hi : ∀ y, w a (φ y) ≤ u a (φ y))
    (he : ∀ r ∈ Ioo a b, ∀ y, u r (φ y) < w r (φ y) → φ =ᶠ[𝓝 y] id)
    (ht : t ∈ Icc a b) (x : ℝ) : w t (φ x) ≤ u t (φ x) := by
  let U := fun r y => w r (φ y) - u r (φ y)
  obtain ⟨L,hL,hl⟩ := p.adm.lipschitz_reaction
  have hm : Icc a b ⊆ Ioc 0 (S*T) := fun _ hr => ⟨ha.trans_le hr.1,hr.2.trans hb⟩
  have hd : SubHeat a b L U := by
    intro r hr y hy
    have hr' : r ∈ Ioo 0 (S*T) := Ioo_subset_Ioo ha.le hb hr
    have hu := p.range r (Ioo_subset_Icc_self hr') (φ y)
    have hy' : u r (φ y) < w r (φ y) := sub_pos.mp hy
    have hi' := he _ hr _ hy'
    have hw := hu.1.trans_lt hy'
    obtain ⟨h₁,d,h₂,h₃⟩ := h.local_pde _ hr _ hw
    have h₄ := (p.path.c2 p.first (Ioo_subset_Ioc_self hr')).contDiffAt (x := φ y)
    have hh : U r =ᶠ[𝓝 y] (fun z => w r z - u r z) := by
      filter_upwards [hi'] with z hz
      simp only [U,hz,id_eq]
    have hid : φ y = y := hi'.eq_of_nhds
    refine ⟨?_,_,h₂.sub (p.time hr' _),?_⟩
    · rw [hid] at h₁ h₄
      exact (h₁.sub h₄).congr_of_eventuallyEq hh
    have h₅ := (le_abs_self _).trans (hl _ (div_mem_window p.scale (Ioo_subset_Icc_self hr'))
      _ (show w r (φ y) ∈ unitI from ⟨hw.le,h.upper r (Ioo_subset_Icc_self hr) _⟩) _ hu)
    rw [abs_of_pos (sub_pos.mpr hy')] at h₅
    have h₆ : dxx U r y = dxx w r (φ y) - dxx u r (φ y) := by
      exact hh.deriv.deriv_eq.trans ((congrArg
        (deriv (deriv (fun z => w r z - u r z))) hid.symm).trans (second_sub h₁ h₄))
    rw [h₆]
    unfold U
    linarith only [h₃,h₅]
  have hu : ContinuousOn (Function.uncurry U) (Icc a b ×ˢ univ) :=
    (h.joint.sub (ContinuousOn.mono p.joint (prod_mono hm Subset.rfl))).comp
      (continuous_fst.prodMk (hc.comp continuous_snd)).continuousOn
      (fun _ hr => ⟨hr.1,mem_univ _⟩)
  exact sub_nonpos.mp (hd.compare ha.le hL.le hu (fun _ hr _ =>
    (sub_le_self _ (p.range _ (Ioc_subset_Icc_self (hm hr)) _).1).trans (h.upper _ hr _))
      (fun y => sub_nonpos.mpr (hi y)) ht x)

lemma compare (ha : 0 < a) (hb : b ≤ S*T) (hi : ∀ y, w a y ≤ u a y)
    (ht : t ∈ Icc a b) (x : ℝ) : w t x ≤ u t x :=
  h.compare_projection p ha hb continuous_id hi (fun _ _ _ _ => EventuallyEq.rfl) ht x

lemma compare_right {z : ℝ} (ha : 0 < a) (hb : b ≤ S*T)
    (hi : ∀ y ≥ z, w a y ≤ u a y) (hbdy : ∀ r ∈ Icc a b, w r z ≤ u r z)
    (ht : t ∈ Icc a b) (hx : z ≤ x) : w t x ≤ u t x := by
  have hh := h.compare_projection p ha hb (continuous_const.max continuous_id)
    (fun y => hi _ (le_max_left z y)) (fun r hr y hy => by
      have hlt : z < y := lt_of_not_ge fun hle => by
        rw [id_eq,max_eq_left hle] at hy
        exact hy.not_ge (hbdy r (Ioo_subset_Icc_self hr))
      filter_upwards [lt_mem_nhds hlt] with w hw
      exact max_eq_right (le_of_lt hw)) ht x
  rwa [id_eq,max_eq_right hx] at hh

end LowerSolution

lemma Admissible.quadratic_lower (hg : Admissible S g) :
    ∃ κ > (0:ℝ), ∀ s ∈ Icc 0 S, ∀ z ∈ unitI, κ*z^2*(1-z) ≤ reaction g s z := by
  obtain ⟨L,hL,m,hm,hw⟩ := hg.slope_weight
  refine ⟨m/Real.exp L,by positivity,fun s hs z hz => ?_⟩
  have hp := hg.nonneg hs hz
  rcases hz.1.eq_or_lt with he|he
  · rw [← he]; simp
  let F := fun u => Real.exp (L*u)*g s u
  have hc : ContinuousOn F unitI :=
    (continuous_const.mul continuous_id).rexp.continuousOn.mul (hg.2.1 s hs).1.continuousOn
  have hd (u : ℝ) (hu : u ∈ Ioo 0 z) : HasDerivAt F
      (Real.exp (L*u)*(derivWithin (g s) unitI u+L*g s u)) u := by
    have hu' := Ioo_subset_Ioo_right hz.2 hu
    have h₁ := (hg.amp_deriv hs (Ioo_subset_Icc_self hu')).hasDerivAt
      (Icc_mem_nhds hu'.1 hu'.2)
    convert! (((hasDerivAt_id' u).const_mul L).exp).mul h₁ using 1
    ring
  obtain ⟨u,hu,hq⟩ := exists_hasDerivAt_eq_slope F _ he
    (hc.mono (Icc_subset_Icc_right hz.2)) hd
  have h₀ := hw s hs u ⟨hu.1.le,hu.2.le.trans hz.2⟩
  have h₁ := h₀.trans (le_mul_of_one_le_left (hm.le.trans h₀)
    (Real.one_le_exp_iff.mpr (mul_nonneg hL.le hu.1.le)))
  rw [hq,le_div_iff₀ (sub_pos.mpr he)] at h₁
  have h₂ : (m/Real.exp L)*z ≤ g s z := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (Real.exp_pos _),mul_comm (g s z)]
    have h₃ : 0 ≤ F 0 := mul_nonneg (Real.exp_pos _).le (hg.growth_nonneg _ hs)
    rw [sub_zero] at h₁
    exact (h₁.trans (sub_le_self _ h₃)).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_of_le_one_right hL.le hz.2)) hp)
  exact le_trans (le_of_eq (by ring : m/Real.exp L*z^2*(1-z) = z*(1-z)*(m/Real.exp L*z)))
    (mul_le_mul_of_nonneg_left h₂ (mul_nonneg hz.1 (sub_nonneg.mpr hz.2)))

end FrontSelection
