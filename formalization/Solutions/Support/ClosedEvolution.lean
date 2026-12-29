module

public import Solutions.Support.Axis
public import Solutions.Support.MaximumPrinciple

/-! # Identifying the mild evolution with a continuous classical solution -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {S T : ℝ} {g : Medium} {v : Scalar} {u w : Field}

/-- Continuous data give joint continuity at the lower boundary.  This
argument concerns the actual continuous representative of the datum. -/
lemma Parabolic.closed_joint (p : Parabolic S T g v u) (hv : Continuous v) :
    ContinuousOn (Function.uncurry u) (Icc 0 (S*T) ×ˢ univ) := by
  let H := fun z : ℝ × ℝ => ∫ y, kernel 1 y * v (z.2 - Real.sqrt z.1*y)
  have hc : Continuous H := by
    refine continuous_of_dominated (bound := kernel 1) (fun z => ?_)
      (fun z => Eventually.of_forall fun y => ?_) (kernel_int one_pos)
      (Eventually.of_forall fun y => ?_)
    · exact ((kernel_cont 1).mul (hv.comp (continuous_const.sub
        (continuous_const.mul continuous_id)))).aestronglyMeasurable
    · rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (kernel_nonneg _ _)]
      have hi := p.initial.2 (z.2 - Real.sqrt z.1*y)
      rw [abs_of_nonneg hi.1]
      exact mul_le_of_le_one_right (kernel_nonneg _ _) hi.2
    exact continuous_const.mul (hv.comp (continuous_snd.sub
      (continuous_fst.sqrt.mul continuous_const)))
  have h₀ (x : ℝ) : H (0,x) = v x := by
    simp [H,integral_mul_const,kernel_mass one_pos]
  obtain ⟨M,hm⟩ := forcing_strip p.adm.react_cont p.scale le_rfl p.joint p.range
  rintro ⟨t,x⟩ ⟨ht,hx⟩
  change t ∈ Icc 0 (S*T) at ht
  rcases ht.1.eq_or_lt with he|he
  · subst t
    have hlim : Tendsto (fun z => Function.uncurry u z - H z)
        (𝓝[Icc 0 (S*T) ×ˢ (univ : Set ℝ)] (0,x)) (𝓝 0) := by
      apply squeeze_zero_norm' _ (a := fun z => (z.1-0)*M)
      · simpa using ((continuous_fst.continuousWithinAt (x := ((0:ℝ),x))
          (s := Icc 0 (S*T) ×ˢ (univ : Set ℝ))).tendsto.sub_const 0).mul_const M
      filter_upwards [eventually_mem_nhdsWithin] with ⟨s,y⟩ hy
      change ‖u s y - H (s,y)‖ ≤ (s-0)*M
      rcases hy.1.1.eq_or_lt with hs|hs
      · change 0 = s at hs
        subst s; simp [h₀,p.mild.1]
      have hs' : s ∈ Ioc 0 (S*T) := ⟨hs,hy.1.2⟩
      have ha : H (s,y) = heat s v y :=
        (kernel_change hs (fun z => v (y-z))).symm.trans (heat_reflect s v y).symm
      rw [ha,Real.norm_eq_abs,p.mild.law _ hs',sub_zero,add_sub_cancel_left]
      simpa using potential_bound hm hs' y
    have hl := hlim.add (hc.continuousWithinAt.tendsto)
    simp only [sub_add_cancel,zero_add,h₀] at hl
    change Tendsto _ _ (𝓝 (u 0 x))
    rwa [p.mild.1]
  have hh := p.joint (x := (t,x)) ⟨⟨he,ht.2⟩,hx⟩
  apply hh.mono_of_mem_nhdsWithin
  filter_upwards [eventually_mem_nhdsWithin,continuous_fst.continuousWithinAt
    (x := (t,x)) |>.tendsto.eventually (lt_mem_nhds he)] with z hz hz'
  exact ⟨⟨hz',hz.1.2⟩,hz.2⟩

structure ClosedEvolution (S T : ℝ) (g : Medium) (u : Field) : Prop where
  joint : ContinuousOn (Function.uncurry u) (Icc 0 (S*T) ×ˢ univ)
  range : InRange S T u
  space : ∀ t ∈ Ioo 0 (S*T), ContDiff ℝ 2 (u t)
  time : ∀ t ∈ Ioo 0 (S*T), ∀ x,
    HasDerivAt (fun r => u r x) (dxx u t x + reaction g (t/T) (u t x)) t

lemma ClosedEvolution.compare (h : ClosedEvolution S T g u) (h' : ClosedEvolution S T g w)
    (hg : Admissible S g) (hT : 0 < T) (hi : u 0 = w 0)
    {t : ℝ} (ht : t ∈ Icc 0 (S*T)) (x : ℝ) : u t x ≤ w t x := by
  obtain ⟨L,hL,hl⟩ := hg.lipschitz_reaction
  have hd : SubHeat 0 (S*T) L (fun t y => u t y - w t y) := by
    intro r hr y hy
    have hu := (h.space _ hr).contDiffAt (x := y)
    have hw := (h'.space _ hr).contDiffAt (x := y)
    refine ⟨hu.sub hw,_,(h.time _ hr _).sub (h'.time _ hr _),?_⟩
    have hr' := Ioo_subset_Icc_self hr
    have hh := (le_abs_self _).trans (hl _ (div_mem_window hT hr')
      _ (h.range _ hr' y) _ (h'.range _ hr' y))
    rw [abs_of_pos hy] at hh
    unfold dxx dx
    rw [second_sub hu hw]
    linarith only [hh]
  exact sub_nonpos.mp (hd.compare le_rfl hL.le (h.joint.sub h'.joint) (fun r hr y =>
    (sub_le_self _ (h'.range _ hr y).1).trans (h.range _ hr y).2)
    (fun y => by simp [hi]) ht x)

lemma ClosedEvolution.solves (h : ClosedEvolution S T g u) (hg : Admissible S g)
    (hT : 0 < T) (hi : u 0 = v) (hv : Trace v) (hc : Continuous v) :
    Solves S T g v u := by
  obtain ⟨w,hw,_⟩ := hg.well_posed hT hv
  have p := hw.regular hg hT hv
  have h' : ClosedEvolution S T g w :=
    ⟨p.closed_joint hc,p.range,fun _ ht => p.path.c2 p.first (Ioo_subset_Ioc_self ht),
      fun _ => p.time⟩
  refine hw.same_strip hg hT hv ?_
  intro t ht
  funext x
  have he := hi.trans hw.1.1.symm
  exact le_antisymm (h.compare h' hg hT he ht x) (h'.compare h hg hT he.symm ht x)

end FrontSelection
