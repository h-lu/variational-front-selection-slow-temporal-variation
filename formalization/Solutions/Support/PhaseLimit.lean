module

public import Solutions.Support.PhaseRegularization

/-! # Uniform stability and removal of the regularization -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {F Z V : Scalar} {t ε δ c : ℝ}

lemma PhaseEq.error (hz : PhaseEq F c ε Z) (hv : PhaseEq F c δ V)
    (hc : 0 ≤ c) (hd : 0 ≤ δ) (ht : t ∈ unitI) : Z t ≤ V t + 2*c*δ := by
  have hm : 0 ≤ 2*c*δ := by positivity
  have hle := scalar_error hz.cont hv.cont (hz.zero.trans_le hv.zero.ge) hm
    (fun x hx hgt => by
      refine ⟨_,_,hz.ode x hx,hv.ode x hx,?_⟩
      have hcut := (rootCut_le hd (V x)).trans (add_le_add
        ((Real.sqrt_le_sqrt hgt.le).trans (rootCut_lower ε (Z x))) le_rfl)
      linarith only [mul_le_mul_of_nonneg_left hcut (show 0 ≤ 2*c by positivity)]) ht
  rw [sub_zero] at hle
  exact hle.trans (add_le_add le_rfl (mul_le_of_le_one_right hm ht.2))

lemma PhaseEq.flow_cont (hz : PhaseEq F c ε Z) (hF : ContinuousOn F unitI) :
    ContinuousOn (fun x => F x - 2*c*rootCut ε (Z x)) unitI :=
  hF.sub (continuousOn_const.mul ((hz.cont.sup continuousOn_const).sqrt))

lemma PhaseEq.integral (hz : PhaseEq F c ε Z) (hF : ContinuousOn F unitI) (ht : t ∈ unitI) :
    (∫ x in (0:ℝ)..t, F x - 2*c*rootCut ε (Z x)) = Z t := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (hz.cont.mono (Icc_subset_Icc le_rfl ht.2))
    (fun x hx => hz.ode x (Ioo_subset_Ioo le_rfl ht.2 hx))
    (window_integrable (hz.flow_cont hF) (left_mem_Icc.mpr zero_le_one) ht)
  rwa [hz.zero,sub_zero] at h

lemma limiting_phase (hF : ContinuousOn F unitI) (hc : 0 ≤ c)
    (V : ℝ → Scalar) (h : ∀ ε ∈ Ioc (0:ℝ) 1, PhaseEq F c ε (V ε))
    (hZ : ∀ x ∈ unitI, IsLUB ((fun ε => V ε x) '' Ioc (0:ℝ) 1) (Z x)) :
    PhaseEq F c 0 Z := by
  have hV : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ∈ Ioc (0:ℝ) 1 := Ioc_mem_nhdsGT zero_lt_one
  have hv : TendstoUniformlyOn V Z (𝓝[>] 0) unitI := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro d hd
    have hsmall : Tendsto (fun ε : ℝ => 2*c*ε) (𝓝[>] 0) (𝓝 0) := by
      simpa using (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds).const_mul (2*c)
    filter_upwards [hV,hsmall.eventually (gt_mem_nhds hd)] with ε he he'
    intro x hx
    have ha := hZ x hx
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (ha.1 ⟨ε,he,rfl⟩))]
    refine (sub_le_iff_le_add'.mpr (ha.2 ?_)).trans_lt he'
    rintro _ ⟨δ,hδ,rfl⟩
    exact (h δ hδ).error (h ε he) hc he.1.le hx
  have hzc := hv.continuousOn ((hV.mono fun _ he => (h _ he).cont).frequently)
  let A := fun x => |F x| + 2*c*(Real.sqrt (Z x) + 1)
  let B := fun x => F x - 2*c*rootCut 0 (Z x)
  have ha : ContinuousOn A unitI :=
    hF.abs.add (continuousOn_const.mul (hzc.sqrt.add continuousOn_const))
  have hb : ContinuousOn B unitI :=
    hF.sub (continuousOn_const.mul ((hzc.sup continuousOn_const).sqrt))
  have he : EqOn Z (primitive B) unitI := by
    intro t ht
    have hi : uIoc 0 t ⊆ unitI := by
      rw [uIoc_of_le ht.1]
      exact Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2)
    let f (ε x : ℝ) := F x - 2*c*rootCut ε (V ε x)
    have htend : Tendsto (fun ε => ∫ x in (0:ℝ)..t, f ε x) (𝓝[>] 0) (𝓝 (primitive B t)) := by
      apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence A _ _
        (window_integrable ha (left_mem_Icc.mpr zero_le_one) ht)
      · exact Eventually.of_forall fun x hx => by
          have he : Tendsto (fun ε => ε) (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
            tendsto_id
          exact tendsto_const_nhds.sub
            (tendsto_const_nhds.mul (((hv.tendsto_at (hi hx)).max (he.pow 2)).sqrt))
      · filter_upwards [hV] with ε hε
        exact (((h ε hε).flow_cont hF).mono hi).aestronglyMeasurable measurableSet_uIoc
      filter_upwards [hV] with ε hε
      refine Eventually.of_forall fun x hx => ?_
      have hcut := (rootCut_le hε.1.le (V ε x)).trans
        (add_le_add (Real.sqrt_le_sqrt ((hZ x (hi hx)).1 ⟨ε,hε,rfl⟩)) hε.2)
      rw [Real.norm_eq_abs]
      apply (abs_sub _ _).trans
      rw [abs_of_nonneg (mul_nonneg (by positivity : 0 ≤ 2*c)
        (hε.1.le.trans (rootCut_ge hε.1.le (V ε x))))]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hcut (by positivity))
    exact tendsto_nhds_unique (hv.tendsto_at ht) (htend.congr'
      (hV.mono fun _ hε => (h _ hε).integral hF ht))
  refine ⟨(he (left_mem_Icc.mpr zero_le_one)).trans (primitive_zero _),hzc,fun t ht => ?_⟩
  apply (primitive_deriv_interior hb ht).congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with x hx using he hx

lemma phase_exists (hF : ContinuousOn F unitI) (hc : 0 ≤ c) : ∃ Z, PhaseEq F c 0 Z := by
  choose! V hV using fun ε => phase_cut_exists hF hc (ε := ε)
  let Z x := sSup ((fun ε => V ε x) '' Ioc (0:ℝ) 1)
  refine ⟨Z,limiting_phase hF hc V hV (fun x hx => ?_)⟩
  have h1 : (1:ℝ) ∈ Ioc (0:ℝ) 1 := right_mem_Ioc.mpr zero_lt_one
  refine isLUB_csSup ⟨_,1,h1,rfl⟩ ?_
  refine ⟨V 1 x + 2*c*1,?_⟩
  rintro _ ⟨ε,hε,rfl⟩
  exact (hV ε hε).error (hV 1 h1) hc zero_le_one hx

end FrontSelection
