module

public import Solutions.Support.NagumoWave
public import Solutions.Support.RecordReturn
public import Solutions.Support.MovingMaximum

/-! # The Nagumo step path and its first departure -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

lemma departure_axis {d : ℝ} {X C : Scalar} (hd : 0 ≤ d)
    (he : EqOn X C (Icc 0 d))
    (hne : ∀ᶠ s in 𝓝[>] d, X s ≠ C s) :
    departure (Ici 0) X C = (d : EReal) := by
  apply le_antisymm
  · apply ge_of_tendsto (EReal.tendsto_coe.mpr (show Tendsto (fun s : ℝ => s)
      (𝓝[>] d) (𝓝 d) from tendsto_id.mono_left nhdsWithin_le_nhds))
    filter_upwards [eventually_mem_nhdsWithin,hne] with s hs h
    exact sInf_le ⟨s,⟨hd.trans (le_of_lt hs),hd.trans_lt hs,h⟩,rfl⟩
  apply le_sInf
  rintro _ ⟨u,⟨hu,_,hn⟩,rfl⟩
  exact EReal.coe_le_coe_iff.mpr (le_of_not_gt fun h => hn (he ⟨hu,h.le⟩))

lemma no_departure {X C : Scalar} (he : EqOn X C (Ici 0)) : departure (Ici 0) X C = ⊤ := by
  have hz : {s ∈ Ici (0:ℝ) | 0 < s ∧ X s ≠ C s} = ∅ :=
    eq_empty_of_forall_notMem fun _ h => h.2.2 (he h.1)
  rw [departure,hz,image_empty,sInf_empty]

namespace Nagumo

variable {s r S : ℝ}

lemma primitive_eq (s : ℝ) : primitive (growth nagumo) s = s^2/2 := by
  rw [growth_eq,primitive]
  simp

lemma average_eq (r s : ℝ) : average (growth nagumo) r s = (r+s)/2 := by
  by_cases he : r = s
  · rw [he,average_diag,growth_eq]; ring
  rw [average,ite_eq_right he,primitive_eq,primitive_eq,div_eq_iff (sub_ne_zero.mpr (Ne.symm he))]
  ring

lemma cont_eq (hs : 0 ≤ s) : continued (growth nagumo) (fun _ => qN) s = nagumoC s := by
  rw [continued_constant (by rw [growth_eq]; exact continuousOn_id) _
    (right_mem_Icc.mpr hs),primitive_eq,nagumoC]
  ring

lemma root_eq (s : ℝ) : chordRoot (growth nagumo) 0 s = nagumoRoot s := by
  rw [chordRoot,average_eq,zero_add,nagumoRoot]

lemma root_sq (hs : 0 ≤ s) : nagumoRoot s ^ 2 = s/2 :=
  Real.sq_sqrt (by positivity)

lemma root_pos (hs : 0 < s) : 0 < nagumoRoot s := Real.sqrt_pos.mpr (by positivity)
lemma root_one : nagumoRoot 1 = qN := by simp [nagumoRoot,qN]

lemma step_early : EqOn (stepPath nagumo) nagumoC (Icc 0 1) := by
  intro s hs
  rcases hs.1.eq_or_lt with he|hp
  · subst s; simp [stepPath,position,nagumoC]
  rw [← cont_eq hs.1,(Record.step_iff (medium _ one_pos) (branch 1) ⟨hp,hs.2⟩)]
  have h := Record.maximum (medium _ one_pos).growth_continuous qN hs
  obtain ⟨t,ht,ht'⟩ := h.1
  apply le_antisymm _ (Record.maximum_nonneg (medium _ one_pos).growth_continuous qN hs)
  rw [← ht',Record.difference,primitive_eq,square]
  nlinarith [ht.1,ht.2.trans hs.2]

lemma step_ne (hs : 1 < s) : stepPath nagumo s ≠ nagumoC s := by
  have hp := one_pos.trans hs
  have hg := medium _ hp
  rw [← cont_eq hp.le,ne_eq,Record.step_iff hg (branch s) (right_mem_Ioc.mpr hp)]
  have h := (Record.maximum hg.growth_continuous qN (right_mem_Icc.mpr hp.le)).2
    (mem_image_of_mem _ (right_mem_Icc.mpr hp.le))
  rw [Record.difference,primitive_eq,square] at h
  nlinarith

lemma step_late (hs : 1 ≤ s) : stepPath nagumo s = 2*s*nagumoRoot s := by
  have hh : 1/2 < s := by linarith
  have hr : Ramp s (1/2) nagumo (fun _ => qN) :=
    ⟨medium _ (by linarith),branch _,by rw [growth_eq]; exact strictMonoOn_id,crossing hh⟩
  have hn : LaunchSign s (1/2) (growth nagumo) (fun _ => qN) false := by
    intro t ht r _
    refine ⟨-(1/2),?_,by simp⟩
    simp only [testG,average_eq]
    convert! (((hasDerivAt_id' r).add_const t).div_const 2).const_sub (qN^2) using 1
  obtain ⟨r,_,he,hv,_⟩ := (hr.negative_test hn).2 s (right_mem_Ioc.mpr hh)
  rw [ite_eq_left (by rw [testG,square,average_eq]; linarith)] at he
  subst r
  rw [hv,objective,continued,primitive_zero,zero_add,linear,root_eq,sub_zero]

lemma step_departure : departure (Ici 0) (stepPath nagumo) nagumoC = 1 := by
  simpa using departure_axis zero_le_one step_early
    (eventually_mem_nhdsWithin.mono fun _ hs => step_ne hs)

end Nagumo

end FrontSelection
