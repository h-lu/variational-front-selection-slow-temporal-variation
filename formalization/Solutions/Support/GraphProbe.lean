module

public import Solutions.Support.MovingLevel
public import Solutions.Support.ShortEnvelope
public import Solutions.Support.TimeSlide

/-! # Physical-time derivatives along a Lipschitz moving boundary -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

def graphOffset (T : ℝ) (F : Scalar) (t : ℝ) := T*F (t/T)
def alongGraph (T : ℝ) (F : Scalar) (u : Field) : Field :=
  fun t x => u t (x+graphOffset T F t)

variable {S T t x L r : ℝ} {F Q v : Scalar} {u : Field} {g : Medium}

lemma graph_cont (hF : ContinuousOn F (Icc 0 S)) (hT : 0 < T) :
    ContinuousOn (graphOffset T F) (Icc 0 (S*T)) :=
  continuousOn_const.mul (hF.comp (continuousOn_id.div_const T) (fun _ ht => div_mem_window hT ht))

lemma graph_slope (hT : 0 < T) (hS : 0 < S) (hF : ∃ C, LipschitzOnWith C F (Icc 0 S))
    (p : TimeProbe 1 (S*T) (graphDrift F T) Q t) (x : ℝ) :
    p.Slope (fun r => x+graphOffset T F r) p.β := by
  obtain ⟨C,hC⟩ := hF
  have hm (r) (hr : r ∈ Ioc 1 (S*T)) := div_mem_window hT
    (show r ∈ Icc 0 (S*T) from ⟨zero_le_one.trans hr.1.le,hr.2⟩)
  apply p.drift.congr'
  refine Eventually.of_forall fun n => ?_
  simp only [meanOn,graphDrift,graphOffset,intervalIntegral.integral_comp_div _ hT.ne',
    smul_eq_mul,(ac_subinterval (ac_lip hC hS.le) (hm _ (p.mem n)) (hm _ p.time)).integral_deriv_eq_sub]
  ring

lemma translated_second {f : Scalar} (hf : ContDiffAt ℝ 2 f (x+r)) :
    deriv (deriv (fun y => f (y+r))) x = deriv (deriv f) (x+r) := by
  have he : deriv (fun y => f (y+r)) =ᶠ[𝓝 x] fun y => deriv f (y+r) := by
    filter_upwards [((continuousAt_id.add continuousAt_const).eventually
      (hf.eventually (by norm_num)))] with y hy
    simpa using! ((has_first hy).comp y ((hasDerivAt_id' y).add_const r)).deriv
  exact he.deriv_eq.trans (by simpa using! ((has_second hf).comp x
    ((hasDerivAt_id' x).add_const r)).deriv)

namespace Parabolic

variable (q : Parabolic S T g v u)
include q

lemma along_joint (hF : ContinuousOn F (Icc 0 S)) : JointOn 1 (S*T) (alongGraph T F u) := by
  have hc := (graph_cont hF q.scale).comp (continuous_fst.continuousOn
    (s := Ioc 1 (S*T) ×ˢ (univ : Set ℝ))) (fun _ h => ⟨zero_le_one.trans h.1.1.le,h.1.2⟩)
  exact ContinuousOn.comp q.joint (continuous_fst.continuousOn.prodMk
    (continuous_snd.continuousOn.add hc)) (fun _ h => ⟨⟨zero_lt_one.trans h.1.1,h.1.2⟩,mem_univ _⟩)

lemma along_smooth (F : Scalar) (ht : t ∈ Ioc 1 (S*T)) :
    ContDiff ℝ 2 (alongGraph T F u t) :=
  (q.path.c2 q.first ⟨zero_lt_one.trans ht.1,ht.2⟩).comp (contDiff_id.add contDiff_const)

lemma along_slope (hF : ∃ C, LipschitzOnWith C F (Icc 0 S))
    (p : TimeProbe 1 (S*T) (graphDrift F T) Q t) (x : ℝ) :
    let U := alongGraph T F u
    p.Slope (fun r => U r x) (dxx U t x + p.β*dx U t x + reaction g (t/T) (U t x)) := by
  intro U
  let X := fun r => x+graphOffset T F r
  have hm (r) (hr : r ∈ Ioc 1 (S*T)) : r ∈ Ioc 0 (S*T) := ⟨zero_lt_one.trans hr.1,hr.2⟩
  have ht := hm t p.time
  have h₁ := graph_slope q.scale q.adm.1 hF p x
  have hf : ContinuousOn X (Icc 0 (S*T)) :=
    continuousOn_const.add (graph_cont hF.choose_spec.continuousOn q.scale)
  have h₂ : Tendsto (fun n => X (p.prev n)) atTop (𝓝 (X t)) :=
    (hf _ (Ioc_subset_Icc_self ht)).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨p.tend,Eventually.of_forall fun n => Ioc_subset_Icc_self (hm _ (p.mem n))⟩)
  choose z hz he using fun n => spaceQuot_mvt (q.path.diff (hm _ (p.mem n))) (X t) (X (p.prev n))
  have h₃ : Tendsto z atTop (𝓝 (X t)) := by
    have hl := tendsto_const_nhds.min h₂ (a₁ := X t)
    have hu := tendsto_const_nhds.max h₂ (a₁ := X t)
    simp only [min_self,max_self] at hl hu
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu (fun n => (hz n).1) (fun n => (hz n).2)
  have h₄ := q.path.gradient.cont.tendsto ht p.tend h₃ (Eventually.of_forall fun n => hm _ (p.mem n))
  have h₅ := p.deriv ((q.path.time q.first ht (X t)).mono_of_mem_nhdsWithin (by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht.1)] with r hr hr'
    exact ⟨hr',le_trans hr ht.2⟩))
  have hx : dx U t x = dx u t (X t) := by
    simpa [dx,U,alongGraph,X] using! (((q.path.diff ht _).hasDerivAt).comp x
      ((hasDerivAt_id' x).add_const (graphOffset T F t))).deriv
  have hxx : dxx U t x = dxx u t (X t) :=
    translated_second (q.path.c2 q.first ht).contDiffAt
  rw [hxx,hx,show dxx u t (X t) + _ + _ =
      (dxx u t (X t) + forcing (reaction g) T u t (X t)) + dx u t (X t)*p.β by
        change dxx u t (X t) + p.β*dx u t (X t) + reaction g (t/T) (u t (X t)) = _
        unfold forcing; ring]
  apply (Tendsto.add h₅ (h₄.mul h₁)).congr'
  refine Eventually.of_forall fun n => ?_
  change (u t (X t)-u (p.prev n) (X t))/_ + dx u (p.prev n) (z n)*((X t-X (p.prev n))/_)
    = (u t (X t)-u (p.prev n) (X (p.prev n)))/_
  rw [← he n,← mul_div_assoc,← add_div]
  congr 1
  linarith only [spaceQuot_mul u (p.prev n) (X t) (X (p.prev n))]

end Parabolic

end FrontSelection
