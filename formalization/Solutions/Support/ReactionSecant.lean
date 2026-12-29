module

public import Solutions.Support.HeatOrder

/-! # A continuous linear potential for differences of solutions -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

def meanDerivative (g : Medium) (s y z : ℝ) :=
  ∫ θ in (0:ℝ)..1, reactionD g s (θ*(y-z)+z)

def diffPotential (g : Medium) (T L : ℝ) (u w : Field) : Field :=
  fun r x => L + meanDerivative g (r/T) (u r x) (w r x)

variable {S T s y z θ L M t : ℝ} {v V : Scalar} {g : Medium} {u w : Field}

lemma unit_segment (hy : y ∈ unitI) (hz : z ∈ unitI) (hθ : θ ∈ unitI) :
    θ*(y-z)+z ∈ unitI := by
  rw [show θ*(y-z)+z = θ*y+(1-θ)*z by ring]
  exact (convex_Icc (0:ℝ) 1) hy hz hθ.1 (sub_nonneg.mpr hθ.2) (by ring)

lemma Admissible.meanDerivative_mul (hg : Admissible S g) (hs : s ∈ Icc 0 S)
    (hy : y ∈ unitI) (hz : z ∈ unitI) :
    meanDerivative g s y z * (y-z) = reaction g s y - reaction g s z := by
  have hd : ContinuousOn (fun θ => reactionD g s (θ*(y-z)+z)) unitI :=
    hg.reactD_cont.comp (continuousOn_const.prodMk (continuousOn_id.mul_const _ |>.add_const _))
      (fun _ h => ⟨hs,unit_segment hy hz h⟩)
  have hf : ContinuousOn (fun θ => reaction g s (θ*(y-z)+z)) unitI :=
    hg.react_cont.comp (continuousOn_const.prodMk (continuousOn_id.mul_const _ |>.add_const _))
      (fun _ h => ⟨hs,unit_segment hy hz h⟩)
  unfold meanDerivative
  rw [← intervalIntegral.integral_mul_const]
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hf ?_ ?_).trans (by simp)
  · intro r hr
    have ha := ((hasDerivAt_id' r).mul_const (y-z)).add_const z
    rw [one_mul] at ha
    refine (hg.react_deriv hs (unit_segment hy hz (Ioo_subset_Icc_self hr))).comp_hasDerivAt r ha ?_
    filter_upwards [Icc_mem_nhds hr.1 hr.2] with _ h
    exact unit_segment hy hz h
  exact (ContinuousOn.mono (hd.mul_const (y-z))
    (by rw [uIcc_of_le zero_le_one]; exact Subset.rfl)).intervalIntegrable

lemma diffPotential_data (p : Parabolic S T g v u) (q : Parabolic S T g V w)
    (hL : ∀ s ∈ Icc 0 S, ∀ z ∈ unitI, |reactionD g s z| ≤ L) :
    StripData 0 (S*T) (2*L) (diffPotential g T L u w) ∧
    ∀ r ∈ Ioc 0 (S*T), ∀ x, 0 ≤ diffPotential g T L u w r x := by
  let F := fun (a : ℝ × ℝ) θ => reactionD g (a.1/T) (θ*(u a.1 a.2 - w a.1 a.2)+w a.1 a.2)
  let D : Set (ℝ × ℝ) := Ioc 0 (S*T) ×ˢ univ
  have hm (a : ℝ × ℝ) (ha : a ∈ D) (θ : ℝ) (hθ : θ ∈ unitI) :
      (a.1/T,θ*(u a.1 a.2-w a.1 a.2)+w a.1 a.2) ∈ Icc 0 S ×ˢ unitI :=
    ⟨div_mem_window p.scale (Ioc_subset_Icc_self ha.1),
      unit_segment (p.range _ (Ioc_subset_Icc_self ha.1) _) (q.range _ (Ioc_subset_Icc_self ha.1) _) hθ⟩
  have hc (a : ℝ × ℝ) (ha : a ∈ D) : ContinuousOn (F a) unitI :=
    p.adm.reactD_cont.comp (continuousOn_const.prodMk
      ((continuousOn_id.mul_const _).add_const _)) (hm a ha)
  have ht (θ : ℝ) (hθ : θ ∈ unitI) : ContinuousOn (fun a => F a θ) D :=
    p.adm.reactD_cont.comp ((continuous_fst.continuousOn.div_const T).prodMk
      ((continuousOn_const.mul (ContinuousOn.sub p.joint q.joint)).add q.joint))
      (fun _ ha => hm _ ha _ hθ)
  have hb (a : ℝ × ℝ) (ha : a ∈ D) (θ : ℝ) (hθ : θ ∈ unitI) : ‖F a θ‖ ≤ L := by
    rw [Real.norm_eq_abs]
    exact hL _ (hm _ ha _ hθ).1 _ (hm _ ha _ hθ).2
  have h₁ (a : ℝ × ℝ) (ha : a ∈ D) : |meanDerivative g (a.1/T) (u a.1 a.2) (w a.1 a.2)| ≤ L := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := F a) (a := 0) (b := 1) (C := L)
      (by rw [uIoc_of_le zero_le_one]; exact fun θ h => hb a ha _ (Ioc_subset_Icc_self h))
    simpa [meanDerivative,F] using h
  have h₂ (a : ℝ × ℝ) (ha : a ∈ D) :
      diffPotential g T L u w a.1 a.2 ∈ Icc 0 (2*L) := by
    obtain ⟨h,h'⟩ := abs_le.mp (h₁ a ha)
    unfold diffPotential
    constructor <;> linarith
  refine ⟨⟨?_,fun r hr x => ?_⟩,fun r hr x => (h₂ (r,x) ⟨hr,mem_univ _⟩).1⟩
  · intro a ha
    change Tendsto (fun a => L + ∫ θ in (0:ℝ)..1, F a θ) (𝓝[D] a) (𝓝 (L+∫ θ in (0:ℝ)..1, F a θ))
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    apply Tendsto.const_add
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => L) ?_ ?_
      (integrableOn_const (by simp)) ?_
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact ((hc _ hz).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [self_mem_nhdsWithin] with z hz
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
      exact hb z hz θ (Ioc_subset_Icc_self hθ)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    exact ht θ (Ioc_subset_Icc_self hθ) a ha
  have hh := h₂ (r,x) ⟨hr,mem_univ _⟩
  exact (abs_of_nonneg hh.1).trans_le hh.2

def linearForce (k u : Field) : Field := fun r y => k r y * u r y

lemma HeatFlow.congr_force {a b : ℝ} {z : Field} (h : HeatFlow a b v w u)
    (he : ∀ t ∈ Ioc a b, ∀ x, z t x = w t x) : HeatFlow a b v z u := by
  intro t ht x
  rw [h _ ht]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro r hr
  dsimp only
  rw [show z r = w r from funext (he r (open_time ht hr))]

lemma Parabolic.linear_difference (p : Parabolic S T g v u) (q : Parabolic S T g V w)
    (L : ℝ) :
    let W := weighted L (fun r x => u r x-w r x)
    let k := diffPotential g T L u w
    HeatFlow 0 (S*T) (fun x => v x - V x) (linearForce k W) W := by
  obtain ⟨C,hC⟩ := p.adm.extension
  have hf := p.ext_force hC
  have hw := q.ext_force hC
  have hh := p.mild.law.sub q.mild.law p.initial.bdd q.initial.bdd hf hw
  obtain ⟨A,ha⟩ := p.mild.strip p.joint
  obtain ⟨B,hb⟩ := q.mild.strip q.joint
  have h := hh.exp (p.initial.bdd.sub q.initial.bdd) (hf.sub hw) (ha.sub hb) le_rfl L
  simp only [mul_zero,Real.exp_zero,one_mul] at h
  apply h.congr_force
  intro r hr x
  have ht := Ioc_subset_Icc_self hr
  have he := p.adm.meanDerivative_mul (div_mem_window p.scale ht) (p.range r ht x) (q.range r ht x)
  simp only [linearForce,diffPotential,forcing,weighted,← he]
  ring

end FrontSelection
