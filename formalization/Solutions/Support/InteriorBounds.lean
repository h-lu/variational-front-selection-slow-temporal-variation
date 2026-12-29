module

public import Solutions.Support.NonlinearRegularity
public import Solutions.Support.Logistic

/-! # Uniform interior derivative bounds over all traces -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {a b t S T M N : ℝ} {g : Medium} {u w : Field} {v : Scalar}

def spaceBound (h M N : ℝ) := gradNorm h*M + ∫ r in Ioo 0 h, gradNorm r*N

lemma HeatPath.space_bound (hp : HeatPath b w u) (ha : 0 < a)
    (ht : t ∈ Ioc a b) (hv : ∀ x, |u a x| ≤ M)
    (hw : ∀ s ∈ Ioc a t, ∀ x, |w s x| ≤ N) (x : ℝ) :
    |dx u t x| ≤ spaceBound (t-a) M N := by
  have ha' : a ∈ Ioo 0 b := ⟨ha,ht.1.trans_le ht.2⟩
  have hi : BoundedData M (u a) :=
    ⟨(hp.data.cont.slice (Ioo_subset_Ioc_self ha')).aemeasurable,hv⟩
  obtain ⟨K,hK⟩ := hp.force _ ha'
  have hq : StripData a t N w :=
    ⟨ContinuousOn.mono hK.cont (prod_mono (Ioc_subset_Ioc_right ht.2) Subset.rfl),hw⟩
  rw [dx,((hp.start _ ha').space hi hK ht x).deriv]
  exact (abs_add_le _ _).trans (add_le_add (dx_gaussian.estimate hi (sub_pos.mpr ht.1) x)
    ((dx_gaussian.potential_data gradNorm_int hq).bound _ (right_mem_Ioc.mpr ht.1) x))

lemma field_bound {F : Medium}
    (hc : ContinuousOn (Function.uncurry F) (Icc 0 S ×ˢ unitI)) :
    ∃ C > (0:ℝ), ∀ s ∈ Icc 0 S, ∀ z ∈ unitI, |F s z| ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
  refine ⟨|C|+1,by positivity,fun s hs z hz => ?_⟩
  rw [← Real.norm_eq_abs]
  exact (hC (s,z) ⟨hs,hz⟩).trans ((le_abs_self C).trans (le_add_of_nonneg_right one_pos.le))

lemma Parabolic.space_bounds (p : Parabolic S T g v u)
    (hM : ∀ s ∈ Icc 0 S, ∀ z ∈ unitI, |reaction g s z| ≤ M)
    (hN : ∀ s ∈ Icc 0 S, ∀ z ∈ unitI, |reactionD g s z| ≤ N) :
    let A := spaceBound (1/2) 1 M
    let B := spaceBound (1/2) A (N*A)
    (∀ t ∈ Icc 1 (S*T), ∀ x, |dx u t x| ≤ A) ∧
    (∀ t ∈ Icc 2 (S*T), ∀ x, |dxx u t x| ≤ B) := by
  let A := spaceBound (1/2) 1 M
  have h₁ : ∀ t ∈ Icc 1 (S*T), ∀ x, |dx u t x| ≤ A := by
    intro t ht x
    have ha : 0 < t-1/2 := by linarith [ht.1]
    have hr : t ∈ Ioc (t-1/2) (S*T) := ⟨by linarith,ht.2⟩
    have hd : Trace (u (t-1/2)) :=
      ⟨p.mild.2.2.1 _ ⟨ha.le,hr.1.le.trans ht.2⟩,p.range _ ⟨ha.le,hr.1.le.trans ht.2⟩⟩
    unfold A
    rw [← sub_sub_cancel t (1/2)]
    apply p.path.space_bound ha hr hd.bdd.bound _ x
    intro s hs z
    have hs' : s ∈ Icc 0 (S*T) := ⟨ha.le.trans hs.1.le,hs.2.trans ht.2⟩
    exact hM _ (div_mem_window p.scale hs') _ (p.range _ hs' _)
  refine ⟨h₁,fun t ht x => ?_⟩
  have ha : 1 ≤ t-1/2 := by linarith [ht.1]
  have hr : t ∈ Ioc (t-1/2) (S*T) := ⟨by linarith,ht.2⟩
  change _ ≤ spaceBound (1/2) A (N*A)
  rw [← sub_sub_cancel t (1/2)]
  refine p.first.space_bound (zero_lt_one.trans_le ha) hr
    (h₁ _ ⟨ha,hr.1.le.trans ht.2⟩) ?_ x
  intro s hs z
  have hs' : s ∈ Icc 1 (S*T) := ⟨ha.trans hs.1.le,hs.2.trans ht.2⟩
  have hs₀ : s ∈ Ioc 0 (S*T) := ⟨zero_lt_one.trans_le hs'.1,hs'.2⟩
  have hq := hN _ (div_mem_window p.scale (Ioc_subset_Icc_self hs₀))
    _ (p.range s (Ioc_subset_Icc_self hs₀) z)
  rw [dx,(p.force_deriv hs₀ z).deriv,abs_mul]
  exact mul_le_mul hq (h₁ _ hs' z) (abs_nonneg _) ((abs_nonneg _).trans hq)

lemma Admissible.inverse_bound (hg : Admissible S g)
    {K m : ℝ} (hK : 0 < K) (hm : 0 < m) :
    ∃ C > (0:ℝ), ∀ T > (0:ℝ), ∀ (v : Scalar) (u : Field), Trace v → Solves S T g v u →
      ∀ t ∈ Icc 2 (S*T), ∀ y ∈ Icc (-K) K, ∀ x,
        let p := slopeAt u t x y
        m ≤ p →
        |(dxx u t x + reaction g (t/T) (logistic y)) / (-dx u t x)| +
          |skew y * p - dxx u t x / (p * jac y)| ≤ C := by
  obtain ⟨M,hM,hf⟩ := field_bound hg.react_cont
  obtain ⟨N,hN,hf'⟩ := field_bound hg.reactD_cont
  obtain ⟨z,_,hj⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (neg_le_self hK.le)) jac_continuous.continuousOn
  let A := spaceBound (1/2) 1 M
  let B := spaceBound (1/2) A (N*A)
  have hz := jac_pos z
  refine ⟨(|B|+M)/(m*jac z)+(|A|/jac z+|B|/(m*jac z)),by positivity,?_⟩
  intro T hT v u hv hu t ht y hy x p hp
  have ht' : t ∈ Icc 1 (S*T) := ⟨by linarith [ht.1],ht.2⟩
  obtain ⟨h₁,h₂⟩ := (hu.regular hg hT hv).space_bounds hf hf'
  have hx : |dx u t x| ≤ |A| := (h₁ t ht' x).trans (le_abs_self A)
  have hx' : |dxx u t x| ≤ |B| := (h₂ t ht x).trans (le_abs_self B)
  have hr := hf _ (div_mem_window hT ⟨zero_le_one.trans ht'.1,ht.2⟩) _ (logistic_unit y)
  have he : p*jac y = -dx u t x := div_mul_cancel₀ _ (jac_pos y).ne'
  have hlow : m*jac z ≤ p*jac y := mul_le_mul hp (hj hy) hz.le (hm.le.trans hp)
  have hpos := mul_pos hm hz
  have hd : 0 < p*jac y := hpos.trans_le hlow
  have hpx : |p| ≤ |A|/jac z := by
    rw [show p = -dx u t x/jac y from rfl,abs_div,abs_neg,abs_of_pos (jac_pos y)]
    exact div_le_div₀ (abs_nonneg _) hx hz (hj hy)
  rw [← he,abs_div,abs_of_pos hd]
  apply add_le_add (div_le_div₀ (by positivity)
    ((abs_add_le _ _).trans (add_le_add hx' hr)) hpos hlow)
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_div,abs_of_pos hd]
  exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (skew_abs _)).trans hpx)
    (div_le_div₀ (abs_nonneg _) hx' hpos hlow)

end FrontSelection
