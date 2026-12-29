module

public import Solutions.Support.HalfPicard

/-! # The reflected equation and the prescribed half-line kernel -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

def graphDrift (F : Scalar) (T t : ℝ) := deriv F (t/T)
def graphRate (a : Scalar) (T σ t : ℝ) := a (t/T) + σ

variable {r s T σ L K N M t x : ℝ} {F a v B Q : Scalar} {u D w : Field}

lemma scale_Ioc (hT : 0 < T) (ht : t ∈ Ioc (r*T) (s*T)) : t/T ∈ Ioc r s :=
  ⟨(lt_div_iff₀ hT).mpr ht.1,(div_le_iff₀ hT).mpr ht.2⟩

lemma scale_Icc (hT : 0 < T) (ht : t ∈ Icc (r*T) (s*T)) : t/T ∈ Icc r s :=
  ⟨(le_div_iff₀ hT).mpr ht.1,(div_le_iff₀ hT).mpr ht.2⟩

lemma drift_bounds (hT : 0 < T) (hrs : r < s)
    (ha : ContinuousOn a (Icc r s)) (hF : ∃ C, LipschitzOnWith C F (Icc r s)) (σ : ℝ) :
    ∃ L, DriftBounds (r*T) (s*T) L (graphDrift F T) (graphRate a T σ) := by
  obtain ⟨C,hC⟩ := hF
  obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn (ha.add (continuousOn_const (c := σ)))
  let L := max (max (C:ℝ) |deriv F s|) A
  refine ⟨L,mul_lt_mul_of_pos_right hrs hT,⟨⟨fun t _ => graphDrift F T t,
    (measurable_deriv F).comp (measurable_fst.div_const T),fun _ _ => rfl⟩,?_⟩,⟨?_,?_⟩⟩
  · intro t ht _
    have h := scale_Ioc hT ht
    apply le_trans _ (le_max_left _ _)
    unfold graphDrift
    rcases h.2.eq_or_lt with e|e
    · rw [e]; exact le_max_right _ _
    rw [← Real.norm_eq_abs]
    exact (norm_deriv_le_of_lipschitzOn (Icc_mem_nhds h.1 e) hC).trans (le_max_left _ _)
  · apply JointOn.borel
    change ContinuousOn (fun p : ℝ × ℝ => a (p.1/T) + σ) (Ioc (r*T) (s*T) ×ˢ univ)
    apply ContinuousOn.add _ continuousOn_const
    exact ha.comp (continuous_fst.continuousOn.div_const T)
      (fun _ hp => Ioc_subset_Icc_self (scale_Ioc hT hp.1))
  intro t ht _
  rw [← Real.norm_eq_abs]
  exact (hA _ (Ioc_subset_Icc_self (scale_Ioc hT ht))).trans (le_max_right _ _)

lemma half_kernel (h : DriftBounds (r*T) (s*T) L (graphDrift F T) (graphRate a T σ))
    (hw : MeasStrip (r*T) (s*T) K w) (hu : StripData (r*T) (s*T) M u)
    (he : ∀ τ ∈ Ioc (r*T) (s*T), ∀ y > 0, u τ y = D τ y)
    (ht : t ∈ Ioc (r*T) (s*T)) (x : ℝ) {τ : ℝ} (hτ : τ ∈ Ioo (r*T) t) :
    IntegrableOn (halfTerm F a T σ w D t x τ) (Ioi 0) ∧
      convolve kernel (t-τ) (massSource (graphRate a T σ) w u τ) x +
        convolve (dx kernel) (t-τ) (driftSource (graphDrift F T) u τ) x =
        ∫ y in Ioi 0, halfTerm F a T σ w D t x τ y := by
  have hτ' := open_time ht hτ
  have hp := sub_pos.mpr hτ.2
  have hi := gaussian_bound.conv_int ((h.mass hw hu).data hτ') hp x
  have hj := dx_gaussian.conv_int ((h.flux hu).data hτ') hp x
  rw [convolve,convolve,← integral_add hi hj]
  refine reflect_integral (hi.add hj) (fun y hy => ?_)
  simp only [halfTerm,dirichlet_deriv,massSource,driftSource,
    oddPart_neg,evenPart_neg,oddPart_pos _ hy,evenPart_pos _ hy,graphRate,graphDrift,
    he τ hτ' y hy,sub_neg_eq_add,dirichlet]
  ring

lemma half_integrals (h : DriftBounds (r*T) (s*T) L (graphDrift F T) (graphRate a T σ))
    (hv : HalfData N v) (hw : MeasStrip (r*T) (s*T) K w) (hu : StripData (r*T) (s*T) M u)
    (he : ∀ τ ∈ Ioc (r*T) (s*T), ∀ y > 0, u τ y = D τ y)
    (ht : t ∈ Ioc (r*T) (s*T)) (x : ℝ) :
    let init := fun y => dirichlet (t-r*T) x y * v y
    let K := halfTerm F a T σ w D t x
    let q := fun τ => ∫ y in Ioi 0, K τ y
    IntegrableOn init (Ioi 0) ∧
    (∀ τ ∈ Ioo (r*T) t, IntegrableOn (K τ) (Ioi 0)) ∧
    IntegrableOn q (Ioo (r*T) t) ∧
    halfStep (r*T) (graphDrift F T) (graphRate a T σ) v w u t x =
      (∫ y in Ioi 0, init y) + ∫ τ in Ioo (r*T) t, q τ := by
  intro init K' q
  have hi := gaussian_bound.measured_int constant_lag (h.mass hw hu) ht x
  have hj := dx_gaussian.measured_int gradNorm_int (h.flux hu) ht x
  have hq : EqOn (fun τ =>
      convolve kernel (t-τ) (massSource (graphRate a T σ) w u τ) x +
        convolve (dx kernel) (t-τ) (driftSource (graphDrift F T) u τ) x) q (Ioo (r*T) t) :=
    fun _ hτ => (half_kernel h hw hu he ht x hτ).2
  refine ⟨(heat_odd hv (sub_pos.mpr ht.1) x).1,
    fun _ hτ => (half_kernel h hw hu he ht x hτ).1,
    IntegrableOn.congr_fun (hi.add hj) hq measurableSet_Ioo,?_⟩
  rw [halfStep,potential,potential,add_assoc,← integral_add hi hj,
    (heat_odd hv (sub_pos.mpr ht.1) x).2,setIntegral_congr_fun measurableSet_Ioo hq]

lemma Reflected.half (h : DriftBounds (r*T) (s*T) L (graphDrift F T) (graphRate a T σ))
    (hv : HalfData N v) (hw : MeasStrip (r*T) (s*T) K w)
    (hu : Reflected (r*T) (s*T) (graphDrift F T) (graphRate a T σ) v w u)
    (hp : ∀ t ∈ Ioc (r*T) (s*T), ∀ x ≥ 0, 0 ≤ u t x) :
    HalfHeat F a T σ r s v w u := by
  obtain ⟨M,hm⟩ := hu.strip
  refine ⟨fun _ hx => by rw [hu.start,oddPart_pos _ hx],
    fun _ ht => hu.zero (Ioc_subset_Icc_self ht),
    ⟨M,fun _ ht _ hx => ⟨hp _ ht _ hx,(le_abs_self _).trans (hm.bound _ ht _)⟩⟩,
    ContinuousOn.mono hu.joint (prod_mono Subset.rfl (subset_univ _)),?_⟩
  intro t ht x hx
  obtain ⟨hi,hj,hk,he⟩ := half_integrals (D := u) h hv hw hm (fun _ _ _ _ => rfl) ht x
  exact ⟨hi,hj,hk,(hu.eq _ ht _).trans he⟩

lemma HalfHeat.strip (hd : HalfHeat F a T σ r s v w D) :
    ∃ M, StripData (r*T) (s*T) M (fun t => oddPart (D t)) := by
  obtain ⟨M,hm⟩ := hd.2.2.1
  refine ⟨M,?_,fun t ht => reflected_bound fun x hx =>
    (abs_of_nonneg (hm _ ht _ hx.le).1).trans_le (hm _ ht _ hx.le).2⟩
  let I := Ioc (r*T) (s*T) ×ˢ (univ : Set ℝ)
  let A := (Prod.snd : ℝ × ℝ → ℝ) ⁻¹' Ici 0
  let f := fun p : ℝ × ℝ => D p.1 |p.2|
  have hf : ContinuousOn f I := hd.2.2.2.1.comp
    (continuous_fst.prodMk continuous_snd.abs).continuousOn
    (fun p hp => ⟨hp.1,abs_nonneg _⟩)
  have hp : ContinuousOn (A.piecewise f (-f)) I := by
    apply ContinuousOn.piecewise _ (hf.mono inter_subset_left) (hf.neg.mono inter_subset_left)
    intro p hp
    have he := continuous_snd.frontier_preimage_subset (Ici (0:ℝ)) hp.2
    rw [frontier_Ici] at he
    change p.2 = 0 at he
    simp only [Pi.neg_apply,f,he,abs_zero,hd.2.1 _ hp.1.1,neg_zero]
  refine hp.congr ?_
  intro p hp
  change oddPart (D p.1) p.2 = _
  rcases lt_trichotomy p.2 0 with hx|hx|hx
  · rw [piecewise_eq_of_notMem A _ _ (show p ∉ A from not_le.mpr hx)]
    change _ = -D p.1 |p.2|
    rw [abs_of_neg hx,← oddPart_pos (D p.1) (neg_pos.mpr hx),oddPart_neg,neg_neg]
  · rw [piecewise_eq_of_mem A _ _ (show p ∈ A from hx.ge)]
    simp only [hx,oddPart_zero,f,abs_zero,hd.2.1 _ hp.1]
  rw [piecewise_eq_of_mem A _ _ (show p ∈ A from hx.le),oddPart_pos _ hx]
  simp only [f,abs_of_pos hx]

lemma HalfHeat.reflected (hd : HalfHeat F a T σ r s v w D)
    (h : DriftBounds (r*T) (s*T) L (graphDrift F T) (graphRate a T σ))
    (hv : HalfData N v) (hw : MeasStrip (r*T) (s*T) K w) :
    Reflected (r*T) (s*T) (graphDrift F T) (graphRate a T σ) v w (fun t => oddPart (D t)) := by
  refine ⟨?_,hd.strip,?_⟩
  · have he : (Ioi 0).indicator (D (r*T)) = (Ioi 0).indicator v :=
      indicator_congr (fun _ hx => hd.1 _ hx)
    funext x
    simp only [oddPart,he]
  intro t ht x
  obtain ⟨M,hm⟩ := hd.strip
  let u := fun t => oddPart (D t)
  let A := halfStep (r*T) (graphDrift F T) (graphRate a T σ) v w u
  have he (y : ℝ) (hy : 0 < y) : u t y = A t y := by
    obtain ⟨_,_,_,hj⟩ := half_integrals (D := D) h hv hw hm
      (fun _ _ _ hx => oddPart_pos _ hx) ht y
    exact (oddPart_pos _ hy).trans ((hd.2.2.2.2 _ ht _ hy).2.2.2.trans hj.symm)
  have ho (y : ℝ) : A t (-y) = -A t y := halfStep_neg _ _ _ _ _ _ _ _
  change oddPart (D t) x = A t x
  rcases lt_trichotomy x 0 with hx|hx|hx
  · have hj := he (-x) (neg_pos.mpr hx)
    unfold u at hj
    rw [oddPart_neg,ho] at hj
    exact neg_injective hj
  · have hj := ho 0
    rw [neg_zero] at hj
    rw [hx,oddPart_zero]
    linarith
  exact he _ hx

end FrontSelection
