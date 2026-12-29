module

public import Solutions.Support.WaveMove
public import Solutions.Support.IntervalChain

/-! # Concatenation of seed displacements on a finite partition -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {S t r b v ε η z y : ℝ} {g : Medium} {V : Scalar}

def SeedMove (S : ℝ) (g : Medium) (r b z ε : ℝ) :=
  ∀ R > (0:ℝ), ∀ m > (0:ℝ), ∃ N > (0:ℝ), ∃ h > (0:ℝ), ∀ᶠ T in atTop,
    ∀ w u, Parabolic S T g w u → ∀ x₀, Seed u (r*T) x₀ R m →
      ∃ x, Seed u (b*T) x N h ∧ |(x-x₀)/T-z| ≤ ε

namespace SeedMove

lemma refl (S : ℝ) (g : Medium) (r : ℝ) : SeedMove S g r r 0 0 := by
  intro R hR m hm
  exact ⟨R,hR,m,hm,Eventually.of_forall fun T w u _ x hx => ⟨x,hx,by simp⟩⟩

lemma trans (h : SeedMove S g r t z ε) (k : SeedMove S g t b y η) :
    SeedMove S g r b (z+y) (ε+η) := by
  intro R hR m hm
  obtain ⟨R',hR',m',hm',h⟩ := h R hR m hm
  obtain ⟨R'',hR'',m'',hm'',k⟩ := k R' hR' m' hm'
  refine ⟨R'',hR'',m'',hm'',?_⟩
  filter_upwards [h,k] with T hT hT' w u p x hx
  obtain ⟨x',hx',he⟩ := hT _ _ p _ hx
  obtain ⟨x'',hx'',he'⟩ := hT' _ _ p _ hx'
  refine ⟨x'',hx'',?_⟩
  rw [show (x''-x)/T-(z+y) = ((x'-x)/T-z)+((x''-x')/T-y) by ring]
  exact (abs_add_le _ _).trans (add_le_add he he')

lemma enlarge (h : SeedMove S g r b z ε) (hη : ε + |z-y| ≤ η) :
    SeedMove S g r b y η := by
  intro R hR m hm
  obtain ⟨N,hN,k,hk,h⟩ := h R hR m hm
  refine ⟨N,hN,k,hk,?_⟩
  filter_upwards [h] with T hT w u p x hx
  obtain ⟨x',hx',he⟩ := hT _ _ p _ hx
  exact ⟨x',hx',(abs_sub_le _ z _).trans ((add_le_add_left he _).trans hη)⟩

lemma slower (hg : Admissible S g) (hr : 0 ≤ r) (hb : b ∈ Ioc r S)
    (hv : 0 < v) (hV : FrontTest V) (he : ∀ s ∈ Icc r b, Slower g s v V)
    (hε : 0 < ε) : SeedMove S g r b (v*(b-r)) ε := by
  intro R hR m hm
  obtain ⟨D,hD,N,hN,m',hm',h⟩ := hV.propagate hg hr hb.2 hv he hR hm
  have ht := (tendsto_id (x := (atTop : Filter ℝ))).const_div_atTop (v*D)
  refine ⟨N,hN,m',hm',?_⟩
  filter_upwards [eventually_ge_atTop (D/(b-r)),ht.abs.eventually
    (gt_mem_nhds (by simpa using hε : |(0:ℝ)| < ε))] with T hT ht' w u p x₀ hi
  rw [div_le_iff₀' (sub_pos.mpr hb.1)] at hT
  refine ⟨_,h T w u p (by linarith only [hT]) x₀ hi,?_⟩
  rw [show (x₀+v*(b*T-(r*T+D))-x₀)/T-v*(b-r) = -(v*D/T) by
    have := p.scale
    field_simp
    ring,abs_neg]
  exact ht'.le

lemma local_wave (hg : Admissible S g) (hr : 0 ≤ r) (hb : b ∈ Ioc r S)
    (hv : 0 < v) (hV : FrontTest V) (he : ∀ s ∈ Icc r b, Slower g s v V ∧ |v-leastSpeed g s| ≤ ε/2)
    (hε : 0 < ε) :
    SeedMove S g r b (∫ s in r..b, leastSpeed g s) (ε*(b-r)) := by
  apply (slower hg hr hb hv hV (fun s hs => (he s hs).1)
    (mul_pos (half_pos hε) (sub_pos.mpr hb.1))).enlarge
  have hi := window_integrable hg.speed_cont ⟨hr,hb.1.le.trans hb.2⟩ ⟨hr.trans hb.1.le,hb.2⟩
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := r) (b := b)
    (C := ε/2) (f := fun s => v-leastSpeed g s) (by
      rw [uIoc_of_le hb.1.le]
      intro s hs
      exact (he _ (Ioc_subset_Icc_self hs)).2)
  rw [intervalIntegral.integral_sub intervalIntegrable_const hi,intervalIntegral.integral_const,
    smul_eq_mul,mul_comm _ v,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hb.1)] at h
  linarith only [h]

lemma wave (hg : Admissible S g) (hr : r ∈ Icc 0 S) (hb : b ∈ Icc r S)
    (hε : 0 < ε) :
    SeedMove S g r b (∫ s in r..b, leastSpeed g s) (ε*(b-r)) := by
  refine interval_chain (P := fun a b => SeedMove S g a b (∫ s in a..b, leastSpeed g s)
    (ε*(b-a))) hb.1 ?_ ?_ ?_
  · simpa using refl S g r
  · intro x hx y hy hi hj
    have hx' := Icc_subset_Icc hr.1 hb.2 hx
    have hy' : y ∈ Icc 0 S := ⟨hx'.1.trans hy.1.le,hy.2.trans hb.2⟩
    have h := hi.trans hj
    rw [intervalIntegral.integral_add_adjacent_intervals
      (window_integrable hg.speed_cont hr hx') (window_integrable hg.speed_cont hx' hy'),
      show ε*(x-r)+ε*(y-x) = ε*(y-r) by ring] at h
    exact h
  intro z hz
  obtain ⟨v,hv,V,hV,he⟩ := hg.local_slower (Icc_subset_Icc hr.1 hb.2 hz) (half_pos hε)
  obtain ⟨U,hU,h⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp he
  refine ⟨U,hU,fun x hx y hy hu => ?_⟩
  have hx' := hr.1.trans hx.1
  have hy' := hy.2.trans hb.2
  exact local_wave hg hx' ⟨hy.1,hy'⟩ hv hV
    (fun _ hs => h ⟨hu hs,Icc_subset_Icc hx' hy' hs⟩) hε

end SeedMove

lemma wave_seed_proof : WaveSeed := by
  intro S g hg r hr b hb R hR m hm ε hε
  have hd := sub_pos.mpr hb.1
  obtain ⟨N,hN,m',hm',h⟩ := SeedMove.wave hg hr (Ioc_subset_Icc_self hb)
    (div_pos (half_pos hε) hd) R hR m hm
  refine ⟨N,hN,m',hm',?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with T h hT w u hw hu x₀ hx
  obtain ⟨x,hx',he⟩ := h _ _ (hu.regular hg hT hw) _ hx
  rw [div_mul_cancel₀ _ hd.ne'] at he
  exact ⟨x,hx',he.trans_lt (half_lt_self hε)⟩

end FrontSelection
