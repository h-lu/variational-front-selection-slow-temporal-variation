module

public import Solutions.Support.Branch

/-! # A sharp deficit for a constant branch via the quadratic dual inequality -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

namespace Record
variable {S b r s v k p K : ℝ} {a : Scalar} {g : Medium}

def difference (a : Scalar) (b t : ℝ) := primitive a t - b^2*t

@[simp] lemma difference_zero (a : Scalar) (b : ℝ) : difference a b 0 = 0 := by
  simp [difference]

lemma difference_continuous (ha : ContinuousOn a (Icc 0 S)) (b : ℝ) :
    ContinuousOn (difference a b) (Icc 0 S) :=
  (primitive_continuous ha).sub (continuousOn_const.mul continuousOn_id)

lemma maximum (ha : ContinuousOn a (Icc 0 S)) (b : ℝ) (hs : s ∈ Icc 0 S) :
    IsGreatest (difference a b '' Icc 0 s) (excess a b s) :=
  window_max ((difference_continuous ha b).mono (Icc_subset_Icc_right hs.2)) hs.1

lemma maximum_nonneg (ha : ContinuousOn a (Icc 0 S)) (b : ℝ) (hs : s ∈ Icc 0 S) :
    0 ≤ excess a b s := by
  simpa using (maximum ha b hs).2 (mem_image_of_mem (difference a b) (left_mem_Icc.mpr hs.1))

/-- Dual form of the square bound, with k the local square root of growth
or the exponent on a chord. -/
lemma dual (hb : 0 < b) (hk : 0 ≤ k) (hm : k ≤ K) (p : ℝ) :
    2*p*(k^2-b^2) ≤ (b+K)^2*(k-b)^2 + p^2 := by
  have h := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (show 0 ≤ b+k by linarith) (add_le_add le_rfl hm) 2)
    (sq_nonneg (k-b))
  linarith only [h, sq_nonneg (p - (b+k)*(k-b))]

lemma wave_point (hg : Admissible S g) (hb : Branch S g (fun _ => b)) (hp : 0 ≤ p)
    (hv : v ∈ Icc 0 S) :
    let A := sSup (growth g '' Icc 0 S)
    2*p*(growth g v-b^2) ≤
      b*(b+Real.sqrt A)^2 * (branchSpeed (growth g) (fun _ => b) v - leastSpeed g v) + p^2 := by
  intro A
  have hb0 : 0 < b := hb.pos v hv
  have ha := hg.growth_nonneg v hv
  have hm : growth g v ≤ A := (window_max hg.growth_continuous hg.1.le).2
    (mem_image_of_mem _ hv)
  rw [hb.least_eq v hv]
  split
  next h =>
    rw [sub_self,mul_zero,zero_add]
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr h)).trans (sq_nonneg p)
  next =>
    have h := dual hb0 (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hm) p
    rw [Real.sq_sqrt ha] at h
    unfold branchSpeed
    rw [speed_gap ha hb0, mul_assoc b, mul_left_comm b, mul_div_cancel₀ _ hb0.ne']
    exact h

lemma wave_deficit (hg : Admissible S g) (hb : Branch S g (fun _ => b)) (hp : 0 ≤ p)
    (hr : 0 ≤ r) (hv : v ∈ Icc r s) (hs : s ≤ S) :
    let C := continued (growth g) (fun _ => b)
    let D := difference (growth g) b
    let L := b*(b+Real.sqrt (sSup (growth g '' Icc 0 S)))^2
    2*p*(D v-D r) ≤ L * (C s - C r - (∫ t in r..s, leastSpeed g t)) + p^2*(s-r) := by
  intro C D L
  have hr' : r ∈ Icc 0 S := ⟨hr, hv.1.trans (hv.2.trans hs)⟩
  have hv' : v ∈ Icc 0 S := Icc_subset_Icc hr hs hv
  have hs' : s ∈ Icc 0 S := ⟨hv'.1.trans hv.2,hs⟩
  have hb0 : 0 < b := hb.pos r hr'
  have hL : 0 ≤ L := by unfold L; positivity
  have ia := window_integrable hg.growth_continuous hr' hv'
  have ic := window_integrable (hb.speed_continuous hg) hr' hv'
  have im := window_integrable (hb.geometry hg).2.2.1 hr' hv'
  have h := intervalIntegral.integral_mono_on hv.1
    ((ia.sub (intervalIntegrable_const (c := b^2))).const_mul (2*p))
    (((ic.sub im).const_mul L).add (intervalIntegrable_const (c := p^2)))
    (fun _ h => wave_point hg hb hp (Icc_subset_Icc hr hv'.2 h))
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub ia intervalIntegrable_const,
    intervalIntegral.integral_add ((ic.sub im).const_mul L) intervalIntegrable_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_sub ic im,
    intervalIntegral.integral_const,intervalIntegral.integral_const,
    ← primitive_sub hg.growth_continuous hr' hv',
    ← primitive_sub (hb.speed_continuous hg) hr' hv'] at h
  have htail := hb.wave_le hg hv'.1 hv.2 hs
  have hi := intervalIntegral.integral_add_adjacent_intervals im
    (window_integrable (hb.geometry hg).2.2.1 hv' hs')
  have hmore := mul_le_mul_of_nonneg_left htail hL
  dsimp only [C, D, difference, continued, smul_eq_mul] at *
  linarith only [h, hmore, congrArg (L * ·) hi, mul_nonneg (sq_nonneg p) (sub_nonneg.mpr hv.2)]

lemma chord_loss (ha : ContinuousOn a (Icc 0 S)) (hb : 0 < b)
    (hr : 0 ≤ r) (hs : s ≤ S) {h l : ℝ} (hk : Chord a r s h k) (he : h = b*l) :
    let C := continued a (fun _ => b)
    b*(C s - C r - (l + 2*k*(s-r))) = (s-r)*(k-b)^2 := by
  intro C
  unfold C
  rw [continued_constant ha b ⟨hr.trans hk.1.le, hs⟩,
    continued_constant ha b ⟨hr,hk.1.le.trans hs⟩]
  have h := hk.2.2.2.1
  rw [he] at h
  field_simp
  linarith only [h]

lemma chord_deficit (ha : ContinuousOn a (Icc 0 S)) (hb : 0 < b) (hp : 0 ≤ p)
    (hr : 0 ≤ r) (hv : v ∈ Icc r s) (hs : s ≤ S) (hk : Chord a r s 0 k) :
    let C := continued a (fun _ => b)
    let D := difference a b
    let L := b*(b+Real.sqrt (sSup (a '' Icc 0 S)))^2
    2*p*(D v-D r) ≤ L * (C s - C r - (0 + 2*k*(s-r))) + p^2*(s-r) := by
  intro C D L
  have hprefix : D v - D r ≤ (k^2-b^2)*(v-r) := by
    unfold D difference
    rcases hv.1.eq_or_lt with he|h1
    · simp [he]
    rcases hv.2.eq_or_lt with he|h2
    · subst v
      linarith only [hk.2.2.2.1]
    linarith only [hk.2.2.2.2 v ⟨h1,h2⟩]
  have he := chord_loss ha hb hr hs hk (l := 0) (by simp)
  have hm := (chord_estimate ha hr hs le_rfl hk).1
  have hd := dual hb hk.2.1 hm p
  have hi := mul_le_mul_of_nonneg_left hprefix (show 0 ≤ 2*p by positivity)
  have hl := mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr hv.1)
  unfold L
  rw [mul_right_comm b,he]
  linarith only [hi,hl,mul_nonneg (mul_nonneg (sq_nonneg (b+Real.sqrt (sSup (a '' Icc 0 S))))
    (sq_nonneg (k-b))) (sub_nonneg.mpr hv.2),mul_nonneg (sq_nonneg p) (sub_nonneg.mpr hv.2)]

lemma sum_deficit (hg : Admissible S g) (hb : Branch S g (fun _ => b)) (hp : 0 ≤ p)
    (hs : s ≤ S) {z : ℝ} (hz : z ∈ sums (growth g) (leastSpeed g) stepCost 0 0 0 s) :
    let C := continued (growth g) (fun _ => b)
    let D := difference (growth g) b
    let L := b*(b+Real.sqrt (sSup (growth g '' Icc 0 S)))^2
    ∀ v ∈ Icc 0 s, 2*p*D v ≤ L * (C s - z) + p^2*s := by
  intro C D L
  refine sums_induction (P := fun t y => ∀ v ∈ Icc 0 t, 2*p*D v ≤ L*(C t-y) + p^2*t)
    hz ?_ ?_
  · simp [D,C,continued]
  intro t u y w i ht hu hseg _ ih v hv
  have hloc : ∀ x ∈ Icc t u, 2*p*(D x-D t) ≤ L * (C u-C t-w) + p^2*(u-t) := by
    intro x hx
    rcases hseg.2 with rfl|⟨l,h,k,hl,_,hk,_,rfl⟩
    · exact wave_deficit hg hb hp ht hx (hu.trans hs)
    obtain ⟨rfl,rfl⟩ := launch_step hl
    exact chord_deficit hg.growth_continuous (hb.pos 0 (left_mem_Icc.mpr hg.1.le))
      hp ht hx (hu.trans hs) hk
  rcases le_total v t with h|h
  · linarith only [ih v ⟨hv.1,h⟩,hloc t (left_mem_Icc.mpr hseg.1.le)]
  linarith only [ih t (right_mem_Icc.mpr ht), hloc v ⟨h,hv.2⟩]

lemma sharp_deficit (hg : Admissible S g) (hb : Branch S g (fun _ => b))
    (hs : s ∈ Ioc 0 S) :
    let A := sSup (growth g '' Icc 0 S)
    (excess (growth g) b s)^2 / (b*(b+Real.sqrt A)^2*s) ≤
      continued (growth g) (fun _ => b) s - stepPath g s := by
  intro A
  let M := excess (growth g) b s
  let C := continued (growth g) (fun _ => b)
  let L := b*(b+Real.sqrt A)^2
  have hs0 := hs.1
  have hs' := Ioc_subset_Icc_self hs
  have hb0 : 0 < b := hb.pos s hs'
  have hL : 0 < L := by unfold L; positivity
  have hM := maximum_nonneg hg.growth_continuous b hs'
  obtain ⟨v,hv,he⟩ := (maximum hg.growth_continuous b hs').1
  rw [le_sub_comm]
  apply (path_lub (hb.geometry hg) step_floor hs').2
  intro z hz
  rw [le_sub_comm]
  apply (div_le_iff₀ (mul_pos hL hs0)).mpr
  have h : 2*(M/s)*M ≤ L*(C s-z)+(M/s)^2*s := by
    have h := sum_deficit hg hb (div_nonneg hM hs0.le) hs.2 hz v hv
    rw [he] at h
    exact h
  change M^2 ≤ (C s-z)*(L*s)
  field_simp at h
  linarith only [h]

lemma priced_upper (hg : Admissible S g) (hb : Branch S g (fun _ => b))
    (hs : s ∈ Icc 0 S) :
    ratePath g (↑b) s ≤ continued (growth g) (fun _ => b) s := by
  have hb0 : 0 < b := hb.pos s hs
  refine path_upper (Y := continued (growth g) (fun _ => b)) hs.1 (by simp [continued]) ?_ ?_
  · intro r u hr hru hu
    exact le_sub_iff_add_le'.mp (hb.wave_le hg hr hru.le (hu.trans hs.2))
  intro r u l h k hr hu hl hk
  have he : h = b*l := by
    rcases hl with ⟨rfl,rfl⟩|⟨_,hpos,he⟩
    · simp
    rw [rateCost, ite_eq_left hpos,← EReal.coe_mul] at he
    exact (EReal.coe_injective he).symm
  have hn := chord_loss hg.growth_continuous hb0 hr (hu.trans hs.2) hk he
  have h := mul_nonneg (sub_pos.mpr hk.1).le (sq_nonneg (k-b))
  rw [← hn] at h
  linarith only [nonneg_of_mul_nonneg_right h hb0]

end Record

end FrontSelection
