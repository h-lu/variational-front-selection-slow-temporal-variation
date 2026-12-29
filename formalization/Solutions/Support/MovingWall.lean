module

public import Solutions.Support.SmallHeat
public import Solutions.Support.ShiftBudget

/-! # Budgets on the shifted comparison path -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

structure MovingWall (S : ℝ) (a c : Scalar) (H : Cost) (d η σ : ℝ) (F : Scalar) : Prop where
  geo : Geometry S a c
  cost : RegularWith H d
  margin : 0 < η
  positive : 0 < σ
  short : σ < η^2/8
  price : σ*S < d*η/8
  graph : F = shifted (path a c H) η

variable {S d η σ r s l p m : ℝ} {a c F k : Scalar} {H : Cost}

lemma Weight.integral_rate (hk : Weight r s k) (hrs : r < s)
    (ha : ContinuousOn a (Icc r s)) (hF : ∃ L, LipschitzOnWith L F (Icc r s)) (σ : ℝ) :
    (∫ t in r..s, slowRate F a k σ t) =
      (∫ t in r..s, (k t)^2 - k t * deriv F t + a t) + σ*(s-r) := by
  have hi : IntervalIntegrable (fun t => (k t)^2-k t*deriv F t+a t) volume r s := by
    have he := hk.slow_int hrs ha hF 0
    unfold slowRate at he
    simpa only [add_zero] using he
  unfold slowRate
  rw [intervalIntegral.integral_add hi intervalIntegrable_const,intervalIntegral.integral_const,
    smul_eq_mul,mul_comm σ]

lemma constant_weight (r s : ℝ) (hm : 0 ≤ m) : Weight r s (fun _ => m) :=
  ⟨fun _ _ _ _ _ => le_rfl,fun _ _ => hm⟩

@[simp] lemma initial_const (m r : ℝ) : initialWeight (fun _ => m) r = m :=
  tendsto_const_nhds.limUnder_eq

@[simp] lemma final_const (m s : ℝ) : finalWeight (fun _ => m) s = m :=
  tendsto_const_nhds.limUnder_eq

namespace MovingWall

variable (h : MovingWall S a c H d η σ F)
include h

lemma regular : Regular H := ⟨d,h.cost⟩

lemma lip : ∃ L, LipschitzOnWith L F (Icc 0 S) := by
  rw [h.graph]
  exact shifted_lip h.geo h.regular _

lemma lip_on (hr : 0 ≤ r) (hs : s ≤ S) : ∃ L, LipschitzOnWith L F (Icc r s) :=
  ⟨_,h.lip.choose_spec.mono (Icc_subset_Icc hr hs)⟩

lemma growth (hr : 0 ≤ r) (hs : s ≤ S) : ContinuousOn a (Icc r s) :=
  h.geo.2.1.mono (Icc_subset_Icc hr hs)

lemma start (hr : r ∈ Icc 0 S) : η ≤ F r := by
  have hx := (path_mono h.geo h.regular.floor).monotoneOn
    (left_mem_Icc.mpr h.geo.1.le) hr hr.1
  rw [path_zero] at hx
  rw [h.graph,shifted]
  linarith only [hx,mul_nonneg h.margin.le hr.1]

lemma raised (hs : s ∈ Ioc 0 S) (hl : 0 < l) (hp : H l = ↑p)
    (hy : l ≤ path a c H s) :
    ∃ k, Weight 0 s k ∧
      (∫ t in (0:ℝ)..s, (k t)^2-k t*deriv F t+a t) + initialWeight k 0*l ≤ p := by
  let G := fun t => if t = 0 then F 0 + l else F t
  have P : PathObstacle S a c H 0 s η l p G := by
    refine ⟨h.geo,h.regular,le_rfl,hs.1,hs.2,h.margin.le,.inr ⟨rfl,hl,hp⟩,?_,?_,?_⟩
    · simp [G,h.graph]
    · exact fun t ht => (ite_eq_right ht.1.ne').trans (congrFun h.graph t)
    rwa [path_zero,zero_add]
  refine ⟨_,P.weight,?_⟩
  rw [h.graph]
  exact P.tilt.trans (sub_le_self _ (by have := hs.1; rw [sub_zero]; positivity))

lemma low (hs : s ∈ Ioc 0 S) (hl : 0 < l) (hp : H l = ↑p)
    (hy : path a c H s ≤ l) : primitive a s ≤ p := by
  have he : Launch H 0 l p := .inr ⟨rfl,hl,hp⟩
  have hi := path_line h.geo h.regular.floor (left_mem_Icc.mpr hs.1.le) hs.2
    he (k := 0) le_rfl (fun t ht => ?_) (right_mem_Icc.mpr hs.1.le)
  · simpa only [primitive_zero,sub_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,zero_mul,sub_nonpos] using hi
  rw [launch_add he (path_zero _ _ _),path_zero,zero_add,mul_zero,zero_mul,add_zero]
  exact ((path_mono h.geo h.regular.floor).monotoneOn
    ⟨ht.1,ht.2.trans hs.2⟩ (Ioc_subset_Icc_self hs) ht.2).trans hy

omit h in
lemma budget_zero (hp : primitive a s ≤ p) (l : ℝ) :
    (∫ t in (0:ℝ)..s, ((0:ℝ)^2-0*deriv F t+a t)) + initialWeight (fun _ => 0) 0*l ≤ p := by
  simpa [primitive] using hp

lemma budget (hs : s ∈ Ioc 0 S) (hl : 0 < l) (hp : H l = ↑p) :
    ∃ k, Weight 0 s k ∧
      (∫ t in (0:ℝ)..s, (k t)^2-k t*deriv F t+a t) + initialWeight k 0*l ≤ p := by
  rcases le_total l (path a c H s) with hy|hy
  · exact h.raised hs hl hp hy
  exact ⟨_,constant_weight _ _ le_rfl,budget_zero (h.low hs hl hp hy) l⟩

lemma free_gap (hr : r ∈ Ico 0 s) (hs : s ≤ S) {L : ℝ≥0} (hL : LipschitzOnWith L F (Icc 0 S)) :
    ∃ k, Weight r s k ∧ initialWeight k r ≤ (L:ℝ) ∧
      (∫ t in r..s, slowRate F a k σ t) ≤ -σ*(s-r) := by
  have P : PathObstacle S a c H r s η 0 0 F :=
    ⟨h.geo,h.regular,hr.1,hr.2,hs,h.margin.le,.inl ⟨rfl,rfl⟩,by rw [h.graph,add_zero],
      fun t _ => congrFun h.graph t,by
        rw [add_zero]
        exact (path_mono h.geo h.regular.floor ⟨hr.1,hr.2.le.trans hs⟩
          ⟨hr.1.trans hr.2.le,hs⟩ hr.2).le⟩
  refine ⟨_,P.weight,?_,?_⟩
  · apply (P.weight.initial hr.2).2.trans
    have hl : sSup (initialSlopes r s F) ≤ (L:ℝ) := by
      apply P.data.lub.2
      rintro _ ⟨t,ht,rfl⟩
      rw [div_le_iff₀ (sub_pos.mpr ht.1)]
      have hj := hL.dist_le_mul t ⟨hr.1.trans ht.1.le,ht.2.trans hs⟩ r ⟨hr.1,hr.2.le.trans hs⟩
      rw [Real.dist_eq,Real.dist_eq,abs_of_pos (sub_pos.mpr ht.1)] at hj
      exact (le_abs_self _).trans hj
    unfold halfSlope
    linarith [P.data.hullD_max (left_mem_Icc.mpr hr.2.le),L.coe_nonneg]
  rw [P.weight.integral_rate hr.2 (h.growth hr.1 hs) (h.lip_on hr.1 hs)]
  have he := P.tilt
  rw [← h.graph] at he
  simp only [mul_zero,add_zero] at he
  linarith only [he,mul_nonneg (sub_nonneg.mpr h.short.le) (sub_nonneg.mpr hr.2.le)]

end MovingWall

end FrontSelection
