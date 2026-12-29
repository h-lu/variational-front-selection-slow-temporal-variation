module

public import Solutions.Support.ExteriorMinima
public import Solutions.Support.InteriorFilling

/-! # Locating a seed at a minimizing emission -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {S s r l h ξ k L R : ℝ} {g : Medium} {v : Traces} {u : Fields} {T : ℕ → ℝ}
local notation "X" => upperPath g v
local notation "A" => growth g
local notation "H₀" => subCost v T
local notation "I" => exteriorRate A X H₀
local notation "K" => halfSlopes A X H₀

namespace ExteriorWindow

variable (E : ExteriorWindow S g v u T L R)

lemma rate_pos (hs : E.inside s ξ) (e : Visible X H₀ s ξ r l h)
    (ha : action A s ξ r l h = I s ξ) : 0 < lineRate s ξ r l :=
  E.m_pos.trans_le (E.slope_lower hs ⟨r,l,h,e,ha,rfl⟩)

lemma paid_gap (hs : E.inside s ξ) (e : Visible X H₀ s ξ 0 l h)
    (ha : action A s ξ 0 l h = I s ξ) (hl : 0 < l) (hp : H₀ l = ↑h)
    {w : ℝ} (hw : l < w) (hw' : w < ξ) : (h : EReal) < H₀ w := by
  by_contra! hn
  have he := le_antisymm hn (hp.ge.trans (subCost_pos_mono hl hw.le))
  have ht := e.1.2.1
  have hv : Visible X H₀ s ξ 0 w h := by
    refine ⟨⟨le_rfl,ht,.inr ⟨rfl,hl.trans hw,he⟩⟩,hw'.le,fun y hy => (e.2.2 y hy).trans ?_⟩
    have h₁ : (ξ-l)*(y-0)/(s-0) - (ξ-w)*(y-0)/(s-0) ≤ w-l := by
      rw [← sub_div,div_le_iff₀ (sub_pos.mpr ht)]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hw.le) (sub_nonneg.mpr hy.2)]
    linarith only [h₁]
  have h₁ := E.le_action hs hv
  rw [← ha,action,action] at h₁
  have h₂ : (ξ-w)^2 < (ξ-l)^2 := by nlinarith
  linarith only [h₁,div_lt_div_of_pos_right h₂ (mul_pos (by norm_num : (0:ℝ) < 4) (sub_pos.mpr ht))]

lemma locate_paid (hs : E.inside s ξ) (e : Visible X H₀ s ξ 0 l h)
    (ha : action A s ξ 0 l h = I s ξ) (hl : 0 < l) (hp : H₀ l = ↑h)
    {d δ : ℝ} (hd : h < d) (hδ : 0 < δ) :
    ∀ᶠ i in atTop, ∃ x, Seed (u (T i)) 0 x 1 (Real.exp (-T i*d)) ∧ |x/T i-l| < δ := by
  have hlξ : l < ξ := sub_pos.mp ((mul_pos (mul_pos zero_lt_two (E.rate_pos hs e ha))
    (sub_pos.mpr e.1.2.1)).trans_eq (lineRate_eq e.1.2.1 _ _))
  obtain ⟨w,hw,hw'⟩ := exists_between (lt_min hlξ (lt_add_of_pos_right _ hδ))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hw'
  obtain ⟨b,hb,hb'⟩ := EReal.lt_iff_exists_real_btwn.mp
    (lt_min (E.paid_gap hs e ha hl hp hw h₁) (EReal.coe_lt_coe_iff.mpr hd))
  obtain ⟨c,hc,hc'⟩ := exists_between (EReal.coe_lt_coe_iff.mp hb)
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (max_lt hl (sub_lt_self _ hδ))
  obtain ⟨hq,hqδ⟩ := max_lt_iff.mp hq
  obtain ⟨a,ha'⟩ := E.ht.2 q (Rat.cast_pos.mp hq)
  have he := (rational_le (Rat.cast_pos.mp hq) ha' hq').trans_lt
    (hp.trans_lt (EReal.coe_lt_coe_iff.mpr hc))
  obtain ⟨hb₁,hb₂⟩ := lt_min_iff.mp hb'
  filter_upwards [E.ht.1.eventually (eventually_gt_atTop (0:ℝ)),
    mass_price E.ht.1 (fun _ hy => E.ht.upper_bound hy) (hl.trans hw) hb₁,
    ha'.eventually (gt_mem_nhds he)] with i hi hi' hj
  rw [scaleCost,ite_eq_left hq] at hj
  have ht := E.hc.trace _ hi
  obtain ⟨x,hx,hx'⟩ := ht.interval_of_price hi hj
  have hxw : x < T i*w := by
    by_contra! hn
    have hle := hx'.trans (((ht.unitMass_lub (T i*w)).1 ⟨x,hn,rfl⟩).trans hi')
    exact (Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hc' (neg_neg_of_pos hi))).not_ge hle
  refine ⟨x,?_,abs_lt.mpr ⟨?_,?_⟩⟩
  · rw [Seed,(E.hc.pde hi).mild.1]
    exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (hc'.trans (EReal.coe_lt_coe_iff.mp hb₂)).le (neg_nonpos.mpr hi.le))).trans
      (hx'.trans (intervalIntegral.integral_mono_interval (sub_le_self _ zero_le_one)
        (le_add_of_nonneg_right zero_le_one) le_rfl (Eventually.of_forall fun z => (ht.2 z).1)
        (ht.intervalIntegrable _ _)))
  · linarith only [hqδ,(le_div_iff₀' hi).mpr hx]
  linarith only [h₂,(div_lt_iff₀' hi).mpr hxw]

lemma locate_emission (hs : E.inside s ξ) (e : Visible X H₀ s ξ r l h)
    (ha : action A s ξ r l h = I s ξ) {d : ℝ} (hd : h < d) :
    ∃ B > (0:ℝ), ∀ δ > (0:ℝ), ∀ᶠ i in atTop, ∃ x,
      Seed (u (T i)) (r*T i) x B (Real.exp (-T i*d)) ∧ |x/T i-l| < δ := by
  rcases e.1.2.2 with ⟨rfl,rfl⟩|⟨rfl,hl,hp⟩
  · obtain ⟨B,hB,m,hm,he⟩ := E.hc.seed ⟨e.1.1,e.1.2.1.le.trans (E.window hs.1).2⟩
    refine ⟨B,hB,fun δ hδ => ?_⟩
    filter_upwards [E.ht.1.eventually (he δ hδ),E.ht.1.eventually
      (absorb_exp hd (1/m))] with i hi hj
    obtain ⟨x,hx,hx'⟩ := hi
    rw [one_div,inv_mul_le_iff₀ hm,mul_zero,Real.exp_zero,mul_one] at hj
    exact ⟨x,hj.trans hx,hx'⟩
  exact ⟨1,zero_lt_one,fun _ hδ => by simpa only [zero_mul] using E.locate_paid hs e ha hl hp hd hδ⟩

end ExteriorWindow

end FrontSelection
