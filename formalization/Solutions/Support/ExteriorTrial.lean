module

public import Solutions.Support.LinearStart
public import Solutions.Support.SmoothedPrice

/-! # Lower comparison along a line with a strict amplitude margin -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {S T r b h d p v V R B δ C M x t x₀ : ℝ} {g : Medium} {u : Field} {w : Scalar}

def LineBudget (a : Scalar) (r b h p : ℝ) : Prop :=
  ∀ y ∈ Icc r b, primitive a y - primitive a r - h ≤ p^2*(y-r)

lemma LineBudget.range {a : Scalar} (hp : LineBudget a r b h p) (hT : 0 < T)
    (hδ : 0 < δ) (ht : t ∈ Icc (r*T) (b*T)) : chordAmp a T r h p δ t ∈ Ioc 0 δ :=
  ⟨mul_pos hδ (Real.exp_pos _),mul_le_of_le_one_right hδ.le
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hT.le
      (sub_nonpos.mpr (hp _ (physical_closed hT ht)))))⟩

lemma LineBudget.lower (hp : LineBudget (growth g) r b h p)
    (hg : Admissible S g) (hc : LinearRemainder S g C) (hC : 0 < C)
    (hT : 0 < T) (hr : 0 ≤ r) (hb : b ≤ S) (hv : 0 < v) (hR : 0 < R)
    (hδ : δ ∈ Ioc 0 1) (he : v^2/4 + Real.pi^2/R^2 + C*δ - p^2 ≤ 0) (x₀ : ℝ) :
    LowerSolution g T (r*T) (b*T) (sineTrial (growth g) T r h p v R δ x₀) := by
  rw [sine_travel]
  have ha := fun t (ht : t ∈ Icc (r*T) (b*T)) => hp.range hT hδ.1 ht
  refine ⟨travel_joint (amp_cont hg.growth_continuous hr hb hT _ _ _) (sine_cont _ hR)
    (origin_cont _ _ _),fun t ht x => (travel_range (ha t ht) (sine_unit hv.le R)
      _ x).2.trans hδ.2,?_⟩
  intro t ht x hx
  have hm := ha t (Ioo_subset_Icc_self ht)
  have hs := Ioo_subset_Ioo hr hb (physical_open hT ht)
  obtain ⟨hc',y,hd,hd'⟩ := sine_residual hc hC (Ioo_subset_Icc_self hs) hδ.2 hm
    (amp_deriv hg.growth_continuous hT hs _ _ _ _) le_rfl hv
    (origin_deriv v x₀ (r*T) t) (sine_mem (pos_of_mul_pos_right hx hm.1.le))
  exact ⟨hc',y,hd,by linarith only [hd'.trans (mul_nonpos_of_nonpos_of_nonneg he hx.le)]⟩

lemma line_amp_one (hg : Admissible S g) (hT : 0 < T)
    (hr : 0 ≤ r) (ht : r*T+1 ≤ S*T)
    (hM : ∀ s ∈ Icc 0 S, growth g s ≤ M) (hδ : 0 < δ) (p h : ℝ) :
    chordAmp (growth g) T r h p δ (r*T+1) ≤ δ*Real.exp M*Real.exp (-T*h) := by
  let b := (r*T+1)/T
  have hb : b ∈ Icc r S := physical_closed hT ⟨(lt_add_one _).le,ht⟩
  have hr' : r ∈ Icc 0 S := ⟨hr,hb.1.trans hb.2⟩
  have hb' : b ∈ Icc 0 S := ⟨hr.trans hb.1,hb.2⟩
  have hi := window_integrable hg.growth_continuous hr' hb'
  have h₂ := intervalIntegral.integral_mono_on hb.1 hi (intervalIntegrable_const (c := M))
    (fun s hs => hM s (Icc_subset_Icc hr hb.2 hs))
  rw [intervalIntegral.integral_const,smul_eq_mul] at h₂
  have h₃ : T*(primitive (growth g) b - primitive (growth g) r) ≤ M := by
    rw [primitive_sub hg.growth_continuous hr' hb']
    exact (mul_le_mul_of_nonneg_left h₂ hT.le).trans_eq (by unfold b; field_simp; ring)
  rw [chordAmp,mul_assoc,← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hδ.le
  change T*(primitive (growth g) b-_-h-p^2*(b-r)) ≤ _
  linarith only [h₃,mul_nonneg hT.le (mul_nonneg (sq_nonneg p) (sub_nonneg.mpr hb.1))]

lemma Parabolic.line_start (q : Parabolic S T g w u)
    (hr : 0 ≤ r) (ht : r*T+1 ≤ S*T) (hv : v ∈ Ioc 0 V) (hB : 0 < B) (hδ : 0 < δ)
    (hM : ∀ s ∈ Icc 0 S, growth g s ≤ M)
    (h₂ : δ*Real.exp M ≤ kernel 1 (V+R+B))
    (hi : Seed u (r*T) x₀ B (Real.exp (-T*h))) (p x : ℝ) :
    sineTrial (growth g) T r h p v R δ x₀ (r*T+1) x ≤ u (r*T+1) x := by
  have ha : r*T+1 ∈ Ioc (r*T) (S*T) := ⟨lt_add_one _,ht⟩
  have hr' : r*T ∈ Icc 0 (S*T) := ⟨mul_nonneg hr q.scale.le,ha.1.le.trans ha.2⟩
  rw [sine_travel,travel]
  by_cases hz : x-originAt v x₀ (r*T) (r*T+1) ∈ Ioo 0 R
  case neg =>
    rw [sineProfile,ite_eq_right hz,mul_zero]
    exact (q.range _ ⟨hr'.1.trans ha.1.le,ha.2⟩ x).1
  apply le_trans (mul_le_of_le_one_right (mul_pos hδ (Real.exp_pos _)).le (sine_unit hv.1.le R _).2)
  simp only [originAt,add_sub_cancel_left,mul_one] at hz
  have hx : |x-x₀| ≤ V+R := by
    rw [abs_of_pos (show 0 < x-x₀ by linarith [hv.1,hz.1])]
    linarith [hz.2,hv.2]
  have he := q.seed_ball hr' ha hB hi hx
  rw [add_sub_cancel_left] at he
  exact (line_amp_one q.adm q.scale hr ht hM hδ p h).trans
    ((mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le).trans he)

lemma Admissible.trial_bound (hg : Admissible S g) (hv : V ∈ Ioo 0 (2*p)) (hB : 0 < B) :
    ∃ R > (0:ℝ), ∃ D > (0:ℝ), ∀ {T : ℝ} {w : Scalar} {u : Field}, Parabolic S T g w u →
      ∀ {r b h v x₀ : ℝ}, 0 ≤ r → b ≤ S → r*T+1 ≤ b*T → LineBudget (growth g) r b h p →
      v ∈ Ioc 0 V → Seed u (r*T) x₀ B (Real.exp (-T*h)) →
      ∀ x, x-(x₀+v*(b*T-r*T)) = R/2 →
        D*Real.exp (-T*(h+p^2*(b-r)-primitive (growth g) b+primitive (growth g) r))
          ≤ u (b*T) x := by
  obtain ⟨C,hC,hc⟩ := hg.linear_error
  obtain ⟨R,hR,hd⟩ := (sine_parameters hv C).exists
  obtain ⟨M,_,hM⟩ := field_bound hg.continuous
  have hM' (s : ℝ) (hs : s ∈ Icc 0 S) : growth g s ≤ M :=
    (le_abs_self _).trans (hM s hs 0 (left_mem_Icc.mpr zero_le_one))
  have hk := div_pos (kernel_pos zero_lt_one (V+R+B)) (Real.exp_pos M)
  obtain ⟨δ,⟨hδ,he⟩,_,hδ'⟩ := (hd.and (eventually_mem_set.mpr (Ioo_mem_nhdsGT hk))).exists
  have hm : R/2 ∈ Ioo 0 R := ⟨half_pos hR,half_lt_self hR⟩
  refine ⟨R,hR,δ*sineProfile V R (R/2),mul_pos hδ.1 (sine_pos V hm),?_⟩
  intro T w u q r b h v x₀ hr hb ht hp hv' hi x hx
  have hT := q.scale
  have hb' := mul_le_mul_of_nonneg_right hb hT.le
  have h₁ := q.line_start hr (ht.trans hb') hv' hB hδ.1 hM'
    ((le_div_iff₀ (Real.exp_pos _)).mp hδ'.le) hi p
  have h₂ := hp.lower hg hc hC hT hr hb hv'.1 hR hδ
    (by nlinarith only [he,hv'.1,hv'.2]) x₀
  have h₃ := (h₂.later (lt_add_one _).le).compare q
    (add_pos_of_nonneg_of_pos (mul_nonneg hr hT.le) one_pos) hb' h₁ (right_mem_Icc.mpr ht) x
  rw [sine_travel,travel,originAt,hx,chordAmp,mul_div_cancel_right₀ _ hT.ne'] at h₃
  refine le_trans ?_ h₃
  rw [show -T*(h+p^2*(b-r)-primitive (growth g) b+primitive (growth g) r) =
    T*(primitive (growth g) b-primitive (growth g) r-h-p^2*(b-r)) by ring,mul_right_comm δ]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hδ.1.le (Real.exp_pos _).le)
  rw [sineProfile,sineProfile,ite_eq_left hm,ite_eq_left hm,sineCore,sineCore]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by
    linarith only [mul_le_mul_of_nonneg_right hv'.2 hR.le]))
    (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      ((div_le_iff₀ hR).mpr (mul_le_mul_of_nonneg_left hm.2.le Real.pi_pos.le)))

end FrontSelection
