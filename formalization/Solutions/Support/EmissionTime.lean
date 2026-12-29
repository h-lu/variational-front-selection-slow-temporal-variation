module

public import Solutions.Support.Emission

/-! # Restarting before and after a pulse of the cutoff source -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {S T L M r s p q t k D : ℝ} {B Q F a : Scalar} {u w : Field}

lemma uniform_drift (hS : 0 < S) (ha : ContinuousOn a (Icc 0 S))
    (hF : ∃ L, LipschitzOnWith L F (Icc 0 S)) (σ : ℝ) :
    ∃ L ≥ (0:ℝ), ∀ T > (0:ℝ), DriftBounds 0 (S*T) L (graphDrift F T) (graphRate a T σ) := by
  obtain ⟨N,hN⟩ := drift_bounds one_pos hS ha hF σ
  rw [zero_mul,mul_one] at hN
  refine ⟨N,hN.nonneg,fun T hT => ?_⟩
  obtain ⟨K,hK⟩ := drift_bounds hT hS ha hF σ
  rw [zero_mul] at hK
  refine ⟨hK.lt,⟨hK.drift.meas,fun t ht _ => ?_⟩,⟨hK.rate.meas,fun t ht _ => ?_⟩⟩
  · simpa only [graphDrift,div_one] using hN.bdd
      ⟨div_pos ht.1 hT,(div_le_iff₀ hT).mpr ht.2⟩
  simpa only [graphRate,div_one] using hN.qdd
    ⟨div_pos ht.1 hT,(div_le_iff₀ hT).mpr ht.2⟩

lemma Reflected.before_bin (hu : Reflected 1 (S*T) B Q 0 (timeBin T r s w) u)
    (hb : DriftBounds 1 (S*T) L B Q)
    (ht : t ∈ Icc 1 (S*T)) (ht' : t ≤ max 1 (r*T)) : u t = 0 := by
  rcases ht.1.eq_or_lt with h|h
  · rw [← h,hu.start]
    funext y
    simp [oddPart]
  have hr : t ≤ r*T := (le_max_iff.mp ht').resolve_left h.not_ge
  have h₁ := hb.restrict le_rfl ht.2 h
  have h₂ : Reflected 1 t B Q 0 0 u :=
    (hu.restrict ht.2).congr (fun _ _ => rfl) (fun y hy =>
      indicator_of_notMem (show y ∉ Ioc (r*T) (s*T) from
        fun hj => hj.1.not_ge (hy.2.le.trans hr)) _)
  exact h₁.unique (source_zero _ _) h₂ (Reflected.trivial _ _ _ _) (right_mem_Icc.mpr h.le)

lemma Reflected.bin_start (hu : Reflected 1 (S*T) B Q 0 (timeBin T r s w) u)
    (hb : DriftBounds 1 (S*T) L B Q) (hw : MeasStrip 1 (S*T) M (timeBin T r s w))
    (ht : t ∈ Ioc (max 1 (r*T)) (S*T)) :
    Reflected (max 1 (r*T)) t B Q 0 (timeBin T r s w) u := by
  have hr : max 1 (r*T) ∈ Icc 1 (S*T) := ⟨le_max_left _ _,ht.1.le.trans ht.2⟩
  have he := hu.between hb half_zero hw hr ht
  rwa [hu.before_bin hb hr le_rfl] at he

lemma Reflected.after_bin (hu : Reflected 1 (S*T) B Q 0 (timeBin T r s w) u)
    (hb : DriftBounds 1 (S*T) L B Q) (hw : MeasStrip 1 (S*T) M (timeBin T r s w))
    (hs : 1 ≤ s*T) (ht : t ∈ Ioc (s*T) (S*T)) :
    Reflected (s*T) t B Q (u (s*T)) 0 u :=
  (hu.between hb half_zero hw ⟨hs,ht.1.le.trans ht.2⟩ ht).congr
    (fun _ _ => rfl) (fun y hy =>
      indicator_of_notMem (show y ∉ Ioc (r*T) (s*T) from fun hj => hy.1.not_ge hj.2) _)

def pulseRate (L k : ℝ) := k^2 + k*L + L + 1

lemma pulseRate_pos (hL : 0 ≤ L) (hk : 0 ≤ k) : 0 < pulseRate L k := by
  unfold pulseRate; positivity

lemma Reflected.forced_bound (hu : Reflected p q B Q 0 w u)
    (hb : DriftBounds p q L B Q) (hw : MeasStrip p q M w) (hp : PositiveSource p q w)
    (hk : 0 ≤ k) (hD : 0 ≤ D) (he : ∀ t ∈ Ioc p q, ∀ y > 0, w t y ≤ D*Real.exp (-k*y))
    (x : ℝ) (hx : 0 < x) :
    u q x ≤ D * Real.exp (pulseRate L k * (q-p)) * Real.exp (-k*x) := by
  have h₁ := hu.exponential hb half_zero hw (fun _ _ => le_rfl) hp
    (hb.forced hk hD) hk hD (by simp) he (right_mem_Ioc.mpr hb.lt) hx
  refine h₁.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  rw [pulseRate,add_mul _ 1,one_mul,Real.exp_add]
  calc
    _ ≤ D * Real.exp (q-p) * Real.exp ((k^2+k*L+L)*(q-p)) := by
      gcongr
      exact (lt_add_one _).le.trans (Real.add_one_le_exp _)
    _ = _ := by ring

end FrontSelection
