module

public import Solutions.Support.FrontFloor
public import Solutions.Support.LocalReflection

/-! # Reflection from a compact exterior subband -/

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


namespace ExteriorWindow

variable (E : ExteriorWindow S g v u T L R)

variable {d x y γ P : ℝ}

include E in
lemma far_small (hd : 0 < d) (he : d < E.z) :
    ∃ c > (0:ℝ), ∀ᶠ i in atTop, ∀ t ∈ Icc L R, ∀ y : ℝ,
      X t+d ≤ y/T i → u (T i) (t*T i) y ≤ Real.exp (-T i*c) := by
  obtain ⟨c,hc,h⟩ := E.edge_small hd he
  refine ⟨c,hc,?_⟩
  filter_upwards [h,E.ht.1.eventually (eventually_gt_atTop 0)] with i hi hT t ht y hy
  have h₀ := E.window ht
  have ht' : t*T i ∈ Icc 0 (S*T i) :=
    ⟨mul_nonneg h₀.1.le hT.le,mul_le_mul_of_nonneg_right h₀.2 hT.le⟩
  exact ((E.hc.pde hT).far_lub ht' _).1
    ⟨y,(le_div_iff₀ hT).mp hy,rfl⟩ |>.trans (hi t ht)

lemma edge_physical {e : ℝ} (hd : 0 < d) (he : e < E.z) :
    ∀ᶠ i in atTop, ∀ t ∈ Icc L R, ∀ y : ℝ, y/T i-X t ∈ Icc d e →
      0 < u (T i) (t*T i) y ∧ E.m/2 < logSlope (u (T i)) (t*T i) y := by
  filter_upwards [E.edge_control hd he,E.ht.1.eventually (eventually_gt_atTop 0)]
    with i hi hT t ht y hy
  simpa only [add_sub_cancel,mul_comm (T i),div_mul_cancel₀ _ hT.ne'] using hi t ht _ hy

lemma reflection_order (hg : 0 < γ) (hg' : γ < E.z) :
    ∀ᶠ i in atTop, ∀ t ∈ Icc L R,
      (∀ y : ℝ, X t+γ ≤ y/T i → u (T i) (t*T i) y ≤ u (T i) (t*T i) 0) ∧
      (∀ x : ℝ, x/T i-X t ∈ Icc γ (E.z/4) →
        ∀ z ∈ Icc 0 x, u (T i) (t*T i) (x+z) ≤ u (T i) (t*T i) (x-z)) := by
  obtain ⟨c,hc,hh⟩ := E.far_small hg hg'
  obtain ⟨α,hα,ha⟩ := ((eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)).and
    (E.left_large hc)).exists
  filter_upwards [hh,ha,E.edge_physical hα (half_lt_self E.width),
    E.ht.1.eventually (eventually_gt_atTop 0)] with i h₁ h₂ h₃ hT t ht
  have h₀ := E.window ht
  have ht' : t*T i ∈ Ioc 0 (S*T i) :=
    ⟨mul_pos h₀.1 hT,mul_le_mul_of_nonneg_right h₀.2 hT.le⟩
  have p := E.hc.pde hT
  constructor
  · intro y hy
    exact (h₁ _ ht _ hy).trans (h₂ _ ht _ le_rfl (by
      rw [zero_div]
      exact (add_pos (E.path_pos h₀) hα).le))
  intro x hx z hz
  by_cases he : (x-z)/T i ≤ X t+α
  · refine (h₁ _ ht _ ?_).trans (h₂ _ ht _ (sub_nonneg.mpr hz.2) he)
    rw [add_div]
    linarith only [hx.1,div_nonneg hz.1 hT.le]
  have hz' : x-z ≤ x+z := by linarith only [hz.1]
  have hm : AntitoneOn (u (T i) (t*T i)) (Icc (x-z) (x+z)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun y _ => (p.path.diff ht' y).continuousAt.continuousWithinAt)
      (fun y _ => (p.path.diff ht' y).differentiableWithinAt)
    intro y hy
    obtain ⟨hy₁,hy₂⟩ := interior_subset hy
    have hy₃ : y/T i-X t ∈ Icc α (E.z/2) := by
      have h₄ := div_le_div_of_nonneg_right hy₁ hT.le
      have h₅ := div_le_div_of_nonneg_right hy₂ hT.le
      rw [add_div] at h₅
      rw [sub_div] at h₄ he
      constructor <;> linarith only [h₄,h₅,he,hx.2,show 0 < α from hα]
    obtain ⟨hp,hq⟩ := h₃ _ ht _ hy₃
    have hd := (lt_div_iff₀ hp).mp ((half_pos E.m_pos).trans hq)
    rw [zero_mul] at hd
    exact (neg_pos.mp hd).le
  exact hm (left_mem_Icc.mpr hz') (right_mem_Icc.mpr hz') hz'


lemma lag_estimate (hs : s ∈ Icc P R) (hd : 0 < d) (hl : d < P-L) :
    s-d ∈ Icc L R ∧ floorSpeed S (leastSpeed g)*d ≤ X s-X (s-d) ∧
      X s-X (s-d) ≤ E.C*d := by
  have hr : s-d ∈ Icc L R :=
    ⟨by linarith only [hs.1,hl],(sub_le_self _ hd.le).trans hs.2⟩
  have hs' := hs.2.trans E.win.2.2
  have h₁ := E.hc.wave_lower (show s-d ∈ Icc 0 s from
    ⟨(E.window hr).1.le,sub_le_self _ hd.le⟩) hs'
  have h₂ := E.lip _ (Ioc_subset_Icc_self (E.window hr)) s ⟨sub_le_self _ hd.le,hs'⟩
  rw [sub_sub_cancel] at h₁ h₂
  exact ⟨hr,h₁,h₂⟩

lemma reflect (hP : L < P) :
    ∃ γ > (0:ℝ), γ < E.z ∧ ∀ᶠ i in atTop, ∀ s ∈ Icc P R, ∀ x : ℝ,
      |x/T i-X s| ≤ γ → dx (u (T i)) (s*T i) x ≤ 0 := by
  have hF := E.hc.1.geometry.floor.1
  have hL := E.window (left_mem_Icc.mpr E.win.2.1)
  have hp := E.path_pos hL
  have hz := E.width
  obtain ⟨d,hd,hd'⟩ := exists_between (lt_min (sub_pos.mpr hP)
    (div_pos (show 0 < E.z/8 by positivity) E.pos))
  obtain ⟨hd₁,hd₂⟩ := lt_min_iff.mp hd'
  have hd₃ := (lt_div_iff₀' E.pos).mp hd₂
  obtain ⟨γ,hg,hg'⟩ := exists_between (lt_min (half_pos (mul_pos hF hd))
    (lt_min (show 0 < E.z/8 by positivity) (show 0 < X L/4 by positivity)))
  obtain ⟨hg₁,hg₂⟩ := lt_min_iff.mp hg'
  obtain ⟨hg₃,hg₄⟩ := lt_min_iff.mp hg₂
  have hg₅ : γ < E.z := by linarith only [hg,hg₃]
  refine ⟨γ,hg,hg₅,?_⟩
  filter_upwards [E.reflection_order hg hg₅,E.ht.1.eventually (eventually_gt_atTop 0)]
    with i hi hT s hs x hx
  obtain ⟨hr,h₁,h₂⟩ := E.lag_estimate hs hd hd₁
  have hs₀ : s ∈ Icc L R := ⟨hP.le.trans hs.1,hs.2⟩
  have hs' := E.window hs₀
  have h₃ := E.hc.strict.monotoneOn (Ioc_subset_Icc_self hL)
    (Ioc_subset_Icc_self hs') hs₀.1
  rw [abs_le] at hx
  have hx' : 0 < x := by
    have h₄ : 0 < x/T i := by linarith only [hx.1,h₃,hg₄,hg]
    simpa using (lt_div_iff₀ hT).mp h₄
  have h₄ : x/T i-X (s-d) ∈ Icc γ (E.z/4) :=
    ⟨by linarith only [hx.1,h₁,hg₁],by linarith only [hx.2,h₂,hg₃,hd₃]⟩
  refine (E.hc.pde hT).local_reflection (mul_pos (E.window hr).1 hT)
    (mul_le_mul_of_nonneg_right (sub_le_self _ hd.le) hT.le)
    (mul_le_mul_of_nonneg_right hs'.2 hT.le) hx' ((hi _ hr).2 _ h₄) ?_
  intro t ht
  have ht' := physical_closed hT ht
  have ht₀ : t/T i ∈ Icc L R := ⟨hr.1.trans ht'.1,ht'.2.trans hs.2⟩
  have h₅ := E.hc.strict.monotoneOn (Ioc_subset_Icc_self (E.window ht₀))
    (Ioc_subset_Icc_self hs') ht'.2
  have h₆ : X (t/T i)+γ ≤ 2*x/T i := by
    rw [mul_div_assoc]
    linarith only [hx.1,h₃,h₅,hg₄,hg]
  simpa only [div_mul_cancel₀ _ hT.ne'] using (hi _ ht₀).1 (2*x) h₆


include E in
lemma strict_range :
    ∀ᶠ i in atTop, ∀ t ∈ Ioc 0 (S*T i), ∀ x, u (T i) t x ∈ Ioo (0:ℝ) 1 := by
  have aux {b K : ℝ} {w U : Field} (h : RelativeFlow b K w U) {s y : ℝ}
      (hs : s ∈ Ioc 0 b) (hy : 0 < U s y) {t : ℝ} (ht : t ∈ Ioc 0 b) (x : ℝ) :
      0 < U t x := by
    have hv := h.trace 0 ⟨le_rfl,ht.1.le.trans ht.2⟩
    have hn : 0 ≤ heatTerm (t-0) (U 0) x :=
      fun z => mul_nonneg (kernel_nonneg _ _) (hv.2 z).1
    have hp : 0 < heat (t-0) (U 0) x := by
      refine lt_of_le_of_ne (integral_nonneg hn) (fun he => ?_)
      have hz := (integral_eq_zero_iff_of_nonneg hn
        (hv.bdd.heat_int (sub_pos.mpr ht.1) x)).mp he.symm
      have hh : heat (s-0) (U 0) y = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hz] with z hz'
        exact mul_eq_zero_of_right _ ((mul_eq_zero.mp hz').resolve_left
          (kernel_pos (sub_pos.mpr ht.1) _).ne')
      have hi := h.upper le_rfl hs y
      rw [hh,mul_zero] at hi
      exact hy.not_ge hi
    exact pos_of_mul_pos_right (hp.trans_le (h.lower le_rfl ht x)) (Real.exp_pos _).le
  have hd := half_pos E.width
  have hd' := half_lt_self E.width
  have hL := left_mem_Icc.mpr E.win.2.1
  obtain ⟨c,hc,he⟩ := E.far_small hd hd'
  filter_upwards [he,E.edge_control hd hd',E.ht.1.eventually (eventually_gt_atTop 0)]
    with i hi hj hT t ht x
  have p := E.hc.pde hT
  obtain ⟨K,hF⟩ := p.adm.extension
  have h₀ := E.window hL
  have hs : L*T i ∈ Ioc 0 (S*T i) :=
    ⟨mul_pos h₀.1 hT,mul_le_mul_of_nonneg_right h₀.2 hT.le⟩
  have h₁ := (hj _ hL _ (left_mem_Icc.mpr le_rfl)).1
  have h₂ := hi _ hL ((X L+E.z/2)*T i) (by rw [mul_div_cancel_right₀ _ hT.ne'])
  have h₃ := h₂.trans_lt (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hT) hc))
  exact ⟨aux (p.relative hF) hs h₁ ht x,
    sub_pos.mp (aux (p.complement hF) hs (sub_pos.mpr h₃) ht x)⟩

end ExteriorWindow

end FrontSelection
