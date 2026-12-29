module

public import Solutions.Support.PlaneWeight

/-! # Boundary coverage and propagation on a short interval -/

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

variable {τ σ α δ M x b : ℝ} {F : Finset (PlaneWeight S)}

def covers (g : Medium) (v : Traces) (F : Finset (PlaneWeight S)) (α t : ℝ) :=
  ∃ w ∈ F, 2*w.k 0*α ≤ w.phase (upperPath g v) (growth g) t

lemma cover_bound (hr : r ∈ Icc 0 S) (hτ : 0 < τ) (hσ : 0 ≤ σ) (hα : 0 ≤ α)
    (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hc : covers g v F α r) (hx : x/τ ≤ X r + 2*α) :
    1 ≤ ∑ w ∈ F, w.bound X A τ σ M δ r x := by
  obtain ⟨w,hw,hw'⟩ := hc
  refine le_trans ?_ (Finset.single_le_sum (f := fun w : PlaneWeight S => w.bound X A τ σ M δ r x)
    (fun _ _ => (Real.exp_pos _).le) hw)
  rw [PlaneWeight.bound,Real.one_le_exp_iff]
  have h₀ := w.weight.1 (left_mem_Icc.mpr (hr.1.trans hr.2)) hr hr.1
  have h₁ := mul_le_mul_of_nonneg_right h₀ hα
  have h₂ := mul_le_mul_of_nonneg_left ((div_le_iff₀ hτ).mp hx) (w.weight.2 _ hr)
  have h₃ : 2*w.k r*α ≤ w.phase X A r + σ*r + w.loss M δ r := by
    linarith only [h₁,hw',mul_nonneg hσ hr.1,w.loss_nonneg hr hM hδ]
  linarith only [h₂,mul_le_mul_of_nonneg_left h₃ hτ.le]

include E in
lemma forward_cover (hr : r ∈ Icc 0 S) {t : ℝ} (ht : t/τ ∈ Icc r S)
    (hτ : 0 < τ) (hσ : 0 ≤ σ) (hα : 0 ≤ α)
    (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hc : covers g v F α r) (hx : x/τ ≤ X r+2*α) :
    1 ≤ expSum A τ σ F (fun w => w.k r) (fun w => w.intercept X A σ M δ r) t x := by
  refine (cover_bound hr hτ hσ hα hM hδ hc hx).trans (Finset.sum_le_sum fun w _ => ?_)
  rw [← w.initial X A hτ σ M δ,expPlane,expPlane,mul_div_cancel_right₀ _ hτ.ne',Real.exp_le_exp]
  have h₁ : primitive A r ≤ primitive A (t/τ) :=
    E.hc.1.geometry.window.mono hr ⟨hr.1.trans ht.1,ht.2⟩ ht.1
  have h₂ := mul_le_mul_of_nonneg_left ht.1 (add_nonneg (sq_nonneg (w.k r)) hσ)
  exact sub_le_sub_right (mul_le_mul_of_nonneg_left (add_le_add (add_le_add_right h₂ _) h₁) hτ.le) _

def planeDominates (g : Medium) (v : Traces) (u : Fields) (F : Finset (PlaneWeight S))
    (τ σ M δ r : ℝ) :=
  ∀ x, u τ (r*τ) x ≤ ∑ w ∈ F, w.bound (upperPath g v) (growth g) τ σ M δ r x

def linearOutside (S : ℝ) (g : Medium) (v : Traces) (u : Fields) (α σ τ : ℝ) :=
  ∀ t ∈ Icc 1 (S*τ), ∀ x : ℝ, upperPath g v (t/τ) + α ≤ x/τ →
    reaction g (t/τ) (u τ t x) ≤ (growth g (t/τ)+σ)*u τ t x

include E

lemma linear_region (hα : 0 < α) (hσ : 0 < σ) :
    ∀ᶠ τ in atTop, linearOutside S g v u α σ τ := by
  obtain ⟨C,hC,h⟩ := E.hc.1.linear_error
  filter_upwards [E.hc.outside hα (div_pos hσ hC),eventually_gt_atTop (0:ℝ)]
    with τ h₁ hτ t ht x hx
  have ht' := Icc_subset_Icc_left zero_le_one ht
  exact h.upper hC (div_mem_window hτ ht') ((E.hc.pde hτ).range _ ht' _)
    ((le_abs_self _).trans (h₁ _ ht _ hx).le)

lemma propagate_one (hd : DriftBounds 0 S M (deriv X) A)
    (hr : r ∈ Icc 0 S) (hs : s ∈ Ioc r S) (hτ : 0 < τ) (hσ : 0 ≤ σ) (hα : 0 ≤ α)
    (h₀ : 1 ≤ r*τ) (hδ : 0 ≤ δ) (hstep : s-r ≤ δ) (hmesh : E.C*δ ≤ α)
    (hlin : linearOutside S g v u α σ τ)
    (hc : covers g v F α r) (hc' : covers g v F α s)
    (hi : planeDominates g v u F τ σ M δ r) :
    planeDominates g v u F τ σ M δ s := by
  have q := E.hc.pde hτ
  have hs' : s ∈ Icc 0 S := ⟨hr.1.trans hs.1.le,hs.2⟩
  have h₁ := mul_le_mul_of_nonneg_right hs.2 hτ.le
  have h₂ := mul_le_mul_of_nonneg_right hs.1.le hτ.le
  intro x
  rcases le_total x (τ*X s) with hx|hx
  · have hx' : x/τ ≤ X s + 2*α :=
      ((div_le_iff₀' hτ).mpr hx).trans (le_add_of_nonneg_right (by positivity))
    exact (q.range _ ⟨mul_nonneg hs'.1 hτ.le,h₁⟩ x).2.trans
      (cover_bound hs' hτ hσ hα hd.nonneg hδ hc' hx')
  refine le_trans (q.exp_compare F (fun w => w.k r) (fun w => w.intercept X A σ M δ r)
    (zero_lt_one.trans_le h₀) h₁ hσ ?_ ?_ h₂ x)
    (Finset.sum_le_sum fun w _ => w.next hd E.hc.1.growth_continuous hr hs
      (E.hc.ac hr.1 hs.1 hs.2) hstep hτ hx σ)
  · intro y
    simpa only [expSum,PlaneWeight.initial _ _ _ hτ] using! hi y
  intro t ht y hy
  have ht' : t ∈ Icc 1 (S*τ) := Ioo_subset_Icc_self (Ioo_subset_Ioo h₀ h₁ ht)
  apply hlin _ ht' y
  by_contra! hn
  have ht'' := physical_closed hτ (Ioo_subset_Icc_self ht)
  have h₃ := E.lip r hr _ (Icc_subset_Icc_right hs.2 ht'')
  have h₄ : y/τ ≤ X r+2*α := by
    linarith only [hn,h₃,hmesh,mul_le_mul_of_nonneg_left
      ((sub_le_sub_right ht''.2 r).trans hstep) E.pos.le]
  exact hy.not_ge ((q.range _ (Icc_subset_Icc_left zero_le_one ht') y).2.trans
    (E.forward_cover hr (Icc_subset_Icc_right hs.2 ht'') hτ hσ hα hd.nonneg hδ hc h₄))

lemma plane_compare (hb : b ∈ Icc 0 S) (hτ : 0 < τ) (hσ : 0 ≤ σ) (hα : 0 < α)
    (ht : 1 ≤ b*τ) (hlin : linearOutside S g v u α σ τ)
    (hc : ∀ r ∈ Icc 0 b, covers g v F α r)
    (hi : ∀ x ≥ (0:ℝ), u τ 1 x ≤ ∑ w ∈ F, w.bound X A τ σ 0 0 (1/τ) x) :
    planeDominates g v u F τ σ 0 0 b := by
  obtain ⟨M,hd⟩ := E.hc.drift
  let a := 1/τ
  have ha : a ∈ Ioc 0 b := ⟨div_pos zero_lt_one hτ,(div_le_iff₀ hτ).mpr ht⟩
  have ha' := Icc_subset_Icc_right hb.2 (Ioc_subset_Icc_self ha)
  have he : a*τ = 1 := div_mul_cancel₀ _ hτ.ne'
  have hp (δ : ℝ) (hδ : 0 < δ) (hs : E.C*δ ≤ α) :
      planeDominates g v u F τ σ M δ b := by
    let P := planeDominates g v u F τ σ M δ
    have h₀ : P a := by
      intro x
      rw [he]
      rcases le_total x 0 with hx|hx
      · have hx' : x/τ ≤ X a+2*α := by
          have h₁ : 0 < X a := path_pos E.hc.1.geometry E.hc.lower.floor ⟨ha.1,ha'.2⟩
          exact (div_nonpos_of_nonpos_of_nonneg hx hτ.le).trans (by positivity)
        exact ((E.hc.pde hτ).range _ ⟨zero_le_one,ht.trans (mul_le_mul_of_nonneg_right hb.2 hτ.le)⟩ x).2.trans
          (cover_bound ha' hτ hσ hα.le hd.nonneg hδ.le (hc _ (Ioc_subset_Icc_self ha)) hx')
      refine (hi _ hx).trans (Finset.sum_le_sum fun w _ => ?_)
      change w.bound X A τ σ 0 0 a x ≤ _
      rw [PlaneWeight.bound,PlaneWeight.bound,Real.exp_le_exp]
      have h₁ := w.loss_nonneg ha' hd.nonneg hδ.le
      rw [show w.loss 0 0 a = 0 by simp [PlaneWeight.loss]]
      linarith only [mul_nonneg hτ.le h₁]
    refine (interval_chain (P := fun r s => P r → P s) ha.2 (fun h => h)
      (fun _ _ _ _ h₁ h₂ h => h₂ (h₁ h)) ?_) h₀
    intro t _
    refine ⟨Ioo (t-δ/2) (t+δ/2),Ioo_mem_nhds (by linarith) (by linarith),?_⟩
    intro r hr s hs' hs''
    have hr' := Icc_subset_Icc_left ha.1.le hr
    exact E.propagate_one hd (Icc_subset_Icc_right hb.2 hr') (Ioc_subset_Ioc_right hb.2 hs')
      hτ hσ hα.le (he.ge.trans (mul_le_mul_of_nonneg_right hr.1 hτ.le)) hδ.le
      (by linarith only [(hs'' (left_mem_Icc.mpr hs'.1.le)).1,
        (hs'' (right_mem_Icc.mpr hs'.1.le)).2]) hs hlin (hc _ hr')
      (hc s ⟨hr'.1.trans hs'.1.le,hs'.2⟩)
  intro x
  have hcont : Continuous (fun δ => ∑ w ∈ F, w.bound X A τ σ M δ b x) := by
    unfold PlaneWeight.bound PlaneWeight.loss
    fun_prop
  have hj : ∀ᶠ δ in 𝓝[>] (0:ℝ), u τ (b*τ) x ≤ ∑ w ∈ F, w.bound X A τ σ M δ b x := by
    filter_upwards [Ioc_mem_nhdsGT (div_pos hα E.pos)] with δ hδ
    exact hp δ hδ.1 ((le_div_iff₀' E.pos).mp hδ.2) x
  simpa only [PlaneWeight.bound,PlaneWeight.loss,zero_mul] using
    ge_of_tendsto (hcont.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto hj

end ExteriorWindow

end FrontSelection
