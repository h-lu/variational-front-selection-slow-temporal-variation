module

public import Solutions.Support.PolynomialCap

/-! # Transport and amplification of a seed by compact lower solutions -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {S T t r a b x y k v θ κ m R : ℝ} {g : Medium} {u : Field} {w A : Scalar}

def QuadraticFloor (S : ℝ) (g : Medium) (κ : ℝ) :=
  ∀ s ∈ Icc 0 S, ∀ z ∈ unitI, κ*z^2*(1-z) ≤ reaction g s z

lemma cap_lower (h : QuadraticFloor S g κ) (hκ : 0 < κ) (hT : 0 < T) (ha : 0 ≤ a)
    (hb : b ≤ S*T) (hk : 0 < k) (hv : |v| ≤ k/8) (hθ : θ < 1) (x : ℝ)
    (hc : Continuous A) (hA : ∀ t ∈ Icc a b, A t ∈ Ioc 0 θ ∧ 128*k^2 ≤ κ*(1-θ)*A t)
    (hd : ∀ t ∈ Ioo a b, ∃ d ≤ A t*k^2/2, HasDerivAt A d t) :
    LowerSolution g T a b (travel A (polyCap k) (originAt v x a)) := by
  have hu (t : ℝ) (ht : t ∈ Icc a b) (z : ℝ) :
      A t*polyCap k z ≤ 1 := (mul_le_of_le_one_right (hA _ ht).1.1.le
    (cap_unit k z).2).trans ((hA _ ht).1.2.trans hθ.le)
  refine ⟨travel_joint hc.continuousOn (cap_cont _) (origin_cont _ _ _),fun t ht _ => hu _ ht _,?_⟩
  intro t ht z hz
  let X := originAt v x a
  have ht' := Ioo_subset_Icc_self ht
  obtain ⟨⟨ht₁,ht₂⟩,hl⟩ := hA _ ht'
  have hp : 0 < polyCap k (z-X t) := pos_of_mul_pos_right hz ht₁.le
  have hj := (cap_jets hp).1
  obtain ⟨d,hd',hd⟩ := hd t ht
  refine ⟨travel_smooth _ _ hj,_,travel_time hd (origin_deriv _ _ _ _) hj,?_⟩
  rw [travel_second _ _ hj]
  have hs := div_mem_window hT (Icc_subset_Icc ha hb ht')
  exact (cap_inequality hk hκ ht₁ ht₂ hθ hl hp hv hd').trans
    (add_le_add_right (h _ hs _ ⟨hz.le,hu t ht' _⟩) _)

lemma Parabolic.raise_cap (p : Parabolic S T g w u) (h : QuadraticFloor S g κ)
    (hκ : 0 < κ) (ha : 0 < a) (ht : t ∈ Ioc a (S*T)) (hk : 0 < k)
    (hm : m ∈ Ioc 0 θ) (hθ : θ < 1) (hl : 128*k^2 ≤ κ*(1-θ)*m)
    (hw : 2 ≤ m*k^2*(t-a)) (hi : ∀ y, |k*(y-x)| ≤ 1 → m ≤ u a y)
    (hy : |y-x| ≤ k/8*(t-a)) : θ ≤ u t y := by
  have ht' := sub_pos.mpr ht.1
  let d := (θ-m)/(t-a)
  let A := fun r => m+d*(r-a)
  have hd : 0 ≤ d := div_nonneg (sub_nonneg.mpr hm.2) ht'.le
  have hd' : d ≤ m*k^2/2 := by
    unfold d
    rw [div_le_iff₀ ht']
    linarith only [hθ,hm.1,hw]
  have he : A t = θ := by unfold A d; rw [div_mul_cancel₀ _ ht'.ne',add_sub_cancel]
  have hlo (r : ℝ) (hr : r ∈ Icc a t) : m ≤ A r :=
    le_add_of_nonneg_right (mul_nonneg hd (sub_nonneg.mpr hr.1))
  have hA (r : ℝ) (hr : r ∈ Icc a t) : A r ∈ Ioc 0 θ ∧ 128*k^2 ≤ κ*(1-θ)*A r :=
    ⟨⟨hm.1.trans_le (hlo _ hr),(add_le_add_right (mul_le_mul_of_nonneg_left
      (sub_le_sub_right hr.2 a) hd) m).trans_eq he⟩,hl.trans (mul_le_mul_of_nonneg_left
      (hlo _ hr) (mul_nonneg hκ.le (sub_nonneg.mpr hθ.le)))⟩
  let v := (y-x)/(t-a)
  have hv : |v| ≤ k/8 := by
    rwa [show v = (y-x)/(t-a) from rfl,abs_div,abs_of_pos ht',div_le_iff₀ ht']
  have hf := cap_lower h hκ p.scale ha.le ht.2 hk hv hθ x
    (show Continuous A by unfold A; fun_prop) hA (fun r hr => ⟨d,hd'.trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (hlo _ (Ioo_subset_Icc_self hr)) (sq_nonneg _)) zero_le_two),
      by simpa only [mul_one] using!
        ((((hasDerivAt_id' r).sub_const a).const_mul d).const_add m)⟩)
  have hi' (z : ℝ) : travel A (polyCap k) (originAt v x a) a z ≤ u a z := by
    simp only [travel,A,originAt,sub_self,mul_zero,add_zero]
    by_cases hx : |k*(z-x)| ≤ 1
    · exact (mul_le_of_le_one_right hm.1.le (cap_unit k _).2).trans (hi z hx)
    have hf : polyCap k (z-x) ≤ 0 := le_of_not_gt fun hh =>
      hx (by simpa using sq_le_sq.mp (show (k*(z-x))^2 ≤ (1:ℝ)^2 by simpa using (cap_pos hh).le))
    exact (mul_nonpos_of_nonneg_of_nonpos hm.1.le hf).trans
      (p.range _ ⟨ha.le,ht.1.le.trans ht.2⟩ z).1
  have hfin := hf.compare p ha ht.2 hi' (right_mem_Icc.mpr ht.1.le) y
  simpa [travel,originAt,he,v,div_mul_cancel₀ _ ht'.ne',polyCap] using hfin

lemma Admissible.seed_speed (hg : Admissible S g) (hR : 0 < R) (hm : 0 < m)
    (hθ : θ ∈ Ioo (0:ℝ) 1) :
    ∃ c > (0:ℝ), ∃ L > (0:ℝ), ∀ T w u, Parabolic S T g w u →
      ∀ r ∈ Icc 0 (S*T), ∀ x, Seed u r x R m →
        ∀ t ∈ Icc (r+L) (S*T), ∀ y, |y-x| ≤ c*(t-r) → θ ≤ u t y := by
  obtain ⟨κ,hκ,hf⟩ := hg.quadratic_lower
  let M := kernel 1 2*m
  have hM : 0 < M := mul_pos (kernel_pos zero_lt_one _) hm
  have hp := mul_pos hκ (sub_pos.mpr hθ.2)
  obtain ⟨N,hN'⟩ := exists_gt (max R (max (M/θ) (128/(κ*(1-θ)*M))))
  obtain ⟨hR',h₀⟩ := max_lt_iff.mp hN'
  have hN := hR.trans hR'
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp h₀
  let k := N⁻¹
  let A := M/N
  have hk : 0 < k := inv_pos.mpr hN
  have hA : 0 < A := div_pos hM hN
  have hA' : A ≤ θ := by
    rw [div_lt_iff₀ hθ.1] at h₁
    exact (div_le_iff₀' hN).mpr h₁.le
  have h₃ : 128*k^2 ≤ κ*(1-θ)*A := by
    rw [div_lt_iff₀' (mul_pos hp hM)] at h₂
    unfold k A
    field_simp
    linarith only [h₂]
  let L := 2*N^2+2/(A*k^2)
  have hL : 0 < L := by unfold L; positivity
  refine ⟨k/16,by positivity,L,hL,?_⟩
  intro T w u p r hr x hx t ht y hy
  let a := r+N^2
  have h₄ : 2*N^2 ≤ t-r := by
    linarith only [ht.1,show 2*N^2 ≤ L from le_add_of_nonneg_right (by positivity)]
  have ha : 0 < a := add_pos_of_nonneg_of_pos hr.1 (sq_pos_of_pos hN)
  have hat : a < t := by unfold a; linarith only [h₄,sq_pos_of_pos hN]
  refine p.raise_cap hf hκ ha ⟨hat,ht.2⟩ hk ⟨hA,hA'⟩ hθ.2 h₃ ?_ (x := x) ?_ ?_
  · rw [← div_le_iff₀' (by positivity)]
    unfold a
    have := ht.1
    unfold L at this
    linarith only [this,sq_pos_of_pos hN]
  · intro z hz
    have hz' : |z-x| ≤ N := by
      rw [abs_mul,abs_of_pos hk,show k = N⁻¹ from rfl,← div_eq_inv_mul,div_le_one hN] at hz
      exact hz
    have hle := p.seed_ball hr (t := a)
      ⟨lt_add_of_pos_right _ (sq_pos_of_pos hN),hat.le.trans ht.2⟩ hR hx hz'
    rw [show a-r = N^2 by unfold a; ring] at hle
    have h₅ := kernel_mono (sq_pos_of_pos hN)
      (show |N+R| ≤ |Real.sqrt (N^2)*2| by
        rw [Real.sqrt_sq hN.le,abs_of_pos (by positivity),abs_of_pos (by positivity)]
        linarith only [hR'])
    rw [kernel_scale (sq_pos_of_pos hN),Real.sqrt_sq hN.le] at h₅
    exact le_trans (le_of_eq (show A = kernel 1 2/N*m by unfold A M; ring))
      ((mul_le_mul_of_nonneg_right h₅ hm.le).trans hle)
  · refine hy.trans ?_
    unfold a
    linarith only [mul_le_mul_of_nonneg_left h₄ hk.le]

lemma Trace.seed_of_lower {m : ℝ} (h : Trace w) (hR : 0 < R)
    (hl : ∀ z ∈ Icc (x-R) (x+R), m ≤ w z) :
    2*R*m ≤ ∫ z in (x-R)..(x+R), w z := by
  have he := intervalIntegral.integral_mono_on (show x-R ≤ x+R by linarith)
    (intervalIntegrable_const (c := m)) (h.intervalIntegrable _ _) hl
  rw [intervalIntegral.integral_const,smul_eq_mul] at he
  linarith only [he]

lemma Admissible.cone_filling (hg : Admissible S g) : ConeFilling S g := by
  intro R hR m hm
  obtain ⟨c,hc,D,hD,h⟩ := hg.seed_speed hR hm
    (show (1/2:ℝ) ∈ Ioo (0:ℝ) 1 by constructor <;> norm_num)
  refine ⟨c/2,by positivity,fun ε hε => ?_⟩
  obtain ⟨θ,hθ,hθ'⟩ := exists_between (max_lt zero_lt_one (sub_lt_self (1:ℝ) hε))
  obtain ⟨hθ₁,hθ₂⟩ := max_lt_iff.mp hθ
  obtain ⟨d,hd,E,hE,h'⟩ := hg.seed_speed zero_lt_one zero_lt_one ⟨hθ₁,hθ'⟩
  refine ⟨D+2*E+2/c,by positivity,?_⟩
  intro T hT v u hv hu r hr y hy t ht x hx
  have p := hu.regular hg hT hv
  have htime := ht.1
  have hD' : r+D ≤ t-E := by linarith [show 0 < 2/c by positivity]
  have hE' : t-E ∈ Icc 0 (S*T) :=
    ⟨(add_nonneg hr.1 hD.le).trans hD',(sub_le_self _ hE.le).trans ht.2⟩
  have hS : Seed u (t-E) x 1 1 := by
    have hi : ∀ z ∈ Icc (x-1) (x+1), 1/2 ≤ u (t-E) z := by
      intro z hz
      apply h T v u p r hr y hy (t-E) ⟨hD',hE'.2⟩ z
      apply (abs_sub_le z x y).trans
      have he : |z-x| ≤ 1 := abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩
      have hb : 2/c ≤ t-r-2*E := by linarith
      rw [div_le_iff₀' hc] at hb
      linarith only [he,hx,hb]
    simpa [Seed] using (p.trace hE').seed_of_lower zero_lt_one hi
  have hl := h' T v u p _ hE' x hS t ⟨by simp,ht.2⟩ x
    (by simp [show 0 ≤ d*E by exact mul_nonneg hd.le hE.le])
  rw [abs_of_nonpos (sub_nonpos.mpr
    (p.range t ⟨hE'.1.trans (sub_le_self _ hE.le),ht.2⟩ x).2)]
  linarith only [hl,hθ₂]

end FrontSelection
