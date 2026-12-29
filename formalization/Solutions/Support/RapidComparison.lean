module

public import Solutions.Support.RapidBounds

/-! # Strict comparison of the shooting parameter at distinct exponents -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

namespace Shooting

/-- A bounded scalar function cannot solve this inequality. It must take a
negative value on the left, can then never cross zero, and must decrease
at a uniform rate on the right. -/
lemma incompatible {W K : Scalar} {M ε : ℝ} (he : 0 < ε)
    (hbounded : ∀ y, |W y| ≤ M) (hleft : ∀ᶠ y in atBot, K y ≤ 0)
    (hright : ∀ᶠ y in atTop, 0 ≤ K y)
    (hd : ∀ y, ∃ v, HasDerivAt W v y ∧ v ≤ K y * W y - ε) : False := by
  choose v hv hu using hd
  have hc : Continuous W := continuous_iff_continuousAt.mpr fun x => (hv x).continuousAt
  let D := (2*M+1)/ε
  have hm := (abs_nonneg _).trans (hbounded 0)
  have hD : 0 < D := by unfold D; positivity
  have hlong {x y : ℝ} (heq : y - x = D)
      (h : ∀ z ∈ Ioo x y, K z * W z ≤ 0) : False := by
    have hxy := sub_pos.mp (heq.symm ▸ hD : 0 < y - x)
    obtain ⟨z,hz,hv'⟩ := exists_hasDerivAt_eq_slope W v hxy hc.continuousOn (fun z _ => hv z)
    have h₁ : v z ≤ -ε := by linarith only [hu z,h _ hz]
    rw [hv',div_le_iff₀ (sub_pos.mpr hxy),heq,neg_mul,
      show ε * D = 2*M+1 by unfold D; field_simp] at h₁
    linarith only [h₁,(abs_le.mp (hbounded x)).2,(abs_le.mp (hbounded y)).1]
  obtain ⟨l,hl⟩ := eventually_atBot.mp hleft
  obtain ⟨r,hr⟩ := eventually_atTop.mp hright
  obtain ⟨x,hx⟩ : ∃ x, W x < 0 := by
    by_contra! h
    apply hlong (x := l-D) (y := l) (by ring)
    exact fun z hz => mul_nonpos_of_nonpos_of_nonneg (hl z hz.2.le) (h z)
  apply hlong (x := max x r) (y := max x r + D) (by ring)
  intro z hz
  have hxz := (le_max_left _ _).trans hz.1.le
  refine mul_nonpos_of_nonneg_of_nonpos (hr z ((le_max_right _ _).trans hz.1.le))
    (barrier_down hc hx.le ?_ hxz)
  intro t _ ht
  exact ⟨_,by simpa [ht] using (hu t).trans_lt (by rw [ht,mul_zero]; linarith : K t * W t - ε < 0),hv t⟩

end Shooting


namespace RapidPair

variable {a b c : ℝ} {h : Scalar} {p q : ℝ × Scalar}

def coef (a : ℝ) (h : Scalar) (p q : ℝ × Scalar) (y : ℝ) : ℝ :=
  skew y - perturbed a p.1 h 0 (logistic y) / (p.2 y*q.2 y)

lemma coef_limit (H : Perturbation a b h) (hp : RapidPair a b h p) (hq : RapidPair a c h q)
    (hc : 0 < c) : Tendsto (coef a h p q) atTop (𝓝 (1-a/(b*c))) := by
  have hg := ((hp.frozen H).cont 0 (left_mem_Icc.mpr zero_le_one)).tendsto.comp logistic_top_within
  have he : perturbed a p.1 h 0 0 = a := H.growth _ _
  rw [he] at hg
  exact skew_top.sub (hg.div ((hp.limit H.1).mul (hq.limit hc)) (mul_pos H.1 hc).ne')

lemma weighted_diff (H : Perturbation a b h) (hp : RapidPair a b h p) (hq : RapidPair a c h q)
    (hc : 0 < c) (y : ℝ) :
    HasDerivAt (fun z => (q.2 z-p.2 z-(c-b))/logistic z)
      ((coef a h p q y + 1 - logistic y)*((q.2 y-p.2 y-(c-b))/logistic y) +
      (c-b)*((coef a h p q y-1+a/(b*c))/logistic y) +
      2*(q.1^2-p.1^2)/q.2 y) y := by
  have hb := H.1
  have h₁ := hp.slope_pos y
  have h₂ := hq.slope_pos y
  have hu := logistic_pos y
  convert! ((((hq.2.1.2 y).sub (hp.2.1.2 y)).sub_const (c-b)).div (logistic_deriv y) hu.ne') using 1
  simp only [coef,jac,perturbed,Pi.sub_apply]
  field_simp
  ring

lemma cross_ratio (H : Perturbation a b h) (hbc : b < c) : a/(b*c) < 2 := by
  have hb := H.1
  exact lt_of_le_of_lt (div_le_div_of_nonneg_left H.nonneg (sq_pos_of_pos hb)
    (by rw [sq]; gcongr)) H.2.1.2


variable (H : Perturbation a b h) (hp : RapidPair a b h p) (hq : RapidPair a c h q)
    (hbc : b < c)
include H hp hq hbc

lemma coef_bound (y : ℝ) :
    (coef a h p q y-1+a/(b*c))/logistic y ≤ -1 := by
  have hb := H.1
  have hc := hb.trans hbc
  have hpq := mul_pos (hp.slope_pos y) (hq.slope_pos y)
  have hu := logistic_pos y
  have hf : p.2 y*q.2 y ≤ b*c*(1+logistic y/10) := by
    calc
      _ ≤ (b*(1+3/100*logistic y))*(c*(1+3/100*logistic y)) :=
        mul_le_mul (hp.slope_bounds hb y).2 (hq.slope_bounds hc y).2
          (hq.slope_pos y).le (by positivity)
      _ = b*c*((1+3/100*logistic y)^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by nlinarith only [hu,logistic_lt y]) (by positivity)
  have hr := cross_ratio H hbc
  have hg : a/(b*c) - logistic y ≤ perturbed a p.1 h 0 (logistic y)/(p.2 y*q.2 y) := by
    calc
      _ ≤ a/(b*c)/(1+logistic y/10) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith only [mul_lt_mul_of_pos_right hr hu,hu,sq_nonneg (logistic y)]
      _ = a/(b*c*(1+logistic y/10)) := by rw [div_div]
      _ ≤ a/(p.2 y*q.2 y) := div_le_div_of_nonneg_left H.nonneg hpq hf
      _ ≤ _ := div_le_div_of_nonneg_right (hp.dominates H (logistic_unit _)) hpq.le
  rw [div_le_iff₀ hu,coef,skew]
  linarith only [hg]

lemma forcing_bound (he : q.1-p.1 ≤ (c-b)/20) (y : ℝ) :
    2*(q.1^2-p.1^2)/q.2 y ≤ (c-b)/2 := by
  have hc := H.1.trans hbc
  have hsum : q.1+p.1 ≤ 4*c := by
    linarith only [(hp.coeff_bounds H.1).2,(hq.coeff_bounds hc).2,hbc]
  rw [div_le_iff₀ (hq.slope_pos y),sq_sub_sq]
  have hpos := sub_pos.mpr hbc
  have hm := mul_le_mul he hsum (add_pos hq.1 hp.1).le (by positivity)
  nlinarith only [hm,mul_le_mul_of_nonneg_left (hq.slope_bounds hc y).1 hpos.le,
    mul_pos hpos hc]


/-- Finite differences give a uniform lower bound up to the boundary of
the admissible set. -/
lemma separated : (c-b)/20 < q.1-p.1 := by
  by_contra! he
  have hc := H.1.trans hbc
  let K := fun y => coef a h p q y + 1 - logistic y
  let W := fun y => (q.2 y - p.2 y - (c-b))/logistic y
  apply Shooting.incompatible (W := W) (K := K) (M := (c+b)*(3/100))
    (ε := (c-b)/2) (by linarith)
  · intro y
    rw [show W y = ((q.2 y-c)-(p.2 y-b))/logistic y by unfold W; ring,
      abs_div,abs_of_pos (logistic_pos y),div_le_iff₀ (logistic_pos y)]
    linarith only [abs_sub (q.2 y-c) (p.2 y-b),hq.deviation hc y,hp.deviation H.1 y]
  · filter_upwards [logistic_bot.eventually (lt_mem_nhds (by norm_num : (2:ℝ)/3 < 1))] with y hy
    have hg := H.nonneg.trans (hp.dominates H (logistic_unit y))
    have hl := div_nonneg hg (mul_pos (hp.slope_pos y) (hq.slope_pos y)).le
    unfold K coef skew
    linarith only [hl,hy]
  · have ht := ((coef_limit H hp hq hc).add_const 1).sub logistic_top
    exact ht.eventually (le_mem_nhds (by linarith only [cross_ratio H hbc]))
  intro y
  refine ⟨_,weighted_diff H hp hq hc y,?_⟩
  unfold K W
  linarith only [mul_le_mul_of_nonneg_left (coef_bound H hp hq hbc y) (sub_nonneg.mpr hbc.le),
    forcing_bound H hp hq hbc he y]

lemma increasing : p.1 < q.1 :=
  sub_pos.mp (lt_trans (by linarith : 0 < (c-b)/20) (separated H hp hq hbc))

end RapidPair

end FrontSelection
