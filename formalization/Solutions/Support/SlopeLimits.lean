module

public import Solutions.Support.LeastWave

/-! # Scalar crossing and asymptotically autonomous slope equations -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {a b t d x y : ℝ} {f F A B C : Scalar}

lemma barrier_down (hc : Continuous f) (ha : f a ≤ b)
    (hd : ∀ x ≥ a, f x = b → ∃ v < (0:ℝ), HasDerivAt f v x)
    (ht : a ≤ t) : f t ≤ b := by
  by_contra! hgt
  have hne : {x | x ∈ Icc a t ∧ f x ≤ b}.Nonempty := ⟨a,left_mem_Icc.mpr ht,ha⟩
  obtain ⟨x,hx⟩ := (isCompact_Icc.of_isClosed_subset (isClosed_Icc.isClosed_le
    hc.continuousOn continuousOn_const) (fun _ h => h.1)).exists_isGreatest hne
  have hxt := hx.1.1.2.lt_of_ne (by rintro rfl; exact hgt.not_ge hx.1.2)
  have hle : ∀ᶠ y in 𝓝[>] x, f y < b := by
    rcases hx.1.2.eq_or_lt with he|he
    · obtain ⟨v,hv,h'⟩ := hd x hx.1.1.1 he
      have hs := h'.tendsto_slope.mono_left (nhdsGT_le_nhdsNE x)
      filter_upwards [self_mem_nhdsWithin,hs.eventually (gt_mem_nhds hv)] with y hy hy'
      rw [slope_def_field] at hy'
      exact (sub_neg.mp (neg_of_div_neg_left hy' (sub_pos.mpr hy).le)).trans_eq he
    exact (hc.continuousWithinAt.tendsto.eventually (gt_mem_nhds he))
  obtain ⟨y,hy,hy'⟩ := (hle.and (Ioo_mem_nhdsGT hxt : ∀ᶠ y in 𝓝[>] x, y ∈ Ioo x t)).exists
  exact hy'.1.not_ge (hx.2 ⟨⟨hx.1.1.1.trans hy'.1.le,hy'.2.le⟩,hy.le⟩)

lemma barrier_up (hc : Continuous f) (ha : b ≤ f a)
    (hd : ∀ x ≥ a, f x = b → ∃ v > (0:ℝ), HasDerivAt f v x)
    (ht : a ≤ t) : b ≤ f t := by
  apply neg_le_neg_iff.mp
  apply barrier_down hc.neg (neg_le_neg ha) _ ht
  intro y hy he
  obtain ⟨v,hv,hv'⟩ := hd y hy (neg_injective he)
  exact ⟨-v,neg_neg_of_pos hv,hv'.neg⟩

lemma crossing_zero (hc : Continuous f) (hf : Tendsto F atTop (𝓝 d))
    (hder : ∀ x, f x = b → HasDerivAt f (F x) x)
    (hl : ∃ᶠ x in atTop, f x < b) (hu : ∃ᶠ x in atTop, b < f x) :
    d = 0 := by
  rcases lt_trichotomy d 0 with h|h|h
  · obtain ⟨a,ha⟩ := (hf.eventually (gt_mem_nhds h)).exists_forall_of_atTop
    obtain ⟨x,hx,hx'⟩ := frequently_atTop.mp hl a
    obtain ⟨y,hy,hy'⟩ := frequently_atTop.mp hu x
    exact False.elim (hy'.not_ge (barrier_down hc hx'.le
      (fun z hz he => ⟨_,ha _ (hx.trans hz),hder z he⟩) hy))
  · exact h
  obtain ⟨a,ha⟩ := (hf.eventually_const_lt h).exists_forall_of_atTop
  obtain ⟨x,hx,hx'⟩ := frequently_atTop.mp hu a
  obtain ⟨y,hy,hy'⟩ := frequently_atTop.mp hl x
  exact False.elim (hy'.not_ge (barrier_up hc hx'.le
    (fun z hz he => ⟨_,ha _ (hx.trans hz),hder z he⟩) hy))

lemma limit_deriv_zero (hd : ∀ t, HasDerivAt f (F t) t)
    (hf : Tendsto f atTop (𝓝 a)) (hF : Tendsto F atTop (𝓝 b)) : b = 0 := by
  have hc := continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)
  choose u hu he using fun x => exists_hasDerivAt_eq_slope f F (show x < x+1 by linarith)
    hc.continuousOn (fun x _ => hd x)
  have ht : Tendsto u atTop atTop := tendsto_atTop_mono (fun x => (hu x).1.le) tendsto_id
  have hz := (hf.comp (tendsto_atTop_add_const_right _ (1:ℝ) tendsto_id)).sub hf
  rw [sub_self] at hz
  apply tendsto_nhds_unique (hF.comp ht)
  exact hz.congr' (Eventually.of_forall fun x => by simp [Function.comp,he])

lemma quadratic_no_interval {p q r : ℝ} (hp : p ≠ 0) (hab : a < b)
    (h : ∀ x ∈ Ioo a b, p*x^2 + q*x + r = 0) : False := by
  obtain ⟨y,hy,hy'⟩ := exists_between hab
  obtain ⟨x,hx,hx'⟩ := exists_between hy
  obtain ⟨z,hz,hz'⟩ := exists_between hy'
  have hxy : p*(x+y)+q = 0 := by
    apply (mul_eq_zero.mp (show (x-y)*(p*(x+y)+q) = 0 by
      linarith only [h x ⟨hx,hx'.trans hy'⟩,h y ⟨hy,hy'⟩])).resolve_left (sub_ne_zero.mpr hx'.ne)
  have hyz : p*(y+z)+q = 0 := by
    apply (mul_eq_zero.mp (show (y-z)*(p*(y+z)+q) = 0 by
      linarith only [h y ⟨hy,hy'⟩,h z ⟨hy.trans hz,hz'⟩])).resolve_left (sub_ne_zero.mpr hz.ne)
  exact (mul_ne_zero hp (sub_ne_zero.mpr (hx'.trans hz).ne))
    (by linarith only [hxy,hyz])

lemma asymptotic_ode_limit {p q r : ℝ} (hp : p ≠ 0)
    (hA : Tendsto A atTop (𝓝 p)) (hB : Tendsto B atTop (𝓝 q)) (hC : Tendsto C atTop (𝓝 r))
    (hb : ∃ M, ∀ y, f y ∈ Ioc 0 M)
    (hd : ∀ y, HasDerivAt f (A y*f y + C y/f y + B y) y) :
    ∃ l ≥ (0:ℝ), Tendsto f atTop (𝓝 l) ∧ p*l^2 + q*l + r = 0 := by
  obtain ⟨M,hM⟩ := hb
  have ha : IsBoundedUnder (· ≤ ·) atTop f := isBoundedUnder_of_eventually_le
    (Eventually.of_forall fun t => (hM t).2)
  have h0 : IsBoundedUnder (· ≥ ·) atTop f := isBoundedUnder_of_eventually_ge
    (Eventually.of_forall fun t => (hM t).1.le)
  have hn := le_liminf_of_le ha.isCoboundedUnder_ge
    (Eventually.of_forall fun x => (hM x).1.le)
  have he := (liminf_le_limsup ha h0).eq_of_not_lt (fun hlt => by
    refine quadratic_no_interval (q := q) (r := r) hp hlt (fun x hx => ?_)
    have hx' := hn.trans_lt hx.1
    have hz := crossing_zero (continuous_iff_continuousAt.mpr fun y => (hd y).continuousAt)
      (((hA.mul_const x).add (hC.div_const x)).add hB)
      (fun y hy => by
        have h := hd y
        rw [hy] at h
        exact h) (frequently_lt_of_liminf_lt ha.isCoboundedUnder_ge hx.1)
          (frequently_lt_of_lt_limsup h0.isCoboundedUnder_le hx.2)
    field_simp at hz
    linarith only [hz])
  have ht := tendsto_of_liminf_eq_limsup rfl he.symm ha h0
  refine ⟨_,hn,ht,?_⟩
  have hder (y : ℝ) : HasDerivAt (fun t => (f t)^2)
      (2*(A y*(f y)^2 + B y*f y + C y)) y := by
    convert! (hd y).pow 2 using 1
    have h := (hM y).1
    norm_num
    field_simp
    ring
  have hr := limit_deriv_zero hder (ht.pow 2)
    ((((hA.mul (ht.pow 2)).add (hB.mul ht)).add hC).const_mul 2)
  exact (mul_eq_zero.mp hr).resolve_left two_ne_zero

variable {g : Medium} {s c : ℝ} {P : Scalar}

lemma SlopeODE.ends (h : SlopeODE g s c P) (hg : Frozen g s) :
    (∃ l ≥ (0:ℝ), Tendsto P atBot (𝓝 l) ∧ l^2 + c*l - g s 1 = 0) ∧
    (∃ r ≥ (0:ℝ), Tendsto P atTop (𝓝 r) ∧ r^2 - c*r + growth g s = 0) := by
  have hu : Tendsto (fun y => logistic (-y)) atTop (𝓝[unitI] 1) :=
    tendsto_nhdsWithin_iff.mpr ⟨logistic_bot.comp tendsto_neg_atTop_atBot,
      Eventually.of_forall fun _ => logistic_unit _⟩
  have hv : Tendsto logistic atTop (𝓝[unitI] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨logistic_top,Eventually.of_forall logistic_unit⟩
  constructor
  · have ha : Tendsto (fun y => -skew (-y)) atTop (𝓝 1) := by
      simpa [skew,show (2:ℝ) - 1 = 1 by norm_num] using! (((hu.mono_right nhdsWithin_le_nhds).const_mul 2).const_sub 1).neg
    have hc := ((hg.cont 1 (right_mem_Icc.mpr zero_le_one)).tendsto.comp hu).neg
    have hd (y : ℝ) : HasDerivAt (fun x => P (-x))
        (-skew (-y)*P (-y) + -(g s (logistic (-y)))/P (-y) + c) y := by
      convert! (h.2 (-y)).comp y (hasDerivAt_id' y).neg using 1
      ring
    obtain ⟨l,hl,ht,he⟩ := asymptotic_ode_limit one_ne_zero ha (tendsto_const_nhds (x := c)) hc
      ⟨h.1.choose,fun _ => h.1.choose_spec _⟩ hd
    exact ⟨l,hl,by simpa [Function.comp_def] using ht.comp tendsto_neg_atBot_atTop,
      by simpa [sub_eq_add_neg] using he⟩
  have ha : Tendsto skew atTop (𝓝 1) := by
    simpa using! (logistic_top.const_mul 2).const_sub 1
  have hc := (hg.cont 0 (left_mem_Icc.mpr zero_le_one)).tendsto.comp hv
  obtain ⟨r,hr,ht,he⟩ := asymptotic_ode_limit one_ne_zero ha (tendsto_const_nhds (x := -c)) hc h.1
    (by intro y; simpa [sub_eq_add_neg] using! h.2 y)
  exact ⟨r,hr,ht,by simpa [sub_eq_add_neg,growth] using he⟩

end FrontSelection
