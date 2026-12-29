module

public import Solutions.Support.RationalCost
public import Solutions.Support.Exposed

/-! # Increasing the price of an exposed start on a subsequence -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {d l p b r e s S : ℝ} {v : Traces} {H K : Cost} {a c : Scalar}

def tentPrice (d l e x : ℝ) := max 0 (e-d/2*|x-l|)

lemma tentPrice_step (hd : 0 < d) (l e : ℝ) {x y : ℝ} (hxy : x < y) :
    tentPrice d l e x ≤ tentPrice d l e y + d/2*(y-x) := by
  have h₁ := mul_le_mul_of_nonneg_left (abs_sub_le y x l) (half_pos hd).le
  rw [abs_of_pos (sub_pos.mpr hxy)] at h₁
  unfold tentPrice
  exact max_le (add_nonneg (le_max_left _ _) (mul_pos (half_pos hd) (sub_pos.mpr hxy)).le)
    (by linarith only [h₁,le_max_right (0:ℝ) (e-d/2*|y-l|)])

def raisedPrice (H : Cost) (d l e : ℝ) (x : ℝ) :=
  (↑((H x).toReal+tentPrice d l e x) : EReal)

lemma raised_regular (h : RegularWith H d) (hl : 0 < l) (hf : H l < ⊤)
    (he : e ≤ d/2*l) :
    RegularWith (raisedPrice H d l e) (d/2) ∧
    (∀ x ≥ (0:ℝ), H x ≤ raisedPrice H d l e x) := by
  rcases h.2.2 with hh|⟨h₁,h₂,h₃⟩
  · exact False.elim (hf.ne (hh l hl))
  have hc (x : ℝ) (hx : 0 ≤ x) : H x = ↑(H x).toReal := by
    rcases hx.eq_or_lt with rfl|hp
    · simp [h.1.1]
    exact cost_real h.1 hx (h₁ _ hp)
  have hle (x : ℝ) (hx : 0 ≤ x) : H x ≤ raisedPrice H d l e x :=
    (hc _ hx).trans_le (EReal.coe_le_coe_iff.mpr (le_add_of_nonneg_right (le_max_left _ _)))
  refine ⟨⟨⟨?_,fun x hx => (h.1.2 x hx).trans (hle x hx.le)⟩,half_pos h.2.1,.inr
    ⟨fun _ _ => EReal.coe_lt_top _,?_,?_⟩⟩,hle⟩
  · simp [raisedPrice,h.1.1,tentPrice,abs_of_pos hl,max_eq_left (sub_nonpos.mpr he)]
  · simp only [raisedPrice,EReal.toReal_coe]
    exact h₂.add (by unfold tentPrice; fun_prop)
  intro x y hx hxy
  have hh := h₃ x y hx hxy
  rw [hc _ hx,hc _ (hx.trans hxy.le),← EReal.coe_add,EReal.coe_le_coe_iff] at hh
  rw [raisedPrice,raisedPrice,← EReal.coe_add,EReal.coe_le_coe_iff]
  linarith only [hh,tentPrice_step h.2.1 l e hxy]

lemma raise_at (h : RegularWith H d) (hl : 0 < l) (h₁ : H l < (p:EReal))
    (hb : b < l) :
    ∃ K : Cost, Regular K ∧ H l < K l ∧ (∀ x ≥ (0:ℝ), H x ≤ K x) ∧
      ∀ x > (0:ℝ), K x = H x ∨ (b < x ∧ K x ≤ ↑p) := by
  have hf := h₁.trans (EReal.coe_lt_top _)
  have hp := h₁
  rw [cost_real h.1 hl.le hf,EReal.coe_lt_coe_iff] at hp
  obtain ⟨q,hq,hq'⟩ := exists_between hp
  have hh : ∀ᶠ x in 𝓝 l, (H x).toReal < q := by
    rcases h.2.2 with hh|hh
    · exact False.elim (hf.ne (hh l hl))
    exact ((hh.2.1 l hl).continuousAt (Ioi_mem_nhds hl)).eventually (gt_mem_nhds hq)
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp ((hh.and (lt_mem_nhds hb)).and (lt_mem_nhds hl))
  have hd := half_pos h.2.1
  let e := min (d/2*l) (min (d/2*r) (p-q))
  have he : 0 < e := lt_min (mul_pos hd hl) (lt_min (mul_pos hd hr) (sub_pos.mpr hq'))
  obtain ⟨h₂,h₃⟩ := raised_regular h hl hf (show e ≤ d/2*l from min_le_left _ _)
  refine ⟨_,⟨_,h₂⟩,?_,h₃,?_⟩
  · exact (cost_real h.1 hl.le hf).trans_lt (EReal.coe_lt_coe_iff.mpr
      (lt_add_of_pos_right _ (by simpa [tentPrice] using he)))
  intro x hx
  have hx' : H x = ↑(H x).toReal := by
    rcases h.2.2 with hh|hh
    · exact False.elim (hf.ne (hh l hl))
    exact cost_real h.1 hx.le (hh.1 _ hx)
  rcases le_or_gt e (d/2*|x-l|) with ha|ha
  · left
    simpa [raisedPrice,tentPrice,max_eq_left (sub_nonpos.mpr ha)] using hx'.symm
  right
  have hr₁ : e ≤ d/2*r := min_le_of_right_le (min_le_left _ _)
  have hr₂ : e ≤ p-q := min_le_of_right_le (min_le_right _ _)
  have hr₃ := hr' (show x ∈ Metric.ball l r by
    rw [Metric.mem_ball,Real.dist_eq]
    exact (mul_lt_mul_iff_right₀ hd).mp (ha.trans_le hr₁))
  refine ⟨hr₃.1.2,EReal.coe_le_coe_iff.mpr ?_⟩
  have hp' : tentPrice d l e x ≤ p-q := max_le (sub_nonneg.mpr hq'.le)
    ((sub_le_self _ (mul_nonneg hd.le (abs_nonneg _))).trans hr₂)
  linarith only [hp',hr₃.1.1]


lemma raised_subseq (h : RegularTails v) (hl : 0 < l) (h₁ : lowerCost v l < upperCost v l) :
    ∃ K : Cost, Regular K ∧ lowerCost v l < K l ∧ (∀ x ≥ (0:ℝ), lowerCost v x ≤ K x) ∧
      ∃ T : ℕ → ℝ, Tendsto T atTop atTop ∧
        ∀ x > (0:ℝ), K x ≤ liminf (fun i => scaleCost v (T i) x) atTop := by
  obtain ⟨p,hp,hp'⟩ := EReal.lt_iff_exists_real_btwn.mp h₁
  obtain ⟨b,hb,hb'⟩ := h.2.general.price_before hl hp'
  obtain ⟨K,hK,hh,h₀,h₂⟩ := raise_at h.1.choose_spec hl hp hb.2
  rw [upperCost,ite_eq_left hb.1] at hb'
  obtain ⟨T,hT,ht⟩ := exists_seq_forall_of_frequently (frequently_lt_of_lt_limsup (h := hb'))
  refine ⟨K,hK,hh,h₀,T,hT,fun x hx => ?_⟩
  rcases h₂ x hx with he|⟨hx',he⟩
  · exact he.trans_le (lower_subseq v hT hx)
  apply he.trans
  refine le_liminf_of_le (h := ?_)
  filter_upwards [hT.eventually (eventually_gt_atTop (0:ℝ))] with i hi
  exact (ht i).le.trans (scale_mono v hi hb.1 hx'.le)

lemma raised_strict (hg : Geometry S a c) (hH : GeneralCost H) (hK : GeneralCost K)
    (hs : s ∈ Ioc 0 S) (hh : H l < K l) (hle : ∀ x ≥ (0:ℝ), H x ≤ K x)
    (hu : ∀ r z, OptimalPair a c H s r z → r = s ∧ z = l) :
    path a c K s < path a c H s := by
  have hs' := Ioc_subset_Icc_self hs
  apply (path_cost_anti hg hK hH hle hs').lt_of_ne
  intro he
  obtain ⟨r,z,hf,he'⟩ := (starts_greatest hg hK hs').1
  have h₁ := hf.reduce hle
  have h₂ := (hf.mono hg hK.1 hH.1 hs.2 hle)
  have hx := h₁.start_le hg hH hs.2
  have h₃ : startValue a c H s r z = path a c H s :=
    le_antisymm hx ((he'.symm.trans he).symm.trans_le h₂)
  obtain ⟨rfl,rfl⟩ := hu r z ⟨h₁,h₃.symm ▸ starts_greatest hg hH hs'⟩
  rw [hf.finite hK.1,h₁.finite hH.1,EReal.coe_lt_coe_iff] at hh
  have ha := hg.window.effective_strict le_rfl hs.1 hs.2
  rw [primitive_zero,sub_zero] at ha
  exact (add_lt_add_left (add_lt_add_right (ha (h₁.price hH.1) (hf.price hK.1) hh) z)
    (ordinary a c r r)).ne ((he'.symm.trans he).trans h₃.symm)

end FrontSelection
