module

public import Solutions.Support.HighCrossing

/-! # Ordered pairs of nearby times and one-sided velocity control -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {a c : Scalar} {H : Cost} {S s d u v ε δ k : ℝ}

lemma speed_transfer {m : ℝ} (hm : 0 < m) (hk : m ≤ k)
    (ha : |a v - a s| < ε*m) (hε : 0 < ε) :
    arrival a s k < arrival a v k + ε := by
  unfold arrival
  have hk' := hm.trans_le hk
  have h : (a s - a v)/k < ε := (div_lt_iff₀ hk').mpr (by
    linarith only [(abs_lt.mp ha).1,mul_le_mul_of_nonneg_left hk hε.le])
  rw [sub_div] at h
  linarith only [h]

/-- Upper bound by the velocity at the varying right endpoint. The
precision of a near optimizer can depend on the pair of times. -/
lemma right_secant (hg : Geometry S a c) (hH : RegularWith H d) (hs : s ∈ Ioo 0 S)
    (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ u ∈ Ioo 0 S, ∀ v ∈ Ioo 0 S, u < v → |u-s| < δ → |v-s| < δ →
      path a c H v - path a c H u ≤ (velocity a c H v + ε)*(v-u) := by
  let θ := ε/8
  have hθ : 0 < θ := by unfold θ; positivity
  have h8 : ε = 8*θ := by unfold θ; ring
  let m := min (floorSpeed S c/2) d
  have hm : 0 < m := min_rate_pos hg hH
  have hs' := Ioo_subset_Icc_self hs
  obtain ⟨δ₁,h₁,hcut⟩ := local_cut hg hH (Ioo_subset_Ioc_self hs) hθ
  obtain ⟨δ₂,h₂,hext⟩ := local_extend hg hH hs.1 hθ hθ
  obtain ⟨δ₃,h₃,hc⟩ := window_radius hg.2.2.1 hs' hθ
  obtain ⟨δ₄,h₄,ha⟩ := window_radius hg.2.1 hs' (mul_pos hθ hm)
  let δ := min (min δ₁ δ₂) (min δ₃ δ₄)
  let W := c s + θ
  have hW : 0 < W := add_pos (hg.2.2.2 s hs').2.2 hθ
  refine ⟨δ,lt_min (lt_min h₁ h₂) (lt_min h₃ h₄),?_⟩
  intro u hu v hv huv hu' hv'
  have hcl (x : ℝ) (hx : x ∈ Icc u v) :
      |x-s| < δ₁ ∧ |x-s| < δ₂ ∧ |x-s| < δ₃ ∧ |x-s| < δ₄ := by
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp (close_middle hu' hv' hx)
    exact ⟨(lt_min_iff.mp h₁).1,(lt_min_iff.mp h₁).2,lt_min_iff.mp h₂⟩
  have hw (x : ℝ) (hx : x ∈ Icc u v) : c x ≤ W := by
    have h := abs_lt.mp (hc x (Icc_subset_Icc hu.1.le hv.2.le hx) (hcl x hx).2.2.1)
    unfold W
    linarith only [h.2]
  have hu₀ := hcl _ (left_mem_Icc.mpr huv.le)
  have hv₀ := hcl _ (right_mem_Icc.mpr huv.le)
  let V := velocity a c H v
  let Y := path a c H
  have hv₁ := Ioo_subset_Ioc_self hv
  have hV : c s < V+θ := by
    unfold V
    linarith only [(abs_lt.mp (hc v (Ioo_subset_Icc_self hv) hv₀.2.2.1)).1,velocity_wave hg hH hv₁]
  obtain ⟨ρ,hρ,hnear⟩ := near_velocity hg hH hv₁ hθ
  obtain ⟨η,hη,hprec⟩ := crossing_precision hW.le hθ hρ
  have ht := sub_pos.mpr huv
  by_contra! hn
  let Z := Y v - min η (θ*(v-u)) - W*(v-u)
  have hW' : 0 < V+6*θ-W := by unfold W; linarith only [hV,hθ]
  have hZ : Y u + (V+6*θ-W)*(v-u) ≤ Z := by
    unfold Z Y V
    linarith only [hn,mul_pos hθ ht, congrArg (fun z => z*(v-u)) h8,
      min_le_right η (θ*(v-u))]
  have hη' := lt_min hη (mul_pos hθ ht)
  have hZ' : Z + W*(v-u) < Y v := by unfold Z; linarith only [hη']
  obtain ⟨r,hr,b,hb,l,h,k,hl,C,hk,hcross⟩ := high_crossing hg hH
    (show u ∈ Icc 0 v from ⟨hu.1.le,huv.le⟩) hv.2.le hw
    ((le_add_of_nonneg_right (mul_pos hW' ht).le).trans hZ) hZ'
  let z := Y r + l + 2*k*(b-r)
  have hzt : Z + W*(b-u) < z := hcross
  have hbu := sub_pos.mpr hb.1
  have hhigh : Y u + (V+6*θ)*(b-u) < z := by
    linarith only [hZ,hzt,mul_le_mul_of_nonneg_left
      (sub_le_sub hb.2 (le_refl u)) hW'.le]
  have hb₀ := hcl b (Ioc_subset_Icc_self hb)
  have hb₁ : b ∈ Ioc 0 S := ⟨hu.1.trans hb.1,hb.2.trans hv.2.le⟩
  have hcut' : z ≤ Y u + (arrival a s k + θ)*(b-u) :=
    hcut b hb₁ u ⟨hu.1.le,hb.1⟩ hu₀.1 hb₀.1 r hr l h k hl C hk
  have hfast : V + 5*θ < arrival a s k := by
    have h := lt_of_mul_lt_mul_right
      (lt_of_add_lt_add_left (hhigh.trans_le hcut')) hbu.le
    linarith only [h]
  have hex : z + (W+θ)*(v-b) ≤ Y v := by
    rcases hb.2.eq_or_lt with e|e
    · have hle := path_chord hg (general_of_regular hH).floor hr.1 hb₁.2 hl C
      rw [launch_add hl (path_zero _ _ _)] at hle
      rw [← e,sub_self,mul_zero,add_zero]
      exact hle
    have hgap : c s + θ ≤ arrival a s k := by linarith only [hV,hfast,hθ]
    have hle := hext b hb₁ hb₀.2.1 v ⟨e,hv.2.le⟩ hv₀.2.1 r hr.1 l h k hl C hk (.inl hgap)
    apply le_trans _ hle
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (sub_pos.mpr e).le)
    unfold W
    linarith only [hV,hfast,hθ,le_max_left (arrival a s k) (arrival a b k)]
  have hclose : Y v - η < z + W*(v-b) := by
    unfold Z at hzt
    linarith only [hzt,min_le_left η (θ*(v-u))]
  obtain ⟨hvb,hdef⟩ := hprec z (Y v) (v-b) (sub_nonneg.mpr hb.2) hex hclose
  have hm' : Y b ≤ Y v := (path_mono hg (general_of_regular hH).floor).monotoneOn
    (Ioc_subset_Icc_self hb₁) (Ioo_subset_Icc_self hv) hb.2
  have hz := Flight.of_chord hg hH hr.1 hb₁.2 hl C hk
  have hd : Flight.deficit a c H (Flight.make b l h r k) ≤ ρ :=
    (sub_le_sub hm' (le_refl z)).trans hdef
  have he : |b-v| ≤ ρ := by rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hb.2)]; exact hvb.le
  have hvk : arrival a v k < V + θ := (le_max_right _ _).trans_lt (hnear _ hz he hd)
  have hsk := speed_transfer hm hz.bounds.2.2.1 (ha _ (Ioo_subset_Icc_self hv) hv₀.2.2.2) hθ
  change arrival a s k < arrival a v k + θ at hsk
  linarith only [hsk,hvk,hfast,hθ]

lemma left_secant (hg : Geometry S a c) (hH : RegularWith H d) (hs : s ∈ Ioo 0 S)
    (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ u ∈ Ioo 0 S, ∀ v ∈ Ioo 0 S, u < v → |u-s| < δ → |v-s| < δ →
      (velocity a c H u-ε)*(v-u) ≤ path a c H v - path a c H u := by
  have h := (show 0 < ε/4 by positivity)
  obtain ⟨ρ,hρ,hext⟩ := velocity_extend hg hH hs.1 h hε
  obtain ⟨η,hη,hc⟩ := window_radius hg.2.2.1 (Ioo_subset_Icc_self hs) h
  refine ⟨min (ρ/2) η,lt_min (half_pos hρ) hη,?_⟩
  intro u hu v hv huv hu' hv'
  have huρ := (lt_min_iff.mp hu').1
  have hvρ := (lt_min_iff.mp hv').1
  rcases le_or_gt (c u + ε/4) (velocity a c H u) with hfast|hslow
  · exact hext _ hu _ ⟨huv,hv.2.le⟩ (huρ.trans (half_lt_self hρ))
      (by linarith only [(abs_lt.mp huρ).1,(abs_lt.mp hvρ).2]) hfast
  have hbound (x : ℝ) (hx : x ∈ Icc u v) : velocity a c H u-ε ≤ c x := by
    have h₁ := abs_lt.mp (hc x (Icc_subset_Icc hu.1.le hv.2.le hx)
      (lt_min_iff.mp (close_middle hu' hv' hx)).2)
    have h₂ := abs_lt.mp (hc u (Ioo_subset_Icc_self hu) (lt_min_iff.mp hu').2)
    linarith only [h₁.1,h₂.2,hslow,hε]
  have hi := intervalIntegral.integral_mono_on huv.le intervalIntegrable_const
    (window_integrable hg.2.2.1 (Ioo_subset_Icc_self hu) (Ioo_subset_Icc_self hv)) hbound
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm] at hi
  exact hi.trans (le_sub_iff_add_le'.mpr (path_wave hg (general_of_regular hH).floor
    ⟨hu.1.le,huv.le⟩ hv.2.le))

def PairControl (S : ℝ) (Y V : Scalar) (s : ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ u ∈ Ioo 0 S, ∀ v ∈ Ioo 0 S, u < v →
    |u-s| < δ → |v-s| < δ → V u - ε ≤ slope Y u v ∧ slope Y u v ≤ V v + ε

lemma velocity_pairs (hg : Geometry S a c) (hH : RegularWith H d) (hs : s ∈ Ioo 0 S) :
    PairControl S (path a c H) (velocity a c H) s := by
  intro ε hε
  obtain ⟨ρ,hρ,h₁⟩ := left_secant hg hH hs hε
  obtain ⟨η,hη,h₂⟩ := right_secant hg hH hs hε
  refine ⟨min ρ η,lt_min hρ hη,?_⟩
  intro u hu v hv huv hu' hv'
  exact ⟨(le_slope_iff huv).mpr (h₁ _ hu _ hv huv (lt_min_iff.mp hu').1 (lt_min_iff.mp hv').1),
    (slope_le_iff huv).mpr (h₂ _ hu _ hv huv (lt_min_iff.mp hu').2 (lt_min_iff.mp hv').2)⟩

end FrontSelection
