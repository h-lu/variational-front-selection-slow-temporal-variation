module

public import Solutions.Support.PowerLate

/-! # The linear power ramp, flat launch objective and velocity jump -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

namespace Power

local notation "g" => powerG 1
local notation "a" => growth (powerG 1)
local notation "b" => powerExponent 1
local notation "C" => continued (growth (powerG 1)) (powerExponent 1)
local notation "X" => stepPath (powerG 1)

lemma linear_growth : a = growth nagumo := by ext; simp [growth_eq,powerGrowth]

lemma linear_test {r : ℝ} (hr : 0 ≤ r) (s : ℝ) : testG a b r s = (1-s)/2 := by
  rw [testG,square 1 hr,linear_growth,Nagumo.average_eq,powerGrowth,Real.rpow_one]
  ring

lemma flat : ∀ r ∈ Icc (0:ℝ) 1, objective a b 1 r = C 1 := by
  have R := ramp one_pos one_lt_two
  have hd (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : HasDerivAt (objective a b 1) 0 x := by
    obtain ⟨v,hv,_,_,he⟩ := R.objective_sign ⟨one_pos,one_lt_two.le⟩
      (show x ∈ Ioo 0 (min (1:ℝ) 1) by simpa)
    rwa [← he (by rw [linear_test hx.1.le]; norm_num)]
  intro r hr
  rcases hr.2.eq_or_lt with he|he
  · rw [he,objective_diag]
  obtain ⟨x,_,hx⟩ := exists_hasDerivAt_eq_slope (objective a b 1) (fun _ => 0)
    he ((R.objective_cont one_lt_two.le).mono (Icc_subset_Icc_left hr.1))
    (fun _ hx => hd _ (Ioo_subset_Ioo_left hr.1 hx))
  rw [eq_div_iff (sub_ne_zero.mpr he.ne'),zero_mul,objective_diag] at hx
  exact (sub_eq_zero.mp hx.symm).symm

lemma linear_pre : EqOn X C (Icc 0 1) := by
  have R := ramp one_pos one_lt_two
  refine R.pre_path ?_
  intro s hs r hr
  rcases hs.2.eq_or_lt with he|he
  · subst s; exact (flat _ hr).le
  have hm := R.obj_increasing (show s ∈ Ioc 0 2 from ⟨hs.1,he.le.trans one_lt_two.le⟩)
    (r := 0) le_rfl (le_min (le_refl s) hs.2)
    (fun x hx => by rw [linear_test hx.1.le]; linarith)
  simpa using hm.monotoneOn hr (right_mem_Icc.mpr hs.1.le) hr.2

lemma linear_post : EqOn X (linear a 0) (Ici 1) := by
  intro s hs
  rcases (show 1 ≤ s from hs).eq_or_lt with he|he
  · subst s
    rw [linear_pre (right_mem_Icc.mpr zero_le_one),← flat 0 (left_mem_Icc.mpr zero_le_one),
      objective_zero]
  have R := ramp one_pos he
  have h₀ := left_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  have hm := R.obj_decreasing (right_mem_Ioc.mpr (one_pos.trans he))
    (r := 0) le_rfl (le_min he.le (le_refl 1))
    (fun _ hx => by rw [linear_test hx.1.le]; linarith)
  simpa using (R.post_max linear_pre (right_mem_Icc.mpr he.le) h₀
    (fun _ hv => hm.antitoneOn h₀ hv hv.1)).1

lemma linear_corner :
    departure (Ici 0) X C = 1 ∧ HasDerivWithinAt X 2 (Iio 1) 1 ∧
      HasDerivWithinAt X (3/Real.sqrt 2) (Ioi 1) 1 := by
  have R := ramp one_pos one_lt_two
  have hl := R.continued_deriv R.transition
  rw [speed_one] at hl
  have hr := R.linear_deriv R.transition
  have he : arrival a 1 (chordRoot a 0 1) = 3/Real.sqrt 2 := by
    rw [arrival,linear_growth,Nagumo.root_eq,Nagumo.root_one,Nagumo.growth_eq,
      Nagumo.reciprocal,qN]
    ring
  rw [he] at hr
  refine ⟨?_,hl.hasDerivWithinAt.congr_of_eventuallyEq ?_
    (linear_pre (right_mem_Icc.mpr zero_le_one)),hr.hasDerivWithinAt.congr_of_eventuallyEq
    (eventually_mem_nhdsWithin.mono fun _ ht => linear_post (le_of_lt ht)) (linear_post le_rfl)⟩
  · have hp : 0 < 3/Real.sqrt 2 - 2 := by
      rw [sub_pos,lt_div_iff₀ (by positivity)]
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    have ht := (hr.sub hl).tendsto_slope.mono_left (nhdsGT_le_nhdsNE 1)
    rw [← EReal.coe_one]
    apply departure_axis zero_le_one linear_pre
    filter_upwards [ht.eventually (lt_mem_nhds hp),eventually_mem_nhdsWithin] with s hs hs'
    have hq := (slope_pos_iff (show 1 < s from hs')).mp hs
    simp only [Pi.sub_apply] at hq
    rw [← linear_post le_rfl,linear_pre (right_mem_Icc.mpr zero_le_one),sub_self] at hq
    rw [linear_post (le_of_lt hs')]
    exact (sub_pos.mp hq).ne'
  filter_upwards [Ico_mem_nhdsLT zero_lt_one] with t ht using linear_pre (Ico_subset_Icc_self ht)

end Power

end FrontSelection
