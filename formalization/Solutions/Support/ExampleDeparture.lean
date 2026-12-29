module

public import Solutions.Support.ExampleLaunch

/-! # Immediate and delayed departure, with opposite signs of the speed difference -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

namespace Three

variable {B : Scalar} {s : ℝ}

lemma immediate (hB : ExampleCoefficient (1/4) B) :
    ContinuousDeparture (stepPath (exampleG B)) (continued exampleGrowth (exampleExponent (1/4)))
      (branchSpeed exampleGrowth (exampleExponent (1/4))) (2/5) ∧
    ∀ s ∈ Ioo (2/5 : ℝ) (3/5), DifferentiableAt ℝ (stepPath (exampleG B)) s ∧
      branchSpeed exampleGrowth (exampleExponent (1/4)) s < deriv (stepPath (exampleG B)) s := by
  rw [← growth_eq B]
  have R := ramp second hB
  have hn := negative B second (by norm_num)
  have hm : StrictMonoOn (exampleExponent (1/4)) unitI := by
    intro r hr s hs hrs
    exact Real.sqrt_lt_sqrt (bounds second hr).1.le (by linarith)
  have hz {t : ℝ} (ht : t < 3/5) :
      0 < testG (growth (exampleG B)) (exampleExponent (1/4)) 0 t := by
    rw [launch_eq B second (left_mem_Icc.mpr zero_le_one)]
    linarith
  refine ⟨⟨departure_eq (by norm_num) (by norm_num) (R.pre hn) ?_,R.pre hn,
    R.pre_deriv hn (by norm_num),R.speed_cont hn (by norm_num)⟩,?_⟩
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (2:ℝ)/5 < 3/5)] with t ht
    exact (R.separates hn hm ⟨ht.1,ht.2.trans (by norm_num)⟩ (hz ht.2)).ne'
  intro s hs
  obtain ⟨_,_,_,_,_,_,_,hh⟩ := R.root_motion hn hm
    ⟨hs.1,hs.2.trans (by norm_num)⟩ (hz hs.2)
  exact hh

lemma constant : exampleExponent 0 = fun _ => Real.sqrt (13/20) := by
  ext s
  simp [exampleExponent]

lemma record (hB : ExampleCoefficient 0 B) (hs : s ∈ Ioc (0:ℝ) 1) :
    stepPath (exampleG B) s = continued (growth (exampleG B)) (exampleExponent 0) s ↔
      s ≤ 4/5 := by
  have hb := branch third hB
  rw [constant] at hb ⊢
  rw [Record.step_iff (medium third hB) hb hs]
  let b := Real.sqrt (13/20)
  have hm := Record.maximum (medium third hB).growth_continuous b (Ioc_subset_Icc_self hs)
  have he (t : ℝ) : Record.difference (growth (exampleG B)) b t = t*(t-4/5)/2 := by
    rw [Record.difference,growth_eq,primitive_eq,show b^2 = 13/20 from Real.sq_sqrt (by norm_num)]
    ring
  constructor
  · intro hz
    have hh := hm.2 (mem_image_of_mem (Record.difference _ b) (right_mem_Icc.mpr hs.1.le))
    rw [he,hz] at hh
    by_contra! hgt
    linarith only [hh,mul_pos hs.1 (sub_pos.mpr hgt)]
  intro hle
  refine le_antisymm ?_ (Record.maximum_nonneg (medium third hB).growth_continuous _
    (Ioc_subset_Icc_self hs))
  obtain ⟨t,ht,hv⟩ := hm.1
  rw [← hv,he]
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos ht.1
    (sub_nonpos.mpr (ht.2.trans hle))) (by norm_num)

lemma origin_speed (hB : ExampleCoefficient 0 B) (hs : s ∈ Ico (4/5:ℝ) 1) :
    HasDerivAt (stepPath (exampleG B))
      (arrival (growth (exampleG B)) s (chordRoot (growth (exampleG B)) 0 s)) s := by
  have R := ramp third hB
  have hz : testG (growth (exampleG B)) (exampleExponent 0) 0 s ≤ 0 := by
    rw [launch_eq B third (left_mem_Icc.mpr zero_le_one)]
    linarith only [hs.1]
  have hd := (R.from_zero (negative B third (by norm_num))
    ⟨lt_of_lt_of_le (by norm_num) hs.1,hs.2.le⟩ hz).2.2
  rwa [SpeedAt,ite_eq_right hs.2.ne] at hd

lemma delayed (hB : ExampleCoefficient 0 B) :
    ContinuousDeparture (stepPath (exampleG B)) (continued exampleGrowth (exampleExponent 0))
      (branchSpeed exampleGrowth (exampleExponent 0)) (4/5) ∧
    ∀ s ∈ Ioo (4/5 : ℝ) 1, DifferentiableAt ℝ (stepPath (exampleG B)) s ∧
      deriv (stepPath (exampleG B)) s < branchSpeed exampleGrowth (exampleExponent 0) s := by
  rw [← growth_eq B]
  have R := ramp third hB
  have hn := negative B third (by norm_num)
  have he : EqOn (stepPath (exampleG B)) (continued (growth (exampleG B)) (exampleExponent 0))
      (Icc 0 (4/5)) := by
    intro s hs
    rcases hs.1.eq_or_lt with h|h
    · subst s
      exact R.pre hn (by norm_num)
    exact (record hB ⟨h,hs.2.trans (by norm_num)⟩).mpr hs.2
  refine ⟨⟨departure_eq (by norm_num) (by norm_num) he ?_,he,?_,R.speed_cont hn (by norm_num)⟩,?_⟩
  · filter_upwards [Ioc_mem_nhdsGT (by norm_num : (4:ℝ)/5 < 1)] with s hs
    exact mt (record hB ⟨lt_trans (by norm_num) hs.1,hs.2⟩).mp hs.1.not_ge
  · have hd := origin_speed hB (s := 4/5) (by norm_num)
    have hroot : chordRoot (growth (exampleG B)) 0 (4/5) = exampleExponent 0 (4/5) := by
      rw [chordRoot,growth_eq,average_eq,constant]
      norm_num
    rw [hroot] at hd
    exact hd
  intro s hs
  have hd := origin_speed hB (Ioo_subset_Ico_self hs)
  refine ⟨hd.differentiableAt,?_⟩
  rw [hd.deriv]
  have hs' : s ∈ Icc (0:ℝ) 1 := ⟨le_trans (by norm_num) hs.1.le,hs.2.le⟩
  refine smaller_root_faster (R.branch.pos _ hs') ?_ (R.roots le_rfl
    (lt_trans (by norm_num) hs.1) hs.2.le).2.2
  rw [chordRoot,growth_eq,average_eq,constant]
  exact Real.sqrt_lt_sqrt (by norm_num) (by linarith only [hs.1])

end Three

end FrontSelection
