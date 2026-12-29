module

public import Solutions.Support.PowerSign
public import Solutions.Support.InteriorLaunch
public import Solutions.Support.NagumoStep

/-! # The superlinear power ramp and the terminal launch from the origin -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

namespace Power

variable {α s : ℝ}

lemma exp_increasing (hα : 0 < α) (S : ℝ) :
    StrictMonoOn (powerExponent α) (Icc 0 S) := by
  intro x hx y hy h
  have hp := nonneg α hx.1
  exact Real.sqrt_lt_sqrt (by positivity)
    (by linarith only [increasing hα hx.1 hy.1 h])

lemma exp_one (α : ℝ) : powerExponent α 1 = 1 := by
  norm_num [powerExponent,powerGrowth]

lemma speed_one (α : ℝ) : branchSpeed (growth (powerG α)) (powerExponent α) 1 = 2 := by
  norm_num [branchSpeed,exp_one,growth_eq,powerGrowth]

def stop (α : ℝ) := ((1+α)/2)^(1/α)

lemma stop_gt (h : 1 < α) : 1 < stop α :=
  Real.one_lt_rpow (by linarith) (one_div_pos.mpr (one_pos.trans h))

lemma stop_eq (h : 1 < α) : testG (growth (powerG α)) (powerExponent α) 0 (stop α) = 0 := by
  have hp := one_pos.trans h
  rw [testG,growth_eq,square α le_rfl,average_zero hp (one_pos.trans (stop_gt h))]
  unfold powerGrowth stop
  rw [one_div α,Real.rpow_inv_rpow (by positivity) hp.ne',Real.zero_rpow hp.ne']
  field_simp
  ring

lemma late_origin (h : 1 < α) (hs : stop α ≤ s) :
    StepLaunch (powerG α) 0 s ∧ stepPath (powerG α) s = linear (powerGrowth α) 0 s := by
  have hs' := (stop_gt h).trans_le hs
  have R := ramp (one_pos.trans h) hs'
  have ha := stop_eq h
  have hz : testG (growth (powerG α)) (powerExponent α) 0 s ≤ 0 := by
    rcases hs.eq_or_lt with he|he
    · exact he ▸ ha.le
    have h₁ := average_mono_right R.adm.growth_continuous R.growing.monotoneOn le_rfl
      (one_pos.trans (stop_gt h)).le he le_rfl
    unfold testG at ha ⊢
    linarith only [ha,h₁]
  obtain ⟨hc,he,_⟩ := R.from_zero (negative h s) (right_mem_Ioc.mpr hs') hz
  exact ⟨hc,by rwa [growth_eq] at he⟩

lemma late (h : 1 < α) :
    let a := powerGrowth α
    let b := powerExponent α
    let C := continued a b
    let X := stepPath (powerG α)
    let e := stop α
    1 < e ∧ EqOn X C (Icc 0 1) ∧ departure (Ici 0) X C = 1 ∧
      HasDerivAt X 2 1 ∧ ContinuousAt (deriv X) 1 ∧
      (∀ s ≥ e, StepLaunch (powerG α) 0 s ∧ X s = linear a 0 s) ∧
      ∃ r : Scalar, StrictAntiOn r (Ioo 1 e) ∧ Tendsto r (𝓝[>] 1) (𝓝 1) ∧
        Tendsto r (𝓝[<] e) (𝓝 0) ∧
        ∀ s ∈ Ioo 1 e, UniqueRoot (Ioo 0 1) (fun v => testG a b v s) (r s) ∧
          StepLaunch (powerG α) (r s) s ∧ chordRoot a (r s) s = b (r s) ∧
          b (r s) < b s ∧ b s < Real.sqrt (a s) ∧
          C s < X s ∧ linear a 0 s < X s ∧
          DifferentiableAt ℝ X s ∧ branchSpeed a b s < deriv X s := by
  have hp := one_pos.trans h
  have he := stop_gt h
  let S := stop α+1
  have hS : 1 < S := he.trans (lt_add_one _)
  have R := ramp hp hS
  have hn := negative h S
  have hi := R.interior_interval hn (exp_increasing hp _) ⟨he,lt_add_one _⟩ (stop_eq h)
  have hd := R.pre_deriv hn (right_mem_Ioc.mpr zero_lt_one)
  rw [speed_one] at hd
  have hl := R.pre hn
  rw [growth_eq] at hl hi
  refine ⟨he,hl,?_,hd,R.speed_cont hn R.transition,fun _ => late_origin h,hi⟩
  obtain ⟨ρ,_,_,_,hr⟩ := hi
  rw [← EReal.coe_one]
  apply departure_axis zero_le_one hl
  filter_upwards [Ioo_mem_nhdsGT he] with t ht
  exact (hr _ ht).2.2.2.2.2.1.ne'

end Power

end FrontSelection
