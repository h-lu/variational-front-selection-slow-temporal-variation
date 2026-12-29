module

public import Solutions.Support.Admissible
public import Solutions.Support.FinitePath

/-! # Least speeds on a prescribed branch -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {S s x y : ℝ} {a b : Scalar} {g : Medium}

lemma speed_gap (hx : 0 ≤ x) (hy : 0 < y) :
    y + x/y - 2*Real.sqrt x = (Real.sqrt x-y)^2/y := by
  field_simp
  nlinarith [Real.sq_sqrt hx]

lemma speed_above (hx : 0 ≤ x) (hy : 0 < y) : 2*Real.sqrt x ≤ y+x/y := by
  have h := div_nonneg (sq_nonneg (Real.sqrt x-y)) hy.le
  linarith [speed_gap hx hy]

lemma speed_strict (hx : 0 ≤ x) (hy : 0 < y) (hne : x ≠ y^2) : 2*Real.sqrt x < y+x/y := by
  have he : Real.sqrt x ≠ y := by
    intro e
    exact hne ((Real.sq_sqrt hx).symm.trans (congrArg (· ^ 2) e))
  have h := div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr he)) hy
  linarith [speed_gap hx hy]

lemma Branch.pos (hb : Branch S g b) (s : ℝ) (hs : s ∈ Icc 0 S) : 0 < b s :=
  (hb.2 s hs).1

lemma Branch.least_eq (hb : Branch S g b) (s : ℝ) (hs : s ∈ Icc 0 S) :
    leastSpeed g s = if growth g s ≤ b s ^ 2 then branchSpeed (growth g) b s
      else 2*Real.sqrt (growth g s) := (hb.2 s hs).2.2

lemma Branch.speed_continuous (hb : Branch S g b) (hg : Admissible S g) :
    ContinuousOn (branchSpeed (growth g) b) (Icc 0 S) :=
  hb.1.add (hg.growth_continuous.div hb.1 (fun x hx => (hb.pos x hx).ne'))

lemma Branch.continued_continuous (hb : Branch S g b) (hg : Admissible S g) :
    ContinuousOn (continued (growth g) b) (Icc 0 S) :=
  primitive_continuous (hb.speed_continuous hg)

lemma Branch.speed_le (hb : Branch S g b) (hg : Admissible S g) (s : ℝ) (hs : s ∈ Icc 0 S) :
    leastSpeed g s ≤ branchSpeed (growth g) b s := by
  rw [hb.least_eq s hs]
  split
  · exact le_rfl
  exact speed_above (hg.growth_nonneg s hs) (hb.pos s hs)

lemma Branch.least_formula (hb : Branch S g b) (hg : Admissible S g) (s : ℝ) (hs : s ∈ Icc 0 S) :
    leastSpeed g s = 2 * Real.sqrt (growth g s) +
      max (b s - Real.sqrt (growth g s)) 0 ^ 2 / b s := by
  have ha := hg.growth_nonneg s hs
  have hp := hb.pos s hs
  rw [hb.least_eq s hs]
  split
  next h =>
    have hle : Real.sqrt (growth g s) ≤ b s := (Real.sqrt_le_iff).mpr ⟨hp.le,h⟩
    rw [max_eq_left (sub_nonneg.mpr hle),sub_sq_comm,← speed_gap ha hp,branchSpeed]
    ring
  next h =>
    rw [max_eq_right (sub_nonpos.mpr (Real.le_sqrt_of_sq_le (not_le.mp h).le))]
    simp

lemma Branch.geometry (hb : Branch S g b) (hg : Admissible S g) :
    Geometry S (growth g) (leastSpeed g) := by
  have ha := hg.growth_continuous
  refine ⟨hg.1,ha,?_,?_⟩
  · have h : ContinuousOn (fun s => 2 * Real.sqrt (growth g s) +
        max (b s - Real.sqrt (growth g s)) 0 ^ 2 / b s) (Icc 0 S) :=
      (continuousOn_const.mul ha.sqrt).add
        ((((hb.1.sub ha.sqrt).sup continuousOn_const).pow 2).div hb.1
          (fun s hs => (hb.pos s hs).ne'))
    exact h.congr (fun s hs => hb.least_formula hg s hs)
  intro s hs
  have h0 := hg.growth_nonneg s hs
  have hp := hb.pos s hs
  refine ⟨h0, ?_⟩
  rw [hb.least_eq s hs]
  split
  · exact ⟨speed_above h0 hp, add_pos_of_pos_of_nonneg hp (div_nonneg h0 hp.le)⟩
  next h =>
    exact ⟨le_rfl, mul_pos (by norm_num) (Real.sqrt_pos.mpr
      ((sq_nonneg _).trans_lt (not_le.mp h)))⟩

lemma Branch.wave_le (hb : Branch S g b) (hg : Admissible S g)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ S) :
    (∫ t in x..y, leastSpeed g t) ≤ continued (growth g) b y - continued (growth g) b x := by
  have hx' : x ∈ Icc 0 S := ⟨hx,hxy.trans hy⟩
  have hy' : y ∈ Icc 0 S := ⟨hx.trans hxy,hy⟩
  rw [continued,primitive_sub (hb.speed_continuous hg) hx' hy']
  exact intervalIntegral.integral_mono_on hxy
    (window_integrable (hb.geometry hg).2.2.1 hx' hy')
    (window_integrable (hb.speed_continuous hg) hx' hy')
    (fun _ h => hb.speed_le hg _ (Icc_subset_Icc hx hy h))

lemma continued_constant (ha : ContinuousOn a (Icc 0 S)) (b : ℝ) (hs : s ∈ Icc 0 S) :
    continued a (fun _ => b) s = b*s + primitive a s / b := by
  have hi := window_integrable ha (left_mem_Icc.mpr (hs.1.trans hs.2)) hs
  unfold continued primitive branchSpeed
  rw [intervalIntegral.integral_add intervalIntegrable_const (hi.div_const b),
    intervalIntegral.integral_div, intervalIntegral.integral_const, smul_eq_mul,sub_zero,mul_comm s]

end FrontSelection
