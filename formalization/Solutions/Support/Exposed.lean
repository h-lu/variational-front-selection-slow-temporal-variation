module

public import Solutions.Support.ContactSplit
public import Solutions.Support.WaveRoots

/-! # A strict record exposes a unique paid starting point -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {a c : Scalar} {S r s b l h k : ℝ} {H K : Cost}

lemma Active.small_root (ac : Active a c H s r l h k)
    (hg : Geometry S a c) (hH : Regular H) (hs : s ∈ Ioo 0 S)
    (hd : DifferentiableAt ℝ (path a c H) s) :
    k = nuMinus a s (deriv (path a c H) s) := by
  obtain ⟨d,h'⟩ := hH
  rw [← ac.derivative hg h' hs hd]
  exact (nuMinus_of_sum (ac.positive hg h' hs.2.le)
    (ac.endpoint hg (general_of_regular h').floor hs.2.le)).symm

lemma OptimalPair.value (ho : OptimalPair a c H s r l) (hg : Geometry S a c)
    (hH : GeneralCost H) (hs : s ∈ Icc 0 S) :
    path a c H s = startValue a c H s r l :=
  (starts_greatest hg hH hs).unique ho.2

namespace StrictRecord

variable (R : StrictRecord (path a c H) (path a c K) s) (hg : Geometry S a c)
    (hH : Regular H) (hK : Regular K) (hs : s ∈ Ioo 0 S)
include R hg hH hK hs

lemma optimal_time (ho : OptimalPair a c H s r l) : r = s := by
  have hr := ho.1.1
  refine hr.2.eq_of_not_lt ?_
  intro hlt
  have h₁ := R _ ⟨hr.1,hlt⟩
  have h₂ := path_concat hg hK.floor hr hs.2.le
  have he := ho.value hg hH.general (Ioo_subset_Icc_self hs)
  have hf : Feasible a H r r l := ⟨right_mem_Icc.mpr hr.1,ho.1.2⟩
  have hle := hf.start_le hg hH.general (hr.2.trans hs.2.le)
  rw [startValue,ordinary_diag,add_zero] at hle
  rw [startValue] at he
  linarith only [h₁,h₂,he,hle]

lemma price_gap (ho : OptimalPair a c H s s l) (hle : ∀ x ≥ (0:ℝ), H x ≤ K x) :
    H l < K l := by
  apply (hle _ ho.1.2.1).lt_of_ne
  intro e
  have h₁ := R 0 (left_mem_Ico.mpr hs.1)
  rw [path_zero,path_zero] at h₁
  have hf : Feasible a K s s l := ⟨ho.1.1,ho.1.2.1,e.ge.trans ho.1.2.2⟩
  have he := ho.value hg hH.general (Ioo_subset_Icc_self hs)
  rw [startValue,e] at he
  have h₂ := hf.start_le hg hK.general hs.2.le
  rw [startValue] at h₂
  linarith only [h₁,h₂,he]

lemma full_chord (ho : OptimalPair a c H s s l) (hl : 0 < l) :
    ∃ k, Active a c H s 0 l (H l).toReal k := by
  have hcost := hH.general.1
  have hlaunch := ho.1.launch hcost
  have hh : (H l).toReal ∈ Icc 0 (primitive a s - primitive a 0) := by
    simpa using ho.1.price hcost
  have hp := hh.1.lt_of_ne (fun e => hl.ne' ((launch_floor hlaunch hH.floor).2.2 e.symm))
  have he := ho.value hg hH.general (Ioo_subset_Icc_self hs)
  rw [startValue,ordinary_diag,add_zero] at he
  obtain ⟨i,hi⟩ := hg.window.first_gap le_rfl hs.1 hs.2.le hp
  have hi' : i.right = s := by
    apply i.hi.eq_of_not_lt
    intro hlt
    have hb : i.right ∈ Ioo 0 s := ⟨i.lo.trans_lt i.lt,hlt⟩
    have ht := contact_split hg hH.floor hK.floor hs.2.le hb hlaunch hh i.last
    linarith only [R _ (Ioo_subset_Ico_self hb),ht,he]
  have C := i.chord hg.window le_rfl hs.2.le hh
  rw [Gap.price,ite_eq_left hi,hi,hi'] at C
  refine ⟨_,le_rfl,hlaunch,C,?_⟩
  rw [launch_add hlaunch (path_zero _ _ _),path_zero,zero_add,he,
    C.effective_eq hg.window le_rfl hs.2.le hp.le]

lemma unique (hd : DifferentiableAt ℝ (path a c H) s)
    (hle : ∀ x ≥ (0:ℝ), H x ≤ K x) :
    ∃ l > (0:ℝ), H l < K l ∧ OptimalPair a c H s s l ∧
      ∀ r z, OptimalPair a c H s r z → r = s ∧ z = l := by
  have h₁ (z : ℝ) (ho : OptimalPair a c H s s z) :
      0 < z ∧ path a c H s = z + 2*nuMinus a s (deriv (path a c H) s)*(s-0) := by
    have hl : 0 < z := ho.1.2.1.lt_of_ne (fun e => by
      have hlt := R.price_gap hg hH hK hs ho hle
      rw [← e,hH.general.1.1,hK.general.1.1] at hlt
      exact lt_irrefl _ hlt)
    obtain ⟨k,ac⟩ := R.full_chord hg hH hK hs ho hl
    refine ⟨hl,?_⟩
    rw [← ac.small_root hg hH hs hd]
    have he := ac.2.2.2
    rw [launchPoint,ite_eq_right hl.ne'] at he
    exact he
  have hmax := starts_greatest hg hH.general (Ioo_subset_Icc_self hs)
  obtain ⟨r,l,hf,he⟩ := hmax.1
  have ho : OptimalPair a c H s r l := ⟨hf,he ▸ hmax⟩
  have hr := R.optimal_time hg hH hK hs ho
  subst r
  refine ⟨l,(h₁ _ ho).1,R.price_gap hg hH hK hs ho hle,ho,?_⟩
  intro u z ho'
  have hu := R.optimal_time hg hH hK hs ho'
  subst u
  exact ⟨rfl,add_right_cancel ((h₁ z ho').2.symm.trans (h₁ _ ho).2)⟩

end StrictRecord

end FrontSelection
