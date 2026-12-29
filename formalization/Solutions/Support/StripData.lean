module

public import Solutions.Support.HeatRegularity
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Sources on time strips and integrable singularities -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

/-- The lower endpoint is open, allowing arbitrary initial values. -/
def JointOn (a b : ℝ) (u : Field) :=
  ContinuousOn (Function.uncurry u) (Ioc a b ×ˢ univ)

structure StripData (a b M : ℝ) (u : Field) : Prop where
  cont : JointOn a b u
  bound : ∀ t ∈ Ioc a b, ∀ x, |u t x| ≤ M

variable {a b d t M N x : ℝ} {u w : Field}

namespace JointOn

lemma tendsto {α : Type*} {l : Filter α} {f g : α → ℝ}
    (hu : JointOn a b u) (ht : t ∈ Ioc a b) (hf : Tendsto f l (𝓝 t))
    (hg : Tendsto g l (𝓝 x)) (hm : ∀ᶠ i in l, f i ∈ Ioc a b) :
    Tendsto (fun i => u (f i) (g i)) l (𝓝 (u t x)) :=
  (hu _ ⟨ht,mem_univ _⟩).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨hf.prodMk_nhds hg,hm.mono fun _ h => ⟨h,mem_univ _⟩⟩)

lemma slice (hu : JointOn a b u) (ht : t ∈ Ioc a b) : Continuous (u t) :=
  continuous_iff_continuousAt.mpr fun _ =>
    hu.tendsto ht tendsto_const_nhds tendsto_id (Eventually.of_forall fun _ => ht)

lemma time (hu : JointOn a b u) (x : ℝ) : ContinuousOn (fun s => u s x) (Ioc a b) :=
  fun _ ht => hu.tendsto ht continuousWithinAt_id tendsto_const_nhds eventually_mem_nhdsWithin

lemma mono (hu : JointOn a b u) (hd : a ≤ d) : JointOn d b u :=
  ContinuousOn.mono hu (prod_mono (Ioc_subset_Ioc_left hd) Subset.rfl)

end JointOn

namespace StripData

lemma data (hu : StripData a b M u) (ht : t ∈ Ioc a b) : BoundedData M (u t) :=
  ⟨(hu.cont.slice ht).aemeasurable,hu.bound t ht⟩

lemma nonneg (hu : StripData a b M u) (hab : a < b) : 0 ≤ M :=
  (hu.data (right_mem_Ioc.mpr hab)).nonneg

lemma mono (hu : StripData a b M u) (hd : a ≤ d) : StripData d b M u :=
  ⟨hu.cont.mono hd,fun _ ht => hu.bound _ (Ioc_subset_Ioc_left hd ht)⟩

lemma add (hu : StripData a b M u) (hw : StripData a b N w) :
    StripData a b (M+N) (fun t x => u t x + w t x) :=
  ⟨ContinuousOn.add hu.cont hw.cont,fun _ ht => ((hu.data ht).add (hw.data ht)).bound⟩

lemma mul (hu : StripData a b M u) (hw : StripData a b N w) :
    StripData a b (M*N) (fun t x => u t x * w t x) := by
  refine ⟨ContinuousOn.mul hu.cont hw.cont,fun t ht x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hu.bound _ ht x) (hw.bound _ ht x) (abs_nonneg _) (hu.data ht).nonneg

lemma smul (hu : StripData a b M u) (c : ℝ) :
    StripData a b (|c| * M) (fun t x => c * u t x) :=
  ⟨continuousOn_const.mul hu.cont,fun _ ht => ((hu.data ht).smul c).bound⟩

end StripData

lemma open_integral {f : Scalar} (h : a ≤ b) :
    (∫ x in Ioo a b, f x) = ∫ x in a..b, f x := by
  rw [intervalIntegral.integral_of_le h,integral_Ioc_eq_integral_Ioo]

lemma gradNorm_int (b : ℝ) (hb : 0 ≤ b) : IntervalIntegrable gradNorm volume 0 b := by
  have hi := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := b)
    (show (-1:ℝ) < -(1/2:ℝ) by norm_num)).const_mul (4:ℝ)
  apply hi.congr
  intro t ht
  rw [uIoc_of_le hb] at ht
  dsimp only
  rw [gradNorm,Real.rpow_neg ht.1.le,Real.sqrt_eq_rpow,div_eq_mul_inv (4:ℝ)]

lemma interval_lag_int {c : Scalar} (hc : ∀ b, 0 ≤ b → IntervalIntegrable c volume 0 b)
    (ht : a ≤ t) : IntegrableOn (fun s => c (t-s)) (Ioo a t) := by
  rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le ht]
  simpa using ((hc (t-a) (sub_nonneg.mpr ht)).symm.comp_sub_left t)

lemma open_lag {f : Scalar} (ht : a ≤ t) :
    (∫ s in Ioo a t, f s) = ∫ r in Ioo 0 (t-a), f (t-r) := by
  rw [open_integral ht,open_integral (sub_nonneg.mpr ht),
    intervalIntegral.integral_comp_sub_left,sub_sub_cancel,sub_zero]

lemma open_time {s : ℝ} (ht : t ∈ Ioc a b) (hs : s ∈ Ioo a t) : s ∈ Ioc a b :=
  ⟨hs.1,hs.2.le.trans ht.2⟩

end FrontSelection
