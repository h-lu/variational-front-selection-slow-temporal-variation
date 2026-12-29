module

public import Solutions.Support.SeedSupply
public import Solutions.Support.UnitSmoothing

/-! # Exponential bounds after one physical unit of heat evolution -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {ι : Type*} {f : Filter ι} {T : ι → ℝ} {v : Traces} {u : Fields}
    {S l h a b p : ℝ} {g : Medium} {H : Cost}

lemma GeneralCost.price_before (hH : GeneralCost H) (hl : 0 < l) (hh : (h : EReal) < H l) :
    ∃ b ∈ Ioo 0 l, (h : EReal) < H b := by
  have hc := lowerSemicontinuousWithinAt_iff.mp (hH.2.2.1 l hl.le) _ hh
  have he : ∀ᶠ b in 𝓝[<] l, b ∈ Ioo 0 l := Ioo_mem_nhdsLT hl
  have ht : Tendsto id (𝓝[<] l) (𝓝[Ici 0] l) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_id.mono_left nhdsWithin_le_nhds,
      he.mono fun _ h => h.1.le⟩
  exact (he.and (ht.eventually hc)).exists

lemma exp_le_of_negLog {m : ℝ≥0∞} (hp : 0 < p) (he : (h : EReal) < negLog p m) :
    m ≤ ENNReal.ofReal (Real.exp (-p*h)) := by
  by_contra! h'
  exact he.not_ge ((negLog_antitone hp h'.le).trans_eq (negLog_exp hp h))

lemma absorb_exp (h : a < b) (C : ℝ) :
    ∀ᶠ t : ℝ in atTop, C*Real.exp (-t*b) ≤ Real.exp (-t*a) := by
  have ht := Real.tendsto_exp_atTop.comp
    (tendsto_id.atTop_mul_const (sub_pos.mpr h))
  filter_upwards [ht.eventually (eventually_ge_atTop C)] with t ht'
  refine (mul_le_mul_of_nonneg_right ht' (Real.exp_pos _).le).trans_eq ?_
  rw [Function.comp_apply,id_eq,← Real.exp_add]
  congr 1
  ring

lemma gaussian_le_exp (ha : 0 < a) (p : ℝ) :
    ∀ᶠ t : ℝ in atTop, Real.exp (-((t*a)^2)/8) ≤ Real.exp (-t*p) := by
  filter_upwards [eventually_ge_atTop (0:ℝ),eventually_ge_atTop (8*p/a^2)] with t ht ht'
  rw [div_le_iff₀ (sq_pos_of_pos ha)] at ht'
  exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left ht' ht])

lemma mass_price [f.NeBot] (hT : Tendsto T f atTop)
    (hh : ∀ l > (0:ℝ), H l ≤ liminf (fun i => scaleCost v (T i) l) f)
    (hl : 0 < l) (he : (h : EReal) < H l) :
    ∀ᶠ i in f, (unitMass (v (T i)) (T i*l)).toReal ≤ Real.exp (-T i*h) := by
  filter_upwards [hT.eventually (eventually_gt_atTop (0:ℝ)),
    eventually_lt_of_lt_liminf (he.trans_le (hh _ hl))] with i hi hi'
  rw [scaleCost,ite_eq_left hl] at hi'
  simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top (exp_le_of_negLog hi hi')

lemma smoothed_price [f.NeBot] (hg : Admissible S g) (hv : ∀ t > (0:ℝ), Trace (v t))
    (hu : Evolves S g v u) (hH : GeneralCost H) (hT : Tendsto T f atTop)
    (hh : ∀ l > (0:ℝ), H l ≤ liminf (fun i => scaleCost v (T i) l) f)
    (hl : 0 < l) (he : (h : EReal) < H l) :
    ∀ᶠ i in f, farValue (u (T i)) 1 (T i*l) ≤ Real.exp (-T i*h) := by
  obtain ⟨p,hp,hp'⟩ := EReal.lt_iff_exists_real_btwn.mp he
  obtain ⟨b,hb,hb'⟩ := hH.price_before hl hp'
  obtain ⟨L,hF⟩ := hg.extension
  let C := Real.exp L*heatCover
  have hc : 0 ≤ C := mul_nonneg (Real.exp_pos _).le (zero_le_two.trans heatCover_lower)
  filter_upwards [hT.eventually (eventually_gt_atTop (0:ℝ)),
    (hT.const_mul_atTop hg.1).eventually (eventually_ge_atTop 1),mass_price hT hh hb.1 hb',
    hT.eventually (gaussian_le_exp (sub_pos.mpr hb.2) p),
    hT.eventually (absorb_exp (EReal.coe_lt_coe_iff.mp hp) (2*C))] with i hi ht hm he' hfin
  have q := (hu _ hi).regular hg hi (hv _ hi)
  have hx := q.unit_upper hF ht (T i*l) (mul_nonneg hi.le (sub_nonneg.mpr hb.2.le))
  rw [show T i*l-T i*(l-b) = T i*b by ring] at hx
  exact hx.trans ((mul_le_mul_of_nonneg_left (add_le_add hm he') hc).trans
    ((le_of_eq (by ring : C*(Real.exp (-T i*p)+Real.exp (-T i*p)) =
      2*C*Real.exp (-T i*p))).trans hfin))

lemma cost_after_one [f.NeBot] (hg : Admissible S g) (hv : ∀ t > (0:ℝ), Trace (v t))
    (hu : Evolves S g v u) (hH : GeneralCost H) (hT : Tendsto T f atTop)
    (hh : ∀ l > (0:ℝ), H l ≤ liminf (fun i => scaleCost v (T i) l) f)
    (hl : 0 < l) : H l ≤ liminf (fun i =>
      negLog (T i) (ENNReal.ofReal (farValue (u (T i)) 1 (T i*l)))) f := by
  by_contra! h
  obtain ⟨p,hp,hp'⟩ := EReal.lt_iff_exists_real_btwn.mp h
  apply hp.not_ge
  refine le_liminf_of_le (h := ?_)
  filter_upwards [smoothed_price hg hv hu hH hT hh hl hp',
    hT.eventually (eventually_gt_atTop (0:ℝ))] with i hi hi'
  exact (negLog_exp hi' p).symm.trans_le (negLog_antitone hi' (ENNReal.ofReal_le_ofReal hi))

end FrontSelection
