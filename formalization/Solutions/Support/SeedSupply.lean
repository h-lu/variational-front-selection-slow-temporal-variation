module

public import Solutions.Support.Mass
public import Solutions.Support.PathLaw

/-! # Retrieving one paid unit interval under either tail convention -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {α : Type*} {f : Filter α} {T : α → ℝ} {H : Cost} {v : Traces}
    {x d s b h r k y z : ℝ} {w : Scalar}

lemma negLog_exp (hT : 0 < x) (h : ℝ) :
    negLog x (ENNReal.ofReal (Real.exp (-x*h))) = (h : EReal) := by
  rw [negLog_ofReal _ (Real.exp_pos _),Real.log_exp,neg_mul,neg_neg,
    mul_div_cancel_left₀ _ hT.ne']

lemma Trace.interval_of_price (hw : Trace w) (hx : 0 < x)
    (he : negLog x (unitMass w (x*r)) < (h : EReal)) :
    ∃ z ≥ x*r, Real.exp (-x*h) ≤ ∫ t in z..z+1, w t := by
  have hle : Real.exp (-x*h) < (unitMass w (x*r)).toReal := by
    by_contra! hle
    have hb := ENNReal.ofReal_le_ofReal hle
    rw [ENNReal.ofReal_toReal (hw.unitMass_ne_top _)] at hb
    exact he.not_ge ((negLog_exp hx h).symm.trans_le (negLog_antitone hx hb))
  obtain ⟨_,⟨z,hz,rfl⟩,h₀,_⟩ := (hw.unitMass_lub (x*r)).exists_between hle
  exact ⟨z,hz,h₀.le⟩

lemma RegularWith.strict_below (hH : RegularWith H d) (hr : 0 < r) (hrb : r < b)
    (he : H b = ↑h) : H r < ↑h := by
  rcases hH.2.2 with h₀|⟨h₀,_,hm⟩
  · exact (EReal.coe_ne_top h (he.symm.trans (h₀ b (hr.trans hrb)))).elim
  have h₁ := hm r b hr.le hrb
  rw [he] at h₁
  rw [cost_real hH.1 hr.le (h₀ _ hr),← EReal.coe_add,EReal.coe_le_coe_iff] at h₁
  rw [cost_real hH.1 hr.le (h₀ _ hr),EReal.coe_lt_coe_iff]
  exact (lt_add_of_pos_right _ (mul_pos hH.2.1 (sub_pos.mpr hrb))).trans_le h₁

/-- A single paid launch may use a frequent event. All subsequent
segments make only eventual demands on the scale. -/
def Available (frequent : Bool) (f : Filter α) (p : α → Prop) : Prop :=
  if frequent then ∃ᶠ i in f, p i else ∀ᶠ i in f, p i

variable {frequent : Bool} {p q p' : α → Prop}

lemma Available.of_eventually [f.NeBot] (hp : ∀ᶠ i in f, p i) : Available frequent f p := by
  unfold Available
  split
  · exact hp.frequently
  exact hp

lemma Available.then_eventually (hp : Available frequent f p) (hq : ∀ᶠ i in f, q i)
    (he : ∀ i, p i → q i → p' i) : Available frequent f p' := by
  unfold Available at *
  split at hp <;> rename_i h <;> simp only [h,↓reduceIte]
  · exact (hp.and_eventually hq).mono fun _ h => he _ h.1 h.2
  exact (hp.and hq).mono fun _ h => he _ h.1 h.2

def Supply (frequent : Bool) (f : Filter α) (T : α → ℝ) (H : Cost) (v : Traces) :=
  ∀ l > (0:ℝ), ∀ h : ℝ, H l < ↑h →
    Available frequent f (fun i => scaleCost v (T i) l < ↑h)

lemma supply_eventual (hh : ∀ l > (0:ℝ), limsup (fun i => scaleCost v (T i) l) f ≤ H l) :
    Supply false f T H v :=
  fun l hl _ he => eventually_lt_of_limsup_lt ((hh _ hl).trans_lt he)

lemma supply_frequent (hh : ∀ l > (0:ℝ), liminf (fun i => scaleCost v (T i) l) f ≤ H l) :
    Supply true f T H v :=
  fun l hl _ he => frequently_lt_of_liminf_lt (h := (hh _ hl).trans_lt he)

lemma Supply.paid (hS : Supply frequent f T H v) (hT : Tendsto T f atTop)
    (hv : ∀ t > (0:ℝ), Trace (v t)) (hH : RegularWith H d)
    (hr : 0 < r) (hrb : r < b) (he : H b = ↑h) :
    ∃ h' < h, Available frequent f (fun i =>
      ∃ x ≥ T i*r, Real.exp (-T i*h') ≤ ∫ z in x..x+1, v (T i) z) := by
  obtain ⟨h',hl,hu⟩ := EReal.lt_iff_exists_real_btwn.mp (hH.strict_below hr hrb he)
  refine ⟨h',EReal.coe_lt_coe_iff.mp hu,(hS _ hr _ hl).then_eventually
    (hT.eventually (eventually_gt_atTop (0:ℝ))) ?_⟩
  intro i hi hi'
  rw [scaleCost,ite_eq_left hr] at hi
  exact (hv _ hi').interval_of_price hi' hi

lemma approach_speed (hr : r < b) (hk : 0 < k) (hy : y < z+2*k*(b-r)) :
    ∃ c ∈ Ioo 0 (2*k), y < z+c*(b-r) := by
  have ht := sub_pos.mpr hr
  obtain ⟨c,hc,hc'⟩ := exists_between (max_lt (mul_pos zero_lt_two hk)
    (show (y-z)/(b-r) < 2*k by rw [div_lt_iff₀ ht]; linarith only [hy]))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hc
  exact ⟨c,⟨h₁,hc'⟩,by linarith only [(div_lt_iff₀ ht).mp h₂]⟩

end FrontSelection
