module

public import Solutions.Support.SeedSupply
public import Solutions.Support.SeedMove

/-! # Realizing every trimmed finite partition from a seed family -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {α : Type*} {f : Filter α} {T : α → ℝ} {H : Cost} {v : Traces} {u : Fields}
    {S x d s b p h r k y z : ℝ} {g : Medium} {frequent : Bool}

structure SeedRun (frequent : Bool) (f : Filter α) (T : α → ℝ) (S : ℝ) (g : Medium)
    (v : Traces) (u : Fields) (H : Cost) (d : ℝ) : Prop where
  adm : Admissible S g
  seeded : SeedFamily v
  flow : Evolves S g v u
  price : RegularWith H d
  scales : Tendsto T f atTop
  supply : Supply frequent f T H v

def Reaches (frequent : Bool) (f : Filter α) (T : α → ℝ) (u : Fields) (r x : ℝ) :=
  ∀ y < x, ∃ R > (0:ℝ), ∃ m > (0:ℝ), Available frequent f (fun i =>
    ∃ z, Seed (u (T i)) (r*T i) z R m ∧ y ≤ z/T i)

lemma SeedFamily.trace (hv : SeedFamily v) (t : ℝ) (ht : 0 < t) : Trace (v t) :=
  (hv.choose_spec.2.choose_spec.2 t ht).1

namespace SeedRun

variable (q : SeedRun frequent f T S g v u H d)
include q

lemma run {t : ℝ} (ht : 0 < t) : Parabolic S t g (v t) (u t) :=
  (q.flow _ ht).regular q.adm ht (q.seeded.trace _ ht)

lemma start [f.NeBot] : Reaches frequent f T u 0 0 := by
  intro y hy
  obtain ⟨R,hR,m,hm,h⟩ := q.seeded
  refine ⟨R,hR,m,hm,Available.of_eventually ?_⟩
  filter_upwards [q.scales.eventually (eventually_gt_atTop (0:ℝ))] with i hi
  refine ⟨0,?_,by simpa using hy.le⟩
  simpa [Seed,(q.flow _ hi).1.1] using (h _ hi).2

lemma append_wave (h : Reaches frequent f T u r x) (hr : 0 ≤ r) (hb : b ∈ Ioc r S) :
    Reaches frequent f T u b (x + ∫ t in r..b, leastSpeed g t) := by
  intro y hy
  let z := ∫ t in r..b, leastSpeed g t
  obtain ⟨x',hx',hx⟩ := exists_between (show y-z < x by linarith only [hy])
  obtain ⟨R,hR,m,hm,h⟩ := h x' hx
  have hε := div_pos (sub_pos.mpr hx') (sub_pos.mpr hb.1)
  obtain ⟨N,hN,n,hn,he⟩ := SeedMove.wave q.adm ⟨hr,hb.1.le.trans hb.2⟩
    (Ioc_subset_Icc_self hb) hε R hR m hm
  refine ⟨N,hN,n,hn,h.then_eventually (q.scales.eventually
    (he.and (eventually_gt_atTop (0:ℝ)))) ?_⟩
  rintro i ⟨w,hw,hw'⟩ ⟨hi,hi'⟩
  obtain ⟨w',h₁,h₂⟩ := hi _ _ (q.run hi') _ hw
  rw [div_mul_cancel₀ _ (sub_pos.mpr hb.1).ne',sub_div] at h₂
  exact ⟨w',h₁,by unfold z at *; linarith only [hw',(abs_le.mp h₂).1]⟩

lemma append_chord (h : Reaches frequent f T u r x) (hr : 0 ≤ r) (hb : b ≤ S)
    (hp : Chord (growth g) r b 0 p) (hp' : 0 < p) :
    Reaches frequent f T u b (x + 2*p*(b-r)) := by
  intro y hy
  obtain ⟨c,hc,hc'⟩ := approach_speed hp.1 hp' hy
  obtain ⟨R,hR,m,hm,h⟩ := h (y-c*(b-r)) (by linarith)
  obtain ⟨N,hN,n,hn,he⟩ := linear_seed_proof S g q.adm r ⟨hr,hp.1.le.trans hb⟩
    b ⟨hp.1,hb⟩ 0 le_rfl p hp c hc R hR m hm 0
  refine ⟨N,hN,n,hn,h.then_eventually (q.scales.eventually
    (he.and (eventually_gt_atTop (0:ℝ)))) ?_⟩
  rintro i ⟨w,hw,hw'⟩ ⟨hi,hi'⟩
  refine ⟨_,hi _ _ (q.seeded.trace _ hi') (q.flow _ hi') w (.inl ⟨rfl,hw⟩),?_⟩
  rw [add_div,mul_right_comm c,mul_div_cancel_right₀ _ hi'.ne']
  linarith only [hw']

lemma paid_chord (hb : b ≤ S) (hp : Chord (growth g) 0 b h p) (hp' : 0 < p)
    (hx : 0 < x) (he : H x = ↑h) :
    Reaches frequent f T u b (x + 2*p*(b-0)) := by
  intro y hy
  obtain ⟨x',hx',hx''⟩ := exists_between (max_lt hx
    (show y-2*p*(b-0) < x by linarith only [hy]))
  obtain ⟨hc,hc'⟩ := max_lt_iff.mp hx'
  obtain ⟨c,hc₀,hc₁⟩ := approach_speed hp.1 hp' (show y < x'+2*p*(b-0) by linarith)
  obtain ⟨h',hh,h₀⟩ := q.supply.paid q.scales q.seeded.trace q.price hc hx'' he
  have hh' : 0 ≤ h := launch_nonneg (r := 0) (.inr ⟨rfl,hx,he⟩) q.price.1
  obtain ⟨N,hN,n,hn,h₁⟩ := linear_seed_proof S g q.adm 0 (left_mem_Icc.mpr q.adm.1.le)
    b ⟨hp.1,hb⟩ h hh' p hp c hc₀ 1 one_pos 1 one_pos h'
  refine ⟨N,hN,n,hn,h₀.then_eventually (q.scales.eventually
    (h₁.and (eventually_gt_atTop (0:ℝ)))) ?_⟩
  rintro i ⟨w,hw,hw'⟩ ⟨hi,hi'⟩
  refine ⟨_,hi _ _ (q.seeded.trace _ hi') (q.flow _ hi') w (.inr ⟨rfl,hh,hw'⟩),?_⟩
  rw [add_div,mul_right_comm c,mul_div_cancel_right₀ _ hi'.ne']
  exact hc₁.le.trans (add_le_add_left ((le_div_iff₀' hi').mpr hw) _)

lemma realizes [f.NeBot] (hs : s ≤ S)
    (hy : y ∈ sums (growth g) (leastSpeed g) H (floorSpeed S (leastSpeed g)/2) d 0 s) :
    Reaches frequent f T u s y := by
  refine sums_induction (P := Reaches frequent f T u) hy q.start ?_
  intro r b x z i hr hb hz hsum ih
  have hb' := hb.trans hs
  rcases hz.2 with rfl|⟨l,h,p,hl,_,hp,hp',rfl⟩
  · exact q.append_wave ih hr ⟨hz.1,hb'⟩
  rcases hl with ⟨rfl,rfl⟩|⟨rfl,hl,he⟩
  · rw [ite_eq_left rfl] at hp'
    rw [zero_add]
    exact q.append_chord ih hr hb' hp ((half_pos q.adm.geometry.floor.1).trans_le hp')
  rw [ite_eq_right hl.ne'] at hp'
  rw [(sums_bounds hsum).2 rfl,zero_add]
  exact q.paid_chord hb' hp (q.price.2.1.trans_le hp') hl he

lemma position [f.NeBot] (hs : s ∈ Icc 0 S) :
    Reaches frequent f T u s (FrontSelection.position g H s) := by
  intro y hy
  obtain ⟨z,hz,hz',_⟩ := (trim_eq q.adm.geometry q.price le_rfl hs.1 hs.2).exists_between hy
  exact q.realizes hs.2 hz y hz'

end SeedRun

end FrontSelection
