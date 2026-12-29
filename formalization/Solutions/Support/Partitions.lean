module

public import Solutions.Support.Chords

/-! # Calculus of finite, mixed partitions -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology BoundedContinuousFunction
set_option autoImplicit false

namespace FrontSelection

variable {a c : Scalar} {H : Cost} {f d r b s y z : ℝ}

lemma sums_empty (a c : Scalar) (H : Cost) (f d r : ℝ) :
    0 ∈ sums a c H f d r r :=
  ⟨0,fun _ => r, fun _ => 0,rfl,rfl,by simp,by simp⟩

lemma sums_single (h : Segment a c H f d 0 r b z) : z ∈ sums a c H f d r b := by
  refine ⟨1, fun i => if i = 0 then r else b, fun _ => z, rfl, by simp, ?_, by simp⟩
  intro i hi
  have : i = 0 := by omega
  subst i
  exact h

lemma sums_wave (a c : Scalar) (H : Cost) (f d : ℝ) (h : r ≤ b) :
    (∫ x in r..b, c x) ∈ sums a c H f d r b := by
  rcases h.eq_or_lt with rfl|h
  · simpa using sums_empty a c H f d r
  exact sums_single ⟨h, Or.inl rfl⟩

lemma sums_nonempty (a c : Scalar) (H : Cost) (f d : ℝ) (h : r ≤ b) :
    (sums a c H f d r b).Nonempty := ⟨_,sums_wave a c H f d h⟩

/-- Induct by removing the last segment. The interval bounds remain available
at each step, and a price can occur only in the original first segment. -/
lemma sums_induction {P : ℝ → ℝ → Prop} (hy : y ∈ sums a c H f d r s)
    (init : P r 0)
    (step : ∀ {t b y z : ℝ} {i : ℕ}, r ≤ t → b ≤ s → Segment a c H f d i t b z →
      y ∈ sums a c H f d r t → P t y → P b (y+z)) : P s y := by
  obtain ⟨n,t,v,h0,hn,hseg,rfl⟩ := hy
  have ht : StrictMonoOn t (Iic n) := by
    intro i hi j hj hij
    have hj' : j ≤ n := hj
    induction j, hij using Nat.le_induction with
    | base => exact (hseg i hj').1
    | succ j hj ih => exact (ih (by exact Nat.le_of_succ_le hj')
        (Nat.le_of_succ_le hj')).trans (hseg j (show j < n by omega)).1
  have hP : ∀ k ≤ n, P (t k) (∑ i ∈ Finset.range k, v i) := by
    intro k hk
    induction k with
    | zero => simpa [h0] using init
    | succ k ih =>
      have hkn : k < n := hk
      have hrt : r ≤ t k := h0 ▸ ht.monotoneOn (show 0 ≤ n by omega) hkn.le (Nat.zero_le _)
      have hbs : t (k+1) ≤ s := hn ▸ ht.monotoneOn hk (le_refl n) hk
      rw [Finset.sum_range_succ]
      exact step hrt hbs (hseg k hkn)
        ⟨k,t,v,h0,rfl,fun i hi => hseg i (hi.trans hkn),rfl⟩ (ih hkn.le)
  exact hn ▸ hP n le_rfl

lemma sums_bounds (hy : y ∈ sums a c H f d r s) : r ≤ s ∧ (r = s → y = 0) := by
  refine sums_induction (P := fun t z => r ≤ t ∧ (r = t → z = 0)) hy ⟨le_rfl,fun _ => rfl⟩ ?_
  intro t b y z i hrt _ hz _ _
  exact ⟨hrt.trans hz.1.le, fun e => absurd e (hrt.trans_lt hz.1).ne⟩

@[simp] lemma sums_diag (a c : Scalar) (H : Cost) (f d s : ℝ) :
    sums a c H f d s s = {0} := by
  ext y
  exact ⟨fun h => (sums_bounds h).2 rfl, fun e => (show y = 0 from e).symm ▸ sums_empty a c H f d s⟩

@[simp] lemma path_zero (a c : Scalar) (H : Cost) : path a c H 0 = 0 := by
  simp [path]

@[simp] lemma ordinary_diag (a c : Scalar) (r : ℝ) : ordinary a c r r = 0 := by
  simp [ordinary]

lemma sums_append (hy : y ∈ sums a c H f d r b)
    (hz : ∀ i, Segment a c H f d i b s z) : y+z ∈ sums a c H f d r s := by
  obtain ⟨n,t,v,h0,hn,hseg,rfl⟩ := hy
  let t' := fun i => if i ≤ n then t i else s
  let v' := fun i => if i < n then v i else z
  refine ⟨n+1,t',v',by simp [t',h0],by simp [t'],?_,?_⟩
  · intro i hi
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|h
    · simpa [t', v', hn] using hz i
    · simpa [t',v',h,h.le,show i+1 ≤ n from h] using hseg i h
  · rw [Finset.sum_range_succ]
    have he : (∑ i ∈ Finset.range n, v' i) = ∑ i ∈ Finset.range n, v i :=
      Finset.sum_congr rfl fun i hi => ite_eq_left (Finset.mem_range.mp hi)
    simp [he,show v' n = z by simp [v']]

lemma launch_step {l h : ℝ} (hl : Launch stepCost r l h) : l = 0 ∧ h = 0 := by
  rcases hl with he | ⟨_,hp,he⟩
  · exact he
  · simp [stepCost,hp] at he

lemma segment_ordinary {i : ℕ} (h : Segment a c stepCost f d i r b z)
    (H : Cost) (j : ℕ) : Segment a c H f d j r b z := by
  refine ⟨h.1, h.2.imp_right ?_⟩
  rintro ⟨l,h,k,hl,_,hc,hk,he⟩
  obtain ⟨rfl,rfl⟩ := launch_step hl
  exact ⟨0,0,k,.inl ⟨rfl,rfl⟩, by simp,hc,hk,he⟩

lemma sums_concat (hy : y ∈ sums a c H f d r b) (hz : z ∈ sums a c stepCost f d b s) :
    y+z ∈ sums a c H f d r s := by
  refine sums_induction (P := fun t w => y+w ∈ sums a c H f d r t) hz (by simpa) ?_
  intro t u z w i _ _ hw _ ih
  rw [← add_assoc]
  exact sums_append ih (segment_ordinary hw H)

lemma sums_ordinary_subset (H : Cost) : sums a c stepCost f d r s ⊆ sums a c H f d r s := by
  intro z hz
  simpa using sums_concat (sums_empty a c H f d r) hz

lemma sums_weaken {f' d' : ℝ} (hf : f' ≤ f) (hd : d' ≤ d) :
    sums a c H f d r s ⊆ sums a c H f' d' r s := by
  rintro y ⟨n,t,v,h0,hn,hseg,rfl⟩
  refine ⟨n,t,v,h0,hn,fun i hi => ?_,rfl⟩
  have h := hseg i hi
  refine ⟨h.1,h.2.imp_right ?_⟩
  rintro ⟨l,h,k,hl,ho,hc,hk,he⟩
  exact ⟨l,h,k,hl,ho,hc,le_trans (by split <;> simp_all) hk,he⟩

end FrontSelection
