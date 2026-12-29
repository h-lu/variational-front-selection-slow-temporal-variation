/- SPDX-License-Identifier: Apache-2.0 -/
module
import Statement

/-! Independent expressions for sensitive conventions. All tests below are
definitional equality checks. None is a proof of a target. -/

open FrontSelection Filter MeasureTheory Set
open scoped Classical ENNReal Topology
set_option autoImplicit false

section
variable (S T s t r b l h k θ z : ℝ) (g : Medium) (a c v : Scalar) (H : Cost)
variable (u : Field) (U : Fields) (V : Traces) (ts τ : ℕ → ℝ)
variable (I : Set ℝ) (i : ℕ) (c₀ : ℝ) (K : EReal)
#guard_expr reaction g s z =~ z * (1-z) * g s z
#guard_expr Trace v =~ (AEMeasurable v volume ∧ ∀ x, 0 ≤ v x ∧ v x ≤ 1)
#guard_expr SeedFamily V =~ (∃ B > (0 : ℝ), ∃ m > (0 : ℝ), ∀ n > (0 : ℝ),
    Trace (V n) ∧ m ≤ ∫ x in -B..B, V n x)
#guard_expr source (reaction g) T u t z r =~
  (∫ y, (Real.exp (-((z-y)^2)/(4*(t-r))) / Real.sqrt (4*Real.pi*(t-r))) *
      (u r y * (1-u r y) * g (r/T) (u r y)))
#guard_expr Solves S T g v u =~
  (Mild S T (reaction g) v u ∧ InRange S T u ∧ ClassicalPDE S T g u)
#guard_expr unitMass v z =~
  (⨆ w : ℝ, ⨆ _ : z ≤ w, ∫⁻ x in Icc w (w+1), ENNReal.ofReal (v x))
#guard_expr scaleCost V T l =~
  (if 0 < l then (↑(T⁻¹) : EReal) * (-ENNReal.log (unitMass (V T) (T*l))) else 0)
#guard_expr RegularTails V =~ (Regular (lowerCost V) ∧ Regular (upperCost V))
#guard_expr upperPath g V s =~ path (fun y => g y 0) (leastSpeed g) (lowerCost V) s
#guard_expr lowerPath g V s =~ path (fun y => g y 0) (leastSpeed g) (upperCost V) s
#guard_expr Chord a r b h k =~
  (r < b ∧ 0 ≤ k ∧ 0 ≤ primitive a b - primitive a r - h ∧
   k^2*(b-r) = primitive a b - primitive a r - h ∧
   ∀ y ∈ Ioo r b, primitive a y - primitive a r - h ≤ k^2*(y-r))
#guard_expr Segment a c H 0 0 i r b z =~
  (r < b ∧ ((z = ∫ y in r..b, c y) ∨ ∃ x price p : ℝ,
    ((x = 0 ∧ price = 0) ∨ (r = 0 ∧ 0 < x ∧ H x = ↑price)) ∧
    (x ≠ 0 → i = 0) ∧ Chord a r b price p ∧
    (if x = 0 then (0 : ℝ) else 0) ≤ p ∧ z = x + 2*p*(b-r)))
#guard_expr launchPoint (path a c H) r l =~
  (if l = 0 then sSup (sums a c H 0 0 0 r) else l)
#guard_expr arrival a s k =~ k + a s / k
#guard_expr rightmost u θ t =~ sSup ((fun x : ℝ => (x : EReal)) '' {x | θ ≤ u t x})
#guard_expr observed U θ s T =~ (↑(T⁻¹) : EReal) * rightmost (U T) θ (s*T)
#guard_expr OneHeight U I =~
  (∃ h ∈ Ioo (0 : ℝ) 1, ∀ y ∈ I, ∃ x : ℝ, Tendsto (observed U h y) atTop (𝓝 (↑x : EReal)))
#guard_expr Observes ts τ s =~
  (Tendsto ts atTop atTop ∧ Tendsto (fun n => τ n / ts n) atTop (𝓝 s))
#guard_expr LevelSpeed u θ t c₀ =~
  ((∀ᶠ y in 𝓝 t, Crosses u θ y) ∧ HasDerivAt (fun r' => (rightmost u θ r').toReal) c₀ t)
#guard_expr centered (U T) t z =~ U T t ((rightmost (U T) (1/2) t).toReal + z)
#guard_expr Wave g s c₀ v =~
  (StrictAnti v ∧ ContDiff ℝ 2 v ∧ v 0 = 1/2 ∧
    Tendsto v atBot (𝓝 1) ∧ Tendsto v atTop (𝓝 0) ∧
    ∀ x, deriv (deriv v) x + c₀ * deriv v x + v x * (1 - v x) * g s (v x) = 0)
#guard_expr VelocityLimit U ts τ c₀ =~
  (∀ lo hi, Heights lo hi → ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
    ∀ y ∈ Icc lo hi, ∃ d, LevelSpeed (U (ts n)) y (τ n) d ∧ |d-c₀| < ε)
#guard_expr LocalC 2 (fun n => centered (U (ts n)) (τ n)) v =~
  (ContDiff ℝ 2 v ∧ (∀ᶠ n in atTop, ContDiff ℝ 2 (centered (U (ts n)) (τ n))) ∧
    ∀ j : ℕ, j ≤ 2 → ∀ R > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ y ∈ Icc (-R) R, |iteratedDeriv j (centered (U (ts n)) (τ n)) y -
        iteratedDeriv j v y| < ε)
#guard_expr Instant U s c₀ v =~
  (∀ f q : ℕ → ℝ, Observes f q s →
    VelocityLimit U f q c₀ ∧ (∀ᶠ n in atTop, Crosses (U (f n)) (1/2) (q n)) ∧
    LocalC 2 (fun n => centered (U (f n)) (q n)) v)
#guard_expr UniformPosition S V U a =~
  (∀ lo hi, Heights lo hi →
    (∃ t₀ > (0 : ℝ), PositionOn U a lo hi (fun n => Icc t₀ (S*n))) ∧
    (UniformLeft V → PositionOn U a lo hi (fun n => Ioc 0 (S*n))))
#guard_expr rateIntegrand a k s t =~
  (let w := Real.sqrt (deriv (hull 0 s (primitive a)) t)
   2*w + (max (w-k) 0)^2/k)
#guard_expr RateCriterion g v =~
  (0 < lowerRate v ∧ (lowerRate v = upperRate v ∨ criticalRate g ≤ lowerRate v))
#guard_expr excess a b s =~ sSup ((fun y => primitive a y - b^2*y) '' Icc 0 s)
#guard_expr exampleH s z =~ (3/200)*(1+s)*z^2*Real.cos z
#guard_expr Switch b k s =~
  (if k < qN ∧ b ≤ (qN-k)^2 then
    (2*qN*k ≤ s ∧ s ≤ 1) ∧ (qN-k)*s*(s/(2*qN)-k) = b
   else max 1 (2*k^2) ≤ s ∧ s*(Real.sqrt (s/2)-k)^2 = b)
#guard_expr TailRate v K =~
  (0 < K ∧ Tendsto (fun x => negLog x (∫⁻ y in Ici x, ENNReal.ofReal (v y))) atTop (𝓝 K))
#guard_expr nagumoWave z =~ 1/(1+Real.exp ((1/Real.sqrt 2)*z))
end
