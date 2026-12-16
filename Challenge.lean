module

public import Mathlib

/-!
# Lonely runner barriers, weighted refutation, and pyramid lemma: Palomar challenge surface

Statement-only module (`<= 100` lines, importing Lean core and Mathlib only).
Every theorem declared here is proved unconditionally in `Solution.lean` using only the three
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorryAx` and zero
`native_decide`.
-/

@[expose] public section

namespace LonelyRunner

/-- `‖x‖`: distance from the real `x` to the nearest integer. -/
noncomputable def dist1 (x : ℝ) : ℝ := |x - round x|

/-- The LR property: some time `t` has `‖t v_i‖ ≥ 1/(K+1)` for all `i`. -/
def HasLR {K : ℕ} (v : Fin K → ℕ) : Prop :=
  ∃ t : ℝ, ∀ i, 1 / ((K : ℝ) + 1) ≤ dist1 (t * (v i : ℝ))

/-- A counterexample: positive coordinates, no LR property. -/
def IsCounterexample {K : ℕ} (v : Fin K → ℕ) : Prop :=
  (∀ i, 0 < v i) ∧ ¬ HasLR v

end LonelyRunner

namespace Atlas.FractionalBarrier

open MeasureTheory

/-- The bad set of runner `m` at radius `ε`: the times `t ∈ ℝ/ℤ` with `‖m t‖ < ε`. -/
def badSet (m : ℕ) (ε : ℝ) : Set UnitAddCircle := {t | ‖m • t‖ < ε}

/-- A finite Borel measure `w` on `ℝ/ℤ` is feasible at radius `ε` if `w (badSet m ε) ≤ 1` for all `m ≥ 1`. -/
def Feasible (ε : ℝ) (w : Measure UnitAddCircle) : Prop :=
  IsFiniteMeasure w ∧ ∀ m : ℕ, 1 ≤ m → w (badSet m ε) ≤ 1

/-- **Universal fractional barrier:** the maximum total mass of a feasible measure at radius `ε` is `1/(2ε)`. -/
theorem fractional_barrier {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2) :
    IsGreatest {c | ∃ w : Measure UnitAddCircle, Feasible ε w ∧ w Set.univ = c}
      (ENNReal.ofReal (1 / (2 * ε))) := by sorry

/-- **LRC fractional barrier:** at `ε = 1/(k+1)`, the hitting-set LP optimum is `(k+1)/2`. -/
theorem fractional_barrier_lrc (k : ℕ) (hk : 1 ≤ k) :
    IsGreatest
      {c | ∃ w : Measure UnitAddCircle, Feasible (1 / ((k : ℝ) + 1)) w ∧ w Set.univ = c}
      (ENNReal.ofReal (((k : ℝ) + 1) / 2)) := by sorry

end Atlas.FractionalBarrier

namespace Atlas.ConjectureWFalse

/-- `Feasible v s e`: at some real time every runner `i` is at distance at least `e i` from the integers. -/
def Feasible {k : ℕ} (v : Fin k → ℤ) (s e : Fin k → ℚ) : Prop :=
  ∃ t : ℝ, ∀ i, (e i : ℝ) ≤ LonelyRunner.dist1 (t * (v i : ℝ) + (s i : ℝ))

/-- **Refutation of weighted Conjecture W:** `max e + sum e ≤ 1` does not imply feasibility (witness `V=(1,2,3)`). -/
theorem conjecture_W_false :
    ¬ ∀ (k : ℕ) (v : Fin k → ℤ) (e : Fin k → ℚ), Function.Injective v → (∀ i, 0 < v i) →
      (∀ i, 0 ≤ e i) → (∀ j, e j + ∑ i, e i ≤ 1) → Feasible v 0 e := by sorry

end Atlas.ConjectureWFalse

namespace Atlas.Pyramid

open LonelyRunner

/-- **Rational pyramid lower bound:** `t = 1/q + 1/(q(M+v0))` clears every speed by `v0/(q(M+v0))`. -/
theorem pyramid_general (V : Finset ℕ) (q v0 M : ℕ) (hq : 1 ≤ q) (hpos : ∀ v ∈ V, 0 < v)
    (hv0 : v0 ∈ V) (hleast : ∀ v ∈ V, q ∣ v → v0 ≤ v) (hM : ∀ v ∈ V, v ≤ M) :
    ∀ v ∈ V, (v0 : ℝ) / (q * (M + v0)) ≤ dist1 ((1 / (q : ℝ) + 1 / (q * (M + v0))) * v) := by sorry

/-- **Pyramid lemma:** a counterexample with speeds `≤ M` has a multiple of `q` below `qM/(k+1-q)`. -/
theorem pyramid {k : ℕ} (v : Fin k → ℕ) (hce : IsCounterexample v) (q M : ℕ) (hq1 : 1 ≤ q)
    (hqk : q ≤ k) (hM : ∀ i, v i ≤ M) :
    ∃ i, q ∣ v i ∧ v i * (k + 1 - q) < q * M := by sorry

end Atlas.Pyramid
