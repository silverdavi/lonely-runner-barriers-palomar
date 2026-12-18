module

public import Mathlib

/-!
# Lonely runner barriers, weighted refutation, and pyramid bounds: Palomar challenge surface

Statement-only module (`<= 110` lines, importing Lean core and Mathlib only).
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

/-- A counterexample: `K` positive integer speeds satisfying `¬ HasLR v`. -/
def IsCounterexample {K : ℕ} (v : Fin K → ℕ) : Prop :=
  (∀ i, 0 < v i) ∧ ¬ HasLR v

end LonelyRunner

namespace Atlas.FractionalBarrier

open MeasureTheory

/-- The bad set of positive integer speed `m` at radius `ε`: `{t ∈ ℝ/ℤ | ‖m • t‖ < ε}`. -/
def badSet (m : ℕ) (ε : ℝ) : Set UnitAddCircle := {t | ‖m • t‖ < ε}

/-- A finite Borel measure `w` on `ℝ/ℤ` is feasible at radius `ε` if `w (badSet m ε) ≤ 1` for every integer `m ≥ 1`. -/
def Feasible (ε : ℝ) (w : Measure UnitAddCircle) : Prop :=
  IsFiniteMeasure w ∧ ∀ m : ℕ, 1 ≤ m → w (badSet m ε) ≤ 1

/-- **Universal Borel-measure packing barrier:** for `0 < ε ≤ 1/2`, the maximum total mass `w Set.univ`
over finite Borel measures `w` on `ℝ/ℤ` satisfying `w (badSet m ε) ≤ 1` for every integer `m ≥ 1`
is `1 / (2 * ε)`. -/
theorem fractional_barrier {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2) :
    IsGreatest {c | ∃ w : Measure UnitAddCircle, Feasible ε w ∧ w Set.univ = c}
      (ENNReal.ofReal (1 / (2 * ε))) := by sorry

/-- **Lonely-runner Borel-measure packing barrier:** for every integer `k ≥ 1`, at radius `ε = 1 / (k + 1)`,
the maximum total mass `w Set.univ` over finite Borel measures `w` on `ℝ/ℤ` satisfying
`w (badSet m (1 / (k + 1))) ≤ 1` for all `m ≥ 1` is `(k + 1) / 2`. -/
theorem fractional_barrier_lrc (k : ℕ) (hk : 1 ≤ k) :
    IsGreatest
      {c | ∃ w : Measure UnitAddCircle, Feasible (1 / ((k : ℝ) + 1)) w ∧ w Set.univ = c}
      (ENNReal.ofReal (((k : ℝ) + 1) / 2)) := by sorry

end Atlas.FractionalBarrier

namespace Atlas.ConjectureWFalse

/-- `Feasible v s e`: at some real time every runner `i` clears its rational threshold `e i`. -/
def Feasible {k : ℕ} (v : Fin k → ℤ) (s e : Fin k → ℚ) : Prop :=
  ∃ t : ℝ, ∀ i, (e i : ℝ) ≤ LonelyRunner.dist1 (t * (v i : ℝ) + (s i : ℝ))

/-- **Infeasibility of the concrete three-runner instance:** speeds `v = (1, 2, 3)` with zero shifts
`s = (0, 0, 0)` and thresholds `e = (13/50, 1/5, 13/50)` (where `max e + sum e = 49/50 ≤ 1`) admit no
simultaneously clearing real time `t`. -/
theorem not_feasible_123 : ¬ Feasible ![1, 2, 3] ![0, 0, 0] ![13/50, 1/5, 13/50] := by sorry

/-- **Refutation of universal weighted Conjecture W:** it is not the case that for all `k`, all injective
positive integer speed tuples `v : Fin k → ℤ`, and all nonnegative rational thresholds `e : Fin k → ℚ`
satisfying `e j + ∑ i, e i ≤ 1` for every `j`, zero-shift feasibility `Feasible v 0 e` holds. -/
theorem conjecture_W_false :
    ¬ ∀ (k : ℕ) (v : Fin k → ℤ) (e : Fin k → ℚ), Function.Injective v → (∀ i, 0 < v i) →
      (∀ i, 0 ≤ e i) → (∀ j, e j + ∑ i, e i ≤ 1) → Feasible v 0 e := by sorry

end Atlas.ConjectureWFalse

namespace Atlas.Pyramid

open LonelyRunner

/-- **General rational pyramid bound:** let `V` be a finite set of positive integer speeds bounded above
by `M` (`∀ v ∈ V, 0 < v` and `v ≤ M`), let `q` be a positive integer (`1 ≤ q`), and let `v0 ∈ V` be a
positive speed in `V` such that every speed `v ∈ V` divisible by `q` satisfies `v0 ≤ v`. Then the
rational time `t = 1/q + 1/(q * (M + v0))` clears every `v ∈ V` by at least `v0 / (q * (M + v0))`. -/
theorem pyramid_general (V : Finset ℕ) (q v0 M : ℕ) (hq : 1 ≤ q) (hpos : ∀ v ∈ V, 0 < v)
    (hv0 : v0 ∈ V) (hleast : ∀ v ∈ V, q ∣ v → v0 ≤ v) (hM : ∀ v ∈ V, v ≤ M) :
    ∀ v ∈ V, (v0 : ℝ) / (q * (M + v0)) ≤ dist1 ((1 / (q : ℝ) + 1 / (q * (M + v0))) * v) := by sorry

/-- **Forced-multiple pyramid bound:** let `v : Fin k → ℕ` be an indexed tuple of `k` positive speeds
forming a lonely-runner counterexample (`IsCounterexample v`) with `v i ≤ M` for all `i`, and let `q`
be an integer satisfying `1 ≤ q ≤ k`. Then some speed `v i` is divisible by `q` and satisfies
`v i * (k + 1 - q) < q * M` (equivalently `v i < q * M / (k + 1 - q)` since `k + 1 - q ≥ 1`). -/
theorem pyramid {k : ℕ} (v : Fin k → ℕ) (hce : IsCounterexample v) (q M : ℕ) (hq1 : 1 ≤ q)
    (hqk : q ≤ k) (hM : ∀ i, v i ≤ M) :
    ∃ i, q ∣ v i ∧ v i * (k + 1 - q) < q * M := by sorry

end Atlas.Pyramid
