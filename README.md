# Lonely runner conjecture: Borel-measure packing barrier, weighted refutation, and pyramid bounds

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25305946.svg)](https://doi.org/10.5281/zenodo.25305946)

Standalone Lean 4 (`v4.36.0`) + Mathlib Lake package formatted for mechanical [`leanprover/comparator`](https://github.com/leanprover/comparator) verification in the [Palomar Registry](https://palomar-registry.org/).

## Relationship to companion Lean development

The proof modules in `Atlas/` (`Barrier.lean`, `ConjectureWFalse.lean`, `PyramidLemma.lean`, and `Defs.lean`) are adapted directly by the same author (David H. Silver) from the `lean_sota/` formalization suite accompanying *Subproblems, machinery, barriers, and new bounds across the lonely runner conjecture* ([github.com/silverdavi/lonely-runner](https://github.com/silverdavi/lonely-runner), `v2.0.0`, [doi:10.5281/zenodo.25305946](https://doi.org/10.5281/zenodo.25305946)), ported to Lean 4.36.0 `module` syntax with an explicit `Challenge.lean` / `Solution.lean` specification pair.

## Theorems certified by Comparator (`Challenge.lean` / `Solution.lean`)

1. **Borel-measure packing barrier (`Atlas.FractionalBarrier.fractional_barrier` and `fractional_barrier_lrc`).**
   For `0 < ε ≤ 1/2`, define the bad set of a positive integer speed `m ≥ 1` on `UnitAddCircle = ℝ/ℤ` by `badSet m ε = {t ∈ ℝ/ℤ | ‖m • t‖ < ε}`. A finite Borel measure `w` on `UnitAddCircle` is feasible (`Feasible ε w`) if `w (badSet m ε) ≤ 1` for every integer `m ≥ 1`.
   - `fractional_barrier` certifies that the maximum total mass `w Set.univ` over all feasible finite Borel measures `w` is `1 / (2 * ε)` (attained by scaled Haar measure `volume / (2 * ε)` and proved optimal via Weyl equidistribution on irrational points combined with factorial torsion averaging on rational points).
   - `fractional_barrier_lrc` specializes `ε = 1 / (k + 1)` for every integer `k ≥ 1`, certifying maximum total mass `(k + 1) / 2`.
   - *Relation to the fractional hitting-set covering LP:* This Borel-measure maximization is the continuous packing dual of the fractional hitting-set covering problem, which assigns weights `y_m` to a finite set `S` of positive integer speeds so that `∑_{m ∈ S, ‖m • t‖ < ε} y_m ≥ 1` at every `t ∈ ℝ/ℤ`. `Atlas/FractionalBarrier/Barrier.lean` also formalizes the weak-duality covering lower bound (`fractional_cover_weight_ge` and `fractional_cover_weight_ge_lrc`, showing any finite covering weight assignment has total weight `∑_{m ∈ S} y_m ≥ 1 / (2 * ε)`, or `(k + 1) / 2` at `ε = 1 / (k + 1)`), while the reverse minimax covering upper bound (via Sion's minimax theorem) is not formalized or compared here.

2. **Concrete weighted counterexample and refutation of universal Conjecture W (`Atlas.ConjectureWFalse.not_feasible_123` and `conjecture_W_false`).**
   Let `Feasible v s e` mean that there exists `t : ℝ` with `(e i : ℝ) ≤ dist1 (t * v i + s i)` for every runner `i : Fin k`.
   - `not_feasible_123` certifies the concrete three-runner zero-shift counterexample: for speeds `v = ![1, 2, 3]`, zero starting shifts `s = ![0, 0, 0]`, and rational thresholds `e = ![13/50, 1/5, 13/50]` (whose budget satisfies `e j + ∑ i, e i ≤ 13/50 + 36/50 = 49/50 ≤ 1` for every `j`), `¬ Feasible ![1, 2, 3] ![0, 0, 0] ![13/50, 1/5, 13/50]`, verified via an explicit 5-segment closed rational covering at strictly smaller thresholds `(51/200, 19/100, 51/200)`.
   - `conjecture_W_false` certifies the negation of the universal weighted Conjecture W statement: it is false that for every `k : ℕ`, every injective positive integer speed tuple `v : Fin k → ℤ`, and every nonnegative rational threshold tuple `e : Fin k → ℚ` satisfying `e j + ∑ i, e i ≤ 1` for all `j`, zero-shift feasibility `Feasible v 0 e` holds.

3. **Rational pyramid clearance and forced-multiple counterexample bounds (`Atlas.Pyramid.pyramid_general` and `pyramid`).**
   - `pyramid_general`: Let `V : Finset ℕ` be a finite set of positive integer speeds (`∀ v ∈ V, 0 < v`) bounded above by `M` (`∀ v ∈ V, v ≤ M`), let `q` be a positive integer (`1 ≤ q`), and let `v0 ∈ V` be a positive speed in `V` such that every speed `v ∈ V` divisible by `q` satisfies `v0 ≤ v`. Then at the rational time `t = 1/q + 1/(q * (M + v0))`, every `v ∈ V` satisfies `v0 / (q * (M + v0)) ≤ dist1 (t * v)`.
   - `pyramid`: Let `v : Fin k → ℕ` be an indexed tuple of `k` positive integer speeds forming a lonely-runner counterexample (`IsCounterexample v`, meaning `0 < v i` for all `i : Fin k` and no real `t` satisfies `1 / (k + 1) ≤ dist1 (t * v i)` for all `i`), suppose `v i ≤ M` for all `i : Fin k`, and let `q` be an integer satisfying `1 ≤ q ≤ k` (where `k` is the number of indexed speeds). Then there exists an index `i : Fin k` such that `q ∣ v i` and `v i * (k + 1 - q) < q * M` (equivalently `v i < q * M / (k + 1 - q)`, since `1 ≤ q ≤ k` implies `k + 1 - q ≥ 1`).
