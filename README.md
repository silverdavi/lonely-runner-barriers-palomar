# Lonely runner conjecture: barriers, weighted refutation, and pyramid lemma (Palomar Registry package)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25305946.svg)](https://doi.org/10.5281/zenodo.25305946)

Standalone Lean 4 + Mathlib Lake package formatted for mechanical [`leanprover/comparator`](https://github.com/leanprover/comparator) verification in the [Palomar Registry](https://palomar-registry.org/).

Companion manuscript and full 15-package Lean 4 library: [github.com/silverdavi/lonely-runner](https://github.com/silverdavi/lonely-runner) (`v2.0.0`, [doi:10.5281/zenodo.25305946](https://doi.org/10.5281/zenodo.25305946)).

## Target theorems (`Challenge.lean` / `Solution.lean`)

1. `Atlas.FractionalBarrier.fractional_barrier` and `fractional_barrier_lrc` — exact hitting-set LP optimum `1/(2*eps)` and `(k+1)/2` for all `k >= 1`.
2. `Atlas.ConjectureWFalse.conjecture_W_false` — explicit refutation of weighted Conjecture W on `V = (1, 2, 3)` at `e = (13/50, 1/5, 13/50)`.
3. `Atlas.Pyramid.pyramid_general` and `pyramid` — rational pyramid lonely-time lower bound and forced-multiple counterexample lemma.
