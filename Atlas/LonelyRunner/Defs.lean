module

public import Mathlib

@[expose] public section

/-!
# Lonely Runner: definitions

Copied verbatim (definitions and the elementary `dist1` lemmas) from
`Silver (2026), doi:10.5281/zenodo.24641893`, so that proofs in that project can be ported into
`Atlas` without change. Do not depend on LRC17; keep this copy in sync by hand.

* `dist1 x`            : `‖x‖`, the distance from the real `x` to the nearest integer.
* `HasLR v`            : the LR property of `v : Fin K → ℕ` (some `t` with `‖t v_i‖ ≥ 1/(K+1)` for all `i`).
* `IsCounterexample v` : positive coordinates and no LR property.
* `IsPrimitive v`      : the only common divisor of the coordinates is `1`.
* `LRC m`              : every set of `m` distinct positive integers has the LR property.
* `HypH K`             : hypothesis (H_K), i.e. `LRC m` for every `m < K`.

Added here (not in LRC17): `LRCFin k`, the same statement for injective speed vectors
`v : Fin k → ℕ`, and `lrc_iff_lrcFin` showing the two forms agree.
-/

namespace LonelyRunner

/-- `‖x‖`: distance from the real `x` to the nearest integer. -/
noncomputable def dist1 (x : ℝ) : ℝ := |x - round x|

theorem dist1_nonneg (x : ℝ) : 0 ≤ dist1 x := abs_nonneg _

/-- `‖x‖ ≤ |x - z|` for every integer `z`. -/
theorem dist1_le_abs_sub_int (x : ℝ) (z : ℤ) : dist1 x ≤ |x - z| := round_le x z

/-- `‖x + n‖ = ‖x‖` for integers `n`. -/
theorem dist1_add_int (x : ℝ) (n : ℤ) : dist1 (x + n) = dist1 x := by
  unfold dist1
  apply le_antisymm
  · calc |x + (n : ℝ) - round (x + (n : ℝ))|
        ≤ |x + (n : ℝ) - ((round x + n : ℤ) : ℝ)| := round_le _ _
      _ = |x - round x| := by congr 1; push_cast; ring
  · calc |x - round x|
        ≤ |x - ((round (x + (n : ℝ)) - n : ℤ) : ℝ)| := round_le _ _
      _ = |x + (n : ℝ) - round (x + (n : ℝ))| := by congr 1; push_cast; ring

/-- `‖-x‖ = ‖x‖`. -/
theorem dist1_neg (x : ℝ) : dist1 (-x) = dist1 x := by
  unfold dist1
  apply le_antisymm
  · calc |-x - round (-x)| ≤ |-x - ((-round x : ℤ) : ℝ)| := round_le _ _
      _ = |x - round x| := by
        rw [show -x - ((-round x : ℤ) : ℝ) = -(x - (round x : ℝ)) by push_cast; ring, abs_neg]
  · calc |x - round x| ≤ |x - ((-round (-x) : ℤ) : ℝ)| := round_le _ _
      _ = |-x - round (-x)| := by
        rw [show x - ((-round (-x) : ℤ) : ℝ) = -(-x - (round (-x) : ℝ)) by push_cast; ring, abs_neg]

/-- The LR property: some time `t` has `‖t v_i‖ ≥ 1/(K+1)` for all `i`. -/
def HasLR {K : ℕ} (v : Fin K → ℕ) : Prop :=
  ∃ t : ℝ, ∀ i, 1 / ((K : ℝ) + 1) ≤ dist1 (t * (v i : ℝ))

/-- A counterexample: positive coordinates, no LR property. -/
def IsCounterexample {K : ℕ} (v : Fin K → ℕ) : Prop :=
  (∀ i, 0 < v i) ∧ ¬ HasLR v

/-- Primitive: gcd of the coordinates is `1`. -/
def IsPrimitive {K : ℕ} (v : Fin K → ℕ) : Prop :=
  ∀ n : ℕ, (∀ i, n ∣ v i) → n = 1

/-- `LRC(m)`: every `m` distinct positive integers have the LR property. -/
def LRC (m : ℕ) : Prop :=
  ∀ s : Finset ℕ, s.card = m → (∀ a ∈ s, 0 < a) →
    ∃ t : ℝ, ∀ a ∈ s, 1 / ((m : ℝ) + 1) ≤ dist1 (t * (a : ℝ))

/-- Hypothesis (H_K): `LRC(m)` for every `m < K`. -/
def HypH (K : ℕ) : Prop := ∀ m, m < K → LRC m

/-- `LRC(k)` for speed vectors: every injective `v : Fin k → ℕ` with positive entries has the
LR property. -/
def LRCFin (k : ℕ) : Prop :=
  ∀ v : Fin k → ℕ, Function.Injective v → (∀ i, 0 < v i) → HasLR v

/-- The set form and the vector form of `LRC(k)` agree. -/
theorem lrc_iff_lrcFin (k : ℕ) : LRC k ↔ LRCFin k := by
  constructor
  · intro h v hinj hpos
    have hcard : (Finset.univ.image v).card = k := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    obtain ⟨t, ht⟩ := h (Finset.univ.image v) hcard (by
      intro a ha
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
      exact hpos i)
    exact ⟨t, fun i => ht (v i) (Finset.mem_image_of_mem v (Finset.mem_univ i))⟩
  · intro h s hs hpos
    subst hs
    let e := s.equivFin
    let v : Fin s.card → ℕ := fun i => (e.symm i : ℕ)
    have hinj : Function.Injective v := by
      intro i j hij
      exact e.symm.injective (Subtype.ext hij)
    obtain ⟨t, ht⟩ := h v hinj (fun i => hpos _ (e.symm i).2)
    refine ⟨t, fun a ha => ?_⟩
    have := ht (e ⟨a, ha⟩)
    simpa [v] using this

end LonelyRunner
