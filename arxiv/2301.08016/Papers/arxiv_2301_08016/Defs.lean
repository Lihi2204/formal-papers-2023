module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaurav Bhatnagar, Archna Kumari, Michael J.
   Schlosser, "A weighted extension of Fibonacci numbers", arXiv:2301.08016 (v1),
   https://arxiv.org/abs/2301.08016. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BoardTiling.Basic
public import Mathlib.Data.Nat.Fib.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Weighted Fibonacci Numbers: Core Definitions

Foundational recurrence and combinatorial definitions for Bhatnagar--Kumari--Schlosser,
*A weighted extension of Fibonacci numbers* (`arXiv:2301.08016v1`), stated over arbitrary
semirings and commutative semirings and built directly on `Finpartition.boardTilings` from
`PaperLib.Combinatorics.BoardTiling.Basic`.

## Main declarations

- `Papers.arxiv_2301_08016.weightedFib`, `Papers.arxiv_2301_08016.shiftedWeightedFib`:
  recurrence definitions of weighted and $m$-shifted weighted Fibonacci numbers.
- `Papers.arxiv_2301_08016.tileWeight`, `Papers.arxiv_2301_08016.tilingWeight`,
  `Papers.arxiv_2301_08016.combWeightedFib`: combinatorial tile weights and total board-tiling
  weight.
- `Papers.arxiv_2301_08016.shiftedBoardTilings`,
  `Papers.arxiv_2301_08016.combShiftedWeightedFib`,
  `Papers.arxiv_2301_08016.HasFaultAt`: $m$-shifted board tilings and fault predicate.
- `Papers.arxiv_2301_08016.dominoCount`, `Papers.arxiv_2301_08016.weightedBinom`,
  `Papers.arxiv_2301_08016.weightedBinomInt`: weighted binomial coefficients $g_k^n$
  (`\eqref{Newbino}`).
-/

public section

namespace Papers.arxiv_2301_08016

open Finset

/-! ### Recurrence Definitions of Weighted and Shifted Weighted Fibonacci Numbers -/

section Recurrence

/-- Recurrence definition of the weighted Fibonacci numbers $f_n$:
$f_0 = 0$, $f_1 = 1$, and $f_{n + 2} = f_{n + 1} + w_n f_n$ for $n \ge 0$. -/
@[expose] def weightedFib {R : Type*} [Semiring R] (w : ℕ → R) : ℕ → R
  | 0 => 0
  | 1 => 1
  | n + 2 => weightedFib w (n + 1) + w n * weightedFib w n

/-- Pattern-matching unfolding of `weightedFib`. -/
theorem weightedFib_def {R : Type*} [Semiring R] (w : ℕ → R) (n : ℕ) :
    weightedFib w n = match n with
      | 0 => 0
      | 1 => 1
      | k + 2 => weightedFib w (k + 1) + w k * weightedFib w k := by
  rcases n with _ | _ | k <;> rfl

/-- Base value $f_0 = 0$. -/
@[simp, grind =]
theorem weightedFib_zero {R : Type*} [Semiring R] (w : ℕ → R) : weightedFib w 0 = 0 := rfl

/-- Base value $f_1 = 1$. -/
@[simp, grind =]
theorem weightedFib_one {R : Type*} [Semiring R] (w : ℕ → R) : weightedFib w 1 = 1 := rfl

/-- Recurrence relation $f_{n + 2} = f_{n + 1} + w_n f_n$ for all $n \ge 0$. -/
@[grind =]
theorem weightedFib_add_two {R : Type*} [Semiring R] (w : ℕ → R) (n : ℕ) :
    weightedFib w (n + 2) = weightedFib w (n + 1) + w n * weightedFib w n := rfl

/-- Explicit value $f_2 = 1$. -/
@[simp]
theorem weightedFib_two {R : Type*} [Semiring R] (w : ℕ → R) : weightedFib w 2 = 1 := by
  simp [weightedFib_add_two]

/-- Explicit value $f_3 = 1 + w_1$. -/
theorem weightedFib_three {R : Type*} [Semiring R] (w : ℕ → R) : weightedFib w 3 = 1 + w 1 := by
  simp [weightedFib_add_two]

/-- Explicit value $f_4 = 1 + w_1 + w_2$. -/
theorem weightedFib_four {R : Type*} [Semiring R] (w : ℕ → R) :
    weightedFib w 4 = 1 + w 1 + w 2 := by
  simp [weightedFib_add_two]

/-- Weighted $m$-shifted Fibonacci numbers $f_n^{(m)}$:
$f_0^{(m)} = 0$, $f_1^{(m)} = 1$, and $f_{n + 2}^{(m)} = f_{n + 1}^{(m)} + w_{n + m} f_n^{(m)}$. -/
@[expose] def shiftedWeightedFib {R : Type*} [Semiring R] (w : ℕ → R) (m : ℕ) : ℕ → R
  | 0 => 0
  | 1 => 1
  | n + 2 => shiftedWeightedFib w m (n + 1) + w (n + m) * shiftedWeightedFib w m n

/-- Pattern-matching unfolding of `shiftedWeightedFib`. -/
theorem shiftedWeightedFib_def {R : Type*} [Semiring R] (w : ℕ → R) (m n : ℕ) :
    shiftedWeightedFib w m n = match n with
      | 0 => 0
      | 1 => 1
      | k + 2 => shiftedWeightedFib w m (k + 1) + w (k + m) * shiftedWeightedFib w m k := by
  rcases n with _ | _ | k <;> rfl

/-- Base value $f_0^{(m)} = 0$. -/
@[simp, grind =]
theorem shiftedWeightedFib_zero {R : Type*} [Semiring R] (w : ℕ → R) (m : ℕ) :
    shiftedWeightedFib w m 0 = 0 := rfl

/-- Base value $f_1^{(m)} = 1$. -/
@[simp, grind =]
theorem shiftedWeightedFib_one {R : Type*} [Semiring R] (w : ℕ → R) (m : ℕ) :
    shiftedWeightedFib w m 1 = 1 := rfl

/-- Recurrence relation $f_{n + 2}^{(m)} = f_{n + 1}^{(m)} + w_{n + m} f_n^{(m)}$. -/
@[grind =]
theorem shiftedWeightedFib_add_two {R : Type*} [Semiring R] (w : ℕ → R) (m n : ℕ) :
    shiftedWeightedFib w m (n + 2) =
      shiftedWeightedFib w m (n + 1) + w (n + m) * shiftedWeightedFib w m n := rfl

/-- Explicit value $f_2^{(m)} = 1$. -/
@[simp]
theorem shiftedWeightedFib_two {R : Type*} [Semiring R] (w : ℕ → R) (m : ℕ) :
    shiftedWeightedFib w m 2 = 1 := by
  simp [shiftedWeightedFib_add_two]

/-- Shifted weighted Fibonacci numbers equal `weightedFib` on $k \mapsto w(k + m)$. -/
theorem shiftedWeightedFib_eq_weightedFib_shift {R : Type*} [Semiring R] (w : ℕ → R) (m n : ℕ) :
    shiftedWeightedFib w m n = weightedFib (fun k ↦ w (k + m)) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 => simp [shiftedWeightedFib_add_two, weightedFib_add_two, ih0, ih1]

/-- The $0$-shifted weighted Fibonacci numbers coincide with `weightedFib`. -/
@[simp]
theorem shiftedWeightedFib_zero_shift {R : Type*} [Semiring R] (w : ℕ → R) (n : ℕ) :
    shiftedWeightedFib w 0 n = weightedFib w n := by
  simp [shiftedWeightedFib_eq_weightedFib_shift]

end Recurrence

/-! ### Combinatorial Tiling Definitions, Faults, and Weighted Binomials -/

section Combinatorial

/-- Weight of a single tile `I : Finset ℕ`: a domino (`#I = 2`) covering $(i, i + 1)$ receives
weight $w_i$, and every other tile receives weight $1$. -/
@[expose] def tileWeight {R : Type*} [CommSemiring R] (w : ℕ → R) (I : Finset ℕ) : R :=
  if h : #I = 2 then w (I.min' (Finset.card_pos.mp (by omega))) else 1

/-- Definitional unfolding of `tileWeight`. -/
theorem tileWeight_def {R : Type*} [CommSemiring R] (w : ℕ → R) (I : Finset ℕ) :
    tileWeight w I = if h : #I = 2 then w (I.min' (Finset.card_pos.mp (by omega))) else 1 := rfl

/-- A square tile `{i}` has weight `1`. -/
@[simp, grind =]
theorem tileWeight_singleton {R : Type*} [CommSemiring R] (w : ℕ → R) (i : ℕ) :
    tileWeight w {i} = 1 := by
  simp [tileWeight_def]

/-- A domino tile `{i, i + 1}` covering $(i, i + 1)$ has weight `w i`. -/
@[simp, grind =]
theorem tileWeight_pair_succ {R : Type*} [CommSemiring R] (w : ℕ → R) (i : ℕ) :
    tileWeight w {i, i + 1} = w i := by
  have hcard : #({i, i + 1} : Finset ℕ) = 2 := Finset.card_pair (by omega)
  have hmin : ({i, i + 1} : Finset ℕ).min' (Finset.card_pos.mp (by omega)) = i := by
    refine le_antisymm (Finset.min'_le _ i (by simp)) (Finset.le_min' _ _ _ fun x hx ↦ ?_)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    omega
  simp only [tileWeight_def, hcard, ↓reduceDIte, hmin]

/-- A contiguous two-element interval `Finset.Icc i (i + 1)` has weight `w i`. -/
@[simp]
theorem tileWeight_Icc_two {R : Type*} [CommSemiring R] (w : ℕ → R) (i : ℕ) :
    tileWeight w (Finset.Icc i (i + 1)) = w i := by
  have heq : Finset.Icc i (i + 1) = {i, i + 1} := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
  rw [heq, tileWeight_pair_succ]

/-- Weight $W^f(T)$ of a board tiling `T : Finpartition (Finset.Icc 1 n)`. -/
@[expose] def tilingWeight {R : Type*} [CommSemiring R] (w : ℕ → R) {n : ℕ}
    (T : Finpartition (Finset.Icc 1 n)) : R :=
  ∏ I ∈ T.parts, tileWeight w I

/-- Definitional unfolding of `tilingWeight`. -/
theorem tilingWeight_def {R : Type*} [CommSemiring R] (w : ℕ → R) {n : ℕ}
    (T : Finpartition (Finset.Icc 1 n)) :
    tilingWeight w T = ∏ I ∈ T.parts, tileWeight w I := rfl

/-- Combinatorial definition of weighted Fibonacci numbers:
$f_0 = 0$ and $f_{n + 1} = \sum_{T_n} W^f(T_n)$ over all `{1, 2}`-board tilings of `[n]`. -/
@[expose] noncomputable def combWeightedFib {R : Type*} [CommSemiring R] (w : ℕ → R) : ℕ → R
  | 0 => 0
  | n + 1 => ∑ T ∈ Finpartition.boardTilings ({1, 2} : Set ℕ) n, tilingWeight w T

/-- Pattern-matching unfolding of `combWeightedFib`. -/
theorem combWeightedFib_def {R : Type*} [CommSemiring R] (w : ℕ → R) (n : ℕ) :
    combWeightedFib w n = match n with
      | 0 => 0
      | k + 1 => ∑ T ∈ Finpartition.boardTilings ({1, 2} : Set ℕ) k, tilingWeight w T := by
  cases n <;> rfl

/-- Base value $f_0 = 0$ in `combWeightedFib`. -/
@[simp, grind =]
theorem combWeightedFib_zero {R : Type*} [CommSemiring R] (w : ℕ → R) :
    combWeightedFib w 0 = 0 := rfl

/-- Total weight over `Finpartition.boardTilings ({1, 2} : Set ℕ) n` equals
`combWeightedFib w (n + 1)`. -/
theorem combWeightedFib_succ {R : Type*} [CommSemiring R] (w : ℕ → R) (n : ℕ) :
    combWeightedFib w (n + 1) =
      ∑ T ∈ Finpartition.boardTilings ({1, 2} : Set ℕ) n, tilingWeight w T := rfl

/-- The `{1, 2}`-board tilings of an $(m + n)$-board having no dominoes in the first $m$
positions (equivalently, singletons `{1}, ..., {m}` in `T.parts`). -/
@[expose] noncomputable def shiftedBoardTilings (m n : ℕ) :
    Finset (Finpartition (Finset.Icc 1 (m + n))) :=
  (Finpartition.boardTilings ({1, 2} : Set ℕ) (m + n)).filter fun T ↦
    (Finset.Icc 1 m).image (fun j ↦ ({j} : Finset ℕ)) ⊆ T.parts

/-- Definitional unfolding of `shiftedBoardTilings`. -/
theorem shiftedBoardTilings_def (m n : ℕ) :
    shiftedBoardTilings m n =
      (Finpartition.boardTilings ({1, 2} : Set ℕ) (m + n)).filter fun T ↦
        (Finset.Icc 1 m).image (fun j ↦ ({j} : Finset ℕ)) ⊆ T.parts := rfl

/-- Membership characterization for `shiftedBoardTilings`. -/
@[simp, grind =]
theorem mem_shiftedBoardTilings {m n : ℕ} {T : Finpartition (Finset.Icc 1 (m + n))} :
    T ∈ shiftedBoardTilings m n ↔
      T.IsBoardTiling ({1, 2} : Set ℕ) ∧ ∀ j ∈ Finset.Icc 1 m, ({j} : Finset ℕ) ∈ T.parts := by
  simp [shiftedBoardTilings_def, Finset.image_subset_iff]

/-- For $m = 0$, `shiftedBoardTilings 0 n` equals `Finpartition.boardTilings ({1, 2} : Set ℕ) n`
modulo `0 + n = n`. -/
theorem shiftedBoardTilings_zero (n : ℕ) :
    shiftedBoardTilings 0 n = Finpartition.boardTilings ({1, 2} : Set ℕ) (0 + n) := by
  ext T
  simp [mem_shiftedBoardTilings]

/-- Combinatorial definition of $m$-shifted weighted Fibonacci numbers: $0$ at index $0$, and
total weight of `shiftedBoardTilings m n` at index $n + 1$. -/
@[expose] noncomputable def combShiftedWeightedFib {R : Type*} [CommSemiring R] (w : ℕ → R)
    (m : ℕ) : ℕ → R
  | 0 => 0
  | n + 1 => ∑ T ∈ shiftedBoardTilings m n, tilingWeight w T

/-- Pattern-matching unfolding of `combShiftedWeightedFib`. -/
theorem combShiftedWeightedFib_def {R : Type*} [CommSemiring R] (w : ℕ → R) (m n : ℕ) :
    combShiftedWeightedFib w m n = match n with
      | 0 => 0
      | k + 1 => ∑ T ∈ shiftedBoardTilings m k, tilingWeight w T := by
  cases n <;> rfl

/-- Base value $0$ in `combShiftedWeightedFib`. -/
@[simp, grind =]
theorem combShiftedWeightedFib_zero {R : Type*} [CommSemiring R] (w : ℕ → R) (m : ℕ) :
    combShiftedWeightedFib w m 0 = 0 := rfl

/-- Successor formula for `combShiftedWeightedFib`. -/
theorem combShiftedWeightedFib_succ {R : Type*} [CommSemiring R] (w : ℕ → R) (m n : ℕ) :
    combShiftedWeightedFib w m (n + 1) = ∑ T ∈ shiftedBoardTilings m n, tilingWeight w T := rfl

/-- A tiling `T` has a fault at position $m$ if it does not include a domino covering $(m, m + 1)$.
-/
@[expose] def HasFaultAt {n : ℕ} (T : Finpartition (Finset.Icc 1 n)) (m : ℕ) : Prop :=
  ({m, m + 1} : Finset ℕ) ∉ T.parts

/-- Definitional unfolding of `HasFaultAt`. -/
theorem hasFaultAt_def {n : ℕ} (T : Finpartition (Finset.Icc 1 n)) (m : ℕ) :
    HasFaultAt T m = (({m, m + 1} : Finset ℕ) ∉ T.parts) := rfl

/-- Characterization of `HasFaultAt`. -/
@[simp, grind =]
theorem hasFaultAt_iff {n : ℕ} {T : Finpartition (Finset.Icc 1 n)} {m : ℕ} :
    HasFaultAt T m ↔ ({m, m + 1} : Finset ℕ) ∉ T.parts := Iff.rfl

/-- Number of dominoes (blocks of size $2$) in a board tiling `T`. -/
@[expose] def dominoCount {n : ℕ} (T : Finpartition (Finset.Icc 1 n)) : ℕ :=
  #(T.parts.filter fun I ↦ #I = 2)

/-- Definitional unfolding of `dominoCount`. -/
theorem dominoCount_def {n : ℕ} (T : Finpartition (Finset.Icc 1 n)) :
    dominoCount T = #(T.parts.filter fun I ↦ #I = 2) := rfl

/-- Weighted binomial coefficient $g_k^n$: the weighted sum of all `{1, 2}`-board tilings having
$n$ tiles total and exactly $k$ dominoes (hence board length $n + k$). -/
@[expose] noncomputable def weightedBinom {R : Type*} [CommSemiring R] (w : ℕ → R) (n k : ℕ) : R :=
  ∑ T ∈ (Finpartition.boardTilings ({1, 2} : Set ℕ) (n + k)).filter
    (fun T ↦ #T.parts = n ∧ dominoCount T = k), tilingWeight w T

/-- Definitional unfolding of `weightedBinom`. -/
theorem weightedBinom_def {R : Type*} [CommSemiring R] (w : ℕ → R) (n k : ℕ) :
    weightedBinom w n k =
      ∑ T ∈ (Finpartition.boardTilings ({1, 2} : Set ℕ) (n + k)).filter
        (fun T ↦ #T.parts = n ∧ dominoCount T = k), tilingWeight w T := rfl

/-- Integer-indexed weighted binomial coefficient $g_k^n$ extending `weightedBinom` by $0$ for
$k < 0$. -/
@[expose] noncomputable def weightedBinomInt {R : Type*} [CommSemiring R] (w : ℕ → R) (n : ℕ)
    (k : ℤ) : R :=
  if 0 ≤ k then weightedBinom w n k.toNat else 0

/-- Definitional unfolding of `weightedBinomInt`. -/
theorem weightedBinomInt_def {R : Type*} [CommSemiring R] (w : ℕ → R) (n : ℕ) (k : ℤ) :
    weightedBinomInt w n k = if 0 ≤ k then weightedBinom w n k.toNat else 0 := rfl

/-- On non-negative integers, `weightedBinomInt` coincides with `weightedBinom`. -/
@[simp]
theorem weightedBinomInt_natCast {R : Type*} [CommSemiring R] (w : ℕ → R) (n k : ℕ) :
    weightedBinomInt w n k = weightedBinom w n k := by
  simp [weightedBinomInt_def]

/-- On negative integers, `weightedBinomInt` evaluates to `0`. -/
theorem weightedBinomInt_of_neg {R : Type*} [CommSemiring R] (w : ℕ → R) (n : ℕ) {k : ℤ}
    (hk : k < 0) : weightedBinomInt w n k = 0 := by
  simp [weightedBinomInt_def, not_le.mpr hk]

end Combinatorial

end Papers.arxiv_2301_08016
