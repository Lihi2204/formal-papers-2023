module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes J Brust, Philip E Gill, "An
   $LDL^T$ Trust-Region Quasi-Newton Method", arXiv:2312.06884 (v1),
   https://arxiv.org/abs/2312.06884v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.SemidefLDLT
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.IsDiag

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Right-Acting Givens Elimination for Augmented `LDLᵀ` Rank-One Updates

Formalization of the augmented rank-one factorization identity, right-acting planar Givens
rotation elimination of the appended column, and concrete `Fin 2` counterexamples for the two
source discrepancies in Section 2.1 of Brust and Gill (`arXiv:2312.06884v1`). All results are
proved under standard Lean axioms.

## Main declarations

* `augLower`, `augDiag`, `isSymm_augDiag`, `augLower_mul_augDiag_mul_transpose`:
  augmented `n × (n + 1)` factor `[L | a]` and `(n + 1) × (n + 1)` diagonal matrix `diag(d, α)`
  realizing `L diag(d) Lᵀ + α a aᵀ = [L | a] diag(d, α) [L | a]ᵀ`.
* `rankOneGivensCos`, `rankOneGivensSin`, `rankOneGivens`, `augLowerStep`, `rankOneGivensProd`,
  `givensUpdatedLower`, `givensUpdatedMiddle`, `isLowerTriangular_givensUpdatedLower`,
  `isSymm_givensUpdatedMiddle`, `givens_rankOne_factorization`:
  orthogonal right-acting Givens rotations zeroing the last column of `[L | a]` while preserving
  lower triangularity of the leading `n × n` block, yielding
  `L diag(d) Lᵀ + α a aᵀ = L_next * M_next * L_nextᵀ` with symmetric `M_next`.
* `paperPrintedGivens`, `givens_paper_row_index_not_orthogonal`:
  concrete `2 × 2` nonsingular counterexample showing that using row `n` instead of row `j` in
  the off-diagonal Givens entry fails both orthogonality and column annihilation.
* `not_isDiag_givens_rankOne_leadingBlock`:
  concrete `2 × 2` positive-definite counterexample showing that `givensUpdatedMiddle L d a α`
  is generally not diagonal.

## Source correspondence

Corresponds to `arXiv:2312.06884v1` (`article.tex`), Section 2.1 (`\label{sec:updates}`,
lines 147–215):

* Equation `\label{eq:update}` and augmented identity (lines 150–159): `augLower`, `augDiag`,
  `augLower_mul_augDiag_mul_transpose`.
* Equations `\label{eq:recursion}` and `\label{eq:ldlup}` (lines 160–213): `rankOneGivens`,
  `augLowerStep`, `rankOneGivensProd`, `givensUpdatedLower`, `givensUpdatedMiddle`,
  `givens_rankOne_factorization`.

## Formalization Notes

* In `arXiv:2312.06884v1` (`article.tex`, Section 2.1, line 175), `Q_k^{(j)}(j, n + 1)` writes
  `\bar{L}_k^{(j)}(n, n + 1)` (row `n`) in place of `\bar{L}_k^{(j)}(j, n + 1)` (row `j`),
  failing orthogonality and column annihilation (`givens_paper_row_index_not_orthogonal`).
* In `arXiv:2312.06884v1` (`article.tex`, Section 2.1, lines 200–211), the
  leading `n × n` block of `Q_kᵀ diag(D_k, α_k) Q_k` is denoted `D_{k+1}` (reserved for diagonal
  matrices on line 142), which is generally non-diagonal (`not_isDiag_givens_rankOne_leadingBlock`).
-/

public section

namespace Papers.arxiv_2312_06884

open scoped Matrix

/-! ### 1. Augmented factorization identity -/

section AugmentedFactorization

variable {n : ℕ}

/-- Augmented `n × (n + 1)` matrix `[L | a]` formed by appending `a` to the right of `L`. -/
def augLower (L : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) : Matrix (Fin n) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦ Fin.lastCases (a i) (fun j' ↦ L i j') j

/-- Definitional formula for `augLower`. -/
theorem augLower_def (L : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) :
    augLower L a = Matrix.of fun i j ↦ Fin.lastCases (a i) (fun j' ↦ L i j') j := by rfl

@[simp, grind =] theorem augLower_apply_castSucc (L : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ)
    (i j : Fin n) : augLower L a i j.castSucc = L i j := by simp [augLower]

@[simp, grind =] theorem augLower_apply_last (L : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ)
    (i : Fin n) : augLower L a i (Fin.last n) = a i := by simp [augLower]

/-- Augmented `(n + 1) × (n + 1)` diagonal matrix `diag(d, α)`. -/
def augDiag (d : Fin n → ℝ) (α : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.diagonal (Fin.lastCases α d)

/-- Definitional formula for `augDiag`. -/
theorem augDiag_def (d : Fin n → ℝ) (α : ℝ) :
    augDiag d α = Matrix.diagonal (Fin.lastCases α d) := by rfl

@[simp, grind =] theorem augDiag_apply_castSucc_castSucc (d : Fin n → ℝ) (α : ℝ) (i j : Fin n) :
    augDiag d α i.castSucc j.castSucc = Matrix.diagonal d i j := by
  by_cases hij : i = j
  · subst hij; simp [augDiag]
  · have hij' : i.castSucc ≠ j.castSucc := fun h ↦ hij (Fin.castSucc_injective n h)
    simp [augDiag, Matrix.diagonal_apply_ne, hij, hij']

@[simp, grind =] theorem augDiag_apply_last_last (d : Fin n → ℝ) (α : ℝ) :
    augDiag d α (Fin.last n) (Fin.last n) = α := by simp [augDiag]

@[simp, grind =] theorem augDiag_apply_castSucc_last (d : Fin n → ℝ) (α : ℝ) (i : Fin n) :
    augDiag d α i.castSucc (Fin.last n) = 0 := by
  simp [augDiag, Matrix.diagonal_apply_ne, (Fin.castSucc_lt_last i).ne]

@[simp, grind =] theorem augDiag_apply_last_castSucc (d : Fin n → ℝ) (α : ℝ) (j : Fin n) :
    augDiag d α (Fin.last n) j.castSucc = 0 := by
  simp [augDiag, Matrix.diagonal_apply_ne, (Fin.castSucc_lt_last j).ne']

/-- The augmented diagonal matrix `diag(d, α)` is symmetric. -/
theorem isSymm_augDiag (d : Fin n → ℝ) (α : ℝ) : (augDiag d α).IsSymm := by
  exact Matrix.isSymm_diagonal _

/-- Augmented rank-one factorization identity:
`[L | a] diag(d, α) [L | a]ᵀ = L diag(d) Lᵀ + α a aᵀ`. -/
theorem augLower_mul_augDiag_mul_transpose (L : Matrix (Fin n) (Fin n) ℝ)
    (d a : Fin n → ℝ) (α : ℝ) :
    augLower L a * augDiag d α * (augLower L a)ᵀ =
      L * Matrix.diagonal d * Lᵀ + α • Matrix.vecMulVec a a := by
  ext i k
  rw [Matrix.mul_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul, Fin.sum_univ_castSucc]
  simp only [augDiag, Matrix.mul_diagonal, Matrix.transpose_apply, augLower_apply_castSucc,
    augLower_apply_last, Fin.lastCases_castSucc, Fin.lastCases_last]
  ring

end AugmentedFactorization

/-! ### 2. Right-acting Givens rotations eliminating the last column of `[L | a]` -/

section GivensRotations

/-- Cosine parameter `c(u, v) = u / √(u² + v²)` (with `c(0, 0) = 1`) for the right-acting Givens
rotation sending `(u, v)` to `(√(u² + v²), 0)`. -/
noncomputable def rankOneGivensCos (u v : ℝ) : ℝ :=
  if u = 0 ∧ v = 0 then 1 else u / Real.sqrt (u ^ 2 + v ^ 2)

/-- Definitional formula for `rankOneGivensCos`. -/
theorem rankOneGivensCos_def (u v : ℝ) :
    rankOneGivensCos u v = if u = 0 ∧ v = 0 then 1 else u / Real.sqrt (u ^ 2 + v ^ 2) := by rfl

@[simp, grind =] theorem rankOneGivensCos_zero_zero : rankOneGivensCos 0 0 = 1 := by
  simp [rankOneGivensCos]

/-- Sine parameter `s(u, v) = -v / √(u² + v²)` (with `s(0, 0) = 0`) for the right-acting Givens
rotation sending `(u, v)` to `(√(u² + v²), 0)`. -/
noncomputable def rankOneGivensSin (u v : ℝ) : ℝ :=
  if u = 0 ∧ v = 0 then 0 else -v / Real.sqrt (u ^ 2 + v ^ 2)

/-- Definitional formula for `rankOneGivensSin`. -/
theorem rankOneGivensSin_def (u v : ℝ) :
    rankOneGivensSin u v = if u = 0 ∧ v = 0 then 0 else -v / Real.sqrt (u ^ 2 + v ^ 2) := by rfl

@[simp, grind =] theorem rankOneGivensSin_zero_zero : rankOneGivensSin 0 0 = 0 := by
  simp [rankOneGivensSin]

private lemma sum_sq_pos_of_not_and_zero {u v : ℝ} (huv : ¬ (u = 0 ∧ v = 0)) :
    0 < u ^ 2 + v ^ 2 := by
  rcases not_and_or.mp huv with hu | hv
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hu) (sq_nonneg v)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg u) (sq_pos_of_ne_zero hv)

/-- Pythagorean identity `c(u, v)² + s(u, v)² = 1`. -/
theorem rankOneGivensCos_sq_add_sin_sq (u v : ℝ) :
    rankOneGivensCos u v ^ 2 + rankOneGivensSin u v ^ 2 = 1 := by
  by_cases huv : u = 0 ∧ v = 0
  · rcases huv with ⟨rfl, rfl⟩; simp
  · have hpos : 0 < u ^ 2 + v ^ 2 := sum_sq_pos_of_not_and_zero huv
    simp only [rankOneGivensCos, rankOneGivensSin, huv, ↓reduceIte]
    rw [div_pow, div_pow, neg_sq, ← add_div, Real.sq_sqrt hpos.le, div_self hpos.ne']

/-- First-coordinate action of the right-acting Givens rotation: `c u - s v = √(u² + v²)`. -/
theorem rankOneGivensCos_mul_sub_sin_mul (u v : ℝ) :
    rankOneGivensCos u v * u - rankOneGivensSin u v * v = Real.sqrt (u ^ 2 + v ^ 2) := by
  by_cases huv : u = 0 ∧ v = 0
  · rcases huv with ⟨rfl, rfl⟩; simp
  · have hpos : 0 < u ^ 2 + v ^ 2 := sum_sq_pos_of_not_and_zero huv
    have hrpos : 0 < Real.sqrt (u ^ 2 + v ^ 2) := Real.sqrt_pos.mpr hpos
    simp only [rankOneGivensCos, rankOneGivensSin, huv, ↓reduceIte]
    field_simp [hrpos.ne']
    nlinarith [Real.sq_sqrt hpos.le]

/-- Annihilation identity of the right-acting Givens rotation: `s u + c v = 0`. -/
theorem rankOneGivensSin_mul_add_cos_mul (u v : ℝ) :
    rankOneGivensSin u v * u + rankOneGivensCos u v * v = 0 := by
  by_cases huv : u = 0 ∧ v = 0
  · rcases huv with ⟨rfl, rfl⟩; simp
  · simp only [rankOneGivensCos, rankOneGivensSin, huv, ↓reduceIte]; ring

/-- Planar Givens rotation matrix on `Fin (n + 1)` acting on columns `j.castSucc` and `Fin.last n`
so that right-multiplication sends `(u, v)` to `(√(u² + v²), 0)`. -/
noncomputable def rankOneGivens (n : ℕ) (j : Fin n) (u v : ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.givensMatrix j.castSucc (Fin.last n) (rankOneGivensCos u v) (rankOneGivensSin u v)

/-- Definitional formula for `rankOneGivens`. -/
theorem rankOneGivens_def (n : ℕ) (j : Fin n) (u v : ℝ) :
    rankOneGivens n j u v =
      Matrix.givensMatrix j.castSucc (Fin.last n)
        (rankOneGivensCos u v) (rankOneGivensSin u v) := by rfl

/-- Every `rankOneGivens` rotation belongs to the real orthogonal group `unitaryGroup`. -/
theorem rankOneGivens_mem_unitaryGroup (n : ℕ) (j : Fin n) (u v : ℝ) :
    rankOneGivens n j u v ∈ Matrix.unitaryGroup (Fin (n + 1)) ℝ := by
  refine Matrix.givensMatrix_mem_unitaryGroup (Fin.castSucc_lt_last j).ne ?_
  simpa only [Real.norm_eq_abs, sq_abs] using rankOneGivensCos_sq_add_sin_sq u v

/-- Right orthogonality `Q * Qᵀ = 1` of `rankOneGivens`. -/
theorem rankOneGivens_mul_transpose (n : ℕ) (j : Fin n) (u v : ℝ) :
    rankOneGivens n j u v * (rankOneGivens n j u v)ᵀ = 1 := by
  have h := Matrix.mem_unitaryGroup_iff.mp (rankOneGivens_mem_unitaryGroup n j u v)
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h

/-- Left orthogonality `Qᵀ * Q = 1` of `rankOneGivens`. -/
theorem rankOneGivens_transpose_mul (n : ℕ) (j : Fin n) (u v : ℝ) :
    (rankOneGivens n j u v)ᵀ * rankOneGivens n j u v = 1 := by
  have h := Matrix.mem_unitaryGroup_iff'.mp (rankOneGivens_mem_unitaryGroup n j u v)
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h

/-- Every `rankOneGivens` rotation has determinant `1`. -/
theorem det_rankOneGivens (n : ℕ) (j : Fin n) (u v : ℝ) :
    (rankOneGivens n j u v).det = 1 := by
  refine Matrix.det_givensMatrix (Fin.castSucc_lt_last j).ne ?_
  simpa only [Real.norm_eq_abs, sq_abs] using rankOneGivensCos_sq_add_sin_sq u v

/-- Action of right-multiplying by `rankOneGivens n j u v` on column `j.castSucc`. -/
theorem mul_rankOneGivens_apply_self {m n : ℕ} (A : Matrix (Fin m) (Fin (n + 1)) ℝ)
    (j : Fin n) (u v : ℝ) (i : Fin m) :
    (A * rankOneGivens n j u v) i j.castSucc =
      rankOneGivensCos u v * A i j.castSucc - rankOneGivensSin u v * A i (Fin.last n) := by
  have hjl : j.castSucc ≠ Fin.last n := (Fin.castSucc_lt_last j).ne
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc, Finset.sum_eq_single j]
  · rw [rankOneGivens_def, Matrix.givensMatrix_apply_pp, Matrix.givensMatrix_apply_qp hjl,
      star_trivial]
    ring
  · intro k _ hkj
    have h1 : k.castSucc ≠ j.castSucc := fun h ↦ hkj (Fin.castSucc_injective n h)
    have h2 : k.castSucc ≠ Fin.last n := (Fin.castSucc_lt_last k).ne
    rw [rankOneGivens_def, Matrix.givensMatrix_apply_of_ne_row h1 h2]; simp [h1]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

/-- Action of right-multiplying by `rankOneGivens n j u v` on the last column `Fin.last n`. -/
theorem mul_rankOneGivens_apply_last {m n : ℕ} (A : Matrix (Fin m) (Fin (n + 1)) ℝ)
    (j : Fin n) (u v : ℝ) (i : Fin m) :
    (A * rankOneGivens n j u v) i (Fin.last n) =
      rankOneGivensSin u v * A i j.castSucc + rankOneGivensCos u v * A i (Fin.last n) := by
  have hjl : j.castSucc ≠ Fin.last n := (Fin.castSucc_lt_last j).ne
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc, Finset.sum_eq_single j]
  · rw [rankOneGivens_def, Matrix.givensMatrix_apply_pq hjl, Matrix.givensMatrix_apply_qq hjl,
      star_trivial]
    ring
  · intro k _ hkj
    have h1 : k.castSucc ≠ j.castSucc := fun h ↦ hkj (Fin.castSucc_injective n h)
    have h2 : k.castSucc ≠ Fin.last n := (Fin.castSucc_lt_last k).ne
    rw [rankOneGivens_def, Matrix.givensMatrix_apply_of_ne_row h1 h2]; simp [h2]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

/-- Columns other than `j.castSucc` and `Fin.last n` are unchanged by right-multiplying with
`rankOneGivens n j u v`. -/
theorem mul_rankOneGivens_apply_castSucc_of_ne {m n : ℕ} (A : Matrix (Fin m) (Fin (n + 1)) ℝ)
    {j k : Fin n} (hkj : k ≠ j) (u v : ℝ) (i : Fin m) :
    (A * rankOneGivens n j u v) i k.castSucc = A i k.castSucc := by
  have h1 : k.castSucc ≠ j.castSucc := fun h ↦ hkj (Fin.castSucc_injective n h)
  have h2 : k.castSucc ≠ Fin.last n := (Fin.castSucc_lt_last k).ne
  rw [Matrix.mul_apply, Finset.sum_eq_single k.castSucc]
  · rw [rankOneGivens_def, Matrix.givensMatrix_apply_of_ne_col h1 h2]; simp
  · intro r _ hrk
    rw [rankOneGivens_def, Matrix.givensMatrix_apply_of_ne_col h1 h2]; simp [hrk]
  · intro hk; exact False.elim (hk (Finset.mem_univ k.castSucc))

/-- Right-multiplying `A` by `rankOneGivens n j (A i j.castSucc) (A i (Fin.last n))` replaces the
`(i, j.castSucc)` entry by `√((A i j.castSucc)² + (A i (Fin.last n))²)`. -/
theorem mul_rankOneGivens_apply_elim_self {m n : ℕ} (A : Matrix (Fin m) (Fin (n + 1)) ℝ)
    (j : Fin n) (i : Fin m) :
    (A * rankOneGivens n j (A i j.castSucc) (A i (Fin.last n))) i j.castSucc =
      Real.sqrt (A i j.castSucc ^ 2 + A i (Fin.last n) ^ 2) := by
  rw [mul_rankOneGivens_apply_self, rankOneGivensCos_mul_sub_sin_mul]

/-- Right-multiplying `A` by `rankOneGivens n j (A i j.castSucc) (A i (Fin.last n))` annihilates
the `(i, Fin.last n)` entry. -/
theorem mul_rankOneGivens_apply_elim_last {m n : ℕ} (A : Matrix (Fin m) (Fin (n + 1)) ℝ)
    (j : Fin n) (i : Fin m) :
    (A * rankOneGivens n j (A i j.castSucc) (A i (Fin.last n))) i (Fin.last n) = 0 := by
  rw [mul_rankOneGivens_apply_last, rankOneGivensSin_mul_add_cos_mul]

variable {n : ℕ}

/-- Step-by-step Givens elimination sequence on `[L | a]`: starting from `augLower L a` at `k = 0`,
step `k < n` right-multiplies by the Givens rotation eliminating entry `(k, n)` against `(k, k)`. -/
noncomputable def augLowerStep (L : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) :
    ℕ → Matrix (Fin n) (Fin (n + 1)) ℝ
  | 0 => augLower L a
  | k + 1 =>
    if hk : k < n then
      let prev := augLowerStep L a k
      let j : Fin n := ⟨k, hk⟩
      prev * rankOneGivens n j (prev j j.castSucc) (prev j (Fin.last n))
    else
      augLowerStep L a k

@[simp, grind =] theorem augLowerStep_zero (L : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) :
    augLowerStep L a 0 = augLower L a := by rfl

/-- Recursive step formula for `augLowerStep` when `k < n`. -/
theorem augLowerStep_succ_of_lt (L : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ)
    {k : ℕ} (hk : k < n) :
    augLowerStep L a (k + 1) =
      augLowerStep L a k *
        rankOneGivens n ⟨k, hk⟩
          (augLowerStep L a k ⟨k, hk⟩ (⟨k, hk⟩ : Fin n).castSucc)
          (augLowerStep L a k ⟨k, hk⟩ (Fin.last n)) := by
  simp [augLowerStep, hk]

/-- Stabilization of `augLowerStep` for `k ≥ n`. -/
theorem augLowerStep_succ_of_le (L : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ)
    {k : ℕ} (hk : n ≤ k) :
    augLowerStep L a (k + 1) = augLowerStep L a k := by
  simp [augLowerStep, Nat.not_lt.mpr hk]

/-- Accumulated right-acting orthogonal Givens product `Q^{(1)} ⋯ Q^{(k)}` associated with
`augLowerStep L a k`. -/
noncomputable def rankOneGivensProd (L : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) :
    ℕ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ
  | 0 => 1
  | k + 1 =>
    if hk : k < n then
      let prev := augLowerStep L a k
      let j : Fin n := ⟨k, hk⟩
      rankOneGivensProd L a k * rankOneGivens n j (prev j j.castSucc) (prev j (Fin.last n))
    else
      rankOneGivensProd L a k

@[simp, grind =] theorem rankOneGivensProd_zero (L : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) :
    rankOneGivensProd L a 0 = 1 := by rfl

/-- Recursive step formula for `rankOneGivensProd` when `k < n`. -/
theorem rankOneGivensProd_succ_of_lt (L : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ)
    {k : ℕ} (hk : k < n) :
    rankOneGivensProd L a (k + 1) =
      rankOneGivensProd L a k *
        rankOneGivens n ⟨k, hk⟩
          (augLowerStep L a k ⟨k, hk⟩ (⟨k, hk⟩ : Fin n).castSucc)
          (augLowerStep L a k ⟨k, hk⟩ (Fin.last n)) := by
  simp [rankOneGivensProd, hk]

/-- Stabilization of `rankOneGivensProd` for `k ≥ n`. -/
theorem rankOneGivensProd_succ_of_le (L : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ)
    {k : ℕ} (hk : n ≤ k) :
    rankOneGivensProd L a (k + 1) = rankOneGivensProd L a k := by
  simp [rankOneGivensProd, Nat.not_lt.mpr hk]

/-- Every accumulated product `rankOneGivensProd L a k` belongs to the orthogonal group. -/
theorem rankOneGivensProd_mem_unitaryGroup (L : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) (k : ℕ) :
    rankOneGivensProd L a k ∈ Matrix.unitaryGroup (Fin (n + 1)) ℝ := by
  induction k with
  | zero => exact Submonoid.one_mem _
  | succ k ih =>
    by_cases hk : k < n
    · rw [rankOneGivensProd_succ_of_lt L a hk]
      exact Submonoid.mul_mem _ ih (rankOneGivens_mem_unitaryGroup n ⟨k, hk⟩ _ _)
    · rw [rankOneGivensProd_succ_of_le L a (Nat.le_of_not_lt hk)]; exact ih

/-- Right orthogonality `Q * Qᵀ = 1` of the accumulated Givens product. -/
theorem rankOneGivensProd_mul_transpose (L : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) (k : ℕ) :
    rankOneGivensProd L a k * (rankOneGivensProd L a k)ᵀ = 1 := by
  have h := Matrix.mem_unitaryGroup_iff.mp (rankOneGivensProd_mem_unitaryGroup L a k)
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h

/-- Left orthogonality `Qᵀ * Q = 1` of the accumulated Givens product. -/
theorem rankOneGivensProd_transpose_mul (L : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) (k : ℕ) :
    (rankOneGivensProd L a k)ᵀ * rankOneGivensProd L a k = 1 := by
  have h := Matrix.mem_unitaryGroup_iff'.mp (rankOneGivensProd_mem_unitaryGroup L a k)
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h

/-- Every accumulated Givens product has determinant `1`. -/
theorem det_rankOneGivensProd (L : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) (k : ℕ) :
    (rankOneGivensProd L a k).det = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hk : k < n
    · rw [rankOneGivensProd_succ_of_lt L a hk, Matrix.det_mul, ih, det_rankOneGivens, one_mul]
    · rw [rankOneGivensProd_succ_of_le L a (Nat.le_of_not_lt hk)]; exact ih

/-- Matrix-product characterization of the elimination step:
`augLowerStep L a k = augLower L a * rankOneGivensProd L a k`. -/
theorem augLowerStep_eq_augLower_mul_rankOneGivensProd (L : Matrix (Fin n) (Fin n) ℝ)
    (a : Fin n → ℝ) (k : ℕ) :
    augLowerStep L a k = augLower L a * rankOneGivensProd L a k := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hk : k < n
    · rw [augLowerStep_succ_of_lt L a hk, rankOneGivensProd_succ_of_lt L a hk, ih, Matrix.mul_assoc]
    · rw [augLowerStep_succ_of_le L a (Nat.le_of_not_lt hk),
        rankOneGivensProd_succ_of_le L a (Nat.le_of_not_lt hk), ih]

private lemma augLowerStep_invariants {L : Matrix (Fin n) (Fin n) ℝ} (hL : L.IsLowerTriangular)
    (a : Fin n → ℝ) (k : ℕ) :
    ((augLowerStep L a k).submatrix id Fin.castSucc).IsLowerTriangular ∧
      ∀ i : Fin n, (i : ℕ) < k → augLowerStep L a k i (Fin.last n) = 0 := by
  induction k with
  | zero =>
    refine ⟨fun i j hij ↦ ?_, fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩
    simpa [Matrix.submatrix_apply] using hL hij
  | succ k ih =>
    rcases ih with ⟨htri, hlast⟩
    by_cases hk : k < n
    · set j : Fin n := ⟨k, hk⟩
      have hstep := augLowerStep_succ_of_lt L a hk
      refine ⟨fun i m him ↦ ?_, fun i hi ↦ ?_⟩
      · simp only [Matrix.submatrix_apply, id_eq]; rw [hstep]
        by_cases hmj : m = j
        · rw [hmj, mul_rankOneGivens_apply_self]
          have hij : i < j := hmj ▸ him
          have h1 : augLowerStep L a k i j.castSucc = 0 := htri hij
          rw [h1, hlast i hij]; ring
        · rw [mul_rankOneGivens_apply_castSucc_of_ne _ hmj]; exact htri him
      · rw [hstep]
        by_cases hik : (i : ℕ) < k
        · rw [mul_rankOneGivens_apply_last]
          have hij : i < j := hik
          have h1 : augLowerStep L a k i j.castSucc = 0 := htri hij
          rw [h1, hlast i hik]; ring
        · have hij : i = j := Fin.ext (show (i : ℕ) = k by omega)
          rw [hij]; exact mul_rankOneGivens_apply_elim_last (augLowerStep L a k) j j
    · have hle : n ≤ k := Nat.le_of_not_lt hk
      rw [augLowerStep_succ_of_le L a hle]
      exact ⟨htri, fun i _ ↦ hlast i (lt_of_lt_of_le i.2 hle)⟩

/-- When `L` is lower triangular, the leading `n × n` block of `augLowerStep L a k` remains lower
triangular at every step `k`. -/
theorem isLowerTriangular_submatrix_augLowerStep {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : L.IsLowerTriangular) (a : Fin n → ℝ) (k : ℕ) :
    ((augLowerStep L a k).submatrix id Fin.castSucc).IsLowerTriangular :=
  (augLowerStep_invariants hL a k).1

/-- When `L` is lower triangular, `augLowerStep L a k i (Fin.last n) = 0` for all `i < k`. -/
theorem augLowerStep_apply_last_eq_zero_of_lt {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : L.IsLowerTriangular) (a : Fin n → ℝ) {k : ℕ} {i : Fin n} (hi : (i : ℕ) < k) :
    augLowerStep L a k i (Fin.last n) = 0 :=
  (augLowerStep_invariants hL a k).2 i hi

/-- After `n` Givens rotations, the entire last column of `augLowerStep L a n` vanishes. -/
theorem augLowerStep_last_eq_zero {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : L.IsLowerTriangular) (a : Fin n → ℝ) (i : Fin n) :
    augLowerStep L a n i (Fin.last n) = 0 :=
  augLowerStep_apply_last_eq_zero_of_lt hL a i.2

/-- Leading `n × n` block `L_next` extracted from `augLowerStep L a n`. -/
noncomputable def givensUpdatedLower (L : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (augLowerStep L a n).submatrix id Fin.castSucc

/-- Definitional formula for `givensUpdatedLower`. -/
theorem givensUpdatedLower_def (L : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) :
    givensUpdatedLower L a = (augLowerStep L a n).submatrix id Fin.castSucc := by rfl

@[simp, grind =] theorem givensUpdatedLower_apply (L : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ)
    (i j : Fin n) : givensUpdatedLower L a i j = augLowerStep L a n i j.castSucc := by rfl

/-- Leading `n × n` block `M_next` of `Qᵀ diag(d, α) Q`, where `Q = rankOneGivensProd L a n`. -/
noncomputable def givensUpdatedMiddle (L : Matrix (Fin n) (Fin n) ℝ) (d a : Fin n → ℝ) (α : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ((rankOneGivensProd L a n)ᵀ * augDiag d α * rankOneGivensProd L a n).submatrix
    Fin.castSucc Fin.castSucc

/-- Definitional formula for `givensUpdatedMiddle`. -/
theorem givensUpdatedMiddle_def (L : Matrix (Fin n) (Fin n) ℝ) (d a : Fin n → ℝ) (α : ℝ) :
    givensUpdatedMiddle L d a α =
      ((rankOneGivensProd L a n)ᵀ * augDiag d α * rankOneGivensProd L a n).submatrix
        Fin.castSucc Fin.castSucc := by rfl

@[simp, grind =] theorem givensUpdatedMiddle_apply (L : Matrix (Fin n) (Fin n) ℝ)
    (d a : Fin n → ℝ) (α : ℝ) (i j : Fin n) :
    givensUpdatedMiddle L d a α i j =
      ((rankOneGivensProd L a n)ᵀ * augDiag d α * rankOneGivensProd L a n)
        i.castSucc j.castSucc := by rfl

/-- When `L` is lower triangular, `givensUpdatedLower L a` is lower triangular. -/
theorem isLowerTriangular_givensUpdatedLower {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : L.IsLowerTriangular) (a : Fin n → ℝ) : (givensUpdatedLower L a).IsLowerTriangular := by
  exact isLowerTriangular_submatrix_augLowerStep hL a n

/-- The leading `n × n` middle block `givensUpdatedMiddle L d a α` is symmetric. -/
theorem isSymm_givensUpdatedMiddle (L : Matrix (Fin n) (Fin n) ℝ) (d a : Fin n → ℝ) (α : ℝ) :
    (givensUpdatedMiddle L d a α).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, givensUpdatedMiddle_apply]
  have hsym : ((rankOneGivensProd L a n)ᵀ * augDiag d α * rankOneGivensProd L a n).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      (isSymm_augDiag d α).eq, Matrix.mul_assoc]
  exact hsym.apply i.castSucc j.castSucc

/-- Exact Givens rank-one factorization identity:
`L diag(d) Lᵀ + α a aᵀ = L_next * M_next * L_nextᵀ`, where `L_next = givensUpdatedLower L a` is
lower triangular and `M_next = givensUpdatedMiddle L d a α` is symmetric. -/
theorem givens_rankOne_factorization {L : Matrix (Fin n) (Fin n) ℝ} (hL : L.IsLowerTriangular)
    (d a : Fin n → ℝ) (α : ℝ) :
    L * Matrix.diagonal d * Lᵀ + α • Matrix.vecMulVec a a =
      givensUpdatedLower L a * givensUpdatedMiddle L d a α * (givensUpdatedLower L a)ᵀ := by
  set Q := rankOneGivensProd L a n
  set B := augLowerStep L a n
  set M := Qᵀ * augDiag d α * Q
  have hQ : Q * Qᵀ = 1 := rankOneGivensProd_mul_transpose L a n
  have hB : B = augLower L a * Q := augLowerStep_eq_augLower_mul_rankOneGivensProd L a n
  have hfull : L * Matrix.diagonal d * Lᵀ + α • Matrix.vecMulVec a a = B * M * Bᵀ := by
    calc L * Matrix.diagonal d * Lᵀ + α • Matrix.vecMulVec a a
        = augLower L a * augDiag d α * (augLower L a)ᵀ :=
          (augLower_mul_augDiag_mul_transpose L d a α).symm
      _ = augLower L a * (Q * Qᵀ) * augDiag d α * (Q * Qᵀ) * (augLower L a)ᵀ := by
          simp only [hQ, Matrix.mul_one]
      _ = (augLower L a * Q) * (Qᵀ * augDiag d α * Q) * (augLower L a * Q)ᵀ := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = B * M * Bᵀ := by rw [← hB]
  rw [hfull]
  ext i k
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_castSucc]
  have hlast_k : B k (Fin.last n) = 0 := augLowerStep_last_eq_zero hL a k
  simp only [Matrix.transpose_apply, hlast_k, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hlast_i : B i (Fin.last n) = 0 := augLowerStep_last_eq_zero hL a i
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_castSucc, hlast_i, zero_mul, add_zero]
  rfl

end GivensRotations

/-! ### 3. Concrete `Fin 2` counterexamples for Givens index and diagonality claims -/

section GivensCounterexamples

/-- Variant of the planar Givens matrix in which the off-diagonal sine parameter uses the last row
entry `Lbar ⟨n - 1, _⟩ (Fin.last n)` rather than row `j`. -/
noncomputable def paperPrintedGivens (n : ℕ) [NeZero n] (j : Fin n)
    (Lbar : Matrix (Fin n) (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  let rLast : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  let u := Lbar j j.castSucc
  let v := Lbar j (Fin.last n)
  let vLast := Lbar rLast (Fin.last n)
  Matrix.givensMatrix j.castSucc (Fin.last n)
    (u / Real.sqrt (u ^ 2 + v ^ 2)) (-vLast / Real.sqrt (u ^ 2 + vLast ^ 2))

/-- Definitional formula for `paperPrintedGivens`. -/
theorem paperPrintedGivens_def (n : ℕ) [NeZero n] (j : Fin n)
    (Lbar : Matrix (Fin n) (Fin (n + 1)) ℝ) :
    paperPrintedGivens n j Lbar =
      let rLast : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
      let u := Lbar j j.castSucc
      let v := Lbar j (Fin.last n)
      let vLast := Lbar rLast (Fin.last n)
      Matrix.givensMatrix j.castSucc (Fin.last n)
        (u / Real.sqrt (u ^ 2 + v ^ 2)) (-vLast / Real.sqrt (u ^ 2 + vLast ^ 2)) := by rfl

/-- Concrete `2 × 2` nonsingular counterexample (`L = 1`, `a = ![1, 2]`, `j = 0`) showing that
forming the off-diagonal Givens entry from the last row entry `Lbar 1 2` instead of `Lbar 0 2`
yields `Q_printed * Q_printedᵀ ≠ 1` and `(augLower L a * Q_printed) 0 (Fin.last 2) ≠ 0`, whereas
`rankOneGivens 2 0 1 1` is orthogonal and annihilates entry `(0, 2)`. -/
theorem givens_paper_row_index_not_orthogonal :
    let L : Matrix (Fin 2) (Fin 2) ℝ := 1
    let a : Fin 2 → ℝ := ![1, 2]
    let Lbar := augLower L a
    let Q_printed := paperPrintedGivens 2 0 Lbar
    let Q_corr := rankOneGivens 2 0 1 1
    L.IsUnitLowerTriangular ∧
      Q_printed * Q_printedᵀ ≠ 1 ∧
      (Lbar * Q_printed) 0 (Fin.last 2) ≠ 0 ∧
      Q_corr * Q_corrᵀ = 1 ∧
      (Lbar * Q_corr) 0 (Fin.last 2) = 0 := by
  intro L a Lbar Q_printed Q_corr
  have hL : L.IsUnitLowerTriangular := Matrix.isUnitLowerTriangular_one
  set c : ℝ := 1 / Real.sqrt 2
  set s : ℝ := -2 / Real.sqrt 5
  have h00 : Lbar 0 (0 : Fin 2).castSucc = 1 := by
    dsimp only [Lbar]; rw [augLower_apply_castSucc]; simp [L]
  have h01 : Lbar 0 (1 : Fin 2).castSucc = 0 := by
    dsimp only [Lbar]; rw [augLower_apply_castSucc]; simp [L]
  have h02 : Lbar 0 (Fin.last 2) = 1 := by
    dsimp only [Lbar]; rw [augLower_apply_last]; simp [a]
  have h12 : Lbar ⟨2 - 1, Nat.sub_lt (NeZero.pos 2) Nat.one_pos⟩ (Fin.last 2) = 2 := by
    change augLower L a 1 (Fin.last 2) = 2; rw [augLower_apply_last]; simp [a]
  have hQp : Q_printed = Matrix.givensMatrix (0 : Fin 2).castSucc (Fin.last 2) c s := by
    simp only [Q_printed, paperPrintedGivens_def, h00, h02, h12]
    congr 1 <;> norm_num [c, s]
  have hQ00 : Q_printed 0 0 = c := by
    rw [hQp]; exact Matrix.givensMatrix_apply_pp (0 : Fin 2).castSucc (Fin.last 2) c s
  have hQ01 : Q_printed 0 1 = 0 := by
    rw [hQp, Matrix.givensMatrix_apply_of_ne_col (by decide) (by decide)]; simp
  have hQ02 : Q_printed 0 (Fin.last 2) = s := by
    rw [hQp]; exact Matrix.givensMatrix_apply_pq (by decide : (0 : Fin 2).castSucc ≠ Fin.last 2) c s
  have hQ12 : Q_printed 1 (Fin.last 2) = 0 := by
    rw [hQp, Matrix.givensMatrix_apply_of_ne_row (by decide) (by decide)]; simp
  have hQ22 : Q_printed (Fin.last 2) (Fin.last 2) = c := by
    rw [hQp, Matrix.givensMatrix_apply_qq (by decide : (0 : Fin 2).castSucc ≠ Fin.last 2),
      star_trivial]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hnot_orth : Q_printed * Q_printedᵀ ≠ 1 := by
    intro horth
    have hentry := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 0) horth
    rw [Matrix.mul_apply, Fin.sum_univ_three] at hentry
    change Q_printed 0 0 * Q_printed 0 0 + Q_printed 0 1 * Q_printed 0 1 +
        Q_printed 0 (Fin.last 2) * Q_printed 0 (Fin.last 2) = 1 at hentry
    rw [hQ00, hQ01, hQ02] at hentry
    have hcs : c * c + 0 * 0 + s * s = 13 / 10 := by
      calc c * c + 0 * 0 + s * s = (1 / Real.sqrt 2) ^ 2 + (-2 / Real.sqrt 5) ^ 2 := by ring
        _ = 1 / Real.sqrt 2 ^ 2 + 4 / Real.sqrt 5 ^ 2 := by rw [div_pow, div_pow]; norm_num
        _ = 13 / 10 := by rw [hsq2, hsq5]; norm_num
    linarith
  have hnot_ann : (Lbar * Q_printed) 0 (Fin.last 2) ≠ 0 := by
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    change Lbar 0 (0 : Fin 2).castSucc * Q_printed 0 (Fin.last 2) +
        Lbar 0 (1 : Fin 2).castSucc * Q_printed 1 (Fin.last 2) +
        Lbar 0 (Fin.last 2) * Q_printed (Fin.last 2) (Fin.last 2) ≠ 0
    rw [h00, h01, h02, hQ02, hQ12, hQ22]
    intro hzero
    dsimp only [c, s] at hzero
    have heq : 1 / Real.sqrt 2 = 2 / Real.sqrt 5 := by linear_combination hzero
    have heq_sq := congrArg (fun x : ℝ ↦ x ^ 2) heq
    simp only [div_pow, one_pow, hsq2, hsq5] at heq_sq
    norm_num at heq_sq
  have hcorr_orth : Q_corr * Q_corrᵀ = 1 := rankOneGivens_mul_transpose 2 0 1 1
  have hcorr_ann : (Lbar * Q_corr) 0 (Fin.last 2) = 0 := by
    simpa only [Q_corr, h00, h02] using mul_rankOneGivens_apply_elim_last Lbar 0 0
  exact ⟨hL, hnot_orth, hnot_ann, hcorr_orth, hcorr_ann⟩

/-- Concrete `2 × 2` positive-definite counterexample (`L = 1`, `d = ![1, 2]`, `a = ![1, 1]`,
`α = 3`) showing that the leading `n × n` block `givensUpdatedMiddle L d a α` of
`Qᵀ diag(d, α) Q` is not diagonal in general. -/
theorem not_isDiag_givens_rankOne_leadingBlock :
    let L : Matrix (Fin 2) (Fin 2) ℝ := 1
    let d : Fin 2 → ℝ := ![1, 2]
    let a : Fin 2 → ℝ := ![1, 1]
    let α : ℝ := 3
    L.IsUnitLowerTriangular ∧
      (L * Matrix.diagonal d * Lᵀ).PosDef ∧
      givensUpdatedMiddle L d a α 0 1 ≠ 0 ∧
      ¬ (givensUpdatedMiddle L d a α).IsDiag := by
  intro L d a α
  have hPD : (L * Matrix.diagonal d * Lᵀ).PosDef := by
    rw [show L * Matrix.diagonal d * Lᵀ = Matrix.diagonal d by simp [L], Matrix.posDef_diagonal_iff]
    intro i; fin_cases i <;> norm_num [d]
  have hA0_00 : augLower L a 0 (0 : Fin 2).castSucc = 1 := by
    rw [augLower_apply_castSucc]; simp [L]
  have hA0_02 : augLower L a 0 (Fin.last 2) = 1 := by
    rw [augLower_apply_last]; simp [a]
  have hstep1 : augLowerStep L a 1 = augLower L a * rankOneGivens 2 0 1 1 := by
    have h := augLowerStep_succ_of_lt L a (k := 0) (by decide)
    rw [augLowerStep_zero, show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, hA0_00, hA0_02] at h
    exact h
  have hA1_11 : augLowerStep L a 1 1 (1 : Fin 2).castSucc = 1 := by
    rw [hstep1, mul_rankOneGivens_apply_castSucc_of_ne (j := 0) (k := 1) _ (by decide),
      augLower_apply_castSucc]; simp [L]
  have hA1_12 : augLowerStep L a 1 1 (Fin.last 2) = 1 / Real.sqrt 2 := by
    rw [hstep1, mul_rankOneGivens_apply_last]
    have hne : ¬ ((1 : ℝ) = 0 ∧ (1 : ℝ) = 0) := by norm_num
    simp only [augLower_apply_castSucc, augLower_apply_last, rankOneGivensCos, rankOneGivensSin,
      hne, ↓reduceIte, L, a]; norm_num
  have hQ : rankOneGivensProd L a 2 =
      rankOneGivens 2 0 1 1 * rankOneGivens 2 1 1 (1 / Real.sqrt 2) := by
    have h1 := rankOneGivensProd_succ_of_lt L a (k := 0) (by decide)
    rw [augLowerStep_zero, rankOneGivensProd_zero, Matrix.one_mul,
      show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, hA0_00, hA0_02] at h1
    have h2 := rankOneGivensProd_succ_of_lt L a (k := 1) (by decide)
    change rankOneGivensProd L a (1 + 1) = _
    rw [h2, h1, show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, hA1_11, hA1_12]
  set c₀ := rankOneGivensCos 1 1
  set s₀ := rankOneGivensSin 1 1
  set c₁ := rankOneGivensCos 1 (1 / Real.sqrt 2)
  set s₁ := rankOneGivensSin 1 (1 / Real.sqrt 2)
  have hc₀ : c₀ = 1 / Real.sqrt 2 := by
    simp only [c₀, rankOneGivensCos]
    rw [ite_eq_right_iff.mpr fun h ↦ by norm_num at h]; norm_num
  have hs₀ : s₀ = -1 / Real.sqrt 2 := by
    simp only [s₀, rankOneGivensSin]
    rw [ite_eq_right_iff.mpr fun h ↦ by norm_num at h]; norm_num
  have hs₁_neg : s₁ < 0 := by
    simp only [s₁, rankOneGivensSin]
    rw [ite_eq_right_iff.mpr fun h ↦ by norm_num at h]
    exact div_neg_of_neg_of_pos (by linarith [show 0 < 1 / Real.sqrt 2 by positivity])
      (Real.sqrt_pos.mpr (by positivity))
  have hG0_00 : rankOneGivens 2 0 1 1 (0 : Fin 2).castSucc (0 : Fin 2).castSucc = c₀ :=
    Matrix.givensMatrix_apply_pp (0 : Fin 2).castSucc (Fin.last 2) c₀ s₀
  have hG0_02 : rankOneGivens 2 0 1 1 (0 : Fin 2).castSucc (Fin.last 2) = s₀ :=
    Matrix.givensMatrix_apply_pq (by decide : (0 : Fin 2).castSucc ≠ Fin.last 2) c₀ s₀
  have hG0_20 : rankOneGivens 2 0 1 1 (Fin.last 2) (0 : Fin 2).castSucc = -s₀ := by
    rw [rankOneGivens_def,
      Matrix.givensMatrix_apply_qp (by decide : (0 : Fin 2).castSucc ≠ Fin.last 2), star_trivial]
  have hG0_22 : rankOneGivens 2 0 1 1 (Fin.last 2) (Fin.last 2) = c₀ := by
    rw [rankOneGivens_def,
      Matrix.givensMatrix_apply_qq (by decide : (0 : Fin 2).castSucc ≠ Fin.last 2), star_trivial]
  have hQ_00 : rankOneGivensProd L a 2 (0 : Fin 2).castSucc (0 : Fin 2).castSucc = c₀ := by
    rw [hQ, mul_rankOneGivens_apply_castSucc_of_ne _ (by decide : (0 : Fin 2) ≠ 1), hG0_00]
  have hQ_10 : rankOneGivensProd L a 2 (1 : Fin 2).castSucc (0 : Fin 2).castSucc = 0 := by
    rw [hQ, mul_rankOneGivens_apply_castSucc_of_ne _ (by decide : (0 : Fin 2) ≠ 1),
      rankOneGivens_def, Matrix.givensMatrix_apply_of_ne_row (by decide) (by decide)]; simp
  have hQ_20 : rankOneGivensProd L a 2 (Fin.last 2) (0 : Fin 2).castSucc = -s₀ := by
    rw [hQ, mul_rankOneGivens_apply_castSucc_of_ne _ (by decide : (0 : Fin 2) ≠ 1), hG0_20]
  have hQ_01 : rankOneGivensProd L a 2 (0 : Fin 2).castSucc (1 : Fin 2).castSucc = -s₀ * s₁ := by
    have h01 : rankOneGivens 2 0 1 1 (0 : Fin 2).castSucc (1 : Fin 2).castSucc = 0 := by
      rw [rankOneGivens_def, Matrix.givensMatrix_apply_of_ne_col (by decide) (by decide)]; simp
    rw [hQ, mul_rankOneGivens_apply_self, h01, hG0_02]; ring
  have hQ_11 : rankOneGivensProd L a 2 (1 : Fin 2).castSucc (1 : Fin 2).castSucc = c₁ := by
    have h11 : rankOneGivens 2 0 1 1 (1 : Fin 2).castSucc (1 : Fin 2).castSucc = 1 := by
      rw [rankOneGivens_def, Matrix.givensMatrix_apply_of_ne_row (by decide) (by decide)]; simp
    have h12 : rankOneGivens 2 0 1 1 (1 : Fin 2).castSucc (Fin.last 2) = 0 := by
      rw [rankOneGivens_def, Matrix.givensMatrix_apply_of_ne_row (by decide) (by decide)]; simp
    rw [hQ, mul_rankOneGivens_apply_self, h11, h12]; ring
  have hQ_21 : rankOneGivensProd L a 2 (Fin.last 2) (1 : Fin 2).castSucc = -c₀ * s₁ := by
    have h21 : rankOneGivens 2 0 1 1 (Fin.last 2) (1 : Fin 2).castSucc = 0 := by
      rw [rankOneGivens_def, Matrix.givensMatrix_apply_of_ne_col (by decide) (by decide)]; simp
    rw [hQ, mul_rankOneGivens_apply_self, h21, hG0_22]; ring
  have hM01 : givensUpdatedMiddle L d a α 0 1 = -s₁ := by
    rw [givensUpdatedMiddle_apply, Matrix.mul_apply, Fin.sum_univ_castSucc, Fin.sum_univ_two]
    simp only [augDiag_def, Matrix.mul_diagonal, Matrix.transpose_apply, Fin.lastCases_castSucc,
      Fin.lastCases_last]
    rw [hQ_00, hQ_10, hQ_20, hQ_01, hQ_11, hQ_21, show d 0 = 1 from rfl, show d 1 = 2 from rfl,
      show α = 3 from rfl, hc₀, hs₀]
    field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hne01 : givensUpdatedMiddle L d a α 0 1 ≠ 0 := by rw [hM01]; linarith
  exact ⟨Matrix.isUnitLowerTriangular_one, hPD, hne01, fun hdiag ↦ hne01 (hdiag (by decide))⟩

end GivensCounterexamples

end Papers.arxiv_2312_06884

end
