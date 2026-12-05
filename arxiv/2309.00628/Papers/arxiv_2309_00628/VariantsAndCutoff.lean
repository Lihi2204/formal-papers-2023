module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. S. O. Poloi, T. O. Quinelato,
   "Algoritmos para Multiplicação Matricial", arXiv:2309.00628,
   https://arxiv.org/abs/2309.00628. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2309.00628/README.md.
-/

public import Papers.arxiv_2309_00628.MemorySchedules

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Padding, Early Recursion Termination, Cutoff Criterion (`n ≤ 12`), and Hybrid Variants

This module formalizes Sections 3.1, 3.2, 3.4, and 3.5 of M. S. O. Poloi and T. O. Quinelato,
*Algoritmos para Multiplicação Matricial* (`arXiv:2309.00628`), together with concrete
non-degenerate witnesses over noncommutative matrix rings.

## Main definitions

* `Papers.arxiv_2309_00628.padMatrix`, `Papers.arxiv_2309_00628.unpadMatrix`,
  `Papers.arxiv_2309_00628.padExp`, `Papers.arxiv_2309_00628.paddedStrassenMul`,
  `Papers.arxiv_2309_00628.paddedWinogradMul`: Section 3.1 (`main.tex:366-370`) zero-padding
  of arbitrary rectangular matrices to power-of-two square matrices.
* `Papers.arxiv_2309_00628.strassenModMul`, `Papers.arxiv_2309_00628.winogradModMul`,
  `Papers.arxiv_2309_00628.recursiveSplitCount`: Section 3.2 (`main.tex:371-423`) early
  recursion termination (`Strassen Mod` and `Winograd Mod`) with unrolled base cases up to
  `8 × 8` (`k ≤ 3`).
* `Papers.arxiv_2309_00628.naiveCostReal`, `Papers.arxiv_2309_00628.addCostReal`,
  `Papers.arxiv_2309_00628.winogradStepCostReal`, `Papers.arxiv_2309_00628.strassenMod2Mul`,
  `Papers.arxiv_2309_00628.winogradMod2Mul`, `Papers.arxiv_2309_00628.strassenMod2TotalOps`,
  `Papers.arxiv_2309_00628.winogradMod2TotalOps`: Section 3.4 (`main.tex:496-541`) cutoff
  criterion (`n ≤ 12`) and hybrid algorithms (`Strassen Mod2`, `Winograd Mod2`).
* `Papers.arxiv_2309_00628.twoTempWinogradModMul`,
  `Papers.arxiv_2309_00628.inPlaceWinogradModMul`: Section 3.5 (`main.tex:542-563`)
  combined memory-optimized and cutoff (`n ≤ 12`) algorithms (`Two Temp Winograd Mod`,
  `In-Place Winograd Mod`).

## Main results

* `Papers.arxiv_2309_00628.unpadMatrix_padMatrix_mul`,
  `Papers.arxiv_2309_00628.paddedStrassenMul_eq_mul`,
  `Papers.arxiv_2309_00628.paddedWinogradMul_eq_mul`: correctness of zero-padding for
  arbitrary rectangular dimensions `m × n` by `n × p`.
* `Papers.arxiv_2309_00628.strassenModMul_eq_mul`,
  `Papers.arxiv_2309_00628.winogradModMul_eq_mul`,
  `Papers.arxiv_2309_00628.recursiveSplitCount_lt_of_pos`: exactness and strict reduction of
  recursive subproblems for early termination.
* `Papers.arxiv_2309_00628.cutoff_ineq_iff`,
  `Papers.arxiv_2309_00628.cutoff_reciprocal_iff`,
  `Papers.arxiv_2309_00628.square_cutoff_iff`,
  `Papers.arxiv_2309_00628.square_cutoff_nat_iff`: exact equivalence of the Huss-Lederman
  et al. (1996) cutoff inequality (`main.tex:501-510`) with `n ≤ 12`.
* `Papers.arxiv_2309_00628.strassenMod2TotalOps_lt_naive`,
  `Papers.arxiv_2309_00628.winogradMod2TotalOps_lt_naive`,
  `Papers.arxiv_2309_00628.strassenMod2TotalOps_lt_strassen`,
  `Papers.arxiv_2309_00628.winogradMod2TotalOps_lt_winograd`: strict arithmetic superiority
  of the `n ≤ 12` hybrid algorithms over naive for all `k ≥ 4` (`n ≥ 16`) and over pure
  Strassen/Winograd for all `k ≥ 1`.
* `Papers.arxiv_2309_00628.twoTempWinogradModMul_eq_mul`,
  `Papers.arxiv_2309_00628.inPlaceWinogradModMul_eq_mul`: exactness of Section 3.5 variants.
-/

public section

namespace Papers.arxiv_2309_00628

section Padding

/-- Zero-pad an `m × n` matrix to a square `N × N` matrix (`main.tex:366-370`). -/
@[expose] def padMatrix {R : Type*} [Zero R] {m n N : ℕ}
    (A : Matrix (Fin m) (Fin n) R) : Matrix (Fin N) (Fin N) R :=
  Matrix.of fun i j ↦
    if hi : i.val < m then
      if hj : j.val < n then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else 0

/-- Extract the top-left `m × p` submatrix from an `N × N` matrix (`hm : m ≤ N`, `hp : p ≤ N`). -/
@[expose] def unpadMatrix {R : Type*} {m p N : ℕ} (hm : m ≤ N) (hp : p ≤ N)
    (C : Matrix (Fin N) (Fin N) R) : Matrix (Fin m) (Fin p) R :=
  Matrix.of fun i j ↦ C (Fin.castLE hm i) (Fin.castLE hp j)

/-- Exponent `k = ⌈log₂ (max m (max n p))⌉` ensuring `m, n, p ≤ 2 ^ k` for zero-padding
(`main.tex:367`). -/
@[expose] def padExp (m n p : ℕ) : ℕ :=
  Nat.clog 2 (max m (max n p))

/-- All three dimensions `m, n, p` fit inside `2 ^ padExp m n p`. -/
theorem dims_le_two_pow_padExp (m n p : ℕ) :
    m ≤ 2 ^ padExp m n p ∧ n ≤ 2 ^ padExp m n p ∧ p ≤ 2 ^ padExp m n p := by
  have hmax : max m (max n p) ≤ 2 ^ padExp m n p := Nat.le_pow_clog (by omega) _
  refine ⟨le_trans (le_max_left _ _) hmax, ?_, ?_⟩
  · exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hmax
  · exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hmax

/-- Correctness of zero-padding (`main.tex:366-370`): multiplying zero-padded `N × N` matrices
and extracting the top-left `m × p` block recovers `A * B` over any semiring `R`. -/
theorem unpadMatrix_padMatrix_mul {R : Type*} [Semiring R] {m n p N : ℕ}
    (hm : m ≤ N) (hn : n ≤ N) (hp : p ≤ N)
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin p) R) :
    unpadMatrix hm hp (padMatrix (N := N) A * padMatrix (N := N) B) = A * B := by
  ext i j
  simp only [unpadMatrix, padMatrix, Matrix.of_apply, Matrix.mul_apply, Fin.val_castLE,
    i.isLt, j.isLt, ↓reduceDIte]
  have himg :
      (Finset.univ : Finset (Fin n)).image (Fin.castLE hn) =
        Finset.univ.filter (fun r : Fin N ↦ r.val < n) := by
    ext r
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨q, rfl⟩
      exact q.isLt
    · intro hr
      exact ⟨⟨r.val, hr⟩, by ext; rfl⟩
  rw [← Finset.sum_subset (Finset.filter_subset (fun r : Fin N ↦ r.val < n) Finset.univ)]
  · rw [← himg, Finset.sum_image (fun x _ y _ hxy ↦ Fin.castLE_injective hn hxy)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [r.isLt]
  · intro r _ hr
    have hnot : ¬ r.val < n := by
      simpa [Finset.mem_filter] using hr
    simp [hnot]

/-- Rectangular matrix multiplication via zero-padding and Algorithm 2 (`strassenMul`,
`main.tex:366-370`). -/
@[expose] def paddedStrassenMul {R : Type*} [Ring R] {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin p) R) : Matrix (Fin m) (Fin p) R :=
  let k := padExp m n p
  let h := dims_le_two_pow_padExp m n p
  unpadMatrix h.1 h.2.2 (strassenMul k (padMatrix (N := 2 ^ k) A) (padMatrix (N := 2 ^ k) B))

/-- Rectangular matrix multiplication via zero-padding and Strassen-Winograd (`winogradMul`,
`main.tex:366-370`). -/
@[expose] def paddedWinogradMul {R : Type*} [Ring R] {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin p) R) : Matrix (Fin m) (Fin p) R :=
  let k := padExp m n p
  let h := dims_le_two_pow_padExp m n p
  unpadMatrix h.1 h.2.2 (winogradMul k (padMatrix (N := 2 ^ k) A) (padMatrix (N := 2 ^ k) B))

/-- Correctness of padded Strassen multiplication for arbitrary rectangular matrices
(`main.tex:366-370`). -/
theorem paddedStrassenMul_eq_mul {R : Type*} [Ring R] {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin p) R) :
    paddedStrassenMul A B = A * B := by
  have h := dims_le_two_pow_padExp m n p
  simp only [paddedStrassenMul, strassenMul_eq_mul]
  exact unpadMatrix_padMatrix_mul h.1 h.2.1 h.2.2 A B

/-- Correctness of padded Strassen-Winograd multiplication for arbitrary rectangular matrices
(`main.tex:366-370`). -/
theorem paddedWinogradMul_eq_mul {R : Type*} [Ring R] {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin p) R) :
    paddedWinogradMul A B = A * B := by
  have h := dims_le_two_pow_padExp m n p
  simp only [paddedWinogradMul, winogradMul_eq_mul]
  exact unpadMatrix_padMatrix_mul h.1 h.2.1 h.2.2 A B

end Padding

section EarlyTermination

/-- Specialized unrolled `2 × 2` Winograd kernel (`win2x2`, `main.tex:392-400`). -/
@[expose] def win2x2 {R : Type*} [Ring R]
    (A B : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) R) : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) R :=
  joinQuadrants (knuthWinogradStep (· * ·) (splitQuadrants A) (splitQuadrants B))

/-- Specialized unrolled `4 × 4` Winograd kernel (`win4x4`, `main.tex:390-400`). -/
@[expose] def win4x4 {R : Type*} [Ring R]
    (A B : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) R) : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) R :=
  joinQuadrants (knuthWinogradStep win2x2 (splitQuadrants A) (splitQuadrants B))

/-- Specialized unrolled `8 × 8` Winograd kernel (`win8x8`, `main.tex:388-400`). -/
@[expose] def win8x8 {R : Type*} [Ring R]
    (A B : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) R) : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) R :=
  joinQuadrants (knuthWinogradStep win4x4 (splitQuadrants A) (splitQuadrants B))

/-- Specialized unrolled `2 × 2` Strassen kernel (`main.tex:402`). -/
@[expose] def strassenBase2x2 {R : Type*} [Ring R]
    (A B : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) R) : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) R :=
  joinQuadrants (strassenStep (· * ·) (splitQuadrants A) (splitQuadrants B))

/-- Specialized unrolled `4 × 4` Strassen kernel (`main.tex:402`). -/
@[expose] def strassenBase4x4 {R : Type*} [Ring R]
    (A B : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) R) : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) R :=
  joinQuadrants (strassenStep strassenBase2x2 (splitQuadrants A) (splitQuadrants B))

/-- Specialized unrolled `8 × 8` Strassen kernel (`main.tex:402`). -/
@[expose] def strassenBase8x8 {R : Type*} [Ring R]
    (A B : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) R) : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) R :=
  joinQuadrants (strassenStep strassenBase4x4 (splitQuadrants A) (splitQuadrants B))

private theorem win2x2_eq_mul {R : Type*} [Ring R]
    (A B : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) R) : win2x2 A B = A * B := by
  simp only [win2x2]
  rw [knuthWinogradStep_eq_mul (fun _ _ ↦ rfl), ← splitQuadrants_mul,
    joinQuadrants_splitQuadrants]

private theorem win4x4_eq_mul {R : Type*} [Ring R]
    (A B : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) R) : win4x4 A B = A * B := by
  simp only [win4x4]
  rw [knuthWinogradStep_eq_mul win2x2_eq_mul, ← splitQuadrants_mul,
    joinQuadrants_splitQuadrants]

private theorem win8x8_eq_mul {R : Type*} [Ring R]
    (A B : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) R) : win8x8 A B = A * B := by
  simp only [win8x8]
  rw [knuthWinogradStep_eq_mul win4x4_eq_mul, ← splitQuadrants_mul,
    joinQuadrants_splitQuadrants]

private theorem strassenBase2x2_eq_mul {R : Type*} [Ring R]
    (A B : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) R) : strassenBase2x2 A B = A * B := by
  simp only [strassenBase2x2]
  rw [strassenStep_eq_mul (fun _ _ ↦ rfl), ← splitQuadrants_mul,
    joinQuadrants_splitQuadrants]

private theorem strassenBase4x4_eq_mul {R : Type*} [Ring R]
    (A B : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) R) : strassenBase4x4 A B = A * B := by
  simp only [strassenBase4x4]
  rw [strassenStep_eq_mul strassenBase2x2_eq_mul, ← splitQuadrants_mul,
    joinQuadrants_splitQuadrants]

private theorem strassenBase8x8_eq_mul {R : Type*} [Ring R]
    (A B : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) R) : strassenBase8x8 A B = A * B := by
  simp only [strassenBase8x8]
  rw [strassenStep_eq_mul strassenBase4x4_eq_mul, ← splitQuadrants_mul,
    joinQuadrants_splitQuadrants]

/-- *Winograd Mod* (`main.tex:384-400`): stops recursion at orders `8 × 8`, `4 × 4`, `2 × 2`,
and `1 × 1` via specialized unrolled base kernels. -/
@[expose] def winogradModMul {R : Type*} [Ring R] :
    ∀ k : ℕ, Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R →
      Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R →
      Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R
  | 0, A, B => A * B
  | 1, A, B => win2x2 A B
  | 2, A, B => win4x4 A B
  | 3, A, B => win8x8 A B
  | k + 4, A, B =>
      joinQuadrants (knuthWinogradStep (winogradModMul (k + 3))
        (splitQuadrants A) (splitQuadrants B))

/-- *Strassen Mod* (`main.tex:402`): stops recursion at orders `8 × 8`, `4 × 4`, `2 × 2`, and
`1 × 1` via specialized unrolled base kernels. -/
@[expose] def strassenModMul {R : Type*} [Ring R] :
    ∀ k : ℕ, Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R →
      Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R →
      Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R
  | 0, A, B => A * B
  | 1, A, B => strassenBase2x2 A B
  | 2, A, B => strassenBase4x4 A B
  | 3, A, B => strassenBase8x8 A B
  | k + 4, A, B =>
      joinQuadrants (strassenStep (strassenModMul (k + 3))
        (splitQuadrants A) (splitQuadrants B))

/-- Correctness of *Winograd Mod* (`main.tex:384-400`) for every `k : ℕ` and every ring `R`. -/
theorem winogradModMul_eq_mul {R : Type*} [Ring R] :
    ∀ (k : ℕ) (A B : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R),
      winogradModMul k A B = A * B
  | 0, _, _ => rfl
  | 1, A, B => win2x2_eq_mul A B
  | 2, A, B => win4x4_eq_mul A B
  | 3, A, B => win8x8_eq_mul A B
  | k + 4, A, B => by
      simp only [winogradModMul]
      rw [knuthWinogradStep_eq_mul (winogradModMul_eq_mul (k + 3)), ← splitQuadrants_mul,
        joinQuadrants_splitQuadrants]

/-- Correctness of *Strassen Mod* (`main.tex:402`) for every `k : ℕ` and every ring `R`. -/
theorem strassenModMul_eq_mul {R : Type*} [Ring R] :
    ∀ (k : ℕ) (A B : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R),
      strassenModMul k A B = A * B
  | 0, _, _ => rfl
  | 1, A, B => strassenBase2x2_eq_mul A B
  | 2, A, B => strassenBase4x4_eq_mul A B
  | 3, A, B => strassenBase8x8_eq_mul A B
  | k + 4, A, B => by
      simp only [strassenModMul]
      rw [strassenStep_eq_mul (strassenModMul_eq_mul (k + 3)), ← splitQuadrants_mul,
        joinQuadrants_splitQuadrants]

/-- Number of recursive `b`-way divide-and-conquer subproblem splits when recursion terminates
at exponent threshold `k₀` for input size `2 ^ k` (`b = 7` for Strassen/BDPZ-Winograd,
`b = 8` for unshared Knuth-Winograd). -/
@[expose] def recursiveSplitCount (b k₀ : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if k + 1 ≤ k₀ then 0 else 1 + b * recursiveSplitCount b k₀ k

/-- Closed-form identity `(b - 1) * recursiveSplitCount b k₀ k = b ^ (k - k₀) - 1` for
branching factor `b ≥ 2`. -/
theorem mul_recursiveSplitCount_eq {b : ℕ} (hb : 2 ≤ b) (k₀ k : ℕ) :
    (b - 1) * recursiveSplitCount b k₀ k = b ^ (k - k₀) - 1 := by
  induction k with
  | zero => simp [recursiveSplitCount]
  | succ k ih =>
      simp only [recursiveSplitCount]
      split_ifs with hle
      · have hzero : k + 1 - k₀ = 0 := by omega
        simp [hzero]
      · have hsub : k + 1 - k₀ = (k - k₀) + 1 := by omega
        have hpowpos : 1 ≤ b ^ (k - k₀) := Nat.one_le_pow _ _ (by omega)
        rw [mul_add, mul_one, mul_left_comm, ih, hsub, pow_succ]
        have hmul : b * (b ^ (k - k₀) - 1) = b * b ^ (k - k₀) - b := by
          rw [Nat.mul_sub_left_distrib, mul_one]
        have hge : b ≤ b * b ^ (k - k₀) := Nat.le_mul_of_pos_right b hpowpos
        have hcomm : b * b ^ (k - k₀) = b ^ (k - k₀) * b := mul_comm _ _
        omega

/-- Formalization of `main.tex:404`: stopping recursion early at threshold `k₀ ≥ 1` generates
strictly fewer recursive subproblems than recursing down to `1 × 1` (`k₀ = 0`) for every
input exponent `k ≥ 1`. -/
theorem recursiveSplitCount_lt_of_pos {b k₀ k : ℕ} (hb : 2 ≤ b) (hk₀ : 1 ≤ k₀) (hk : 1 ≤ k) :
    recursiveSplitCount b k₀ k < recursiveSplitCount b 0 k := by
  have h1 := mul_recursiveSplitCount_eq hb k₀ k
  have h0 := mul_recursiveSplitCount_eq hb 0 k
  have hlt : b ^ (k - k₀) < b ^ k :=
    Nat.pow_lt_pow_right (by omega) (by omega)
  have hpos1 : 1 ≤ b ^ (k - k₀) := Nat.one_le_pow _ _ (by omega)
  have hpos0 : 1 ≤ b ^ k := Nat.one_le_pow _ _ (by omega)
  have hmul_lt : (b - 1) * recursiveSplitCount b k₀ k < (b - 1) * recursiveSplitCount b 0 k := by
    rw [h1, h0, Nat.sub_zero]
    omega
  exact lt_of_mul_lt_mul_left hmul_lt (Nat.zero_le _)

end EarlyTermination

section CutoffCriterion

/-- Exact arithmetic complexity model `M(m, k, n) = 2 * m * k * n - m * n` for naive
multiplication of `m × k` and `k × n` matrices (`m * k * n` multiplications plus
`m * n * (k - 1)` additions; `main.tex:501-508`). -/
@[expose] def naiveCostReal (m k n : ℝ) : ℝ :=
  2 * m * k * n - m * n

/-- Exact arithmetic complexity model `G(m, n) = m * n` for adding or subtracting `m × n`
matrices (`main.tex:501-503`). -/
@[expose] def addCostReal (m n : ℝ) : ℝ :=
  m * n

/-- One-level divide-and-conquer cost model (`main.tex:501`):
`7 M(m/2, k/2, n/2) + 4 G(m/2, k/2) + 4 G(k/2, n/2) + 7 G(m/2, n/2)`. -/
@[expose] noncomputable def winogradStepCostReal (m k n : ℝ) : ℝ :=
  7 * naiveCostReal (m / 2) (k / 2) (n / 2) +
    4 * addCostReal (m / 2) (k / 2) +
    4 * addCostReal (k / 2) (n / 2) +
    7 * addCostReal (m / 2) (n / 2)

/-- Exact algebraic simplification of the cutoff inequality (`main.tex:501-507`):
`M(m, k, n) ≤ 7 M(m/2, k/2, n/2) + 4 G(m/2, k/2) + 4 G(k/2, n/2) + 7 G(m/2, n/2)`
is equivalent to `m * k * n ≤ 4 * (m * k + k * n + m * n)`. -/
theorem cutoff_ineq_iff (m k n : ℝ) :
    naiveCostReal m k n ≤ winogradStepCostReal m k n ↔
      m * k * n ≤ 4 * (m * k + k * n + m * n) := by
  have hid :
      winogradStepCostReal m k n - naiveCostReal m k n =
        (4 * (m * k + k * n + m * n) - m * k * n) / 4 := by
    simp only [winogradStepCostReal, naiveCostReal, addCostReal]
    ring
  constructor <;> intro h <;> linarith

/-- Reciprocal form of the Huss-Lederman et al. (1996) cutoff criterion (`main.tex:507`):
for positive real dimensions `m, k, n > 0`,
`m * k * n ≤ 4 * (m * k + k * n + m * n) ↔ 1 ≤ 4 * (1 / n + 1 / k + 1 / m)`. -/
theorem cutoff_reciprocal_iff {m k n : ℝ} (hm : 0 < m) (hk : 0 < k) (hn : 0 < n) :
    m * k * n ≤ 4 * (m * k + k * n + m * n) ↔
      1 ≤ 4 * (1 / n + 1 / k + 1 / m) := by
  have hmkn : 0 < m * k * n := by positivity
  have hfrac :
      4 * (1 / n + 1 / k + 1 / m) = 4 * (m * k + k * n + m * n) / (m * k * n) := by
    field_simp
    ring
  rw [hfrac, one_le_div hmkn]

/-- Combined rectangular cutoff equivalence (`main.tex:501-508`): for `m, k, n > 0`, naive
multiplication uses no more arithmetic operations than one Winograd recursive step iff
`1 ≤ 4 * (1 / n + 1 / k + 1 / m)`. -/
theorem cutoff_cost_iff_reciprocal {m k n : ℝ} (hm : 0 < m) (hk : 0 < k) (hn : 0 < n) :
    naiveCostReal m k n ≤ winogradStepCostReal m k n ↔
      1 ≤ 4 * (1 / n + 1 / k + 1 / m) :=
  (cutoff_ineq_iff m k n).trans (cutoff_reciprocal_iff hm hk hn)

/-- Square cutoff theorem (`main.tex:510`): for square `n × n` matrices with `n > 0`,
naive multiplication is at least as cheap in scalar operations as one Strassen-Winograd
recursive step iff `n ≤ 12`. -/
theorem square_cutoff_iff {n : ℝ} (hn : 0 < n) :
    naiveCostReal n n n ≤ winogradStepCostReal n n n ↔ n ≤ 12 := by
  rw [cutoff_cost_iff_reciprocal hn hn hn]
  have hsimp : 4 * (1 / n + 1 / n + 1 / n) = 12 / n := by
    field_simp
    ring
  rw [hsimp, one_le_div hn]

/-- Exact discrete `ℕ` version of the square cutoff criterion for even order `2 * r` (`r ≥ 1`):
`naiveTotalOps (2*r) (2*r) (2*r) ≤ 7 * naiveTotalOps r r r + 15 * r ^ 2 ↔ 2 * r ≤ 12`. -/
theorem square_cutoff_nat_iff {r : ℕ} (hr : 1 ≤ r) :
    naiveTotalOps (2 * r) (2 * r) (2 * r) ≤ 7 * naiveTotalOps r r r + 15 * r ^ 2 ↔
      2 * r ≤ 12 := by
  rw [naiveTotalOps_square (by omega : 1 ≤ 2 * r), naiveTotalOps_square hr]
  have hle1 : (2 * r) ^ 2 ≤ 2 * (2 * r) ^ 3 := by
    have : 2 * r ≤ 2 * (2 * r) ^ 2 := by nlinarith
    nlinarith
  have hle2 : r ^ 2 ≤ 2 * r ^ 3 := by nlinarith
  have hcast :
      ((2 * (2 * r) ^ 3 - (2 * r) ^ 2 : ℕ) : ℤ) ≤
        ((7 * (2 * r ^ 3 - r ^ 2) + 15 * r ^ 2 : ℕ) : ℤ) ↔
      2 * r ≤ 12 := by
    simp only [Nat.cast_sub hle1, Nat.cast_sub hle2, Nat.cast_add, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_ofNat]
    have hdiff :
        (7 * (2 * (r : ℤ) ^ 3 - (r : ℤ) ^ 2) + 15 * (r : ℤ) ^ 2) -
          (2 * (2 * (r : ℤ)) ^ 3 - (2 * (r : ℤ)) ^ 2) =
        2 * (r : ℤ) ^ 2 * (6 - (r : ℤ)) := by
      ring
    have hr2pos : (0 : ℤ) < 2 * (r : ℤ) ^ 2 := by positivity
    constructor
    · intro h
      have hnonneg : 0 ≤ 2 * (r : ℤ) ^ 2 * (6 - (r : ℤ)) := by linarith [hdiff]
      have h6 : 0 ≤ 6 - (r : ℤ) := nonneg_of_mul_nonneg_right hnonneg hr2pos
      omega
    · intro h
      have h6 : 0 ≤ 6 - (r : ℤ) := by omega
      have hnonneg : 0 ≤ 2 * (r : ℤ) ^ 2 * (6 - (r : ℤ)) := mul_nonneg (le_of_lt hr2pos) h6
      linarith [hdiff]
  rw [← hcast]
  exact_mod_cast Iff.rfl

/-- Analogous one-level cost model for classic 18-addition Strassen (`5, 5, 8` block additions). -/
@[expose] noncomputable def strassen18StepCostReal (m k n : ℝ) : ℝ :=
  7 * naiveCostReal (m / 2) (k / 2) (n / 2) +
    5 * addCostReal (m / 2) (k / 2) +
    5 * addCostReal (k / 2) (n / 2) +
    8 * addCostReal (m / 2) (n / 2)

/-- For classic 18-addition Strassen, one square recursive step beats naive multiplication
above `n = 15`; in particular `n ≤ 12` also implies naive beats classic Strassen. -/
theorem strassen18_square_cutoff_iff {n : ℝ} (hn : 0 < n) :
    naiveCostReal n n n ≤ strassen18StepCostReal n n n ↔ n ≤ 15 := by
  have hid :
      strassen18StepCostReal n n n - naiveCostReal n n n = n ^ 2 * (15 - n) / 4 := by
    simp only [strassen18StepCostReal, naiveCostReal, addCostReal]
    ring
  have hn2 : 0 < n ^ 2 := by positivity
  constructor
  · intro h
    have hnonneg : 0 ≤ n ^ 2 * (15 - n) := by linarith
    have h15 : 0 ≤ 15 - n := nonneg_of_mul_nonneg_right hnonneg hn2
    linarith
  · intro h
    have hnonneg : 0 ≤ n ^ 2 * (15 - n) := mul_nonneg (le_of_lt hn2) (by linarith)
    linarith

/-- For power-of-two matrix orders `n = 2 ^ k`, the cutoff condition `2 ^ k ≤ 12`
(`main.tex:516`) holds iff `k ≤ 3` (i.e. `n ∈ {1, 2, 4, 8}`). -/
theorem powTwo_le_twelve_iff (k : ℕ) : 2 ^ k ≤ 12 ↔ k ≤ 3 := by
  constructor
  · intro h
    by_contra hgt
    have hk4 : 4 ≤ k := by omega
    have h16 : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk4
    omega
  · intro hk
    have h8 : 2 ^ k ≤ 2 ^ 3 := Nat.pow_le_pow_right (by omega) hk
    omega

end CutoffCriterion

section HybridMod2AndCombined

/-- *Strassen Mod2* (`main.tex:512-524`): hybrid Strassen algorithm switching to Algorithm 1
(`naiveMul`) whenever the order `2 ^ k ≤ 12`. -/
@[expose] def strassenMod2Mul {R : Type*} [Ring R] :
    ∀ k : ℕ, Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R →
      Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R →
      Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R
  | 0, A, B => naiveMul A B
  | k + 1, A, B =>
      if 2 ^ (k + 1) ≤ 12 then
        naiveMul A B
      else
        joinQuadrants (strassenStep (strassenMod2Mul k)
          (splitQuadrants A) (splitQuadrants B))

/-- *Winograd Mod2* (`main.tex:512-524`): hybrid Strassen-Winograd algorithm switching to
Algorithm 1 (`naiveMul`) whenever `2 ^ k ≤ 12`. -/
@[expose] def winogradMod2Mul {R : Type*} [Ring R] :
    ∀ k : ℕ, Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R →
      Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R →
      Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R
  | 0, A, B => naiveMul A B
  | k + 1, A, B =>
      if 2 ^ (k + 1) ≤ 12 then
        naiveMul A B
      else
        joinQuadrants (winogradBDPZStep (winogradMod2Mul k)
          (splitQuadrants A) (splitQuadrants B))

/-- *Two Temp Winograd Mod* (`main.tex:542-563`): combines Table 2 (*Two Temp Winograd*) with
the `n ≤ 12` naive cutoff. -/
@[expose] def twoTempWinogradModMul {R : Type*} [Ring R] :
    ∀ k : ℕ, Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R →
      Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R →
      Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R
  | 0, A, B => naiveMul A B
  | k + 1, A, B =>
      if 2 ^ (k + 1) ≤ 12 then
        naiveMul A B
      else
        let init : TwoTempState (Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R) :=
          { a := splitQuadrants A
            b := splitQuadrants B
            c := ⟨0, 0, 0, 0⟩
            x := 0
            y := 0 }
        joinQuadrants (twoTempStep (twoTempWinogradModMul k) init).c

/-- *In-Place Winograd Mod* (`main.tex:542-563`): combines Table 3 (*In-Place Winograd*) with
the `n ≤ 12` naive cutoff. -/
@[expose] def inPlaceWinogradModMul {R : Type*} [Ring R] :
    ∀ k : ℕ, Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R →
      Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R →
      InPlaceResult (Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R)
  | 0, A, B =>
      { leftBuf := A
        rightBuf := B
        prod := naiveMul A B }
  | k + 1, A, B =>
      if 2 ^ (k + 1) ≤ 12 then
        { leftBuf := A
          rightBuf := B
          prod := naiveMul A B }
      else
        let init : InPlaceState (Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R) :=
          { a := splitQuadrants A
            b := splitQuadrants B
            c := ⟨0, 0, 0, 0⟩ }
        let fin := inPlaceStep (inPlaceWinogradModMul k) init
        { leftBuf := joinQuadrants fin.a
          rightBuf := joinQuadrants fin.b
          prod := joinQuadrants fin.c }

/-- Correctness of *Strassen Mod2* (`main.tex:512-524`) for every `k : ℕ` and ring `R`. -/
theorem strassenMod2Mul_eq_mul {R : Type*} [Ring R] :
    ∀ (k : ℕ) (A B : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R),
      strassenMod2Mul k A B = A * B
  | 0, A, B => naiveMul_eq_mul A B
  | k + 1, A, B => by
      simp only [strassenMod2Mul]
      split_ifs
      · exact naiveMul_eq_mul A B
      · rw [strassenStep_eq_mul (strassenMod2Mul_eq_mul k), ← splitQuadrants_mul,
          joinQuadrants_splitQuadrants]

/-- Correctness of *Winograd Mod2* (`main.tex:512-524`) for every `k : ℕ` and ring `R`. -/
theorem winogradMod2Mul_eq_mul {R : Type*} [Ring R] :
    ∀ (k : ℕ) (A B : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R),
      winogradMod2Mul k A B = A * B
  | 0, A, B => naiveMul_eq_mul A B
  | k + 1, A, B => by
      simp only [winogradMod2Mul]
      split_ifs
      · exact naiveMul_eq_mul A B
      · rw [winogradBDPZStep_eq_mul (winogradMod2Mul_eq_mul k), ← splitQuadrants_mul,
          joinQuadrants_splitQuadrants]

/-- Correctness of *Two Temp Winograd Mod* (`main.tex:542-563`) for every `k : ℕ` and
ring `R`. -/
theorem twoTempWinogradModMul_eq_mul {R : Type*} [Ring R] :
    ∀ (k : ℕ) (A B : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R),
      twoTempWinogradModMul k A B = A * B
  | 0, A, B => naiveMul_eq_mul A B
  | k + 1, A, B => by
      simp only [twoTempWinogradModMul]
      split_ifs
      · exact naiveMul_eq_mul A B
      · rw [twoTempStep_correct (twoTempWinogradModMul_eq_mul k), ← splitQuadrants_mul,
          joinQuadrants_splitQuadrants]

/-- Correctness of *In-Place Winograd Mod* (`main.tex:542-563`) for every `k : ℕ` and
ring `R`. -/
theorem inPlaceWinogradModMul_eq_mul {R : Type*} [Ring R] :
    ∀ (k : ℕ) (A B : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R),
      (inPlaceWinogradModMul k A B).prod = A * B
  | 0, A, B => naiveMul_eq_mul A B
  | k + 1, A, B => by
      simp only [inPlaceWinogradModMul]
      split_ifs
      · exact naiveMul_eq_mul A B
      · rw [inPlaceStep_correct (inPlaceWinogradModMul_eq_mul k), ← splitQuadrants_mul,
          joinQuadrants_splitQuadrants]

/-- Exact scalar arithmetic operation count of *Strassen Mod2* (`n ≤ 12` cutoff to naive). -/
@[expose] def strassenMod2TotalOps : ℕ → ℕ
  | 0 => naiveTotalOps 1 1 1
  | k + 1 =>
      if 2 ^ (k + 1) ≤ 12 then
        naiveTotalOps (2 ^ (k + 1)) (2 ^ (k + 1)) (2 ^ (k + 1))
      else
        7 * strassenMod2TotalOps k + 18 * 4 ^ k

/-- Exact scalar arithmetic operation count of *Winograd Mod2* (and *Two Temp / In-Place
Winograd Mod*) with the `n ≤ 12` naive cutoff. -/
@[expose] def winogradMod2TotalOps : ℕ → ℕ
  | 0 => naiveTotalOps 1 1 1
  | k + 1 =>
      if 2 ^ (k + 1) ≤ 12 then
        naiveTotalOps (2 ^ (k + 1)) (2 ^ (k + 1)) (2 ^ (k + 1))
      else
        7 * winogradMod2TotalOps k + 15 * 4 ^ k

private lemma powTwo_step_identities (n : ℕ) (hn : 4 ≤ n) :
    (2 ^ n) ^ 2 = 4 ^ n ∧
    (2 ^ n) ^ 3 = 8 ^ n ∧
    (2 ^ (n + 1)) ^ 2 = 4 * 4 ^ n ∧
    (2 ^ (n + 1)) ^ 3 = 8 * 8 ^ n ∧
    16 * 4 ^ n ≤ 8 ^ n := by
  have h2 : (2 ^ n) ^ 2 = 4 ^ n := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have h3 : (2 ^ n) ^ 3 = 8 ^ n := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have h2s : (2 ^ (n + 1)) ^ 2 = 4 * 4 ^ n := by
    calc (2 ^ (n + 1)) ^ 2 = (2 ^ n * 2) ^ 2 := by rw [pow_succ 2 n]
      _ = 4 * (2 ^ n) ^ 2 := by ring
      _ = 4 * 4 ^ n := by rw [h2]
  have h3s : (2 ^ (n + 1)) ^ 3 = 8 * 8 ^ n := by
    calc (2 ^ (n + 1)) ^ 3 = (2 ^ n * 2) ^ 3 := by rw [pow_succ 2 n]
      _ = 8 * (2 ^ n) ^ 3 := by ring
      _ = 8 * 8 ^ n := by rw [h3]
  have hge : 16 * 4 ^ n ≤ 8 ^ n := by
    have hfact : 8 ^ n = 2 ^ n * 4 ^ n := by
      rw [show (8 : ℕ) = 2 * 4 by norm_num, mul_pow]
    have h2ge : 16 ≤ 2 ^ n := by
      have : 2 ^ 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
      omega
    rw [hfact]
    exact Nat.mul_le_mul_right _ h2ge
  exact ⟨h2, h3, h2s, h3s, hge⟩

/-- *Winograd Mod2* strictly beats naive multiplication in scalar arithmetic operations for
every power-of-two order `2 ^ k` with `k ≥ 4` (`n ≥ 16`, `main.tex:540`, `main.tex:572`). -/
theorem winogradMod2TotalOps_lt_naive :
    ∀ {k : ℕ}, 4 ≤ k →
      winogradMod2TotalOps k < naiveTotalOps (2 ^ k) (2 ^ k) (2 ^ k) := by
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero => decide
  | succ m ih =>
      have ih' : winogradMod2TotalOps (m + 4) <
          naiveTotalOps (2 ^ (m + 4)) (2 ^ (m + 4)) (2 ^ (m + 4)) := ih (by omega)
      have hnot : ¬ 2 ^ (m + 4 + 1) ≤ 12 := by
        rw [powTwo_le_twelve_iff]
        omega
      have hstep : winogradMod2TotalOps (m + 4 + 1) =
          7 * winogradMod2TotalOps (m + 4) + 15 * 4 ^ (m + 4) := by
        rw [winogradMod2TotalOps]
        simp only [hnot, ↓reduceIte]
      obtain ⟨h2, h3, h2s, h3s, hge⟩ := powTwo_step_identities (m + 4) (by omega)
      rw [hstep, naiveTotalOps_square (Nat.one_le_pow _ _ (by omega)), h2s, h3s]
      rw [naiveTotalOps_square (Nat.one_le_pow _ _ (by omega)), h2, h3] at ih'
      omega

/-- *Strassen Mod2* strictly beats naive multiplication in scalar arithmetic operations for
every power-of-two order `2 ^ k` with `k ≥ 4` (`n ≥ 16`, `main.tex:540`, `main.tex:572`). -/
theorem strassenMod2TotalOps_lt_naive :
    ∀ {k : ℕ}, 4 ≤ k →
      strassenMod2TotalOps k < naiveTotalOps (2 ^ k) (2 ^ k) (2 ^ k) := by
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero => decide
  | succ m ih =>
      have ih' : strassenMod2TotalOps (m + 4) <
          naiveTotalOps (2 ^ (m + 4)) (2 ^ (m + 4)) (2 ^ (m + 4)) := ih (by omega)
      have hnot : ¬ 2 ^ (m + 4 + 1) ≤ 12 := by
        rw [powTwo_le_twelve_iff]
        omega
      have hstep : strassenMod2TotalOps (m + 4 + 1) =
          7 * strassenMod2TotalOps (m + 4) + 18 * 4 ^ (m + 4) := by
        rw [strassenMod2TotalOps]
        simp only [hnot, ↓reduceIte]
      obtain ⟨h2, h3, h2s, h3s, hge⟩ := powTwo_step_identities (m + 4) (by omega)
      rw [hstep, naiveTotalOps_square (Nat.one_le_pow _ _ (by omega)), h2s, h3s]
      rw [naiveTotalOps_square (Nat.one_le_pow _ _ (by omega)), h2, h3] at ih'
      omega

/-- *Strassen Mod2* uses strictly fewer scalar operations than un-cut-off Strassen for every
`k ≥ 1`. -/
theorem strassenMod2TotalOps_lt_strassen :
    ∀ {k : ℕ}, 1 ≤ k → strassenMod2TotalOps k < strassenTotalOps k
  | 1, _ => by decide
  | 2, _ => by decide
  | 3, _ => by decide
  | k + 4, _ => by
      have hnot : ¬ 2 ^ (k + 4) ≤ 12 := by
        rw [powTwo_le_twelve_iff]
        omega
      have ih := strassenMod2TotalOps_lt_strassen (k := k + 3) (by omega)
      rw [strassenMod2TotalOps, strassenTotalOps_succ]
      simp only [hnot, ↓reduceIte]
      omega

/-- *Winograd Mod2* uses strictly fewer scalar operations than un-cut-off Strassen-Winograd
for every `k ≥ 1`. -/
theorem winogradMod2TotalOps_lt_winograd :
    ∀ {k : ℕ}, 1 ≤ k → winogradMod2TotalOps k < winogradTotalOps k
  | 1, _ => by decide
  | 2, _ => by decide
  | 3, _ => by decide
  | k + 4, _ => by
      have hnot : ¬ 2 ^ (k + 4) ≤ 12 := by
        rw [powTwo_le_twelve_iff]
        omega
      have ih := winogradMod2TotalOps_lt_winograd (k := k + 3) (by omega)
      rw [winogradMod2TotalOps, winogradTotalOps_succ]
      simp only [hnot, ↓reduceIte]
      omega

end HybridMod2AndCombined

section ConcreteWitnesses

/-- Concrete non-commuting `2 × 2` integer witness matrices confirming exactness without
commutativity across all `2 × 2` methods. -/
theorem witness_noncomm_2x2 :
    ∃ (A B : Matrix (Fin 2) (Fin 2) ℤ),
      A * B ≠ B * A ∧
      naiveMul A B = A * B ∧
      strassen2x2 A B = A * B ∧
      knuthWinograd2x2 A B = A * B ∧
      winogradBDPZ2x2 A B = A * B := by
  let A : Matrix (Fin 2) (Fin 2) ℤ :=
    Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 | 0, 1 => 2 | 1, 0 => 0 | 1, 1 => 3
  let B : Matrix (Fin 2) (Fin 2) ℤ :=
    Matrix.of fun i j ↦ match i, j with | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 0
  refine ⟨A, B, ?_, naiveMul_eq_mul A B, strassen2x2_eq_mul A B,
    knuthWinograd2x2_eq_mul A B, winogradBDPZ2x2_eq_mul A B⟩
  intro heq
  have h00 := congrFun (congrFun heq 0) 0
  simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Concrete non-commuting `4 × 4` (`k = 2`) integer witness confirming agreement across all
recursive power-of-two algorithms, including Table 2 (*Two Temp*), Table 3 (*In-Place*),
*Strassen/Winograd Mod*, *Mod2*, and Section 3.5 combined variants. -/
theorem witness_noncomm_4x4 :
    ∃ (A B : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℤ),
      A * B ≠ B * A ∧
      strassenMul 2 A B = A * B ∧
      winogradKnuthMul 2 A B = A * B ∧
      winogradMul 2 A B = A * B ∧
      twoTempWinogradMul 2 A B = A * B ∧
      (inPlaceWinogradMul 2 A B).prod = A * B ∧
      strassenModMul 2 A B = A * B ∧
      winogradModMul 2 A B = A * B ∧
      strassenMod2Mul 2 A B = A * B ∧
      winogradMod2Mul 2 A B = A * B ∧
      twoTempWinogradModMul 2 A B = A * B ∧
      (inPlaceWinogradModMul 2 A B).prod = A * B := by
  let A : Matrix (Fin 4) (Fin 4) ℤ :=
    Matrix.of fun i j ↦ if i.val = 0 ∧ j.val = 1 then 1 else if i = j then 2 else 0
  let B : Matrix (Fin 4) (Fin 4) ℤ :=
    Matrix.of fun i j ↦ if i.val = 1 ∧ j.val = 0 then 1 else 0
  refine ⟨A, B, ?_, strassenMul_eq_mul 2 A B, winogradKnuthMul_eq_mul 2 A B,
    winogradMul_eq_mul 2 A B, twoTempWinogradMul_eq_mul 2 A B,
    inPlaceWinogradMul_eq_mul 2 A B, strassenModMul_eq_mul 2 A B,
    winogradModMul_eq_mul 2 A B, strassenMod2Mul_eq_mul 2 A B,
    winogradMod2Mul_eq_mul 2 A B, twoTempWinogradModMul_eq_mul 2 A B,
    inPlaceWinogradModMul_eq_mul 2 A B⟩
  intro heq
  have h00 := congrFun (congrFun heq 0) 0
  simp [A, B, Matrix.mul_apply, Fin.sum_univ_four] at h00

/-- Concrete destructive-clobbering witness for Table 3 (`inPlaceStep`): even when the
sub-multiplier overwrites both operand slots with fixed garbage matrices (`1` and `-1`) and
the initial `C` buffer holds nonzero garbage, `inPlaceStep` still outputs the exact
noncommutative block product `A.mul B`. -/
theorem witness_inPlace_destructive_clobber :
    let clobberMul : Matrix (Fin 2) (Fin 2) ℤ → Matrix (Fin 2) (Fin 2) ℤ →
        InPlaceResult (Matrix (Fin 2) (Fin 2) ℤ) :=
      fun X Y ↦ { leftBuf := 1, rightBuf := -1, prod := X * Y }
    ∀ (s : InPlaceState (Matrix (Fin 2) (Fin 2) ℤ)),
      (inPlaceStep clobberMul s).c = s.a.mul s.b := by
  intro clobberMul s
  exact inPlaceStep_correct (fun _ _ ↦ rfl) s

/-- Concrete rectangular non-square (`3 × 5` by `5 × 2`) witness for Section 3.1 zero-padding
with `padExp 3 5 2 = 3` (`2 ^ 3 = 8`). -/
theorem witness_rectangular_padding :
    padExp 3 5 2 = 3 ∧
    ∀ (A : Matrix (Fin 3) (Fin 5) ℤ) (B : Matrix (Fin 5) (Fin 2) ℤ),
      paddedStrassenMul A B = A * B ∧ paddedWinogradMul A B = A * B := by
  refine ⟨by decide, fun A B ↦ ⟨paddedStrassenMul_eq_mul A B, paddedWinogradMul_eq_mul A B⟩⟩

/-- Cutoff sharpness witness (`main.tex:510`): exact equality at `n = 12` (`3312 = 3312`) and
strict Winograd advantage at `n = 13` and `n = 16` (`2 ^ 4`). -/
theorem witness_cutoff_sharpness :
    naiveCostReal 12 12 12 = winogradStepCostReal 12 12 12 ∧
    winogradStepCostReal 13 13 13 < naiveCostReal 13 13 13 ∧
    winogradStepCostReal 16 16 16 < naiveCostReal 16 16 16 := by
  simp only [naiveCostReal, winogradStepCostReal, addCostReal]
  norm_num

end ConcreteWitnesses

end Papers.arxiv_2309_00628
