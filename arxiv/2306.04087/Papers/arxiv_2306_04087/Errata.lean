module

/- Source paper attribution (adapted work):
Authors: Fumiya Kono, Naohito Nakasato, and Maho Nakata.
Title: Accelerating 128-bit Floating-Point Matrix Multiplication on FPGAs.
Source: arXiv:2306.04087v1 (https://arxiv.org/abs/2306.04087).
Copyright (c) 2023 Fumiya Kono, Naohito Nakasato, and Maho Nakata.
Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
legal code: https://creativecommons.org/licenses/by/4.0/legalcode), provided as-is
without warranties (Section 5).
This Lean 4 formalization is an AI-generated adapted work derived from the source
preprint and does not imply endorsement by the original authors or licensors. -/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.Mul

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Compiled Source Discrepancies and Repaired Block-LU Specifications (`arXiv:2306.04087v1`)

Machine-checked counterexamples and repaired statements for the three index/equation
discrepancies in Sections 5.1 and 5.3 (and Figure 7) of:
Fumiya Kono, Naohito Nakasato, and Maho Nakata,
*"Accelerating 128-bit Floating-Point Matrix Multiplication on FPGAs"* (`arXiv:2306.04087v1`).

## Summary of Discrepancies

1. **Sub-matrix column dimension of $A_{21}$ in Section 5.1, Step 1 (line 483)**:
   The text partitions $A \in \mathbb{R}^{n \times n}$ into $A_{11} \in \mathbb{R}^{b \times b}$,
   $A_{12} \in \mathbb{R}^{b \times (n-b)}$, $A_{21} \in \mathbb{R}^{(n-b) \times n}$, and
   $A_{22} \in \mathbb{R}^{(n-b) \times (n-b)}$. For the block partition and subsequent steps
   $L_{21} U_{11} = A_{21}$ and $A_{22} - L_{21} U_{12}$ to be dimensionally compatible,
   $A_{21}$ must have size $(n - b) \times b$, not $(n - b) \times n$ (which differs whenever
   $b \ne n$).
2. **Missing subtraction in Schur-complement update of $A_{22}$ in Figure 7 and Section 5.3
   (lines 474, 660)**:
   Both Figure 7 (`lu.png`) and Section 5.3 (line 660) write $A_{22} = L_{21} U_{12}$ rather than
   the Schur-complement update $A'_{22} = A_{22} - L_{21} U_{12}$ (correctly written in
   Section 5.1, Step 5, line 487).
3. **Transposed dimensions of panel factors $L_{21}$ and $U_{12}$ in Section 5.3 (line 662)**:
   The text describes $L_{21}$ and $U_{12}$ as having dimensions $b \times k$ and $k \times b$,
   respectively, with $k = n - pb$ for $p \ge 1$. For the panel updates
   $A'_{22} = A_{22} - L_{21} U_{12}$ on $A_{22} \in \mathbb{R}^{k \times k}$ to conform,
   $L_{21}$ has dimensions $k \times b$ and $U_{12}$ has dimensions $b \times k$.

## Main Declarations

- `errata1_dims_equal_iff`, `errata1_counterexample_dims_4_1`, `errata1_repaired_col_partition`.
- `errata2_counterexample_spd_2x2`, `errata2_repaired_schur_complement`.
- `errata3_product_dims_iff`, `errata3_counterexample_iter1`, `errata3_repaired_dimensions`.
-/

@[expose] public section

namespace Papers.arxiv_2306_04087

/-! ### Discrepancy 1: Sub-Matrix Column Dimension of `A₂₁` (Sec. 5.1, Line 483) -/

/-- The stated column count `n` of `A₂₁ ∈ ℝ^{(n-b) × n}` in Sec. 5.1 Step 1 (line 483) agrees
with the block column count `b` of `A₁₁ ∈ ℝ^{b × b}` if and only if `b = n` (trivial empty
trailing block `n - b = 0`). -/
theorem errata1_dims_equal_iff (n b : ℕ) :
    (n - b, n) = (n - b, b) ↔ b = n := by
  constructor
  · intro h
    exact (Prod.ext_iff.mp h).2.symm
  · rintro rfl
    rfl

/-- Concrete counterexample for `n = 4, b = 1`: the stated dimensions `(3, 4)` of `A₂₁` do not
match the required block dimensions `(3, 1)`. -/
theorem errata1_counterexample_dims_4_1 :
    (4 - 1, 4) ≠ (4 - 1, 1) := by
  decide

/-- Repaired block partition identity for `A₂₁ : Matrix (Fin (n - b)) (Fin b) ℝ`: the four
blocks `A₁₁ : Fin b × Fin b`, `A₁₂ : Fin b × Fin (n - b)`, `A₂₁ : Fin (n - b) × Fin b`, and
`A₂₂ : Fin (n - b) × Fin (n - b)` form a well-typed square matrix on `Fin b ⊕ Fin (n - b)`
whose total row and column cardinalities both equal `n`. -/
theorem errata1_repaired_col_partition {n b : ℕ} (hb0 : 0 < b) (hb : b < n)
    (A₁₁ : Matrix (Fin b) (Fin b) ℝ)
    (A₁₂ : Matrix (Fin b) (Fin (n - b)) ℝ)
    (A₂₁ : Matrix (Fin (n - b)) (Fin b) ℝ)
    (A₂₂ : Matrix (Fin (n - b)) (Fin (n - b)) ℝ) :
    Fintype.card (Fin b ⊕ Fin (n - b)) = n ∧
      (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂) (Sum.inr ⟨0, by omega⟩) (Sum.inl ⟨0, hb0⟩) =
        A₂₁ ⟨0, by omega⟩ ⟨0, hb0⟩ := by
  exact ⟨by simp [Fintype.card_sum]; omega, rfl⟩

/-! ### Discrepancy 2: Missing Subtraction in Schur Update of `A₂₂` (Fig. 7 & Sec. 5.3, Line 660) -/

/-- Counterexample on the nonsingular `2 × 2` symmetric positive-definite matrix
`A = [[2, 1], [1, 2]]` with block size `b = 1` (so `A₁₁ = 2`, `L₁₁ = 1`, `U₁₁ = 2`, `U₁₂ = 1`,
`L₂₁ = 1 / 2`, `A₂₂ = 2`):
1. The literal formula `A₂₂ = L₂₁ * U₁₂` from Fig. 7 and Sec. 5.3 line 660 fails because
   `L₂₁ * U₁₂ = 1 / 2 ≠ 2 = A₂₂` (and setting `U₂₂ = L₂₁ * U₁₂ = 1 / 2` fails to factor `A`).
2. The Schur-complement update `A'₂₂ = A₂₂ - L₂₁ * U₁₂ = 3 / 2` yields an exact block LU
   factorization `L * U = A`. -/
theorem errata2_counterexample_spd_2x2 :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => if i = j then 2 else 1
    let L₁₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ => 1
    let U₁₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ => 2
    let U₁₂ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ => 1
    let L₂₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ => 1 / 2
    let L₂₂ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ => 1
    let A₂₂ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ => 2
    (A₂₂ ≠ L₂₁ * U₁₂) ∧
      (Matrix.fromBlocks L₁₁ 0 L₂₁ L₂₂ * Matrix.fromBlocks U₁₁ U₁₂ 0 (L₂₁ * U₁₂) ≠
        Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm A) ∧
      (Matrix.fromBlocks L₁₁ 0 L₂₁ L₂₂ * Matrix.fromBlocks U₁₁ U₁₂ 0 (A₂₂ - L₂₁ * U₁₂) =
        Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm A) := by
  intro A L₁₁ U₁₁ U₁₂ L₂₁ L₂₂ A₂₂
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ => M 0 0) h
    simp [A₂₂, L₂₁, U₁₂, Matrix.mul_apply] at h00
    norm_num at h00
  · intro h
    have h11 := congrArg
      (fun M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ => M (Sum.inr 0) (Sum.inr 0)) h
    simp [Matrix.mul_apply, L₂₁, U₁₂, L₂₂, A] at h11
    norm_num at h11
  · ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      fin_cases i <;> fin_cases j <;>
      simp [A, L₁₁, U₁₁, U₁₂, L₂₁, L₂₂, A₂₂, Matrix.mul_apply]

/-- General repaired Schur-complement identity for Fig. 7 and Sec. 5.3 line 660: setting
`A'₂₂ = A₂₂ - L₂₁ * U₁₂` and factoring `A'₂₂ = L₂₂ * U₂₂` yields `L * U = A`. -/
theorem errata2_repaired_schur_complement {b k : ℕ}
    {A₁₁ L₁₁ U₁₁ : Matrix (Fin b) (Fin b) ℝ}
    {A₁₂ U₁₂ : Matrix (Fin b) (Fin k) ℝ}
    {A₂₁ L₂₁ : Matrix (Fin k) (Fin b) ℝ}
    {A₂₂ L₂₂ U₂₂ : Matrix (Fin k) (Fin k) ℝ}
    (h11 : A₁₁ = L₁₁ * U₁₁) (h12 : L₁₁ * U₁₂ = A₁₂) (h21 : L₂₁ * U₁₁ = A₂₁)
    (h22 : L₂₂ * U₂₂ = A₂₂ - L₂₁ * U₁₂) :
    Matrix.fromBlocks L₁₁ 0 L₂₁ L₂₂ * Matrix.fromBlocks U₁₁ U₁₂ 0 U₂₂ =
      Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [Matrix.fromBlocks_multiply, ← h11, ← h12, ← h21, h22]

/-! ### Discrepancy 3: Transposed Dimensions of `L₂₁` and `U₁₂` (Sec. 5.3, Line 662) -/

/-- In Sec. 5.3 (lines 662–664), multiplying a `(b × k)` matrix `L₂₁` by a `(k × b)` matrix `U₁₂`
produces a `(b × b)` matrix rather than a `(k × k)` trailing submatrix `A₂₂` (where
`k = n - p * b`), agreeing only when `k = b`. -/
theorem errata3_product_dims_iff (b k : ℕ) :
    (b, b) = (k, k) ↔ k = b := by
  constructor
  · intro h
    exact (Prod.ext_iff.mp h).1.symm
  · rintro rfl
    rfl

/-- Concrete counterexample at the first iteration `p = 1` for `n = 6, b = 2`: `k = n - 1 * b = 4`,
so the product of `(b × k)` and `(k × b)` has size `2 × 2` instead of the trailing size `4 × 4`. -/
theorem errata3_counterexample_iter1 :
    let n := 6
    let b := 2
    let p := 1
    let k := n - p * b
    k = 4 ∧ (b, b) ≠ (k, k) := by
  decide

/-- Repaired matrix multiplication compatibility when `L₂₁ : Matrix (Fin k) (Fin b) ℝ` (`k × b`)
and `U₁₂ : Matrix (Fin b) (Fin k) ℝ` (`b × k`) with `k = n - p * b` and `1 ≤ p`: the outer product
`L₂₁ * U₁₂` has exact type `Matrix (Fin k) (Fin k) ℝ`, matching `A₂₂ : Matrix (Fin k) (Fin k) ℝ`,
and for `p ≥ 2` embeds into the previous `(n - (p - 1) * b) × (n - (p - 1) * b)` trailing
dimension via `n - p * b + b = n - (p - 1) * b`. -/
theorem errata3_repaired_dimensions {n b p : ℕ} (hp : 1 ≤ p) (hpb : p * b ≤ n)
    (L₂₁ : Matrix (Fin (n - p * b)) (Fin b) ℝ)
    (U₁₂ : Matrix (Fin b) (Fin (n - p * b)) ℝ)
    (A₂₂ : Matrix (Fin (n - p * b)) (Fin (n - p * b)) ℝ)
    (i j : Fin (n - p * b)) :
    n - p * b + b = n - (p - 1) * b ∧
      (A₂₂ - L₂₁ * U₁₂) i j = A₂₂ i j - ∑ t : Fin b, L₂₁ i t * U₁₂ t j := by
  refine ⟨?_, by simp [Matrix.mul_apply]⟩
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hp
  have h1 : (q + 1) * b = q * b + b := by ring
  have h2 : (q + 1 - 1) * b = q * b := by simp only [Nat.add_sub_cancel]
  rw [h2, h1]
  rw [h1] at hpb
  omega

end Papers.arxiv_2306_04087
