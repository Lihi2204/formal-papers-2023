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

public import PaperLib.NumericalAnalysis.LinearAlgebra.InPlaceLU
public import Mathlib.Data.Matrix.Block
public import Mathlib.Topology.Algebra.Order.Field

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Blocked LU Decomposition, Trailing-Submatrix Recurrence, and Operation Complexity

Formalizes the blocked LU factorization algorithm (`Rgetrf` / `dgetrf`), block triangular
structure preservation, unblocked `b = 1` specialization (`dgetrf2`), exact and asymptotic
operation counts, measured performance metric, and block-GEMM dominance from Sections 5.1 and 5.3
of:
Fumiya Kono, Naohito Nakasato, and Maho Nakata,
*"Accelerating 128-bit Floating-Point Matrix Multiplication on FPGAs"* (`arXiv:2306.04087v1`).

## Main Declarations

- **Triangular matrix predicates & block preservation**: `IsLowerTriangular`,
  `IsUpperTriangular`, `isLowerTriangular_def`, `isUpperTriangular_def`,
  `isLowerTriangular_one`, `isUpperTriangular_one`, `isLowerTriangular_fromBlocks`,
  `isUpperTriangular_fromBlocks`.
- **Blocked LU factorization**: `blocked_lu_factorization`, `unblocked_lu_step_specialization`,
  `trailingDim`, `trailingDim_succ`, `trailingDim_step`, `trailingDim_eq_zero_of_le`.
- **Exact & asymptotic complexity and GEMM dominance**: `luFlopSum`, `luFlopSum_eq_poly`,
  `luFlopSum_pos`, `luFlopSum_asymptotic_tendsto`, `luMeasuredGFlops`,
  `luMeasuredGFlops_def`, `luMeasuredGFlops_pos`, `luGemmFlopSum`, `luGemmFlopSum_eq_poly`,
  `luGemmShare_tendsto_one`, `exists_blocked_lu_factorization_witness`.

## Source Correspondence

- `rgemm_fccm23.tex` Section 5.1 `\label{BLU}` (lines 464–489): 6-step recursive blocked LU
  decomposition $A = L U$ -> `IsLowerTriangular`, `IsUpperTriangular`,
  `isLowerTriangular_fromBlocks`, `isUpperTriangular_fromBlocks`, `blocked_lu_factorization`.
- `rgemm_fccm23.tex` Section 5.1 (line 494): reduction to unblocked `dgetrf2` when $b = 1$ ->
  `unblocked_lu_step_specialization`.
- `rgemm_fccm23.tex` Section 5.1 Eq. `\label{flops_lu}` (lines 500–505): exact operation count
  $\frac{2}{3}n^3 - \frac{1}{2}n^2 + \frac{5}{6}n$, leading term $\frac{2}{3}n^3$, and performance
  $F'_{\mathrm{perf}} = \frac{2n^3}{3 T_{\mathrm{exec}} \times 10^9}$ -> `luFlopSum`,
  `luFlopSum_eq_poly`, `luFlopSum_asymptotic_tendsto`, `luMeasuredGFlops`.
- `rgemm_fccm23.tex` Section 5.3 (lines 663–664): trailing submatrix size recurrence
  $k = n - p b$ for iteration index $p \ge 1$ -> `trailingDim`, `trailingDim_succ`,
  `trailingDim_step`.
-/

@[expose] public section

open Filter Topology

namespace Papers.arxiv_2306_04087

/-! ### Triangular Matrices and Block Triangular Preservation -/

section BlockTriangular

/-- A square matrix `L : Matrix (Fin n) (Fin n) ℝ` is lower triangular if all entries strictly
above the main diagonal vanish (`i < j → L i j = 0`). -/
def IsLowerTriangular {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j : Fin n, i < j → L i j = 0

/-- Definitional expansion of `IsLowerTriangular`. -/
theorem isLowerTriangular_def {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) :
    IsLowerTriangular L = ∀ i j : Fin n, i < j → L i j = 0 := rfl

/-- Characterization of `IsLowerTriangular`. -/
@[simp] theorem isLowerTriangular_iff {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) :
    IsLowerTriangular L ↔ ∀ i j : Fin n, i < j → L i j = 0 := .rfl

/-- Every unit lower-triangular matrix in the sense of
`Matrix.IsUnitLowerTriangular` is `IsLowerTriangular`. -/
theorem IsLowerTriangular.of_isUnitLowerTriangular {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : Matrix.IsUnitLowerTriangular L) : IsLowerTriangular L :=
  hL.1

/-- The identity matrix `1` is lower triangular. -/
theorem isLowerTriangular_one (n : ℕ) : IsLowerTriangular (1 : Matrix (Fin n) (Fin n) ℝ) := by
  intro i j hij
  exact Matrix.one_apply_ne (ne_of_lt hij)

/-- A square matrix `U : Matrix (Fin n) (Fin n) ℝ` is upper triangular if all entries strictly
below the main diagonal vanish (`j < i → U i j = 0`). -/
def IsUpperTriangular {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j : Fin n, j < i → U i j = 0

/-- Definitional expansion of `IsUpperTriangular`. -/
theorem isUpperTriangular_def {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) :
    IsUpperTriangular U = ∀ i j : Fin n, j < i → U i j = 0 := rfl

/-- Characterization of `IsUpperTriangular`. -/
@[simp] theorem isUpperTriangular_iff {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) :
    IsUpperTriangular U ↔ ∀ i j : Fin n, j < i → U i j = 0 := .rfl

/-- The identity matrix `1` is upper triangular. -/
theorem isUpperTriangular_one (n : ℕ) : IsUpperTriangular (1 : Matrix (Fin n) (Fin n) ℝ) := by
  intro i j hij
  exact Matrix.one_apply_ne (ne_of_gt hij)

private lemma finSumFinEquiv_val_inl (b k : ℕ) (x : Fin b) :
    (finSumFinEquiv (Sum.inl x) : Fin (b + k)).1 = x.1 := rfl

private lemma finSumFinEquiv_val_inr (b k : ℕ) (y : Fin k) :
    (finSumFinEquiv (Sum.inr y) : Fin (b + k)).1 = b + y.1 := rfl

/-- A `2 × 2` block matrix with zero upper-right block `0 : Matrix (Fin b) (Fin k) ℝ` and lower
triangular diagonal blocks `L₁₁`, `L₂₂` is lower triangular under `finSumFinEquiv`. -/
theorem isLowerTriangular_fromBlocks {b k : ℕ}
    {L₁₁ : Matrix (Fin b) (Fin b) ℝ} {L₂₁ : Matrix (Fin k) (Fin b) ℝ}
    {L₂₂ : Matrix (Fin k) (Fin k) ℝ}
    (h₁₁ : IsLowerTriangular L₁₁) (h₂₂ : IsLowerTriangular L₂₂) :
    IsLowerTriangular (Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks L₁₁ 0 L₂₁ L₂₂)) := by
  intro i j hij
  obtain ⟨u, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨v, rfl⟩ := finSumFinEquiv.surjective j
  cases u with
  | inl i₁ =>
    cases v with
    | inl j₁ =>
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Matrix.fromBlocks_apply₁₁]
      exact h₁₁ i₁ j₁ hij
    | inr j₂ =>
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
  | inr i₂ =>
    cases v with
    | inl j₁ =>
      exfalso
      rw [Fin.lt_def, finSumFinEquiv_val_inr, finSumFinEquiv_val_inl] at hij
      omega
    | inr j₂ =>
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Matrix.fromBlocks_apply₂₂]
      rw [Fin.lt_def, finSumFinEquiv_val_inr, finSumFinEquiv_val_inr] at hij
      exact h₂₂ i₂ j₂ (Fin.lt_def.mpr (by omega))

/-- A `2 × 2` block matrix with zero lower-left block `0 : Matrix (Fin k) (Fin b) ℝ` and upper
triangular diagonal blocks `U₁₁`, `U₂₂` is upper triangular under `finSumFinEquiv`. -/
theorem isUpperTriangular_fromBlocks {b k : ℕ}
    {U₁₁ : Matrix (Fin b) (Fin b) ℝ} {U₁₂ : Matrix (Fin b) (Fin k) ℝ}
    {U₂₂ : Matrix (Fin k) (Fin k) ℝ}
    (h₁₁ : IsUpperTriangular U₁₁) (h₂₂ : IsUpperTriangular U₂₂) :
    IsUpperTriangular (Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks U₁₁ U₁₂ 0 U₂₂)) := by
  intro i j hij
  obtain ⟨u, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨v, rfl⟩ := finSumFinEquiv.surjective j
  cases u with
  | inl i₁ =>
    cases v with
    | inl j₁ =>
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Matrix.fromBlocks_apply₁₁]
      exact h₁₁ i₁ j₁ hij
    | inr j₂ =>
      exfalso
      rw [Fin.lt_def, finSumFinEquiv_val_inl, finSumFinEquiv_val_inr] at hij
      omega
  | inr i₂ =>
    cases v with
    | inl j₁ =>
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    | inr j₂ =>
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Matrix.fromBlocks_apply₂₂]
      rw [Fin.lt_def, finSumFinEquiv_val_inr, finSumFinEquiv_val_inr] at hij
      exact h₂₂ i₂ j₂ (Fin.lt_def.mpr (by omega))

end BlockTriangular

/-! ### Recursive Blocked LU Algorithm and Trailing Submatrix Recurrence -/

section BlockedLUAlgorithm

/-- Correctness of the 6-step blocked LU decomposition algorithm (Sec. 5.1, steps 1–6):
given a block partitioning `A = fromBlocks A₁₁ A₁₂ A₂₁ A₂₂` on `Fin b ⊕ Fin k`, if
1. `A₁₁ = L₁₁ * U₁₁` with `L₁₁` lower triangular and `U₁₁` upper triangular,
2. `L₁₁ * U₁₂ = A₁₂` (triangular solve `TRSM`),
3. `L₂₁ * U₁₁ = A₂₁` (triangular solve `TRSM`), and
4. the Schur-complement GEMM update `A₂₂ - L₂₁ * U₁₂` factors as `L₂₂ * U₂₂` with `L₂₂` lower
   triangular and `U₂₂` upper triangular,
then the assembled block matrices `L = fromBlocks L₁₁ 0 L₂₁ L₂₂` and
`U = fromBlocks U₁₁ U₁₂ 0 U₂₂` are lower and upper triangular and satisfy `L * U = A`. -/
theorem blocked_lu_factorization {b k : ℕ}
    {A₁₁ L₁₁ U₁₁ : Matrix (Fin b) (Fin b) ℝ}
    {A₁₂ U₁₂ : Matrix (Fin b) (Fin k) ℝ}
    {A₂₁ L₂₁ : Matrix (Fin k) (Fin b) ℝ}
    {A₂₂ L₂₂ U₂₂ : Matrix (Fin k) (Fin k) ℝ}
    (hL₁₁ : IsLowerTriangular L₁₁) (hU₁₁ : IsUpperTriangular U₁₁)
    (hL₂₂ : IsLowerTriangular L₂₂) (hU₂₂ : IsUpperTriangular U₂₂)
    (hstep2 : A₁₁ = L₁₁ * U₁₁)
    (hstep3 : L₁₁ * U₁₂ = A₁₂)
    (hstep4 : L₂₁ * U₁₁ = A₂₁)
    (hstep56 : A₂₂ - L₂₁ * U₁₂ = L₂₂ * U₂₂) :
    IsLowerTriangular (Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks L₁₁ 0 L₂₁ L₂₂)) ∧
      IsUpperTriangular (Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks U₁₁ U₁₂ 0 U₂₂)) ∧
      Matrix.fromBlocks L₁₁ 0 L₂₁ L₂₂ * Matrix.fromBlocks U₁₁ U₁₂ 0 U₂₂ =
        Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ := by
  refine ⟨isLowerTriangular_fromBlocks hL₁₁ hL₂₂, isUpperTriangular_fromBlocks hU₁₁ hU₂₂, ?_⟩
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [Matrix.fromBlocks_multiply, ← hstep2, ← hstep3, ← hstep4, ← hstep56]

/-- Unblocked reduction `dgetrf2` at block size `b = 1` (Sec. 5.1, line 494): when the leading
pivot `p = A₁₁ 0 0` is nonzero, one step of blocked LU with `L₁₁ = 1` and `U₁₁ = A₁₁`
yields explicit panel factors `U₁₂ = A₁₂`, `L₂₁ = p⁻¹ • A₂₁`, and Schur complement
`A₂₂ - p⁻¹ • (A₂₁ * A₁₂)`. -/
theorem unblocked_lu_step_specialization {k : ℕ}
    {A₁₁ : Matrix (Fin 1) (Fin 1) ℝ}
    {A₁₂ : Matrix (Fin 1) (Fin k) ℝ}
    {A₂₁ : Matrix (Fin k) (Fin 1) ℝ}
    {A₂₂ L₂₂ U₂₂ : Matrix (Fin k) (Fin k) ℝ}
    (hp : A₁₁ 0 0 ≠ 0)
    (hL₂₂ : IsLowerTriangular L₂₂) (hU₂₂ : IsUpperTriangular U₂₂)
    (hrem : A₂₂ - (A₁₁ 0 0)⁻¹ • (A₂₁ * A₁₂) = L₂₂ * U₂₂) :
    IsLowerTriangular (Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 ((A₁₁ 0 0)⁻¹ • A₂₁) L₂₂)) ∧
      IsUpperTriangular (Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks A₁₁ A₁₂ 0 U₂₂)) ∧
      Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 ((A₁₁ 0 0)⁻¹ • A₂₁) L₂₂ *
          Matrix.fromBlocks A₁₁ A₁₂ 0 U₂₂ =
        Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ := by
  have h11 : A₁₁ = (1 : Matrix (Fin 1) (Fin 1) ℝ) * A₁₁ := (Matrix.one_mul A₁₁).symm
  have h12 : (1 : Matrix (Fin 1) (Fin 1) ℝ) * A₁₂ = A₁₂ := Matrix.one_mul A₁₂
  have h21 : ((A₁₁ 0 0)⁻¹ • A₂₁) * A₁₁ = A₂₁ := by
    ext i j
    have hj0 : j = 0 := Fin.ext (by omega)
    subst hj0
    simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.smul_apply, smul_eq_mul]
    calc (A₁₁ 0 0)⁻¹ * A₂₁ i 0 * A₁₁ 0 0
        = ((A₁₁ 0 0)⁻¹ * A₁₁ 0 0) * A₂₁ i 0 := by ring
      _ = A₂₁ i 0 := by rw [inv_mul_cancel₀ hp, one_mul]
  have h56 : A₂₂ - ((A₁₁ 0 0)⁻¹ • A₂₁) * A₁₂ = L₂₂ * U₂₂ := by
    rwa [Matrix.smul_mul]
  exact blocked_lu_factorization (isLowerTriangular_one 1)
    (fun i j hij => by fin_cases i; fin_cases j; simp at hij)
    hL₂₂ hU₂₂ h11 h12 h21 h56

/-- Trailing submatrix dimension `k = n - p * b` at iteration `p` of blocked LU decomposition
with block size `b` (Sec. 5.3, lines 663–664). -/
def trailingDim (n b p : ℕ) : ℕ :=
  n - p * b

/-- Definitional expansion of `trailingDim`. -/
@[simp] theorem trailingDim_def (n b p : ℕ) : trailingDim n b p = n - p * b := rfl

/-- Trailing dimension recurrence across consecutive iterations:
`trailingDim n b (p + 1) = trailingDim n b p - b`. -/
theorem trailingDim_succ (n b p : ℕ) :
    trailingDim n b (p + 1) = trailingDim n b p - b := by
  have hmul : (p + 1) * b = p * b + b := by ring
  rw [trailingDim_def, trailingDim_def, hmul]
  omega

/-- Trailing dimension relation for `1 ≤ p` matching Sec. 5.3 (`p = 1, 2, ...`):
`trailingDim n b p = trailingDim n b (p - 1) - b`. -/
theorem trailingDim_step {p : ℕ} (hp : 1 ≤ p) (n b : ℕ) :
    trailingDim n b p = trailingDim n b (p - 1) - b := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hp
  simpa using trailingDim_succ n b q

/-- Termination of the blocked LU loop once `n ≤ p * b`. -/
theorem trailingDim_eq_zero_of_le {n b p : ℕ} (h : n ≤ p * b) :
    trailingDim n b p = 0 := by
  rw [trailingDim_def]
  omega

end BlockedLUAlgorithm

/-! ### Exact and Asymptotic Operation Counts and Performance Metrics -/

section LuComplexity

/-- Step-by-step floating-point operation count `∑_{k=0}^{n-1} (2 * k^2 + k + 1)` of unpivoted LU
factorization on an `n × n` matrix. -/
def luFlopSum (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, (2 * (k : ℝ) ^ 2 + (k : ℝ) + 1)

/-- Definitional expansion of `luFlopSum`. -/
theorem luFlopSum_def (n : ℕ) :
    luFlopSum n = ∑ k ∈ Finset.range n, (2 * (k : ℝ) ^ 2 + (k : ℝ) + 1) := rfl

/-- Exact polynomial identity (Sec. 5.1, line 500):
`luFlopSum n = 2 * n^3 / 3 - n^2 / 2 + 5 * n / 6` for every `n : ℕ`. -/
theorem luFlopSum_eq_poly (n : ℕ) :
    luFlopSum n = 2 * (n : ℝ) ^ 3 / 3 - (n : ℝ) ^ 2 / 2 + 5 * (n : ℝ) / 6 := by
  rw [luFlopSum_def]
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- Strict positivity of `luFlopSum n` for all `0 < n`. -/
theorem luFlopSum_pos {n : ℕ} (hn : 0 < n) : 0 < luFlopSum n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [luFlopSum_def, Finset.sum_range_succ]
  have h1 : 0 ≤ ∑ k ∈ Finset.range m, (2 * (k : ℝ) ^ 2 + (k : ℝ) + 1) :=
    Finset.sum_nonneg fun k _ => by positivity
  have h2 : (0 : ℝ) < 2 * (m : ℝ) ^ 2 + (m : ℝ) + 1 := by positivity
  linarith

/-- Asymptotic justification of the leading-order LU complexity `(2 / 3) * n^3` (Sec. 5.1,
Eq. `flops_lu`): as `n → ∞`, `luFlopSum n / (2 * n^3 / 3) → 1`. -/
theorem luFlopSum_asymptotic_tendsto :
    Tendsto (fun n : ℕ => luFlopSum n / (2 * (n : ℝ) ^ 3 / 3)) atTop (nhds 1) := by
  have hlim1 : Tendsto (fun n : ℕ => (3 : ℝ) / (4 * (n : ℝ))) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  have hpow2 : Tendsto (fun n : ℕ => (n : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hlim2 : Tendsto (fun n : ℕ => (5 : ℝ) / (4 * (n : ℝ) ^ 2)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (hpow2.const_mul_atTop (by norm_num))
  have hlim : Tendsto
      (fun n : ℕ => 1 - (3 : ℝ) / (4 * (n : ℝ)) + (5 : ℝ) / (4 * (n : ℝ) ^ 2))
      atTop (nhds (1 - 0 + 0)) :=
    (tendsto_const_nhds.sub hlim1).add hlim2
  simp only [sub_zero, add_zero] at hlim
  refine hlim.congr' (eventually_atTop.mpr ⟨1, fun n hn => ?_⟩)
  dsimp only
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (by omega)).ne'
  rw [luFlopSum_eq_poly]
  field_simp
  ring

/-- Measured LU decomposition performance `F'_perf = 2 * n^3 / (3 * T_exec * 10^9)` in GFlops
(Eq. `flops_lu`). -/
noncomputable def luMeasuredGFlops (n : ℕ) (tExec : ℝ) : ℝ :=
  (2 * (n : ℝ) ^ 3) / (3 * tExec * 10 ^ 9)

/-- Definitional expansion of `luMeasuredGFlops`. -/
theorem luMeasuredGFlops_def (n : ℕ) (tExec : ℝ) :
    luMeasuredGFlops n tExec = (2 * (n : ℝ) ^ 3) / (3 * tExec * 10 ^ 9) := rfl

/-- Strict positivity of `luMeasuredGFlops n tExec` whenever `0 < n` and `0 < tExec`. -/
theorem luMeasuredGFlops_pos {n : ℕ} (hn : 0 < n) {tExec : ℝ} (ht : 0 < tExec) :
    0 < luMeasuredGFlops n tExec := by
  rw [luMeasuredGFlops_def]
  positivity

/-- Exact GEMM operation count performed in step 5 at step index `j` of unblocked (`b = 1`) LU:
updating the `(n - 1 - j) × (n - 1 - j)` trailing submatrix by a rank-1 outer product performs
`2 * (n - 1 - j)^2` operations, whose sum over `j = 0, ..., n - 1` is `∑_{k=0}^{n-1} 2 * k^2`. -/
def luGemmFlopSum (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, 2 * (k : ℝ) ^ 2

/-- Definitional expansion of `luGemmFlopSum`. -/
theorem luGemmFlopSum_def (n : ℕ) :
    luGemmFlopSum n = ∑ k ∈ Finset.range n, 2 * (k : ℝ) ^ 2 := rfl

/-- Exact polynomial closed form `luGemmFlopSum n = 2 * n^3 / 3 - n^2 + n / 3`. -/
theorem luGemmFlopSum_eq_poly (n : ℕ) :
    luGemmFlopSum n = 2 * (n : ℝ) ^ 3 / 3 - (n : ℝ) ^ 2 + (n : ℝ) / 3 := by
  rw [luGemmFlopSum_def]
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- Asymptotic GEMM dominance theorem (Sec. 5.1, line 494): the ratio of Schur-complement GEMM
operations to total LU operations converges to `1` as `n → ∞`. -/
theorem luGemmShare_tendsto_one :
    Tendsto (fun n : ℕ => luGemmFlopSum n / luFlopSum n) atTop (nhds 1) := by
  have hlim1 : Tendsto (fun n : ℕ => (3 : ℝ) / (2 * (n : ℝ))) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  have hpow2 : Tendsto (fun n : ℕ => (n : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hlim2 : Tendsto (fun n : ℕ => (1 : ℝ) / (2 * (n : ℝ) ^ 2)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (hpow2.const_mul_atTop (by norm_num))
  have hlim : Tendsto
      (fun n : ℕ => 1 - (3 : ℝ) / (2 * (n : ℝ)) + (1 : ℝ) / (2 * (n : ℝ) ^ 2))
      atTop (nhds (1 - 0 + 0)) :=
    (tendsto_const_nhds.sub hlim1).add hlim2
  simp only [sub_zero, add_zero] at hlim
  have hlimNum : Tendsto (fun n : ℕ => luGemmFlopSum n / (2 * (n : ℝ) ^ 3 / 3)) atTop (nhds 1) := by
    refine hlim.congr' (eventually_atTop.mpr ⟨1, fun n hn => ?_⟩)
    dsimp only
    have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (by omega)).ne'
    rw [luGemmFlopSum_eq_poly]
    field_simp
  have hdiv : Tendsto
      (fun n : ℕ => (luGemmFlopSum n / (2 * (n : ℝ) ^ 3 / 3)) /
        (luFlopSum n / (2 * (n : ℝ) ^ 3 / 3))) atTop (nhds (1 / 1)) :=
    hlimNum.div luFlopSum_asymptotic_tendsto one_ne_zero
  simp only [div_one] at hdiv
  refine hdiv.congr' (eventually_atTop.mpr ⟨1, fun n hn => ?_⟩)
  have hcubic : (2 * (n : ℝ) ^ 3 / 3) ≠ 0 := by
    have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    positivity
  exact div_div_div_cancel_right₀ hcubic _ _

/-- Nontrivial witness of `blocked_lu_factorization` on a concrete non-diagonal `3 × 3` matrix
partitioned with block size `b = 1` and trailing size `k = 2`. -/
theorem exists_blocked_lu_factorization_witness :
    ∃ (A₁₁ L₁₁ U₁₁ : Matrix (Fin 1) (Fin 1) ℝ)
      (A₁₂ U₁₂ : Matrix (Fin 1) (Fin 2) ℝ)
      (A₂₁ L₂₁ : Matrix (Fin 2) (Fin 1) ℝ)
      (A₂₂ L₂₂ U₂₂ : Matrix (Fin 2) (Fin 2) ℝ),
      L₂₁ 0 0 ≠ 0 ∧ U₁₂ 0 1 ≠ 0 ∧
      Matrix.fromBlocks L₁₁ 0 L₂₁ L₂₂ * Matrix.fromBlocks U₁₁ U₁₂ 0 U₂₂ =
        Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ := by
  let A₁₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ => 2
  let L₁₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
  let U₁₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ => 2
  let A₁₂ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j => if j.1 = 0 then 4 else 6
  let U₁₂ : Matrix (Fin 1) (Fin 2) ℝ := A₁₂
  let A₂₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ => if i.1 = 0 then 2 else 4
  let L₂₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ => if i.1 = 0 then 1 else 2
  let A₂₂ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j => if i.1 = 0 then (if j.1 = 0 then 5 else 8)
      else (if j.1 = 0 then 10 else 17)
  let L₂₂ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j => if i = j then 1 else if i.1 = 1 ∧ j.1 = 0 then 2 else 0
  let U₂₂ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j => if i.1 = 0 then (if j.1 = 0 then 1 else 2)
      else (if j.1 = 1 then 1 else 0)
  refine ⟨A₁₁, L₁₁, U₁₁, A₁₂, U₁₂, A₂₁, L₂₁, A₂₂, L₂₂, U₂₂,
    by norm_num [L₂₁], by norm_num [U₁₂, A₁₂], ?_⟩
  have h11 : A₁₁ = L₁₁ * U₁₁ := by
    ext i j; fin_cases i; fin_cases j; simp [A₁₁, L₁₁, U₁₁]
  have h12 : L₁₁ * U₁₂ = A₁₂ := by
    ext i j; fin_cases i; fin_cases j <;> simp [L₁₁, U₁₂, A₁₂]
  have h21 : L₂₁ * U₁₁ = A₂₁ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [L₂₁, U₁₁, A₂₁, Matrix.mul_apply]; norm_num
  have h56 : A₂₂ - L₂₁ * U₁₂ = L₂₂ * U₂₂ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A₂₂, L₂₁, U₁₂, A₁₂, L₂₂, U₂₂, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  exact (blocked_lu_factorization
    (isLowerTriangular_one 1)
    (fun i j hij => by fin_cases i; fin_cases j; simp at hij)
    (fun i j hij => by fin_cases i <;> fin_cases j <;> simp at hij ⊢; simp [L₂₂])
    (fun i j hij => by fin_cases i <;> fin_cases j <;> simp at hij ⊢; simp [U₂₂])
    h11 h12 h21 h56).2.2

end LuComplexity

end Papers.arxiv_2306_04087
