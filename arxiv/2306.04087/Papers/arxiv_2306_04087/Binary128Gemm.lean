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

public import PaperLib.NumericalAnalysis.FloatingPoint.Basic
public import PaperLib.NumericalAnalysis.FloatingPoint.Binade
public import PaperLib.NumericalAnalysis.FloatingPoint.MatrixError
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# IEEE 754 `binary128` GEMM Architecture, Host–FPGA Partitioning, and Rounding Analysis

Formalizes the mathematical specification of IEEE 754 quadruple-precision (`binary128`,
`_Float128`) General Matrix Multiplication (`Rgemm`) and FPGA matrix multiplication (`mm`)
from Sections 1, 3.1, and 3.2 of:
Fumiya Kono, Naohito Nakasato, and Maho Nakata,
*"Accelerating 128-bit Floating-Point Matrix Multiplication on FPGAs"* (`arXiv:2306.04087v1`).

## Main Declarations

- **IEEE 754 `binary128` constants & binade bounds**: `binary128Precision` (`113`),
  `binary128WordBytes` (`16`), `binary128WordBits` (`128`), `binary128UnitRoundoff` (`2 ^ (-113)`),
  `binary128MachineEps` (`2 ^ (-112)`), `binary128UnitRoundoff_bounds`,
  `binary128_vs_binary64_unitRoundoff`, `rnBinade_binary128_one_add_ten_pow_neg_thirtyfive`,
  `one_lt_rnBinade_binary128_one_add_ten_pow_neg_thirtyfour`,
  `exists_nontrivial_isBinaryFloat_binary128`.
- **GEMM & Host–FPGA partitioning**: `gemmExact`, `fpgaMatMul`, `gemmExact_eq_host_fpga`,
  `gemmExact_transpose_left`, `gemmExact_transpose_right`, `gemmExact_transpose_both`.
- **Column-major leading-dimension storage**: `colMajorIdx`, `colMajorIdx_lt_of_lt`,
  `colMajorIdx_injOn`, `extractColMajorMatrix`, `extractColMajorMatrix_congr`.
- **Arithmetic complexity**: `matMulFlopCount` (`2 * m * n * k`), `gemmScaleAddFlopCount`,
  `gemmTotalFlopCount`, `matMulFlopCount_square` (`2 * n^3`), `fpgaFlopShare_tendsto_one`.
- **`binary128` floating-point forward error analysis**: `one_add_pow_sub_one_le_two_mul`,
  `entryAbs_fpgaMatMul_sub_flMatMul_le`, `entryAbs_fpgaMatMul_sub_flMatMul_binary128_linear`,
  `exists_binary128_gemm_rounding_witness`.

## Source Correspondence

- `rgemm_fccm23.tex` Section 1 (line 68) & Section 3.1 (lines 132, 206): IEEE 754 `binary128`
  (`_Float128`, 16-byte words, 113-bit significand precision) -> `binary128Precision`,
  `binary128WordBytes`, `binary128UnitRoundoff`, `binary128MachineEps`.
- `rgemm_fccm23.tex` Eq. `\label{GEMM_DEF}` (line 128): $C = \alpha A B + \beta C$ ->
  `gemmExact`.
- `rgemm_fccm23.tex` Listing `\label{fort_dgemm}` (lines 134, 137–142): C `Rgemm` interface with
  transpose flags and leading dimensions `lda`, `ldb`, `ldc` -> `colMajorIdx`,
  `extractColMajorMatrix`, `gemmExact_transpose_*`.
- `rgemm_fccm23.tex` Eq. `\label{mm}` (line 147) & lines 172–175: FPGA kernel
  $C'_{ij} = \sum_{p=0}^{k-1} A_{ip} B_{pj}$ and host-side scaling/addition ->
  `fpgaMatMul`, `gemmExact_eq_host_fpga`.
- `rgemm_fccm23.tex` Section 3.2.1 (line 194): square $n \times n$ operation count $2n^3$ ->
  `matMulFlopCount`, `matMulFlopCount_square`.
-/

@[expose] public section

open Filter Topology Matrix

namespace Papers.arxiv_2306_04087

/-! ### IEEE 754 `binary128` Parameters and Binade Precision Bounds -/

section Binary128Format

/-- Significand precision `p = 113` of IEEE 754 `binary128` (`_Float128`) arithmetic. -/
def binary128Precision : ℕ := 113

/-- Definitional expansion of `binary128Precision`. -/
@[simp] theorem binary128Precision_eq : binary128Precision = 113 := rfl

/-- Word size in bytes (`N_Byte = 16`) for IEEE 754 `binary128` values. -/
def binary128WordBytes : ℕ := 16

/-- Definitional expansion of `binary128WordBytes`. -/
@[simp] theorem binary128WordBytes_eq : binary128WordBytes = 16 := rfl

/-- Word size in bits (`128`) for IEEE 754 `binary128` values. -/
def binary128WordBits : ℕ := 128

/-- Definitional expansion of `binary128WordBits`. -/
@[simp] theorem binary128WordBits_eq : binary128WordBits = 128 := rfl

/-- Relation between bit width (`128`) and byte width (`16`) in `binary128`. -/
theorem binary128WordBits_eq_byte_mul : binary128WordBits = binary128WordBytes * 8 := rfl

/-- Unit roundoff `u = 2 ^ (-113)` of IEEE 754 `binary128`. -/
noncomputable def binary128UnitRoundoff : ℝ :=
  FloatingPoint.unitRoundoff binary128Precision

/-- Definitional expansion of `binary128UnitRoundoff`. -/
theorem binary128UnitRoundoff_def :
    binary128UnitRoundoff = FloatingPoint.unitRoundoff binary128Precision := rfl

/-- Exact exponential value `binary128UnitRoundoff = 2 ^ (-113)`. -/
@[simp] theorem binary128UnitRoundoff_eq : binary128UnitRoundoff = (2 : ℝ) ^ (-113 : ℤ) := by
  rw [binary128UnitRoundoff_def, FloatingPoint.unitRoundoff_def, binary128Precision_eq]
  norm_num

/-- Strict positivity of `binary128UnitRoundoff`. -/
theorem binary128UnitRoundoff_pos : 0 < binary128UnitRoundoff := by
  rw [binary128UnitRoundoff_eq]
  positivity

/-- Machine epsilon `ε_mach = 2 ^ (-112)` of IEEE 754 `binary128`. -/
noncomputable def binary128MachineEps : ℝ :=
  FloatingPoint.machineEps binary128Precision

/-- Definitional expansion of `binary128MachineEps`. -/
theorem binary128MachineEps_def :
    binary128MachineEps = FloatingPoint.machineEps binary128Precision := rfl

/-- Exact exponential value `binary128MachineEps = 2 ^ (-112)`. -/
@[simp] theorem binary128MachineEps_eq : binary128MachineEps = (2 : ℝ) ^ (-112 : ℤ) := by
  rw [binary128MachineEps_def, FloatingPoint.machineEps_def, binary128Precision_eq]
  norm_num

/-- Machine epsilon is twice unit roundoff in `binary128`. -/
theorem binary128MachineEps_eq_two_mul :
    binary128MachineEps = 2 * binary128UnitRoundoff := by
  rw [binary128MachineEps_eq, binary128UnitRoundoff_eq]
  norm_num

/-- Tight decimal enclosure `10 ^ (-35) < binary128UnitRoundoff < 10 ^ (-34)`. -/
theorem binary128UnitRoundoff_bounds :
    (10 : ℝ) ^ (-35 : ℤ) < binary128UnitRoundoff ∧
      binary128UnitRoundoff < (10 : ℝ) ^ (-34 : ℤ) := by
  rw [binary128UnitRoundoff_eq]
  norm_num

/-- Comparison between `binary128` (`2 ^ (-113)`) and `binary64` (`2 ^ (-53)`): `binary128` unit
roundoff is smaller by a factor of `2 ^ (-60) < 10 ^ (-18)`. -/
theorem binary128_vs_binary64_unitRoundoff :
    binary128UnitRoundoff * (2 : ℝ) ^ (60 : ℕ) = FloatingPoint.binary64UnitRoundoff ∧
      binary128UnitRoundoff < (10 : ℝ) ^ (-18 : ℤ) * FloatingPoint.binary64UnitRoundoff := by
  rw [binary128UnitRoundoff_eq, FloatingPoint.binary64UnitRoundoff_eq]
  norm_num

/-- IEEE 754 `binary128` round-to-nearest absorption threshold around `1`: adding `10 ^ (-35)`
rounds back to `1`. -/
theorem rnBinade_binary128_one_add_ten_pow_neg_thirtyfive :
    FloatingPoint.rnBinade binary128Precision (1 + (10 : ℝ) ^ (-35 : ℤ)) = 1 := by
  refine FloatingPoint.rnBinade_one_add_eq_one_of_le (by decide) (by positivity) ?_
  rw [← binary128UnitRoundoff_def]
  exact binary128UnitRoundoff_bounds.1.le

/-- IEEE 754 `binary128` round-to-nearest resolution around `1`: adding `10 ^ (-34)` is
strictly resolved above `1`. -/
theorem one_lt_rnBinade_binary128_one_add_ten_pow_neg_thirtyfour :
    1 < FloatingPoint.rnBinade binary128Precision (1 + (10 : ℝ) ^ (-34 : ℤ)) := by
  refine FloatingPoint.one_lt_rnBinade_one_add_of_gt (by decide) ?_
  rw [← binary128UnitRoundoff_def]
  exact binary128UnitRoundoff_bounds.2

/-- Non-vacuity witness: `1 + 2 ^ (-112)` is a nontrivial IEEE 754 `binary128` floating-point
number strictly between `1` and `1 + 10 ^ (-33)`. -/
theorem exists_nontrivial_isBinaryFloat_binary128 :
    ∃ x : ℝ, 1 < x ∧ FloatingPoint.IsBinaryFloat binary128Precision x ∧
      x < 1 + (10 : ℝ) ^ (-33 : ℤ) := by
  refine ⟨1 + binary128MachineEps, ?_, ?_, ?_⟩
  · rw [binary128MachineEps_eq]; norm_num
  · rw [binary128MachineEps_def]
    exact FloatingPoint.isBinaryFloat_one_add_machineEps (by decide)
  · rw [binary128MachineEps_eq]; norm_num

end Binary128Format

/-! ### GEMM Operation and Host–FPGA Architectural Partitioning -/

section GemmArchitecture

/-- Exact BLAS GEMM operation `gemmExact α A B β C = α • (A * B) + β • C` (Eq. `GEMM_DEF`). -/
def gemmExact {m n k : ℕ} (α : ℝ) (A : Matrix (Fin m) (Fin k) ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) (β : ℝ) (C : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  α • (A * B) + β • C

/-- Definitional expansion of `gemmExact`. -/
theorem gemmExact_def {m n k : ℕ} (α : ℝ) (A : Matrix (Fin m) (Fin k) ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) (β : ℝ) (C : Matrix (Fin m) (Fin n) ℝ) :
    gemmExact α A B β C = α • (A * B) + β • C := rfl

/-- Entrywise formula for `gemmExact`. -/
@[simp] theorem gemmExact_apply {m n k : ℕ} (α : ℝ) (A : Matrix (Fin m) (Fin k) ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) (β : ℝ) (C : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) :
    gemmExact α A B β C i j = α * (∑ p : Fin k, A i p * B p j) + β * C i j := by
  simp [gemmExact_def, Matrix.mul_apply]

/-- Core FPGA matrix multiplication kernel `fpgaMatMul A B = A * B` (Eq. `mm`). -/
def fpgaMatMul {m n k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  A * B

/-- Definitional expansion of `fpgaMatMul`. -/
theorem fpgaMatMul_def {m n k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) : fpgaMatMul A B = A * B := rfl

/-- Entrywise formula `C'_{ij} = ∑_{p=0}^{k-1} A_{ip} * B_{pj}` for `fpgaMatMul` (Eq. `mm`). -/
@[simp] theorem fpgaMatMul_apply {m n k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    fpgaMatMul A B i j = ∑ p : Fin k, A i p * B p j := by
  simp [fpgaMatMul_def, Matrix.mul_apply]

/-- Algebraic equivalence of host–FPGA partitioning (Sec. 3.1): offloading `A * B` to the FPGA
kernel `fpgaMatMul` while computing scalar multiplications `α • ·`, `β • ·`, and matrix
addition on the host CPU reproduces `gemmExact α A B β C` identically. -/
theorem gemmExact_eq_host_fpga {m n k : ℕ} (α : ℝ) (A : Matrix (Fin m) (Fin k) ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) (β : ℝ) (C : Matrix (Fin m) (Fin n) ℝ) :
    gemmExact α A B β C = α • fpgaMatMul A B + β • C := rfl

/-- Equivalence when `transa` requests transposition on `A` (Listing `fort_dgemm`): host
transposition followed by FPGA `fpgaMatMul` equals `gemmExact α Aᵀ B β C`. -/
theorem gemmExact_transpose_left {m n k : ℕ} (α : ℝ) (A : Matrix (Fin k) (Fin m) ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) (β : ℝ) (C : Matrix (Fin m) (Fin n) ℝ) :
    gemmExact α Aᵀ B β C = α • fpgaMatMul Aᵀ B + β • C := rfl

/-- Equivalence when `transb` requests transposition on `B` (Listing `fort_dgemm`): host
transposition followed by FPGA `fpgaMatMul` equals `gemmExact α A Bᵀ β C`. -/
theorem gemmExact_transpose_right {m n k : ℕ} (α : ℝ) (A : Matrix (Fin m) (Fin k) ℝ)
    (B : Matrix (Fin n) (Fin k) ℝ) (β : ℝ) (C : Matrix (Fin m) (Fin n) ℝ) :
    gemmExact α A Bᵀ β C = α • fpgaMatMul A Bᵀ + β • C := rfl

/-- Equivalence when both `transa` and `transb` request transposition (Listing `fort_dgemm`). -/
theorem gemmExact_transpose_both {m n k : ℕ} (α : ℝ) (A : Matrix (Fin k) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin k) ℝ) (β : ℝ) (C : Matrix (Fin m) (Fin n) ℝ) :
    gemmExact α Aᵀ Bᵀ β C = α • fpgaMatMul Aᵀ Bᵀ + β • C := rfl

/-- Right additivity of `fpgaMatMul` across column-partitioned tiles. -/
theorem fpgaMatMul_add_right {m n k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (B₁ B₂ : Matrix (Fin k) (Fin n) ℝ) :
    fpgaMatMul A (B₁ + B₂) = fpgaMatMul A B₁ + fpgaMatMul A B₂ := by
  ext i j
  simp [mul_add, Finset.sum_add_distrib]

/-- Left additivity of `fpgaMatMul` across row-partitioned tiles. -/
theorem fpgaMatMul_add_left {m n k : ℕ} (A₁ A₂ : Matrix (Fin m) (Fin k) ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) :
    fpgaMatMul (A₁ + A₂) B = fpgaMatMul A₁ B + fpgaMatMul A₂ B := by
  ext i j
  simp [add_mul, Finset.sum_add_distrib]

end GemmArchitecture

/-! ### Column-Major Leading-Dimension Storage (`lda`, `ldb`, `ldc`) -/

section LeadingDimensionStorage

/-- Linear index `i + j * ld` of entry `(i, j)` in a column-major buffer with leading
dimension `ld` (Listing `fort_dgemm`). -/
def colMajorIdx (ld i j : ℕ) : ℕ :=
  i + j * ld

/-- Definitional expansion of `colMajorIdx`. -/
@[simp] theorem colMajorIdx_def (ld i j : ℕ) : colMajorIdx ld i j = i + j * ld := rfl

/-- Memory-bounds guarantee for a `rows × cols` submatrix stored with leading dimension
`ld ≥ rows`. -/
theorem colMajorIdx_lt_of_lt {rows cols ld i j : ℕ}
    (hi : i < rows) (hld : rows ≤ ld) (hj : j < cols) :
    colMajorIdx ld i j < cols * ld := by
  have hild : i < ld := lt_of_lt_of_le hi hld
  calc colMajorIdx ld i j = i + j * ld := rfl
    _ < ld + j * ld := by omega
    _ = (j + 1) * ld := by ring
    _ ≤ cols * ld := Nat.mul_le_mul_right ld hj

/-- Injectivity of column-major indexing on `[0, rows) × ℕ` whenever `rows ≤ ld`: distinct matrix
coordinates map to distinct linear buffer addresses (no aliasing within a matrix slice). -/
theorem colMajorIdx_injOn {rows ld : ℕ} (hld : rows ≤ ld) :
    ∀ {i₁ j₁ i₂ j₂ : ℕ}, i₁ < rows → i₂ < rows →
      colMajorIdx ld i₁ j₁ = colMajorIdx ld i₂ j₂ → i₁ = i₂ ∧ j₁ = j₂ := by
  intro i₁ j₁ i₂ j₂ hi₁ hi₂ heq
  have hild₁ : i₁ < ld := lt_of_lt_of_le hi₁ hld
  have hild₂ : i₂ < ld := lt_of_lt_of_le hi₂ hld
  rw [colMajorIdx_def, colMajorIdx_def] at heq
  have hj : j₁ = j₂ := by
    by_contra hjne
    rcases lt_or_gt_of_ne hjne with hlt | hlt
    · have hle : j₁ + 1 ≤ j₂ := hlt
      have hmul : (j₁ + 1) * ld ≤ j₂ * ld := Nat.mul_le_mul_right ld hle
      have hstep : i₁ + j₁ * ld < i₂ + j₂ * ld := by
        calc i₁ + j₁ * ld < ld + j₁ * ld := by omega
          _ = (j₁ + 1) * ld := by ring
          _ ≤ j₂ * ld := hmul
          _ ≤ i₂ + j₂ * ld := Nat.le_add_left _ _
      exact hstep.ne heq
    · have hle : j₂ + 1 ≤ j₁ := hlt
      have hmul : (j₂ + 1) * ld ≤ j₁ * ld := Nat.mul_le_mul_right ld hle
      have hstep : i₂ + j₂ * ld < i₁ + j₁ * ld := by
        calc i₂ + j₂ * ld < ld + j₂ * ld := by omega
          _ = (j₂ + 1) * ld := by ring
          _ ≤ j₁ * ld := hmul
          _ ≤ i₁ + j₁ * ld := Nat.le_add_left _ _
      exact hstep.ne heq.symm
  subst hj
  exact ⟨by omega, rfl⟩

/-- Extract a `rows × cols` real matrix from a linear array with leading dimension `ld`. -/
def extractColMajorMatrix (rows cols ld : ℕ) (buf : ℕ → ℝ) : Matrix (Fin rows) (Fin cols) ℝ :=
  Matrix.of fun i j => buf (colMajorIdx ld i.1 j.1)

/-- Definitional expansion of `extractColMajorMatrix`. -/
theorem extractColMajorMatrix_def (rows cols ld : ℕ) (buf : ℕ → ℝ) :
    extractColMajorMatrix rows cols ld buf =
      Matrix.of fun i j => buf (colMajorIdx ld i.1 j.1) := rfl

/-- Entrywise evaluation of `extractColMajorMatrix`. -/
@[simp] theorem extractColMajorMatrix_apply (rows cols ld : ℕ) (buf : ℕ → ℝ)
    (i : Fin rows) (j : Fin cols) :
    extractColMajorMatrix rows cols ld buf i j = buf (colMajorIdx ld i.1 j.1) := rfl

/-- Buffer congruence: if two buffers agree on `[0, cols * ld)` and `rows ≤ ld`, they represent
the exact same `rows × cols` matrix. -/
theorem extractColMajorMatrix_congr {rows cols ld : ℕ} (hld : rows ≤ ld)
    {buf₁ buf₂ : ℕ → ℝ} (hbuf : ∀ idx < cols * ld, buf₁ idx = buf₂ idx) :
    extractColMajorMatrix rows cols ld buf₁ = extractColMajorMatrix rows cols ld buf₂ := by
  ext i j
  simp only [extractColMajorMatrix_apply]
  exact hbuf _ (colMajorIdx_lt_of_lt i.2 hld j.2)

end LeadingDimensionStorage

/-! ### Arithmetic Operation Counts and Host–FPGA Workload Ratio -/

section OperationCounts

/-- Floating-point operation count `2 * m * n * k` of multiplying an `m × k` matrix by a `k × n`
matrix (`m * n` inner products of length `k`, each performing `k` multiplications and `k`
multiply-additions; Sec. 3.2.1). -/
def matMulFlopCount (m n k : ℕ) : ℕ :=
  2 * m * n * k

/-- Definitional expansion of `matMulFlopCount`. -/
@[simp] theorem matMulFlopCount_def (m n k : ℕ) :
    matMulFlopCount m n k = 2 * m * n * k := rfl

/-- Square specialization (Sec. 3.2.1, line 194): multiplying two `n × n` matrices performs
`2 * n ^ 3` floating-point operations. -/
theorem matMulFlopCount_square (n : ℕ) :
    matMulFlopCount n n n = 2 * n ^ 3 := by
  rw [matMulFlopCount_def]
  ring

/-- Host scaling-and-addition operation count `3 * m * n` for forming `α • C' + β • C` on an
`m × n` matrix. -/
def gemmScaleAddFlopCount (m n : ℕ) : ℕ :=
  3 * m * n

/-- Definitional expansion of `gemmScaleAddFlopCount`. -/
@[simp] theorem gemmScaleAddFlopCount_def (m n : ℕ) :
    gemmScaleAddFlopCount m n = 3 * m * n := rfl

/-- Total floating-point operation count `2 * m * n * k + 3 * m * n` of `gemmExact`. -/
def gemmTotalFlopCount (m n k : ℕ) : ℕ :=
  matMulFlopCount m n k + gemmScaleAddFlopCount m n

/-- Definitional expansion of `gemmTotalFlopCount`. -/
@[simp] theorem gemmTotalFlopCount_def (m n k : ℕ) :
    gemmTotalFlopCount m n k = matMulFlopCount m n k + gemmScaleAddFlopCount m n := rfl

/-- Fraction of total GEMM floating-point operations offloaded to the FPGA kernel `fpgaMatMul`. -/
noncomputable def fpgaFlopShare (m n k : ℕ) : ℝ :=
  (matMulFlopCount m n k : ℝ) / (gemmTotalFlopCount m n k : ℝ)

/-- Definitional expansion of `fpgaFlopShare`. -/
theorem fpgaFlopShare_def (m n k : ℕ) :
    fpgaFlopShare m n k = (matMulFlopCount m n k : ℝ) / (gemmTotalFlopCount m n k : ℝ) := rfl

/-- `fpgaFlopShare m n k ≤ 1` for all matrix dimensions `m`, `n`, `k`. -/
theorem fpgaFlopShare_le_one (m n k : ℕ) : fpgaFlopShare m n k ≤ 1 := by
  rw [fpgaFlopShare_def, gemmTotalFlopCount_def]
  have h1 : (0 : ℝ) ≤ (matMulFlopCount m n k : ℝ) := by positivity
  have h2 : (matMulFlopCount m n k : ℝ) ≤
      ((matMulFlopCount m n k + gemmScaleAddFlopCount m n : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_add_right _ _
  exact div_le_one_of_le₀ h2 (by positivity)

/-- For any positive row and column dimensions `0 < m` and `0 < n`, as the inner dimension `k`
grows, the offloaded FPGA share `fpgaFlopShare m n k` converges to `1`. -/
theorem fpgaFlopShare_tendsto_one {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    Tendsto (fun k : ℕ => fpgaFlopShare m n k) atTop (nhds 1) := by
  have hmn : (0 : ℝ) < (m : ℝ) * (n : ℝ) := by positivity
  have hrew : (fun k : ℕ => fpgaFlopShare m n k) =
      fun k : ℕ => 1 - (3 : ℝ) / (2 * (k : ℝ) + 3) := by
    ext k
    rw [fpgaFlopShare_def, gemmTotalFlopCount_def, matMulFlopCount_def, gemmScaleAddFlopCount_def]
    push_cast
    have hdenom1 : 2 * (m : ℝ) * (n : ℝ) * (k : ℝ) + 3 * (m : ℝ) * (n : ℝ) =
        ((m : ℝ) * (n : ℝ)) * (2 * (k : ℝ) + 3) := by ring
    have hdenom2 : (2 : ℝ) * (k : ℝ) + 3 ≠ 0 := by positivity
    rw [hdenom1,
      show 2 * (m : ℝ) * (n : ℝ) * (k : ℝ) = ((m : ℝ) * (n : ℝ)) * (2 * (k : ℝ)) by ring,
      mul_div_mul_left _ _ hmn.ne', one_sub_div hdenom2]
    ring
  rw [hrew]
  have hlim : Tendsto (fun k : ℕ => (3 : ℝ) / (2 * (k : ℝ) + 3)) atTop (nhds 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    exact Tendsto.atTop_add
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
      tendsto_const_nhds
  simpa using tendsto_const_nhds.sub hlim

end OperationCounts

/-! ### IEEE 754 `binary128` Floating-Point Forward Rounding Analysis -/

section FloatingPointError

/-- Elementary linearized product bound: for any `0 ≤ u` with `k * u ≤ 1 / 2`, we have
`(1 + u) ^ k - 1 ≤ 2 * k * u`. -/
theorem one_add_pow_sub_one_le_two_mul {k : ℕ} {u : ℝ} (hu : 0 ≤ u) (hku : (k : ℝ) * u ≤ 1 / 2) :
    (1 + u) ^ k - 1 ≤ 2 * (k : ℝ) * u := by
  have hpow : (1 + u) ^ k ≤ 1 + 2 * (k : ℝ) * u := by
    induction k with
    | zero => simp
    | succ m ih =>
      have hm_le : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
      have hmu : (m : ℝ) * u ≤ 1 / 2 :=
        le_trans (mul_le_mul_of_nonneg_right hm_le hu) hku
      have ihm : (1 + u) ^ m ≤ 1 + 2 * (m : ℝ) * u := ih hmu
      have ihm2 : (1 + u) ^ m ≤ 2 := by linarith
      have humul : u * (1 + u) ^ m ≤ u * 2 := mul_le_mul_of_nonneg_left ihm2 hu
      have hsucc : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      calc (1 + u) ^ (m + 1) = (1 + u) ^ m + u * (1 + u) ^ m := by ring
        _ ≤ (1 + 2 * (m : ℝ) * u) + u * 2 := add_le_add ihm humul
        _ = 1 + 2 * ((m : ℝ) + 1) * u := by ring
        _ = 1 + 2 * ((m + 1 : ℕ) : ℝ) * u := by rw [hsucc]
  linarith

/-- Entrywise forward rounding error bound for FPGA matrix multiplication `fpgaMatMul A B` vs
IEEE 754 floating-point execution `FloatingPoint.flMatMul A B δ η` at precision `p`
(`u = 2 ^ (-p)`), reusing `FloatingPoint.entryAbs_mul_sub_flMatMul_le_mul`. -/
theorem entryAbs_fpgaMatMul_sub_flMatMul_le {m n k : ℕ} (p : ℕ)
    (A : Matrix (Fin m) (Fin k) ℝ) (B : Matrix (Fin k) (Fin n) ℝ)
    (δ η : Fin m → Fin n → Fin k → ℝ)
    (hδ : ∀ i j t, |δ i j t| ≤ FloatingPoint.unitRoundoff p)
    (hη : ∀ i j t, |η i j t| ≤ FloatingPoint.unitRoundoff p)
    (i : Fin m) (j : Fin n) :
    Matrix.entryAbs (fpgaMatMul A B - FloatingPoint.flMatMul A B δ η) i j ≤
      ((1 + FloatingPoint.unitRoundoff p) ^ k - 1) *
        (Matrix.entryAbs A * Matrix.entryAbs B) i j := by
  rw [fpgaMatMul_def]
  exact FloatingPoint.entryAbs_mul_sub_flMatMul_le_mul A B δ η
    (FloatingPoint.unitRoundoff_pos p).le hδ hη i j

/-- Linearized IEEE 754 `binary128` (`p = 113`) forward error bound for FPGA matrix multiplication:
for any matrix dimension `k` with `k * binary128UnitRoundoff ≤ 1 / 2` (which holds for every
practically representable matrix dimension `k ≤ 2 ^ 112`), every entry satisfies
`|C'_{ij} - fl(C')_{ij}| ≤ 2 * k * binary128UnitRoundoff * (|A| * |B|)_{ij}`. -/
theorem entryAbs_fpgaMatMul_sub_flMatMul_binary128_linear {m n k : ℕ}
    (hk : (k : ℝ) * binary128UnitRoundoff ≤ 1 / 2)
    (A : Matrix (Fin m) (Fin k) ℝ) (B : Matrix (Fin k) (Fin n) ℝ)
    (δ η : Fin m → Fin n → Fin k → ℝ)
    (hδ : ∀ i j t, |δ i j t| ≤ binary128UnitRoundoff)
    (hη : ∀ i j t, |η i j t| ≤ binary128UnitRoundoff)
    (i : Fin m) (j : Fin n) :
    Matrix.entryAbs (fpgaMatMul A B - FloatingPoint.flMatMul A B δ η) i j ≤
      2 * (k : ℝ) * binary128UnitRoundoff * (Matrix.entryAbs A * Matrix.entryAbs B) i j := by
  have h1 := entryAbs_fpgaMatMul_sub_flMatMul_le binary128Precision A B δ η
    (fun i j t => by rw [← binary128UnitRoundoff_def]; exact hδ i j t)
    (fun i j t => by rw [← binary128UnitRoundoff_def]; exact hη i j t) i j
  rw [← binary128UnitRoundoff_def] at h1
  have h2 := one_add_pow_sub_one_le_two_mul binary128UnitRoundoff_pos.le hk
  have hAB : 0 ≤ (Matrix.entryAbs A * Matrix.entryAbs B) i j := by
    simp only [Matrix.mul_apply, Matrix.entryAbs_apply]
    exact Finset.sum_nonneg fun t _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
  exact le_trans h1 (mul_le_mul_of_nonneg_right h2 hAB)

/-- Nontrivial witness of a `2 × 2` IEEE 754 `binary128` matrix product schedule and its exact
entrywise error bound on matrices with unit entries. -/
theorem exists_binary128_gemm_rounding_witness :
    ∃ (δ η : Fin 2 → Fin 2 → Fin 2 → ℝ),
      (∀ i j t, |δ i j t| ≤ binary128UnitRoundoff) ∧
      (∀ i j t, |η i j t| ≤ binary128UnitRoundoff) ∧
      ∀ (A B : Matrix (Fin 2) (Fin 2) ℝ),
        (∀ i t, |A i t| ≤ 1) → (∀ t j, |B t j| ≤ 1) →
        ∀ i j, Matrix.entryAbs (fpgaMatMul A B - FloatingPoint.flMatMul A B δ η) i j ≤
          8 * binary128UnitRoundoff := by
  refine ⟨fun _ _ _ => binary128UnitRoundoff, fun _ _ _ => -binary128UnitRoundoff,
    fun _ _ _ => le_of_eq (abs_of_pos binary128UnitRoundoff_pos),
    fun _ _ _ => le_of_eq (by rw [abs_neg]; exact abs_of_pos binary128UnitRoundoff_pos),
    fun A B hA hB i j => ?_⟩
  have hk : ((2 : ℕ) : ℝ) * binary128UnitRoundoff ≤ 1 / 2 := by
    rw [binary128UnitRoundoff_eq]
    norm_num
  have hlin := entryAbs_fpgaMatMul_sub_flMatMul_binary128_linear hk A B
    (fun _ _ _ => binary128UnitRoundoff) (fun _ _ _ => -binary128UnitRoundoff)
    (fun _ _ _ => le_of_eq (abs_of_pos binary128UnitRoundoff_pos))
    (fun _ _ _ => le_of_eq (by rw [abs_neg]; exact abs_of_pos binary128UnitRoundoff_pos))
    i j
  have hAB : (Matrix.entryAbs A * Matrix.entryAbs B) i j ≤ 2 := by
    simp only [Matrix.mul_apply, Matrix.entryAbs_apply]
    calc ∑ t : Fin 2, |A i t| * |B t j|
        ≤ ∑ _t : Fin 2, (1 : ℝ) * 1 :=
          Finset.sum_le_sum fun t _ =>
            mul_le_mul (hA i t) (hB t j) (abs_nonneg _) zero_le_one
      _ = 2 := by norm_num
  have hu : 0 ≤ 2 * ((2 : ℕ) : ℝ) * binary128UnitRoundoff :=
    mul_nonneg (by positivity) binary128UnitRoundoff_pos.le
  calc Matrix.entryAbs (fpgaMatMul A B -
          FloatingPoint.flMatMul A B (fun _ _ _ => binary128UnitRoundoff)
            (fun _ _ _ => -binary128UnitRoundoff)) i j
      ≤ 2 * ((2 : ℕ) : ℝ) * binary128UnitRoundoff *
          (Matrix.entryAbs A * Matrix.entryAbs B) i j := hlin
    _ ≤ 2 * ((2 : ℕ) : ℝ) * binary128UnitRoundoff * 2 := mul_le_mul_of_nonneg_left hAB hu
    _ = 8 * binary128UnitRoundoff := by ring

end FloatingPointError

end Papers.arxiv_2306_04087
