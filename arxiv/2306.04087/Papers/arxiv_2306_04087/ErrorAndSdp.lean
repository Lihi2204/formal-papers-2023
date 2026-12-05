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

public import PaperLib.NumericalAnalysis.FloatingPoint.MatrixError
public import PaperLib.Optimization.Conic.CuttingPlane
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2306_04087.Binary128Gemm

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matrix $E_{\mathrm{L1}}$ Error Metric, Primal–Dual SDP Formulation, and SDPA Dispatch

Formalizes the numerical discrepancy metric $E_{\mathrm{L1}}$ (Eq. `errs`), floating-point
accuracy comparison between FPGA and CPU `binary128` execution, standard-form Primal–Dual
Interior-Point Method (PDIPM) semidefinite programming duality, feasibility residuals, relative
gap, central-path boundary singularity (`IsCentralPathIterate`), and the SDPA FPGA offloading
criterion (`shouldOffloadSdpaGemm`) from Sections 1, 4.1.2, and 5.2 of:
Fumiya Kono, Naohito Nakasato, and Maho Nakata,
*"Accelerating 128-bit Floating-Point Matrix Multiplication on FPGAs"* (`arXiv:2306.04087v1`).

## Main Declarations

- **Average $L^1$ matrix discrepancy $E_{\mathrm{L1}}$**: `matrixAvgL1Error`,
  `matrixAvgL1Error_nonneg`, `matrixAvgL1Error_self`, `matrixAvgL1Error_symm`,
  `matrixAvgL1Error_eq_zero_iff`, `matrixAvgL1Error_triangle`, `matrixAvgL1Error_smul`,
  `matrixAvgL1Error_le_of_entry_le`, `matrixAvgL1Error_fpga_vs_host_binary128`.
- **PDIPM SDP residuals, relative gap, and central-path singularity**: `sdpPrimalFeasError`,
  `sdpPrimalFeasError_nonneg`, `sdpPrimalFeasError_eq_zero_iff`, `sdpRelativeGap`,
  `sdpRelativeGap_nonneg`, `sdpRelativeGap_le_abs_gap`, `sdpRelativeGap_eq_zero_iff`,
  `sdp_zero_relativeGap_optimal`, `IsCentralPathIterate`, `centralPath_duality_gap_trace`,
  `centralPath_det_prod`, `exists_pdipm_singular_limit_witness`.
- **SDPA FPGA offloading criterion**: `sdpaMinOffloadOps` (`10^6`), `shouldOffloadSdpaGemm`,
  `shouldOffloadSdpaGemm_of_square`, `shouldOffloadSdpaGemm_of_gt`,
  `not_shouldOffloadSdpaGemm_iff`, `sdpa_offload_concrete_cases`.

## Source Correspondence

- `rgemm_fccm23.tex` Eq. `\label{errs}` (line 270) & lines 353, 533–535: average $L^1$ norm
  $E_{\mathrm{L1}} = \frac{1}{n^2}\sum_{i=0}^{n-1}\sum_{j=0}^{n-1}|C^F_{ij} - C^R_{ij}|$
  comparing FPGA `mm` and CPU `Rgemm` -> `matrixAvgL1Error`,
  `matrixAvgL1Error_fpga_vs_host_binary128`.
- `rgemm_fccm23.tex` Section 1 (line 72) & Table `\label{sdpa_table2}` (lines 623–655):
  PDIPM near-optimal singularity, relative duality gap, and primal/dual feasibility errors ->
  `sdpPrimalFeasError`, `sdpRelativeGap`, `sdp_zero_relativeGap_optimal`,
  `IsCentralPathIterate`, `centralPath_det_prod`, `exists_pdipm_singular_limit_witness`.
- `rgemm_fccm23.tex` Section 5.2 (lines 568–572): SDPA FPGA offload condition
  `(1) m = n` or `(2) m * n * k > N_min = 10^6` -> `sdpaMinOffloadOps`,
  `shouldOffloadSdpaGemm`.
-/

@[expose] public section

namespace Papers.arxiv_2306_04087

/-! ### Matrix Average $L^1$ Norm Error Metric ($E_{\mathrm{L1}}$) -/

section MatrixAvgL1Error

/-- Average entrywise $L^1$ discrepancy `E_L1 = (∑_{i,j} |CF_{ij} - CR_{ij}|) / n^2` between two
`n × n` real matrices `CF` and `CR` (Eq. `errs`). -/
noncomputable def matrixAvgL1Error {n : ℕ} (CF CR : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (∑ i : Fin n, ∑ j : Fin n, |CF i j - CR i j|) / (n : ℝ) ^ 2

/-- Definitional expansion of `matrixAvgL1Error`. -/
theorem matrixAvgL1Error_def {n : ℕ} (CF CR : Matrix (Fin n) (Fin n) ℝ) :
    matrixAvgL1Error CF CR = (∑ i : Fin n, ∑ j : Fin n, |CF i j - CR i j|) / (n : ℝ) ^ 2 := rfl

/-- Nonnegativity of `matrixAvgL1Error`. -/
theorem matrixAvgL1Error_nonneg {n : ℕ} (CF CR : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ matrixAvgL1Error CF CR := by
  rw [matrixAvgL1Error_def]
  have hsum : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, |CF i j - CR i j| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  exact div_nonneg hsum (sq_nonneg _)

/-- Reflexivity: `matrixAvgL1Error C C = 0`. -/
@[simp] theorem matrixAvgL1Error_self {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    matrixAvgL1Error C C = 0 := by
  simp [matrixAvgL1Error_def]

/-- Symmetry: `matrixAvgL1Error CF CR = matrixAvgL1Error CR CF`. -/
theorem matrixAvgL1Error_symm {n : ℕ} (CF CR : Matrix (Fin n) (Fin n) ℝ) :
    matrixAvgL1Error CF CR = matrixAvgL1Error CR CF := by
  rw [matrixAvgL1Error_def, matrixAvgL1Error_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => abs_sub_comm _ _

/-- Definiteness for `0 < n`: `matrixAvgL1Error CF CR = 0 ↔ CF = CR`. -/
theorem matrixAvgL1Error_eq_zero_iff {n : ℕ} (hn : 0 < n) (CF CR : Matrix (Fin n) (Fin n) ℝ) :
    matrixAvgL1Error CF CR = 0 ↔ CF = CR := by
  rw [matrixAvgL1Error_def]
  have hden : (n : ℝ) ^ 2 ≠ 0 := by positivity
  rw [div_eq_zero_iff, or_iff_left hden]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => abs_nonneg _]
  constructor
  · intro h
    ext i j
    have hi : ∑ j : Fin n, |CF i j - CR i j| = 0 := h i (Finset.mem_univ i)
    have hij := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
      fun j _ => abs_nonneg (CF i j - CR i j)).mp hi j (Finset.mem_univ j)
    exact sub_eq_zero.mp (abs_eq_zero.mp hij)
  · rintro rfl
    simp

/-- Triangle inequality for `matrixAvgL1Error`. -/
theorem matrixAvgL1Error_triangle {n : ℕ} (C₁ C₂ C₃ : Matrix (Fin n) (Fin n) ℝ) :
    matrixAvgL1Error C₁ C₃ ≤ matrixAvgL1Error C₁ C₂ + matrixAvgL1Error C₂ C₃ := by
  rw [matrixAvgL1Error_def, matrixAvgL1Error_def, matrixAvgL1Error_def, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => abs_sub_le (C₁ i j) (C₂ i j) (C₃ i j)

/-- Homogeneous scaling law `matrixAvgL1Error (c • CF) (c • CR) = |c| * matrixAvgL1Error CF CR`. -/
theorem matrixAvgL1Error_smul {n : ℕ} (c : ℝ) (CF CR : Matrix (Fin n) (Fin n) ℝ) :
    matrixAvgL1Error (c • CF) (c • CR) = |c| * matrixAvgL1Error CF CR := by
  rw [matrixAvgL1Error_def, matrixAvgL1Error_def, mul_div_assoc', Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [← mul_sub, abs_mul]

/-- Entrywise domination bound: if `|CF i j - CR i j| ≤ ε` (`0 ≤ ε`) for all `i, j`, then
`matrixAvgL1Error CF CR ≤ ε`. -/
theorem matrixAvgL1Error_le_of_entry_le {n : ℕ} (CF CR : Matrix (Fin n) (Fin n) ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ i j, |CF i j - CR i j| ≤ ε) :
    matrixAvgL1Error CF CR ≤ ε := by
  by_cases hn : n = 0
  · subst hn
    have hzero : matrixAvgL1Error CF CR = 0 := by
      rw [matrixAvgL1Error_def]
      simp
    rwa [hzero]
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    have hden : 0 < (n : ℝ) ^ 2 := by positivity
    rw [matrixAvgL1Error_def, div_le_iff₀ hden]
    calc ∑ i : Fin n, ∑ j : Fin n, |CF i j - CR i j|
        ≤ ∑ _i : Fin n, ∑ _j : Fin n, ε :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
      _ = ε * (n : ℝ) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring

/-- End-to-end IEEE 754 `binary128` accuracy guarantee comparing FPGA matrix multiplication `CF`
against host CPU `Rgemm` `CR` on `n × n` matrices with entries bounded by `M`: for any matrix size
`n` with `n * binary128UnitRoundoff ≤ 1 / 2`, the average discrepancy satisfies
`matrixAvgL1Error CF CR ≤ 4 * n^2 * binary128UnitRoundoff * M^2` (explaining why `binary128`
maintains `E_L1 ~ 10^(-31)` to `10^(-28)` up to `n = 4096`, Sec. 4.2.1 & 5.1.2). -/
theorem matrixAvgL1Error_fpga_vs_host_binary128 {n : ℕ}
    (hn : (n : ℝ) * binary128UnitRoundoff ≤ 1 / 2)
    (A B : Matrix (Fin n) (Fin n) ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hA : ∀ i k, |A i k| ≤ M) (hB : ∀ k j, |B k j| ≤ M)
    (δF ηF δR ηR : Fin n → Fin n → Fin n → ℝ)
    (hδF : ∀ i j t, |δF i j t| ≤ binary128UnitRoundoff)
    (hηF : ∀ i j t, |ηF i j t| ≤ binary128UnitRoundoff)
    (hδR : ∀ i j t, |δR i j t| ≤ binary128UnitRoundoff)
    (hηR : ∀ i j t, |ηR i j t| ≤ binary128UnitRoundoff) :
    matrixAvgL1Error (FloatingPoint.flMatMul A B δF ηF) (FloatingPoint.flMatMul A B δR ηR) ≤
      4 * (n : ℝ) ^ 2 * binary128UnitRoundoff * M ^ 2 := by
  have hu : 0 ≤ binary128UnitRoundoff := binary128UnitRoundoff_pos.le
  refine matrixAvgL1Error_le_of_entry_le _ _ (by positivity) fun i j => ?_
  have hAB : (Matrix.entryAbs A * Matrix.entryAbs B) i j ≤ (n : ℝ) * M ^ 2 := by
    simp only [Matrix.mul_apply, Matrix.entryAbs_apply]
    calc ∑ t : Fin n, |A i t| * |B t j|
        ≤ ∑ _t : Fin n, M * M :=
          Finset.sum_le_sum fun t _ => mul_le_mul (hA i t) (hB t j) (abs_nonneg _) hM
      _ = (n : ℝ) * M ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hF : |FloatingPoint.flMatMul A B δF ηF i j - fpgaMatMul A B i j| ≤
      2 * (n : ℝ) ^ 2 * binary128UnitRoundoff * M ^ 2 := by
    rw [abs_sub_comm]
    have h1 := entryAbs_fpgaMatMul_sub_flMatMul_binary128_linear hn A B δF ηF hδF hηF i j
    rw [Matrix.entryAbs_apply, Matrix.sub_apply] at h1
    calc |fpgaMatMul A B i j - FloatingPoint.flMatMul A B δF ηF i j|
        ≤ 2 * (n : ℝ) * binary128UnitRoundoff * (Matrix.entryAbs A * Matrix.entryAbs B) i j := h1
      _ ≤ 2 * (n : ℝ) * binary128UnitRoundoff * ((n : ℝ) * M ^ 2) :=
          mul_le_mul_of_nonneg_left hAB (by positivity)
      _ = 2 * (n : ℝ) ^ 2 * binary128UnitRoundoff * M ^ 2 := by ring
  have hR : |fpgaMatMul A B i j - FloatingPoint.flMatMul A B δR ηR i j| ≤
      2 * (n : ℝ) ^ 2 * binary128UnitRoundoff * M ^ 2 := by
    have h1 := entryAbs_fpgaMatMul_sub_flMatMul_binary128_linear hn A B δR ηR hδR hηR i j
    rw [Matrix.entryAbs_apply, Matrix.sub_apply] at h1
    calc |fpgaMatMul A B i j - FloatingPoint.flMatMul A B δR ηR i j|
        ≤ 2 * (n : ℝ) * binary128UnitRoundoff * (Matrix.entryAbs A * Matrix.entryAbs B) i j := h1
      _ ≤ 2 * (n : ℝ) * binary128UnitRoundoff * ((n : ℝ) * M ^ 2) :=
          mul_le_mul_of_nonneg_left hAB (by positivity)
      _ = 2 * (n : ℝ) ^ 2 * binary128UnitRoundoff * M ^ 2 := by ring
  calc |FloatingPoint.flMatMul A B δF ηF i j - FloatingPoint.flMatMul A B δR ηR i j|
      ≤ |FloatingPoint.flMatMul A B δF ηF i j - fpgaMatMul A B i j| +
          |fpgaMatMul A B i j - FloatingPoint.flMatMul A B δR ηR i j| :=
        abs_sub_le _ (fpgaMatMul A B i j) _
    _ ≤ 2 * (n : ℝ) ^ 2 * binary128UnitRoundoff * M ^ 2 +
          2 * (n : ℝ) ^ 2 * binary128UnitRoundoff * M ^ 2 := add_le_add hF hR
    _ = 4 * (n : ℝ) ^ 2 * binary128UnitRoundoff * M ^ 2 := by ring

end MatrixAvgL1Error

/-! ### Semidefinite Programming (PDIPM) Residuals, Relative Gap, and Singularity -/

section SemidefiniteProgramming

/-- Primal feasibility residual `∑_{i=0}^{m-1} |tr(A_i X) - b_i|` for a standard-form
semidefinite program (Table `sdpa_table2`). -/
def sdpPrimalFeasError {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (b : Fin m → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin m, |Matrix.trace (A i * X) - b i|

/-- Definitional expansion of `sdpPrimalFeasError`. -/
theorem sdpPrimalFeasError_def {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (b : Fin m → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    sdpPrimalFeasError A b X = ∑ i : Fin m, |Matrix.trace (A i * X) - b i| := rfl

/-- Nonnegativity of `sdpPrimalFeasError`. -/
theorem sdpPrimalFeasError_nonneg {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (b : Fin m → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ sdpPrimalFeasError A b X :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- Exact equivalence: `sdpPrimalFeasError A b X = 0` iff every equality constraint
`tr(A_i X) = b_i` holds. -/
theorem sdpPrimalFeasError_eq_zero_iff {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (b : Fin m → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    sdpPrimalFeasError A b X = 0 ↔ ∀ i : Fin m, Matrix.trace (A i * X) = b i := by
  rw [sdpPrimalFeasError_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _]
  refine ⟨fun h i => sub_eq_zero.mp (abs_eq_zero.mp (h i (Finset.mem_univ i))),
    fun h i _ => by simp [h i]⟩

/-- SDPA normalized relative duality gap
`|dualObj - primalObj| / max 1 ((|primalObj| + |dualObj|) / 2)` (Table `sdpa_table2`). -/
noncomputable def sdpRelativeGap {m n : ℕ} (C X : Matrix (Fin n) (Fin n) ℝ)
    (b y : Fin m → ℝ) : ℝ :=
  |Matrix.sdpDualObj b y - Matrix.sdpPrimalObj C X| /
    max 1 ((|Matrix.sdpPrimalObj C X| + |Matrix.sdpDualObj b y|) / 2)

/-- Definitional expansion of `sdpRelativeGap`. -/
theorem sdpRelativeGap_def {m n : ℕ} (C X : Matrix (Fin n) (Fin n) ℝ) (b y : Fin m → ℝ) :
    sdpRelativeGap C X b y =
      |Matrix.sdpDualObj b y - Matrix.sdpPrimalObj C X| /
        max 1 ((|Matrix.sdpPrimalObj C X| + |Matrix.sdpDualObj b y|) / 2) := rfl

/-- Nonnegativity of `sdpRelativeGap`. -/
theorem sdpRelativeGap_nonneg {m n : ℕ} (C X : Matrix (Fin n) (Fin n) ℝ) (b y : Fin m → ℝ) :
    0 ≤ sdpRelativeGap C X b y := by
  rw [sdpRelativeGap_def]
  have hden : (0 : ℝ) < max 1 ((|Matrix.sdpPrimalObj C X| + |Matrix.sdpDualObj b y|) / 2) :=
    lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  exact div_nonneg (abs_nonneg _) hden.le

/-- `sdpRelativeGap` never exceeds the unnormalized duality gap `|dualObj - primalObj|`. -/
theorem sdpRelativeGap_le_abs_gap {m n : ℕ} (C X : Matrix (Fin n) (Fin n) ℝ) (b y : Fin m → ℝ) :
    sdpRelativeGap C X b y ≤ |Matrix.sdpDualObj b y - Matrix.sdpPrimalObj C X| := by
  rw [sdpRelativeGap_def]
  exact div_le_self (abs_nonneg _) (le_max_left _ _)

/-- Exact equivalence: `sdpRelativeGap C X b y = 0` iff primal and dual objectives agree. -/
theorem sdpRelativeGap_eq_zero_iff {m n : ℕ} (C X : Matrix (Fin n) (Fin n) ℝ) (b y : Fin m → ℝ) :
    sdpRelativeGap C X b y = 0 ↔ Matrix.sdpPrimalObj C X = Matrix.sdpDualObj b y := by
  rw [sdpRelativeGap_def]
  have hden : max 1 ((|Matrix.sdpPrimalObj C X| + |Matrix.sdpDualObj b y|) / 2) ≠ 0 := by positivity
  rw [div_eq_zero_iff, or_iff_left hden, abs_eq_zero, sub_eq_zero, eq_comm]

/-- Zero relative gap on feasible primal-dual iterates `(X, y)` certifies global primal and dual
optimality over `ProperCone.psdCone n` (bridging directly to `Matrix.sdp_optimal_of_zero_gap`). -/
theorem sdp_zero_relativeGap_optimal {m n : ℕ}
    {A : Fin m → Matrix (Fin n) (Fin n) ℝ} {b : Fin m → ℝ}
    {C X : Matrix (Fin n) (Fin n) ℝ} {y : Fin m → ℝ}
    (hP : Matrix.IsSdpPrimalFeasible A b X) (hD : Matrix.IsSdpDualFeasible A C y)
    (hgap : sdpRelativeGap C X b y = 0) :
    (∀ X', Matrix.IsSdpPrimalFeasible A b X' →
        Matrix.sdpPrimalObj C X' ≤ Matrix.sdpPrimalObj C X) ∧
      (∀ y', Matrix.IsSdpDualFeasible A C y' →
        Matrix.sdpDualObj b y ≤ Matrix.sdpDualObj b y') :=
  Matrix.sdp_optimal_of_zero_gap hP hD ((sdpRelativeGap_eq_zero_iff C X b y).mp hgap)

/-- Primal–Dual Interior-Point Method (PDIPM) central-path predicate `X * S = μ • 1` for strictly
positive-definite iterates `X, S ≻ 0` and barrier parameter `μ > 0` (Sec. 1, line 72). -/
def IsCentralPathIterate {n : ℕ} (X S : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ) : Prop :=
  0 < μ ∧ X.PosDef ∧ S.PosDef ∧ X * S = μ • (1 : Matrix (Fin n) (Fin n) ℝ)

/-- Definitional expansion of `IsCentralPathIterate`. -/
theorem isCentralPathIterate_def {n : ℕ} (X S : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ) :
    IsCentralPathIterate X S μ =
      (0 < μ ∧ X.PosDef ∧ S.PosDef ∧ X * S = μ • (1 : Matrix (Fin n) (Fin n) ℝ)) := rfl

/-- On any central-path iterate `(X, S)` of parameter `μ`, the duality inner product equals
`tr(X S) = n * μ`. -/
theorem centralPath_duality_gap_trace {n : ℕ} {X S : Matrix (Fin n) (Fin n) ℝ} {μ : ℝ}
    (h : IsCentralPathIterate X S μ) :
    Matrix.trace (X * S) = (n : ℝ) * μ := by
  rw [h.2.2.2, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, mul_comm]

/-- Determinant identity `det X * det S = μ ^ n` along the PDIPM central path: as `μ → 0⁺`,
the determinant product vanishes, forcing `X` or `S` to approach singular boundary points of
`ProperCone.psdCone n` where extended-precision (`binary128`) arithmetic is required
(Sec. 1, line 72 & Table `sdpa_table2`). -/
theorem centralPath_det_prod {n : ℕ} {X S : Matrix (Fin n) (Fin n) ℝ} {μ : ℝ}
    (h : IsCentralPathIterate X S μ) :
    X.det * S.det = μ ^ n := by
  rw [← Matrix.det_mul, h.2.2.2, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]

/-- Non-vacuity witness on `2 × 2` symmetric matrices (`Matrix.SymmFrobenius 2`,
`ProperCone.psdCone 2`): explicit central-path family `X(μ), S(μ)` approaching
singular rank-1 primal–dual optima with exact zero relative gap and primal feasibility error. -/
theorem exists_pdipm_singular_limit_witness :
    ∃ (A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 1 → ℝ)
      (C Xstar : Matrix (Fin 2) (Fin 2) ℝ) (ystar : Fin 1 → ℝ),
      (∀ (μ : ℝ), 0 < μ →
        ∃ Xμ Sμ : Matrix (Fin 2) (Fin 2) ℝ,
          IsCentralPathIterate Xμ Sμ μ ∧
            Xμ.det * Sμ.det = μ ^ 2 ∧
            sdpRelativeGap C Xμ b ystar ≤ 2 * μ) ∧
      Matrix.IsSdpPrimalFeasible A b Xstar ∧
      Matrix.IsSdpDualFeasible A C ystar ∧
      sdpPrimalFeasError A b Xstar = 0 ∧
      sdpRelativeGap C Xstar b ystar = 0 ∧
      Xstar.det = 0 ∧
      (Matrix.sdpSlack A C ystar).det = 0 := by
  let A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ => 1
  let b : Fin 1 → ℝ := fun _ => 1
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(-1 : ℝ), (-2 : ℝ)]
  let Xstar : Matrix (Fin 2) (Fin 2) ℝ := Matrix.vecMulVec ![1, 0] ![1, 0]
  let ystar : Fin 1 → ℝ := fun _ => -1
  refine ⟨A, b, C, Xstar, ystar, fun μ hμ => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · let Xμ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, μ]
    let Sμ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![μ, 1]
    have hXpos : Xμ.PosDef := Matrix.PosDef.diagonal fun i => by
      fin_cases i
      · exact zero_lt_one
      · exact hμ
    have hSpos : Sμ.PosDef := Matrix.PosDef.diagonal fun i => by
      fin_cases i
      · exact hμ
      · exact zero_lt_one
    have hprod : Xμ * Sμ = μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Xμ, Sμ, Matrix.mul_diagonal, mul_comm]
    have hcp : IsCentralPathIterate Xμ Sμ μ := ⟨hμ, hXpos, hSpos, hprod⟩
    refine ⟨Xμ, Sμ, hcp, centralPath_det_prod hcp, ?_⟩
    have hPobj : Matrix.sdpPrimalObj C Xμ = -1 - 2 * μ := by
      simp [Matrix.sdpPrimalObj_def, Matrix.trace, Fin.sum_univ_two, C, Xμ]
      ring
    have hDobj : Matrix.sdpDualObj b ystar = -1 := by
      simp [Matrix.sdpDualObj_def, b, ystar]
    have hgap_num : |Matrix.sdpDualObj b ystar - Matrix.sdpPrimalObj C Xμ| = 2 * μ := by
      rw [hDobj, hPobj, show (-1 : ℝ) - (-1 - 2 * μ) = 2 * μ by ring, abs_of_pos (by linarith)]
    exact le_trans (sdpRelativeGap_le_abs_gap C Xμ b ystar) (le_of_eq hgap_num)
  · refine ⟨Matrix.posSemidef_vecMulVec_self ![1, 0], fun i => ?_⟩
    fin_cases i
    simp [Matrix.trace, Fin.sum_univ_two, A, Xstar, b]
  · rw [Matrix.isSdpDualFeasible_iff]
    have hslack : Matrix.sdpSlack A C ystar = Matrix.vecMulVec ![0, 1] ![0, 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.sdpSlack_apply, Matrix.vecMulVec_apply, A, C, ystar]; norm_num
    rw [hslack]
    exact Matrix.posSemidef_vecMulVec_self ![0, 1]
  · rw [sdpPrimalFeasError_eq_zero_iff]
    intro i
    fin_cases i
    simp [Matrix.trace, Fin.sum_univ_two, A, Xstar, b]
  · rw [sdpRelativeGap_eq_zero_iff]
    simp [Matrix.sdpPrimalObj_def, Matrix.sdpDualObj_def, Matrix.trace, Fin.sum_univ_two,
      C, Xstar, b, ystar]
  · simp [Xstar, Matrix.det_fin_two]
  · simp [Matrix.sdpSlack_apply, Matrix.det_fin_two, A, C, ystar]

end SemidefiniteProgramming

/-! ### SDPA FPGA Offloading Dispatch Heuristic -/

section SdpaDispatch

/-- Predefined minimum operation count parameter `N_min = 10^6` controlling FPGA offloading in
SDPA-binary128 (Sec. 5.2, line 571). -/
def sdpaMinOffloadOps : ℕ :=
  10 ^ 6

/-- Definitional expansion of `sdpaMinOffloadOps`. -/
@[simp] theorem sdpaMinOffloadOps_eq : sdpaMinOffloadOps = 10 ^ 6 := rfl

/-- SDPA GEMM FPGA offloading predicate (Sec. 5.2, lines 570–571): an `(m × k) × (k × n)`
multiplication is accelerated on the FPGA iff either `(1) m = n` or `(2) m * n * k > N_min`. -/
def shouldOffloadSdpaGemm (m n k : ℕ) (nMin : ℕ := sdpaMinOffloadOps) : Prop :=
  m = n ∨ m * n * k > nMin

/-- Definitional expansion of `shouldOffloadSdpaGemm`. -/
theorem shouldOffloadSdpaGemm_def (m n k nMin : ℕ) :
    shouldOffloadSdpaGemm m n k nMin = (m = n ∨ m * n * k > nMin) := rfl

/-- Decidability of the SDPA FPGA offload criterion `shouldOffloadSdpaGemm`. -/
instance instDecidableShouldOffloadSdpaGemm (m n k nMin : ℕ) :
    Decidable (shouldOffloadSdpaGemm m n k nMin) :=
  inferInstanceAs (Decidable (m = n ∨ m * n * k > nMin))

/-- Square-output dispatch rule: whenever `m = n`, SDPA offloads `Rgemm` to the FPGA
regardless of `k` and `nMin`. -/
theorem shouldOffloadSdpaGemm_of_square {m n : ℕ} (hmn : m = n) (k nMin : ℕ) :
    shouldOffloadSdpaGemm m n k nMin :=
  Or.inl hmn

/-- Large-volume dispatch rule: whenever `nMin < m * n * k`, SDPA offloads `Rgemm` to the
FPGA. -/
theorem shouldOffloadSdpaGemm_of_gt {m n k nMin : ℕ} (hgt : nMin < m * n * k) :
    shouldOffloadSdpaGemm m n k nMin :=
  Or.inr hgt

/-- Host-execution characterization: SDPA keeps `Rgemm` on the host CPU iff `m ≠ n` and
`m * n * k ≤ nMin`. -/
theorem not_shouldOffloadSdpaGemm_iff (m n k nMin : ℕ) :
    ¬ shouldOffloadSdpaGemm m n k nMin ↔ m ≠ n ∧ m * n * k ≤ nMin := by
  rw [shouldOffloadSdpaGemm_def, not_or, gt_iff_lt, not_lt]

/-- Concrete verification of the three SDPA dispatch regimes at `N_min = 10^6`:
square small (`256 × 256 × 64` -> FPGA), non-square large (`100 × 200 × 100` -> FPGA), and
non-square threshold boundary (`100 × 200 × 50` -> host CPU). -/
theorem sdpa_offload_concrete_cases :
    shouldOffloadSdpaGemm 256 256 64 sdpaMinOffloadOps ∧
      shouldOffloadSdpaGemm 100 200 100 sdpaMinOffloadOps ∧
      ¬ shouldOffloadSdpaGemm 100 200 50 sdpaMinOffloadOps := by
  decide

end SdpaDispatch

end Papers.arxiv_2306_04087
