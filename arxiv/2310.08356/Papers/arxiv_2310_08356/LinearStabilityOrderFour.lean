module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gauthier Wissocq, Rémi Abgrall, "A new
   local and explicit kinetic method for linear and non-linear convection-diffusion problems
   with finite kinetic speeds: I. One-dimensional case", arXiv:2310.08356,
   https://arxiv.org/abs/2310.08356v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_08356/README.md.
-/

public import Papers.arxiv_2310_08356.Defs
public import Papers.arxiv_2310_08356.LinearStabilityOrderOneTwo
public import PaperLib.NumericalAnalysis.TimeIntegration.AlgebraicStability
public import PaperLib.NumericalAnalysis.TimeIntegration.DeferredCorrection
public import PaperLib.NumericalAnalysis.TimeIntegration.IMEXRungeKutta

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Papers.arxiv_2310_08356.TimeSpaceDiscretization

/-!
# Linear Stability Analysis for Fourth-Order Time Integration in `arXiv:2310.08356v1`

Complete Fourier linear stability analysis of the one-dimensional kinetic transport equation
`∂_t y = -a ∂_x y` (`a > 0`, `z = -λ g`, `λ = a Δt / Δx ≥ 0`) for the fourth-order Lobatto IIIC
and Lobatto IIIA schemes, both in implicit `ℒ²` form and under deferred correction (DeC) stage
iterations (`arXiv:2310.08356v1`, under standard Lean axioms):

- **Fourth-order Lobatto IIIC implicit `ℒ²` stability**: exact cubic characteristic polynomial
  `det(I_3 - z A) = -(z^3 - 6 z^2 + 18 z - 24) / 24` and non-vanishing on `Re(z) ≤ 0`, explicit
  `3 × 3` inverse of `lobattoIIIC4.stabilityPencil z`, equality of the last-row sum and the
  `(1, 3)`-Padé rational stability function `(-6 z - 24) / (z^3 - 6 z^2 + 18 z - 24)`, rank-1
  positive semidefiniteness of `lobattoIIIC4.burrageButcherMatrix`, algebraic stability,
  $A$-stability, $L$-stability, and unconditional CFL stability for `fourierSymbol1`,
  `fourierSymbol2`, and `fourierSymbol4`.
- **Fourth-order DeC (`M = 4`) matrix polynomial and general Micalizzi–Torlo theorem**: explicit
  `3 × 3` matrix formula (`(1 / 576) • ...`) for `decTransportMatrix lobattoIIIC4 4 z` and
  coincidence of its last-row sum with `Dahlquist.expTaylorPoly 4 z`; general Micalizzi–Torlo
  amplification theorem over any `ButcherTableau` satisfying the linear order-`M` tree conditions
  `bᵀ A^m 1 = 1 / (m + 1)!` (`m < M`), proving that `M` DeC iterations of any stiffly accurate
  `M`-th order Runge–Kutta tableau produce `Dahlquist.expTaylorPoly M z`; instantiation on
  `lobattoIIIC4`, `lobattoIIIA4`, `lobattoIIIC2`, and `lobattoIIIA2` (including agreement for all
  `K ≤ 4` iterations and divergence at `K = 5`).
- **Critical CFL stability bounds for fourth-order DeC (`M = 4`)**:
  - Imaginary-axis identity `‖expTaylorPoly 4 (i y)‖^2 = 1 - y^6 (8 - y^2) / 576` and exact
    imaginary-axis stability interval `|y| ≤ 2 √2`.
  - Centered fourth-order stencil `δ_x^4`: stability for all `0 ≤ λ ≤ 206 / 100` (covering both
    the critical table bound `2.06` and the benchmark value `λ = 2`) and explicit instability at
    `λ = 207 / 100` (`θ = arccos (-9 / 40)`).
  - First-order upwind stencil `δ_x^1`: exact necessary and sufficient cubic criterion
    `λ^3 - 2 λ^2 + 3 λ - 3 ≤ 0` for `0 ≤ λ`, proving stability on `[0, 139 / 100]` and
    instability at `λ = 140 / 100` (`θ = π`).
  - Second-order upwind stencil `δ_x^2`: stability for all `0 ≤ λ ≤ 174 / 100` and explicit
    instability at `λ = 175 / 100` (`θ = arccos (-1 / 2)`), confirming that `λ > 1` is reached for
    all three spatial discretizations.

## Main declarations
- `det_lobattoIIIC4_stabilityPencil`, `inv_lobattoIIIC4_stabilityPencil`,
  `lobattoIIIC4_stabilityFunction`, `lobattoIIIC4_isAlgebraicallyStable`,
  `lobattoIIIC4_isAStable`, `lobattoIIIC4_isLStable`.
- `decTransportMatrix_lobattoIIIC4_four`,
  `sum_lastRow_decTransportMatrix_lobattoIIIC4_four_eq_expTaylorPoly`,
  `micalizziTorlo_rkReadout`, `micalizziTorlo_stifflyAccurate`, `micalizziTorlo_lobattoIIIC4`,
  `micalizziTorlo_lobattoIIIA4`, `micalizziTorlo_lobattoIIIC2`, `micalizziTorlo_lobattoIIIA2`.
- `norm_sq_expTaylorPoly_four_mul_I`, `norm_expTaylorPoly_four_mul_I_le_one_iff`,
  `dec4_fourierSymbol4_stable_of_le_206_div_100`, `dec4_fourierSymbol4_stable_at_two`,
  `dec4_fourierSymbol4_unstable_at_207_div_100`, `dec4_fourierSymbol1_stable_iff`,
  `dec4_fourierSymbol1_stable_of_le_139_div_100`, `dec4_fourierSymbol1_unstable_at_140_div_100`,
  `dec4_fourierSymbol2_stable_of_le_174_div_100`, `dec4_fourierSymbol2_unstable_at_175_div_100`,
  `dec4_exists_gt_one_stable_all_operators`.

## Source correspondence
- `main6.tex` (`arXiv:2310.08356v1`, Section 4.3.3, lines 989–1063,
  `M = 4` rows of Tables 1–2, lines 1064–1110, and Section 5 CFL choice, line 1126; `M = 1, 2, 3,
  5, 6` table entries and `M = 5, 6` stability separation are in `LinearStabilityTablesOrderFour`).
-/

public section

namespace Papers.arxiv_2310_08356

open scoped Matrix

/-! ### Section 4.3.3: Fourth-Order Lobatto IIIC Implicit `ℒ²` Stability -/

section FourthOrderImplicitL2

private lemma fin3_val_two : (2 : Fin 3).1 = 2 := rfl

private lemma one_fin3_01 {R : Type*} [Zero R] [One R] :
    (1 : Matrix (Fin 3) (Fin 3) R) 0 1 = 0 := Matrix.one_apply_ne (by decide)
private lemma one_fin3_02 {R : Type*} [Zero R] [One R] :
    (1 : Matrix (Fin 3) (Fin 3) R) 0 2 = 0 := Matrix.one_apply_ne (by decide)
private lemma one_fin3_10 {R : Type*} [Zero R] [One R] :
    (1 : Matrix (Fin 3) (Fin 3) R) 1 0 = 0 := Matrix.one_apply_ne (by decide)
private lemma one_fin3_12 {R : Type*} [Zero R] [One R] :
    (1 : Matrix (Fin 3) (Fin 3) R) 1 2 = 0 := Matrix.one_apply_ne (by decide)
private lemma one_fin3_20 {R : Type*} [Zero R] [One R] :
    (1 : Matrix (Fin 3) (Fin 3) R) 2 0 = 0 := Matrix.one_apply_ne (by decide)
private lemma one_fin3_21 {R : Type*} [Zero R] [One R] :
    (1 : Matrix (Fin 3) (Fin 3) R) 2 1 = 0 := Matrix.one_apply_ne (by decide)

private lemma ext_fin3_matrix {R : Type*} {M N : Matrix (Fin 3) (Fin 3) R}
    (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1) (h02 : M 0 2 = N 0 2)
    (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) (h12 : M 1 2 = N 1 2)
    (h20 : M 2 0 = N 2 0) (h21 : M 2 1 = N 2 1) (h22 : M 2 2 = N 2 2) : M = N := by
  ext i j; fin_cases i <;> fin_cases j <;> assumption

/-- Exact cubic characteristic polynomial
`det(I_3 - z A) = -(z^3 - 6 z^2 + 18 z - 24) / 24` of `lobattoIIIC4`. -/
theorem det_lobattoIIIC4_stabilityPencil (z : ℂ) :
    (lobattoIIIC4.stabilityPencil z).det = -(z ^ 3 - 6 * z ^ 2 + 18 * z - 24) / 24 := by
  rw [Matrix.det_fin_three]
  simp only [ButcherTableau.stabilityPencil_apply, Matrix.one_apply_eq, one_fin3_01, one_fin3_02,
    one_fin3_10, one_fin3_12, one_fin3_20, one_fin3_21, lobattoIIIC4_matrix_00,
    lobattoIIIC4_matrix_01, lobattoIIIC4_matrix_02, lobattoIIIC4_matrix_10,
    lobattoIIIC4_matrix_11, lobattoIIIC4_matrix_12, lobattoIIIC4_matrix_20,
    lobattoIIIC4_matrix_21, lobattoIIIC4_matrix_22]
  push_cast; ring

/-- The cubic denominator `z^3 - 6 z^2 + 18 z - 24` of `lobattoIIIC4` never vanishes on the closed
left half-plane `Re(z) ≤ 0`. -/
theorem lobattoIIIC4_denom_ne_zero_of_re_nonpos {z : ℂ} (hz : z.re ≤ 0) :
    z ^ 3 - 6 * z ^ 2 + 18 * z - 24 ≠ 0 := by
  intro h0
  have hexp : z ^ 3 - 6 * z ^ 2 + 18 * z - 24 =
      ((z.re ^ 3 - 3 * z.re * z.im ^ 2 - 6 * z.re ^ 2 + 6 * z.im ^ 2 + 18 * z.re - 24 : ℝ) : ℂ) +
        ((z.im * (3 * z.re ^ 2 - z.im ^ 2 - 12 * z.re + 18) : ℝ) : ℂ) * Complex.I := by
    conv_lhs => rw [(Complex.re_add_im z).symm]
    push_cast
    linear_combination
      ((3 * (z.re : ℂ) - 6) * (z.im : ℂ) ^ 2 + (z.im : ℂ) ^ 3 * Complex.I) * Complex.I_sq
  rw [hexp] at h0
  have hre0 := congrArg Complex.re h0
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.zero_re] at hre0
  have hre : z.re ^ 3 - 3 * z.re * z.im ^ 2 - 6 * z.re ^ 2 + 6 * z.im ^ 2 +
      18 * z.re - 24 = 0 := by linarith
  have him0 := congrArg Complex.im h0
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.zero_im] at him0
  have him : z.im * (3 * z.re ^ 2 - z.im ^ 2 - 12 * z.re + 18) = 0 := by linarith
  rcases mul_eq_zero.mp him with hy0 | hy2
  · rw [hy0] at hre
    have hx3 : z.re ^ 3 ≤ 0 := by nlinarith [sq_nonneg z.re]
    nlinarith [sq_nonneg z.re]
  · have hcomb : -8 * z.re ^ 3 + 48 * z.re ^ 2 - 108 * z.re + 84 = 0 := by
      linear_combination hre + (6 - 3 * z.re) * hy2
    have hx3 : z.re ^ 3 ≤ 0 := by nlinarith [sq_nonneg z.re]
    nlinarith [sq_nonneg z.re]

/-- Non-vanishing of `(lobattoIIIC4.stabilityPencil z).det` on `Re(z) ≤ 0`. -/
theorem det_lobattoIIIC4_stabilityPencil_ne_zero_of_re_nonpos {z : ℂ} (hz : z.re ≤ 0) :
    (lobattoIIIC4.stabilityPencil z).det ≠ 0 := by
  rw [det_lobattoIIIC4_stabilityPencil]
  exact div_ne_zero (neg_ne_zero.mpr (lobattoIIIC4_denom_ne_zero_of_re_nonpos hz)) (by norm_num)

/-- Explicit `3 × 3` inverse of `lobattoIIIC4.stabilityPencil z = I_3 - z A` whenever
`z^3 - 6 z^2 + 18 z - 24 ≠ 0`. -/
theorem inv_lobattoIIIC4_stabilityPencil {z : ℂ} (hz : z ^ 3 - 6 * z ^ 2 + 18 * z - 24 ≠ 0) :
    (lobattoIIIC4.stabilityPencil z)⁻¹ =
      (z ^ 3 - 6 * z ^ 2 + 18 * z - 24)⁻¹ •
        Matrix.of fun i j : Fin 3 ↦
          match i.1, j.1 with
          | 0, 0 => -3 * z ^ 2 + 14 * z - 24
          | 0, 1 => -4 * z ^ 2 + 8 * z
          | 0, 2 => z ^ 2 - 4 * z
          | 1, 0 => z ^ 2 - 4 * z
          | 1, 1 => 8 * z - 24
          | 1, 2 => -z ^ 2 + 2 * z
          | 2, 0 => -z ^ 2 - 4 * z
          | 2, 1 => 4 * z ^ 2 - 16 * z
          | 2, 2 => -3 * z ^ 2 + 14 * z - 24
          | _, _ => 0 := by
  have hmul : (z ^ 3 - 6 * z ^ 2 + 18 * z - 24)⁻¹ * (z ^ 3 - 6 * z ^ 2 + 18 * z - 24) = 1 :=
    inv_mul_cancel₀ hz
  refine Matrix.inv_eq_right_inv
    (ext_fin3_matrix ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;>
    rw [Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_three] <;>
    simp only [ButcherTableau.stabilityPencil_apply, Matrix.of_apply, Fin.val_zero, Fin.val_one,
      fin3_val_two, Matrix.one_apply_eq, one_fin3_01, one_fin3_02, one_fin3_10, one_fin3_12,
      one_fin3_20, one_fin3_21, lobattoIIIC4_matrix_00, lobattoIIIC4_matrix_01,
      lobattoIIIC4_matrix_02, lobattoIIIC4_matrix_10, lobattoIIIC4_matrix_11,
      lobattoIIIC4_matrix_12, lobattoIIIC4_matrix_20, lobattoIIIC4_matrix_21,
      lobattoIIIC4_matrix_22, smul_eq_mul] <;>
    push_cast
  · linear_combination hmul
  · ring
  · ring
  · ring
  · linear_combination hmul
  · ring
  · ring
  · ring
  · linear_combination hmul

/-- Equivalence between the implicit Fourier stage equation `ŷ = ŷ_0 + z A ŷ` and the inverted
system `ŷ = (I_3 - z A)⁻¹ ŷ_0` for `lobattoIIIC4`. -/
theorem lobattoIIIC4_fourier_stage_eq_iff {z : ℂ} (hz : z ^ 3 - 6 * z ^ 2 + 18 * z - 24 ≠ 0)
    (y₀ y : Fin 3 → ℂ) :
    y = y₀ + z • (lobattoIIIC4.complexMatrix *ᵥ y) ↔
      y = (lobattoIIIC4.stabilityPencil z)⁻¹ *ᵥ y₀ := by
  have hdet : IsUnit (lobattoIIIC4.stabilityPencil z).det := by
    rw [det_lobattoIIIC4_stabilityPencil]
    exact (div_ne_zero (neg_ne_zero.mpr hz) (by norm_num)).isUnit
  have hpencil : ∀ v : Fin 3 → ℂ,
      lobattoIIIC4.stabilityPencil z *ᵥ v = v - z • (lobattoIIIC4.complexMatrix *ᵥ v) :=
    fun v ↦ by
      rw [ButcherTableau.stabilityPencil_def, Matrix.sub_mulVec, Matrix.one_mulVec,
        Matrix.smul_mulVec]
  constructor
  · intro hy
    have h1 : lobattoIIIC4.stabilityPencil z *ᵥ y = y₀ := by
      rw [hpencil]; ext i; have hi := congr_fun hy i
      simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢; linear_combination hi
    rw [← h1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  · intro hy
    have h1 : lobattoIIIC4.stabilityPencil z *ᵥ y = y₀ := by
      rw [hy, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    rw [hpencil] at h1; ext i; have hi := congr_fun h1 i
    simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢; linear_combination hi

/-- Summing the last row of `(lobattoIIIC4.stabilityPencil z)⁻¹` yields
`(-6 z - 24) / (z^3 - 6 z^2 + 18 z - 24)`. -/
theorem sum_lastRow_inv_lobattoIIIC4_stabilityPencil {z : ℂ}
    (hz : z ^ 3 - 6 * z ^ 2 + 18 * z - 24 ≠ 0) :
    (∑ j : Fin 3, (lobattoIIIC4.stabilityPencil z)⁻¹ 2 j) =
      (-6 * z - 24) / (z ^ 3 - 6 * z ^ 2 + 18 * z - 24) := by
  rw [inv_lobattoIIIC4_stabilityPencil hz, Fin.sum_univ_three]
  simp only [Matrix.smul_apply, Matrix.of_apply, fin3_val_two, Fin.val_zero, Fin.val_one,
    smul_eq_mul]
  rw [eq_div_iff hz]
  linear_combination (-6 * z - 24) * (inv_mul_cancel₀ hz)

/-- Explicit `(1, 3)`-Padé rational formula
`R(z) = (-6 z - 24) / (z^3 - 6 z^2 + 18 z - 24)` for `lobattoIIIC4.stabilityFunction`. -/
theorem lobattoIIIC4_stabilityFunction {z : ℂ} (hz : z ^ 3 - 6 * z ^ 2 + 18 * z - 24 ≠ 0) :
    lobattoIIIC4.stabilityFunction z = (-6 * z - 24) / (z ^ 3 - 6 * z ^ 2 + 18 * z - 24) := by
  have hdet : (lobattoIIIC4.stabilityPencil z).det ≠ 0 := by
    rw [det_lobattoIIIC4_stabilityPencil]
    exact div_ne_zero (neg_ne_zero.mpr hz) (by norm_num)
  rw [lobattoIIIC4.stabilityFunction_of_det_ne_zero hdet, inv_lobattoIIIC4_stabilityPencil hz]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, ButcherTableau.complexWeights_apply,
    lobattoIIIC4_weights_0, lobattoIIIC4_weights_1, lobattoIIIC4_weights_2, Matrix.smul_apply,
    Matrix.of_apply, Fin.val_zero, Fin.val_one, fin3_val_two, Pi.one_apply, smul_eq_mul, mul_one]
  push_cast; rw [eq_div_iff hz]
  linear_combination (-z ^ 3 + 6 * z ^ 2 - 24 * z) * (inv_mul_cancel₀ hz)

/-- Because `lobattoIIIC4` is stiffly accurate, its Runge–Kutta `stabilityFunction` agrees with
the sum of the last row of `(I_3 - z A)⁻¹`. -/
theorem lobattoIIIC4_stabilityFunction_eq_sum_lastRow {z : ℂ}
    (hz : z ^ 3 - 6 * z ^ 2 + 18 * z - 24 ≠ 0) :
    lobattoIIIC4.stabilityFunction z = ∑ j : Fin 3, (lobattoIIIC4.stabilityPencil z)⁻¹ 2 j := by
  rw [lobattoIIIC4_stabilityFunction hz, sum_lastRow_inv_lobattoIIIC4_stabilityPencil hz]

/-- Rank-1 outer-product form of `lobattoIIIC4.burrageButcherMatrix` with entries
`((1, -2, 1)ᵀ (1, -2, 1)) / 36`. -/
theorem lobattoIIIC4_burrageButcherMatrix :
    lobattoIIIC4.burrageButcherMatrix =
      (1 / 36 : ℝ) •
        Matrix.of fun i j : Fin 3 ↦
          match i.1, j.1 with
          | 0, 0 => (1 : ℝ)
          | 0, 1 => -2
          | 0, 2 => 1
          | 1, 0 => -2
          | 1, 1 => 4
          | 1, 2 => -2
          | 2, 0 => 1
          | 2, 1 => -2
          | 2, 2 => 1
          | _, _ => 0 := by
  refine ext_fin3_matrix ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [ButcherTableau.burrageButcherMatrix_apply, Matrix.smul_apply, Matrix.of_apply,
      Fin.val_zero, Fin.val_one, fin3_val_two, lobattoIIIC4_weights_0, lobattoIIIC4_weights_1,
      lobattoIIIC4_weights_2, lobattoIIIC4_matrix_00, lobattoIIIC4_matrix_01,
      lobattoIIIC4_matrix_02, lobattoIIIC4_matrix_10, lobattoIIIC4_matrix_11,
      lobattoIIIC4_matrix_12, lobattoIIIC4_matrix_20, lobattoIIIC4_matrix_21,
      lobattoIIIC4_matrix_22, smul_eq_mul] <;>
    norm_num

/-- `lobattoIIIC4` is algebraically stable (`b_i > 0` and
`xᵀ M x = (x_0 - 2 x_1 + x_2)^2 / 36 ≥ 0`). -/
theorem lobattoIIIC4_isAlgebraicallyStable : lobattoIIIC4.IsAlgebraicallyStable := by
  rw [ButcherTableau.isAlgebraicallyStable_iff]
  refine ⟨fun i ↦ by fin_cases i <;> norm_num, ?_⟩
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨lobattoIIIC4.isHermitian_burrageButcherMatrix, fun x ↦ ?_⟩
  have hquad : dotProduct x (lobattoIIIC4.burrageButcherMatrix *ᵥ x) =
      (1 / 36 : ℝ) * (x 0 - 2 * x 1 + x 2) ^ 2 := by
    rw [lobattoIIIC4_burrageButcherMatrix]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.smul_apply, Matrix.of_apply,
      Fin.val_zero, Fin.val_one, fin3_val_two, smul_eq_mul]
    ring
  rw [star_trivial, hquad]; positivity

/-- `lobattoIIIC4` is $A$-stable (`det(I_3 - z A) ≠ 0` and `‖R(z)‖ ≤ 1` for all `Re(z) ≤ 0`). -/
theorem lobattoIIIC4_isAStable : lobattoIIIC4.IsAStable :=
  lobattoIIIC4_isAlgebraicallyStable.isAStable fun _ hz ↦
    det_lobattoIIIC4_stabilityPencil_ne_zero_of_re_nonpos hz

/-- `lobattoIIIC4` is $L$-stable ($A$-stable and stiffly accurate with `det(A) = 1 / 24 ≠ 0`,
hence `R(z) → 0` as `‖z‖ → ∞`). -/
theorem lobattoIIIC4_isLStable : lobattoIIIC4.IsLStable := by
  refine ⟨lobattoIIIC4_isAStable, lobattoIIIC4.tendsto_stabilityFunction_cobounded_zero ?_ ?_⟩
  · rw [Matrix.det_fin_three]; norm_num
  · exact ⟨2, fun j ↦ by fin_cases j <;> rfl⟩

private lemma neg_mul_re_nonpos_four {lam : ℝ} (hlam : 0 ≤ lam) {g : ℂ} (hg : 0 ≤ g.re) :
    (-(lam : ℂ) * g).re ≤ 0 := by
  simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  nlinarith

/-- Unconditional CFL stability of the implicit `ℒ²` `lobattoIIIC4` transport scheme with
`δ_x^1` (`0 ≤ λ`). -/
theorem lobattoIIIC4_fourierSymbol1_unconditionally_stable {lam : ℝ} (hlam : 0 ≤ lam) (θ : ℝ) :
    ‖lobattoIIIC4.stabilityFunction (-(lam : ℂ) * fourierSymbol1 θ)‖ ≤ 1 :=
  (lobattoIIIC4_isAStable _ (neg_mul_re_nonpos_four hlam (fourierSymbol1_re_nonneg θ))).2

/-- Unconditional CFL stability of the implicit `ℒ²` `lobattoIIIC4` transport scheme with
`δ_x^2` (`0 ≤ λ`). -/
theorem lobattoIIIC4_fourierSymbol2_unconditionally_stable {lam : ℝ} (hlam : 0 ≤ lam) (θ : ℝ) :
    ‖lobattoIIIC4.stabilityFunction (-(lam : ℂ) * fourierSymbol2 θ)‖ ≤ 1 :=
  (lobattoIIIC4_isAStable _ (neg_mul_re_nonpos_four hlam (fourierSymbol2_re_nonneg θ))).2

/-- Unconditional CFL stability of the implicit `ℒ²` `lobattoIIIC4` transport scheme with
`δ_x^4` (`0 ≤ λ`). -/
theorem lobattoIIIC4_fourierSymbol4_unconditionally_stable {lam : ℝ} (hlam : 0 ≤ lam) (θ : ℝ) :
    ‖lobattoIIIC4.stabilityFunction (-(lam : ℂ) * fourierSymbol4 θ)‖ ≤ 1 :=
  (lobattoIIIC4_isAStable _ (neg_mul_re_nonpos_four hlam (fourierSymbol4_re_nonneg θ))).2

end FourthOrderImplicitL2

/-! ### Section 4.3.3: DeC4 Matrix Polynomial and General Micalizzi–Torlo Amplification Theorem -/

section FourthOrderDeCAndMicalizziTorlo

private lemma mul_lobattoIIIC4_complexMatrix_eq (M N : Matrix (Fin 3) (Fin 3) ℂ)
    (h00 : (M 0 0 + M 0 1 + M 0 2) / 6 = N 0 0)
    (h01 : -M 0 0 / 3 + 5 * M 0 1 / 12 + 2 * M 0 2 / 3 = N 0 1)
    (h02 : M 0 0 / 6 - M 0 1 / 12 + M 0 2 / 6 = N 0 2)
    (h10 : (M 1 0 + M 1 1 + M 1 2) / 6 = N 1 0)
    (h11 : -M 1 0 / 3 + 5 * M 1 1 / 12 + 2 * M 1 2 / 3 = N 1 1)
    (h12 : M 1 0 / 6 - M 1 1 / 12 + M 1 2 / 6 = N 1 2)
    (h20 : (M 2 0 + M 2 1 + M 2 2) / 6 = N 2 0)
    (h21 : -M 2 0 / 3 + 5 * M 2 1 / 12 + 2 * M 2 2 / 3 = N 2 1)
    (h22 : M 2 0 / 6 - M 2 1 / 12 + M 2 2 / 6 = N 2 2) :
    M * lobattoIIIC4.complexMatrix = N := by
  refine ext_fin3_matrix ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    rw [Matrix.mul_apply, Fin.sum_univ_three] <;>
    simp only [ButcherTableau.complexMatrix_apply, lobattoIIIC4_matrix_00, lobattoIIIC4_matrix_01,
      lobattoIIIC4_matrix_02, lobattoIIIC4_matrix_10, lobattoIIIC4_matrix_11,
      lobattoIIIC4_matrix_12, lobattoIIIC4_matrix_20, lobattoIIIC4_matrix_21,
      lobattoIIIC4_matrix_22] <;>
    push_cast
  · linear_combination h00
  · linear_combination h01
  · linear_combination h02
  · linear_combination h10
  · linear_combination h11
  · linear_combination h12
  · linear_combination h20
  · linear_combination h21
  · linear_combination h22

private lemma lobattoIIIC4_complexMatrix_sq :
    lobattoIIIC4.complexMatrix ^ 2 =
      (1 / 144 : ℂ) •
        Matrix.of fun i j : Fin 3 ↦
          match i.1, j.1 with
          | 0, 0 => (0 : ℂ)
          | 0, 1 => -12
          | 0, 2 => 12
          | 1, 0 => 12
          | 1, 1 => 9
          | 1, 2 => -3
          | 2, 0 => 24
          | 2, 1 => 48
          | 2, 2 => 0
          | _, _ => 0 := by
  rw [sq]
  refine mul_lobattoIIIC4_complexMatrix_eq _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp <;> norm_num

private lemma lobattoIIIC4_complexMatrix_cube :
    lobattoIIIC4.complexMatrix ^ 3 =
      (1 / 144 : ℂ) •
        Matrix.of fun i j : Fin 3 ↦
          match i.1, j.1 with
          | 0, 0 => (0 : ℂ)
          | 0, 1 => 3
          | 0, 2 => 3
          | 1, 0 => 3
          | 1, 1 => -9 / 4
          | 1, 2 => 3 / 4
          | 2, 0 => 12
          | 2, 1 => 12
          | 2, 2 => 0
          | _, _ => 0 := by
  rw [pow_succ lobattoIIIC4.complexMatrix 2, lobattoIIIC4_complexMatrix_sq]
  refine mul_lobattoIIIC4_complexMatrix_eq _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp <;> norm_num

private lemma lobattoIIIC4_complexMatrix_pow_four :
    lobattoIIIC4.complexMatrix ^ 4 =
      (1 / 576 : ℂ) •
        Matrix.of fun i j : Fin 3 ↦
          match i.1, j.1 with
          | 0, 0 => (4 : ℂ)
          | 0, 1 => 13
          | 0, 2 => 1
          | 1, 0 => 1
          | 1, 1 => -23 / 4
          | 1, 2 => 13 / 4
          | 2, 0 => 16
          | 2, 1 => 4
          | 2, 2 => 4
          | _, _ => 0 := by
  rw [pow_succ lobattoIIIC4.complexMatrix 3, lobattoIIIC4_complexMatrix_cube]
  refine mul_lobattoIIIC4_complexMatrix_eq _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp <;> norm_num

/-- Explicit `3 × 3` matrix formula for
`decTransportMatrix lobattoIIIC4 4 z = I_3 + z A + z^2 A^2 + z^3 A^3 + z^4 A^4`. -/
theorem decTransportMatrix_lobattoIIIC4_four (z : ℂ) :
    decTransportMatrix lobattoIIIC4 4 z =
      (1 / 576 : ℂ) •
        Matrix.of fun i j : Fin 3 ↦
          match i.1, j.1 with
          | 0, 0 => 4 * z ^ 4 + 96 * z + 576
          | 0, 1 => 13 * z ^ 4 + 12 * z ^ 3 - 48 * z ^ 2 - 192 * z
          | 0, 2 => z ^ 4 + 12 * z ^ 3 + 48 * z ^ 2 + 96 * z
          | 1, 0 => z ^ 4 + 12 * z ^ 3 + 48 * z ^ 2 + 96 * z
          | 1, 1 => (-23 * z ^ 4 - 36 * z ^ 3 + 144 * z ^ 2 + 960 * z + 2304) / 4
          | 1, 2 => (13 * z ^ 4 + 12 * z ^ 3 - 48 * z ^ 2 - 192 * z) / 4
          | 2, 0 => 16 * z ^ 4 + 48 * z ^ 3 + 96 * z ^ 2 + 96 * z
          | 2, 1 => 4 * z ^ 4 + 48 * z ^ 3 + 192 * z ^ 2 + 384 * z
          | 2, 2 => 4 * z ^ 4 + 96 * z + 576
          | _, _ => 0 := by
  have hdec : decTransportMatrix lobattoIIIC4 4 z =
      1 + z • lobattoIIIC4.complexMatrix + z ^ 2 • lobattoIIIC4.complexMatrix ^ 2 +
        z ^ 3 • lobattoIIIC4.complexMatrix ^ 3 + z ^ 4 • lobattoIIIC4.complexMatrix ^ 4 := by
    simp only [decTransportMatrix_succ, decTransportMatrix_zero]
    simp only [Nat.reduceAdd, pow_one]
  rw [hdec, lobattoIIIC4_complexMatrix_sq, lobattoIIIC4_complexMatrix_cube,
    lobattoIIIC4_complexMatrix_pow_four]
  refine ext_fin3_matrix ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Fin.val_zero, Fin.val_one,
      fin3_val_two, Matrix.one_apply_eq, one_fin3_01, one_fin3_02, one_fin3_10, one_fin3_12,
      one_fin3_20, one_fin3_21, ButcherTableau.complexMatrix_apply, lobattoIIIC4_matrix_00,
      lobattoIIIC4_matrix_01, lobattoIIIC4_matrix_02, lobattoIIIC4_matrix_10,
      lobattoIIIC4_matrix_11, lobattoIIIC4_matrix_12, lobattoIIIC4_matrix_20,
      lobattoIIIC4_matrix_21, lobattoIIIC4_matrix_22, smul_eq_mul] <;>
    push_cast <;> ring

/-- Four DeC iterations (`M = 4`) of `lobattoIIIC4` have last-row amplification
`1 + z + z^2 / 2 + z^3 / 6 + z^4 / 24`. -/
theorem sum_lastRow_decTransportMatrix_lobattoIIIC4_four (z : ℂ) :
    (∑ j : Fin 3, decTransportMatrix lobattoIIIC4 4 z 2 j) =
      1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 := by
  rw [decTransportMatrix_lobattoIIIC4_four, Fin.sum_univ_three]
  simp only [Matrix.smul_apply, Matrix.of_apply, fin3_val_two, Fin.val_zero, Fin.val_one,
    smul_eq_mul]
  ring

/-- The last-row amplification of `decTransportMatrix lobattoIIIC4 4 z` equals
`Dahlquist.expTaylorPoly 4 z`. -/
theorem sum_lastRow_decTransportMatrix_lobattoIIIC4_four_eq_expTaylorPoly (z : ℂ) :
    (∑ j : Fin 3, decTransportMatrix lobattoIIIC4 4 z 2 j) = Dahlquist.expTaylorPoly 4 z := by
  rw [sum_lastRow_decTransportMatrix_lobattoIIIC4_four]
  simp only [Dahlquist.expTaylorPoly_succ, Dahlquist.expTaylorPoly_zero, Nat.factorial]
  push_cast; ring

private lemma complexMatrix_pow_mulVec_one {s : ℕ} (T : ButcherTableau s) (m : ℕ) (i : Fin s) :
    ((T.complexMatrix ^ m) *ᵥ 1) i = (((T.matrix ^ m) *ᵥ 1) i : ℂ) := by
  induction m generalizing i with
  | zero => simp [Matrix.one_mulVec]
  | succ m ih =>
    have hfun : T.complexMatrix ^ m *ᵥ 1 = fun j ↦ ((T.matrix ^ m *ᵥ 1) j : ℂ) := funext ih
    rw [pow_succ', pow_succ', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hfun]
    simp [Matrix.mulVec, dotProduct]

private lemma dotProduct_complexWeights_decTransportMatrix_mulVec_one {s : ℕ}
    (T : ButcherTableau s) (M : ℕ) (z : ℂ) :
    dotProduct T.complexWeights (decTransportMatrix T M z *ᵥ 1) =
      ∑ m ∈ Finset.range (M + 1),
        z ^ m * ((∑ i : Fin s, T.weights i * ((T.matrix ^ m) *ᵥ 1) i : ℝ) : ℂ) := by
  have hvec : decTransportMatrix T M z *ᵥ 1 =
      ∑ m ∈ Finset.range (M + 1), z ^ m • ((T.complexMatrix ^ m) *ᵥ 1) := by
    induction M with
    | zero => simp [Matrix.one_mulVec]
    | succ M ih =>
      rw [decTransportMatrix_succ, Finset.sum_range_succ, Matrix.add_mulVec, ih,
        Matrix.smul_mulVec]
  rw [hvec, dotProduct]
  simp only [Finset.sum_apply, Pi.smul_apply, ButcherTableau.complexWeights_apply,
    complexMatrix_pow_mulVec_one, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma expTaylorPoly_apply_eq (K : ℕ) (z : ℂ) :
    Dahlquist.expTaylorPoly K z = ∑ j ∈ Finset.range (K + 1), z ^ j / (j.factorial : ℂ) :=
  congr_fun (Dahlquist.expTaylorPoly_def K) z

/-- **Micalizzi–Torlo DeC Runge–Kutta Readout Theorem**: for any `s`-stage `ButcherTableau` `T`
satisfying the linear Runge–Kutta order-`(M + 1)` tree conditions
`bᵀ A^m 1 = 1 / (m + 1)!` for all `m < M + 1`, the Runge–Kutta quadrature readout of `M` deferred
correction stage iterations equals `Dahlquist.expTaylorPoly (M + 1) z`. -/
theorem micalizziTorlo_rkReadout {s M : ℕ} (T : ButcherTableau s)
    (hord : ∀ m < M + 1,
      (∑ i : Fin s, T.weights i * ((T.matrix ^ m *ᵥ 1) i)) = ((m + 1).factorial : ℝ)⁻¹)
    (z : ℂ) :
    1 + z * dotProduct T.complexWeights (decTransportMatrix T M z *ᵥ 1) =
      Dahlquist.expTaylorPoly (M + 1) z := by
  rw [dotProduct_complexWeights_decTransportMatrix_mulVec_one, Finset.mul_sum]
  conv_rhs =>
    rw [expTaylorPoly_apply_eq, Finset.sum_range_succ', pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [hord m (Finset.mem_range.mp hm)]
  push_cast
  rw [div_eq_mul_inv]; ring

/-- For any stiffly accurate `(s + 1)`-stage tableau `T`, the last-row sum of
`decTransportMatrix T (M + 1) z` equals the Runge–Kutta readout
`1 + z * bᵀ (decTransportMatrix T M z *ᵥ 1)`. -/
theorem micalizziTorlo_lastRow_succ_eq_rkReadout {s M : ℕ} (T : ButcherTableau (s + 1))
    (hSA : T.IsStifflyAccurate) (z : ℂ) :
    (∑ j : Fin (s + 1), decTransportMatrix T (M + 1) z (Fin.last s) j) =
      1 + z * dotProduct T.complexWeights (decTransportMatrix T M z *ᵥ 1) := by
  have hSA' := ButcherTableau.isStifflyAccurate_iff.mp hSA
  have hmul_one : ∀ B : Matrix (Fin (s + 1)) (Fin (s + 1)) ℂ,
      (∑ j : Fin (s + 1), B (Fin.last s) j) = (B *ᵥ 1) (Fin.last s) := fun B ↦ by
    simp [Matrix.mulVec, dotProduct]
  rw [hmul_one, decTransportMatrix_succ_eq_one_add, Matrix.add_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
  simp only [Pi.add_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    ButcherTableau.complexMatrix_apply, ButcherTableau.complexWeights_apply, hSA']

/-- **General Micalizzi–Torlo DeC Amplification Theorem (Stiffly Accurate Case)**: for any stiffly
accurate `(s + 1)`-stage `ButcherTableau` `T` satisfying the linear order-`M` tree conditions
`bᵀ A^m 1 = 1 / (m + 1)!` (`m < M`), the last-row amplification factor after `M` DeC iterations
equals the truncated exponential Taylor polynomial `Dahlquist.expTaylorPoly M z`, independent of
the specific implicit Runge–Kutta tableau `T`. -/
theorem micalizziTorlo_stifflyAccurate {s M : ℕ} (T : ButcherTableau (s + 1))
    (hSA : T.IsStifflyAccurate)
    (hord : ∀ m < M,
      (∑ i : Fin (s + 1), T.weights i * ((T.matrix ^ m *ᵥ 1) i)) = ((m + 1).factorial : ℝ)⁻¹)
    (z : ℂ) :
    (∑ j : Fin (s + 1), decTransportMatrix T M z (Fin.last s) j) =
      Dahlquist.expTaylorPoly M z := by
  cases M with
  | zero =>
    simp [decTransportMatrix_zero, Dahlquist.expTaylorPoly_zero, Matrix.one_apply]
  | succ M =>
    rw [micalizziTorlo_lastRow_succ_eq_rkReadout T hSA z, micalizziTorlo_rkReadout T hord z]

/-- Stage-iteration formulation of `micalizziTorlo_stifflyAccurate`: starting from unit Fourier
initial stages `1`, the final stage `(decTransportIter T z 1 M) (Fin.last s)` after `M` DeC
iterations equals `Dahlquist.expTaylorPoly M z`. -/
theorem micalizziTorlo_stifflyAccurate_iter {s M : ℕ} (T : ButcherTableau (s + 1))
    (hSA : T.IsStifflyAccurate)
    (hord : ∀ m < M,
      (∑ i : Fin (s + 1), T.weights i * ((T.matrix ^ m *ᵥ 1) i)) = ((m + 1).factorial : ℝ)⁻¹)
    (z : ℂ) :
    decTransportIter T z 1 M (Fin.last s) = Dahlquist.expTaylorPoly M z := by
  rw [decTransportIter_one_eq_mulVec_one]
  simpa [Matrix.mulVec, dotProduct] using micalizziTorlo_stifflyAccurate T hSA hord z

/-- **Scheme Invariance of DeC Amplification**: any two stiffly accurate Runge–Kutta tableaux `T₁`
and `T₂` (possibly with different stage counts) satisfying the linear order-`M` tree conditions
produce identical DeC amplification functions `Dahlquist.expTaylorPoly K z` for every iteration
count `K ≤ M`. -/
theorem micalizziTorlo_stifflyAccurate_invariance {s₁ s₂ M : ℕ}
    (T₁ : ButcherTableau (s₁ + 1)) (T₂ : ButcherTableau (s₂ + 1))
    (hSA₁ : T₁.IsStifflyAccurate) (hSA₂ : T₂.IsStifflyAccurate)
    (hord₁ : ∀ m < M,
      (∑ i : Fin (s₁ + 1), T₁.weights i * ((T₁.matrix ^ m *ᵥ 1) i)) = ((m + 1).factorial : ℝ)⁻¹)
    (hord₂ : ∀ m < M,
      (∑ i : Fin (s₂ + 1), T₂.weights i * ((T₂.matrix ^ m *ᵥ 1) i)) = ((m + 1).factorial : ℝ)⁻¹)
    {K : ℕ} (hKM : K ≤ M) (z : ℂ) :
    (∑ j : Fin (s₁ + 1), decTransportMatrix T₁ K z (Fin.last s₁) j) =
      ∑ j : Fin (s₂ + 1), decTransportMatrix T₂ K z (Fin.last s₂) j := by
  rw [micalizziTorlo_stifflyAccurate T₁ hSA₁ (fun m hm ↦ hord₁ m (lt_of_lt_of_le hm hKM)),
    micalizziTorlo_stifflyAccurate T₂ hSA₂ (fun m hm ↦ hord₂ m (lt_of_lt_of_le hm hKM))]

private lemma mulVec_fin3_eq (A : Matrix (Fin 3) (Fin 3) ℝ) (u v : Fin 3 → ℝ)
    (h0 : A 0 0 * u 0 + A 0 1 * u 1 + A 0 2 * u 2 = v 0)
    (h1 : A 1 0 * u 0 + A 1 1 * u 1 + A 1 2 * u 2 = v 1)
    (h2 : A 2 0 * u 0 + A 2 1 * u 1 + A 2 2 * u 2 = v 2) :
    A *ᵥ u = v := by
  ext i; fin_cases i <;> simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma lobattoIIIC4_pow_mulVec_one :
    (lobattoIIIC4.matrix ^ 0 *ᵥ 1 = ![1, 1, 1]) ∧
    (lobattoIIIC4.matrix ^ 1 *ᵥ 1 = ![0, 1 / 2, 1]) ∧
    (lobattoIIIC4.matrix ^ 2 *ᵥ 1 = ![0, 1 / 8, 1 / 2]) ∧
    (lobattoIIIC4.matrix ^ 3 *ᵥ 1 = ![1 / 24, 1 / 96, 1 / 6]) ∧
    (lobattoIIIC4.matrix ^ 4 *ᵥ 1 = ![1 / 32, -1 / 384, 1 / 24]) := by
  have h0 : lobattoIIIC4.matrix ^ 0 *ᵥ 1 = ![1, 1, 1] := by
    ext i; fin_cases i <;> simp [Matrix.one_mulVec]
  have h1 : lobattoIIIC4.matrix ^ 1 *ᵥ 1 = ![0, 1 / 2, 1] := by
    rw [pow_one]; exact mulVec_fin3_eq _ _ _ (by norm_num) (by norm_num) (by norm_num)
  have h2 : lobattoIIIC4.matrix ^ 2 *ᵥ 1 = ![0, 1 / 8, 1 / 2] := by
    rw [pow_succ' lobattoIIIC4.matrix 1, ← Matrix.mulVec_mulVec, h1]
    exact mulVec_fin3_eq _ _ _ (by norm_num) (by norm_num) (by norm_num)
  have h3 : lobattoIIIC4.matrix ^ 3 *ᵥ 1 = ![1 / 24, 1 / 96, 1 / 6] := by
    rw [pow_succ' lobattoIIIC4.matrix 2, ← Matrix.mulVec_mulVec, h2]
    exact mulVec_fin3_eq _ _ _ (by norm_num) (by norm_num) (by norm_num)
  have h4 : lobattoIIIC4.matrix ^ 4 *ᵥ 1 = ![1 / 32, -1 / 384, 1 / 24] := by
    rw [pow_succ' lobattoIIIC4.matrix 3, ← Matrix.mulVec_mulVec, h3]
    exact mulVec_fin3_eq _ _ _ (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h0, h1, h2, h3, h4⟩

private lemma lobattoIIIA4_pow_mulVec_one :
    (lobattoIIIA4.matrix ^ 0 *ᵥ 1 = ![1, 1, 1]) ∧
    (lobattoIIIA4.matrix ^ 1 *ᵥ 1 = ![0, 1 / 2, 1]) ∧
    (lobattoIIIA4.matrix ^ 2 *ᵥ 1 = ![0, 1 / 8, 1 / 2]) ∧
    (lobattoIIIA4.matrix ^ 3 *ᵥ 1 = ![0, 1 / 48, 1 / 6]) ∧
    (lobattoIIIA4.matrix ^ 4 *ᵥ 1 = ![0, 0, 1 / 24]) := by
  have h0 : lobattoIIIA4.matrix ^ 0 *ᵥ 1 = ![1, 1, 1] := by
    ext i; fin_cases i <;> simp [Matrix.one_mulVec]
  have h1 : lobattoIIIA4.matrix ^ 1 *ᵥ 1 = ![0, 1 / 2, 1] := by
    rw [pow_one]; exact mulVec_fin3_eq _ _ _ (by norm_num) (by norm_num) (by norm_num)
  have h2 : lobattoIIIA4.matrix ^ 2 *ᵥ 1 = ![0, 1 / 8, 1 / 2] := by
    rw [pow_succ' lobattoIIIA4.matrix 1, ← Matrix.mulVec_mulVec, h1]
    exact mulVec_fin3_eq _ _ _ (by norm_num) (by norm_num) (by norm_num)
  have h3 : lobattoIIIA4.matrix ^ 3 *ᵥ 1 = ![0, 1 / 48, 1 / 6] := by
    rw [pow_succ' lobattoIIIA4.matrix 2, ← Matrix.mulVec_mulVec, h2]
    exact mulVec_fin3_eq _ _ _ (by norm_num) (by norm_num) (by norm_num)
  have h4 : lobattoIIIA4.matrix ^ 4 *ᵥ 1 = ![0, 0, 1 / 24] := by
    rw [pow_succ' lobattoIIIA4.matrix 3, ← Matrix.mulVec_mulVec, h3]
    exact mulVec_fin3_eq _ _ _ (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h0, h1, h2, h3, h4⟩

/-- `lobattoIIIC4` satisfies the linear Runge–Kutta order-4 tree conditions
`bᵀ A^m 1 = 1 / (m + 1)!` for `m < 4`. -/
theorem lobattoIIIC4_linearOrder_four :
    ∀ m < 4,
      (∑ i : Fin 3, lobattoIIIC4.weights i * ((lobattoIIIC4.matrix ^ m *ᵥ 1) i)) =
        ((m + 1).factorial : ℝ)⁻¹ := by
  obtain ⟨h0, h1, h2, h3, _⟩ := lobattoIIIC4_pow_mulVec_one
  intro m hm
  interval_cases m
  · rw [h0, Fin.sum_univ_three]; norm_num [Nat.factorial]
  · rw [h1, Fin.sum_univ_three]; norm_num [Nat.factorial]
  · rw [h2, Fin.sum_univ_three]; norm_num [Nat.factorial]
  · rw [h3, Fin.sum_univ_three]; norm_num [Nat.factorial]

/-- `lobattoIIIA4` satisfies the linear Runge–Kutta order-4 tree conditions
`bᵀ A^m 1 = 1 / (m + 1)!` for `m < 4`. -/
theorem lobattoIIIA4_linearOrder_four :
    ∀ m < 4,
      (∑ i : Fin 3, lobattoIIIA4.weights i * ((lobattoIIIA4.matrix ^ m *ᵥ 1) i)) =
        ((m + 1).factorial : ℝ)⁻¹ := by
  obtain ⟨h0, h1, h2, h3, _⟩ := lobattoIIIA4_pow_mulVec_one
  intro m hm
  interval_cases m
  · rw [h0, Fin.sum_univ_three]; norm_num [Nat.factorial]
  · rw [h1, Fin.sum_univ_three]; norm_num [Nat.factorial]
  · rw [h2, Fin.sum_univ_three]; norm_num [Nat.factorial]
  · rw [h3, Fin.sum_univ_three]; norm_num [Nat.factorial]

/-- `lobattoIIIC2` satisfies the linear Runge–Kutta order-2 tree conditions
`bᵀ A^m 1 = 1 / (m + 1)!` for `m < 2`. -/
theorem lobattoIIIC2_linearOrder_two :
    ∀ m < 2,
      (∑ i : Fin 2, lobattoIIIC2.weights i * ((lobattoIIIC2.matrix ^ m *ᵥ 1) i)) =
        ((m + 1).factorial : ℝ)⁻¹ := by
  intro m hm
  interval_cases m
  · simp only [pow_zero, Matrix.one_mulVec, Fin.sum_univ_two, lobattoIIIC2_weights, Pi.one_apply,
      Nat.factorial]
    norm_num
  · simp only [pow_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two, lobattoIIIC2_weights,
      lobattoIIIC2_matrix_10, lobattoIIIC2_matrix_11, lobattoIIIC2_matrix_00,
      lobattoIIIC2_matrix_01, Pi.one_apply, Nat.factorial]
    norm_num

/-- `lobattoIIIA2` satisfies the linear Runge–Kutta order-2 tree conditions
`bᵀ A^m 1 = 1 / (m + 1)!` for `m < 2`. -/
theorem lobattoIIIA2_linearOrder_two :
    ∀ m < 2,
      (∑ i : Fin 2, lobattoIIIA2.weights i * ((lobattoIIIA2.matrix ^ m *ᵥ 1) i)) =
        ((m + 1).factorial : ℝ)⁻¹ := by
  intro m hm
  interval_cases m
  · simp only [pow_zero, Matrix.one_mulVec, Fin.sum_univ_two, lobattoIIIA2_weights, Pi.one_apply,
      Nat.factorial]
    norm_num
  · simp only [pow_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two, lobattoIIIA2_weights,
      lobattoIIIA2_matrix_10, lobattoIIIA2_matrix_11, lobattoIIIA2_matrix_00,
      lobattoIIIA2_matrix_01, Pi.one_apply, Nat.factorial]
    norm_num

/-- Instantiation of `micalizziTorlo_stifflyAccurate` on `lobattoIIIC4` (`M = 4`). -/
theorem micalizziTorlo_lobattoIIIC4 (z : ℂ) :
    (∑ j : Fin 3, decTransportMatrix lobattoIIIC4 4 z 2 j) = Dahlquist.expTaylorPoly 4 z :=
  micalizziTorlo_stifflyAccurate lobattoIIIC4 lobattoIIIC4_isStifflyAccurate
    lobattoIIIC4_linearOrder_four z

/-- Instantiation of `micalizziTorlo_stifflyAccurate` on `lobattoIIIA4` (`M = 4`). -/
theorem micalizziTorlo_lobattoIIIA4 (z : ℂ) :
    (∑ j : Fin 3, decTransportMatrix lobattoIIIA4 4 z 2 j) = Dahlquist.expTaylorPoly 4 z :=
  micalizziTorlo_stifflyAccurate lobattoIIIA4 lobattoIIIA4_isStifflyAccurate
    lobattoIIIA4_linearOrder_four z

/-- Instantiation of `micalizziTorlo_stifflyAccurate` on `lobattoIIIC2` (`M = 2`). -/
theorem micalizziTorlo_lobattoIIIC2 (z : ℂ) :
    (∑ j : Fin 2, decTransportMatrix lobattoIIIC2 2 z 1 j) = Dahlquist.expTaylorPoly 2 z :=
  micalizziTorlo_stifflyAccurate lobattoIIIC2 lobattoIIIC2_isStifflyAccurate
    lobattoIIIC2_linearOrder_two z

/-- Instantiation of `micalizziTorlo_stifflyAccurate` on `lobattoIIIA2` (`M = 2`). -/
theorem micalizziTorlo_lobattoIIIA2 (z : ℂ) :
    (∑ j : Fin 2, decTransportMatrix lobattoIIIA2 2 z 1 j) = Dahlquist.expTaylorPoly 2 z :=
  micalizziTorlo_stifflyAccurate lobattoIIIA2 lobattoIIIA2_isStifflyAccurate
    lobattoIIIA2_linearOrder_two z

/-- Fourth-order Lobatto IIIC and Lobatto IIIA produce identical DeC amplification functions
`Dahlquist.expTaylorPoly K z` for all `K ≤ 4` iterations (`K = 0, 1, 2, 3, 4`). -/
theorem lobattoIIIC4_eq_lobattoIIIA4_dec_amplification {K : ℕ} (hK : K ≤ 4) (z : ℂ) :
    (∑ j : Fin 3, decTransportMatrix lobattoIIIC4 K z 2 j) =
      ∑ j : Fin 3, decTransportMatrix lobattoIIIA4 K z 2 j :=
  micalizziTorlo_stifflyAccurate_invariance lobattoIIIC4 lobattoIIIA4
    lobattoIIIC4_isStifflyAccurate lobattoIIIA4_isStifflyAccurate
    lobattoIIIC4_linearOrder_four lobattoIIIA4_linearOrder_four hK z

/-- Beyond the minimal `M = 4` iterations (`M = 5`), `lobattoIIIC4` (`bᵀ A^4 1 = 1 / 96`) and
`lobattoIIIA4` (`bᵀ A^4 1 = 1 / 144`) have distinct DeC amplification functions. -/
theorem lobattoIIIC4_ne_lobattoIIIA4_dec_five :
    (∑ j : Fin 3, decTransportMatrix lobattoIIIC4 5 (1 : ℂ) 2 j) ≠
      ∑ j : Fin 3, decTransportMatrix lobattoIIIA4 5 (1 : ℂ) 2 j := by
  obtain ⟨hC0, hC1, hC2, hC3, hC4⟩ := lobattoIIIC4_pow_mulVec_one
  obtain ⟨hA0, hA1, hA2, hA3, hA4⟩ := lobattoIIIA4_pow_mulVec_one
  change (∑ j : Fin 3, decTransportMatrix lobattoIIIC4 (4 + 1) (1 : ℂ) (Fin.last 2) j) ≠
    ∑ j : Fin 3, decTransportMatrix lobattoIIIA4 (4 + 1) (1 : ℂ) (Fin.last 2) j
  rw [micalizziTorlo_lastRow_succ_eq_rkReadout lobattoIIIC4 lobattoIIIC4_isStifflyAccurate,
    micalizziTorlo_lastRow_succ_eq_rkReadout lobattoIIIA4 lobattoIIIA4_isStifflyAccurate]
  change 1 + (1 : ℂ) * dotProduct lobattoIIIC4.complexWeights
      (decTransportMatrix lobattoIIIC4 4 1 *ᵥ 1) ≠
    1 + (1 : ℂ) * dotProduct lobattoIIIA4.complexWeights
      (decTransportMatrix lobattoIIIA4 4 1 *ᵥ 1)
  rw [dotProduct_complexWeights_decTransportMatrix_mulVec_one,
    dotProduct_complexWeights_decTransportMatrix_mulVec_one]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, one_pow, one_mul,
    hC0, hC1, hC2, hC3, hC4, hA0, hA1, hA2, hA3, hA4, Fin.sum_univ_three]
  norm_num

end FourthOrderDeCAndMicalizziTorlo

/-! ### Section 4.3.3: DeC4 Imaginary-Axis Region and Critical CFL Bounds -/

section FourthOrderCFLBounds

private lemma norm_sq_eq_re_sq_add_im_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

private lemma norm_le_one_iff_sq_le_one (z : ℂ) : ‖z‖ ≤ 1 ↔ ‖z‖ ^ 2 ≤ 1 :=
  ⟨fun _ ↦ by nlinarith [norm_nonneg z], fun _ ↦ by nlinarith [norm_nonneg z]⟩

private lemma one_lt_norm_iff_one_lt_sq (z : ℂ) : 1 < ‖z‖ ↔ 1 < ‖z‖ ^ 2 :=
  ⟨fun _ ↦ by nlinarith [norm_nonneg z], fun _ ↦ by nlinarith [norm_nonneg z]⟩

private lemma expTaylorPoly_four_eq (z : ℂ) :
    Dahlquist.expTaylorPoly 4 z = 1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 := by
  simp only [Dahlquist.expTaylorPoly_succ, Dahlquist.expTaylorPoly_zero, Nat.factorial]
  push_cast; ring

/-- Universal polynomial identity for `‖Dahlquist.expTaylorPoly 4 z‖^2` in terms of `x = -Re(z)`
and `r = ‖z‖^2`. -/
theorem norm_sq_expTaylorPoly_four (z : ℂ) :
    let x := -z.re
    let r := ‖z‖ ^ 2
    ‖Dahlquist.expTaylorPoly 4 z‖ ^ 2 =
      1 - 2 * x + 2 * x ^ 2 - 4 * x ^ 3 / 3 + 2 * x ^ 4 / 3 - r * x ^ 3 / 3 +
        r ^ 2 * (x ^ 2 + x) / 12 - r ^ 3 * (x + 1) / 72 + r ^ 4 / 576 := by
  dsimp only
  have hzr : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := norm_sq_eq_re_sq_add_im_sq z
  have hz : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
  rw [hzr, norm_sq_eq_re_sq_add_im_sq, expTaylorPoly_four_eq]
  conv_lhs => rw [hz]
  simp only [pow_succ, pow_zero, one_mul, div_eq_mul_inv,
    show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    show (6 : ℂ)⁻¹ = ((6⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    show (24 : ℂ)⁻¹ = ((24⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.one_re,
    Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- Along the imaginary axis `z = i y`, the fourth-order amplification factor satisfies
`‖expTaylorPoly 4 (i y)‖^2 = 1 - y^6 (8 - y^2) / 576`. -/
theorem norm_sq_expTaylorPoly_four_mul_I (y : ℝ) :
    ‖Dahlquist.expTaylorPoly 4 (Complex.I * (y : ℂ))‖ ^ 2 =
      1 - y ^ 6 * (8 - y ^ 2) / 576 := by
  rw [norm_sq_expTaylorPoly_four]
  have hre : (Complex.I * (y : ℂ)).re = 0 := by simp
  have hnorm : ‖Complex.I * (y : ℂ)‖ ^ 2 = y ^ 2 := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hre, hnorm]; ring

/-- Along the imaginary axis `z = i y`, `‖expTaylorPoly 4 (i y)‖ ≤ 1` holds if and only if
`|y| ≤ 2 √2`. -/
theorem norm_expTaylorPoly_four_mul_I_le_one_iff (y : ℝ) :
    ‖Dahlquist.expTaylorPoly 4 (Complex.I * (y : ℂ))‖ ≤ 1 ↔ |y| ≤ 2 * Real.sqrt 2 := by
  rw [norm_le_one_iff_sq_le_one, norm_sq_expTaylorPoly_four_mul_I]
  have hs2 : (2 * Real.sqrt 2) ^ 2 = 8 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hpos : 0 ≤ 2 * Real.sqrt 2 := by positivity
  constructor
  · intro h
    have hy8 : y ^ 6 * (y ^ 2 - 8) ≤ 0 := by linarith
    have hy2 : y ^ 2 ≤ 8 := by
      by_contra hgt
      have hy2_pos : 0 < y ^ 2 := by linarith
      have hy6_pos : 0 < y ^ 6 := by
        rw [show y ^ 6 = (y ^ 2) ^ 3 by ring]
        exact pow_pos hy2_pos 3
      nlinarith
    have habs_sq : |y| ^ 2 ≤ (2 * Real.sqrt 2) ^ 2 := by rw [sq_abs, hs2]; exact hy2
    nlinarith [abs_nonneg y]
  · intro h
    have hy2 : y ^ 2 ≤ 8 := by
      rw [← sq_abs, ← hs2]
      nlinarith [abs_nonneg y]
    have hy6 : 0 ≤ y ^ 6 := by positivity
    have hprod : 0 ≤ y ^ 6 * (8 - y ^ 2) / 576 :=
      div_nonneg (mul_nonneg hy6 (by linarith)) (by norm_num)
    linarith

/-- For the purely imaginary centered symbol `fourierSymbol4`, fourth-order DeC stability at
`0 ≤ λ` is equivalent to `λ |(fourierSymbol4 θ).im| ≤ 2 √2` for all `θ`. -/
theorem dec4_fourierSymbol4_stable_iff_bound {lam : ℝ} (hlam : 0 ≤ lam) :
    (∀ θ : ℝ, ‖Dahlquist.expTaylorPoly 4 (-(lam : ℂ) * fourierSymbol4 θ)‖ ≤ 1) ↔
      ∀ θ : ℝ, lam * |(fourierSymbol4 θ).im| ≤ 2 * Real.sqrt 2 := by
  have heq : ∀ θ : ℝ,
      -(lam : ℂ) * fourierSymbol4 θ = Complex.I * ((-(lam * (fourierSymbol4 θ).im) : ℝ) : ℂ) := by
    intro θ
    rw [fourierSymbol4_im, fourierSymbol4_apply]; push_cast; ring
  refine ⟨fun h θ ↦ ?_, fun h θ ↦ ?_⟩
  · have hθ := (norm_expTaylorPoly_four_mul_I_le_one_iff (-(lam * (fourierSymbol4 θ).im))).mp
      (heq θ ▸ h θ)
    rwa [abs_neg, abs_mul, abs_of_nonneg hlam] at hθ
  · rw [heq θ, norm_expTaylorPoly_four_mul_I_le_one_iff, abs_neg, abs_mul, abs_of_nonneg hlam]
    exact h θ

/-- Fourth-order DeC (`M = 4`) coupled with `δ_x^4` is Fourier stable for all
`0 ≤ λ ≤ 206 / 100`. -/
theorem dec4_fourierSymbol4_stable_of_le_206_div_100 {lam : ℝ} (h0 : 0 ≤ lam)
    (hlam : lam ≤ 206 / 100) (θ : ℝ) :
    ‖Dahlquist.expTaylorPoly 4 (-(lam : ℂ) * fourierSymbol4 θ)‖ ≤ 1 := by
  have heq : -(lam : ℂ) * fourierSymbol4 θ =
      Complex.I * ((-(lam * (fourierSymbol4 θ).im) : ℝ) : ℂ) := by
    rw [fourierSymbol4_im, fourierSymbol4_apply]; push_cast; ring
  rw [heq, norm_expTaylorPoly_four_mul_I_le_one_iff, abs_neg]
  set c : ℝ := Real.cos θ
  have him_sq : (fourierSymbol4 θ).im ^ 2 = (1 - c ^ 2) * (4 - c) ^ 2 / 9 := by
    rw [fourierSymbol4_im_eq]
    linear_combination ((4 - c) ^ 2 / 9) * Real.sin_sq_add_cos_sq θ
  have hsos : (206 / 100 : ℝ) ^ 2 * ((1 - c ^ 2) * (4 - c) ^ 2 / 9) ≤ 8 := by
    have hpos : 0 ≤ (10609 : ℝ) * (c ^ 2 - 4 * c - 9900 / 10609) ^ 2 +
        9191 * (c + 2836 / 9191) ^ 2 + 13898070000 / 97507319 := by positivity
    linarith
  have h1c2 : 0 ≤ (1 - c ^ 2) * (4 - c) ^ 2 / 9 := by rw [← him_sq]; positivity
  have hlam2 : lam ^ 2 ≤ (206 / 100 : ℝ) ^ 2 := by nlinarith
  have hsq : (lam * (fourierSymbol4 θ).im) ^ 2 ≤ (2 * Real.sqrt 2) ^ 2 := by
    rw [mul_pow, him_sq, mul_pow, Real.sq_sqrt (by norm_num)]
    calc lam ^ 2 * ((1 - c ^ 2) * (4 - c) ^ 2 / 9)
        ≤ (206 / 100 : ℝ) ^ 2 * ((1 - c ^ 2) * (4 - c) ^ 2 / 9) :=
          mul_le_mul_of_nonneg_right hlam2 h1c2
      _ ≤ 8 := hsos
      _ = 2 ^ 2 * 2 := by norm_num
  have hpos_rhs : 0 ≤ 2 * Real.sqrt 2 := by positivity
  rw [← sq_abs (lam * (fourierSymbol4 θ).im)] at hsq
  nlinarith [abs_nonneg (lam * (fourierSymbol4 θ).im)]

/-- Stability of fourth-order DeC (`M = 4`) coupled with `δ_x^4` at the benchmark CFL number
`λ = 2`. -/
theorem dec4_fourierSymbol4_stable_at_two (θ : ℝ) :
    ‖Dahlquist.expTaylorPoly 4 (-(2 : ℂ) * fourierSymbol4 θ)‖ ≤ 1 := by
  simpa using
    dec4_fourierSymbol4_stable_of_le_206_div_100 (lam := 2) (by norm_num) (by norm_num) θ

/-- Instability of fourth-order DeC (`M = 4`) coupled with `δ_x^4` at `λ = 207 / 100`, witnessed
at `θ = arccos (-9 / 40)`. -/
theorem dec4_fourierSymbol4_unstable_at_207_div_100 :
    ∃ θ : ℝ, 1 < ‖Dahlquist.expTaylorPoly 4 (-(207 / 100 : ℂ) * fourierSymbol4 θ)‖ := by
  let θ : ℝ := Real.arccos (-9 / 40)
  refine ⟨θ, ?_⟩
  have hcos : Real.cos θ = -9 / 40 := Real.cos_arccos (by norm_num) (by norm_num)
  have heq : -(207 / 100 : ℂ) * fourierSymbol4 θ =
      Complex.I * ((-((207 / 100 : ℝ) * (fourierSymbol4 θ).im) : ℝ) : ℂ) := by
    rw [fourierSymbol4_im, fourierSymbol4_apply]; push_cast; ring
  set y : ℝ := -((207 / 100 : ℝ) * (fourierSymbol4 θ).im)
  have hy2 : 8 < y ^ 2 := by
    have hsin2 : Real.sin θ ^ 2 = 1 - (-9 / 40 : ℝ) ^ 2 := by
      linear_combination Real.sin_sq_add_cos_sq θ - (Real.cos θ + (-9 / 40)) * hcos
    have hy2_eq : y ^ 2 =
        (207 / 100 : ℝ) ^ 2 * (Real.sin θ ^ 2 * (4 - Real.cos θ) ^ 2 / 9) := by
      dsimp only [y]; rw [neg_sq, mul_pow, fourierSymbol4_im_eq]; ring
    rw [hy2_eq, hsin2, hcos]; norm_num
  have hy6_pos : 0 < y ^ 6 := by
    rw [show y ^ 6 = (y ^ 2) ^ 3 by ring]
    exact pow_pos (by linarith) 3
  have hprod_neg : y ^ 6 * (8 - y ^ 2) / 576 < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hy6_pos (by linarith)) (by norm_num)
  rw [one_lt_norm_iff_one_lt_sq, heq, norm_sq_expTaylorPoly_four_mul_I]
  linarith

/-- Exact polynomial identity for `‖Dahlquist.expTaylorPoly 4 (-λ g_1(θ))‖^2` in terms of
`x = λ (1 - cos θ)`. -/
theorem norm_sq_expTaylorPoly_four_fourierSymbol1 (lam θ : ℝ) :
    let x := lam * (1 - Real.cos θ)
    ‖Dahlquist.expTaylorPoly 4 (-(lam : ℂ) * fourierSymbol1 θ)‖ ^ 2 =
      1 - x * (x ^ 3 * (-lam ^ 4 + 4 * lam ^ 3 - 12 * lam ^ 2 + 24 * lam - 24) +
        x ^ 2 * (4 * lam ^ 3 - 12 * lam ^ 2 + 48) - 72 * x + 72) / 36 := by
  dsimp only
  rw [norm_sq_expTaylorPoly_four]
  have hre : -( -(lam : ℂ) * fourierSymbol1 θ).re = lam * (1 - Real.cos θ) := by
    simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, fourierSymbol1_re, neg_neg]
  have hnorm : ‖-(lam : ℂ) * fourierSymbol1 θ‖ ^ 2 = 2 * lam * (lam * (1 - Real.cos θ)) := by
    rw [norm_mul, norm_neg, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      norm_sq_fourierSymbol1]
    ring
  rw [hre, hnorm]; ring

private lemma g1_monotone_aux {lam : ℝ} (h0 : 0 ≤ lam) (h32 : lam ≤ 3 / 2) (x : ℝ) :
    0 ≤ x ^ 2 * (lam ^ 4 - 4 * lam ^ 3 + 12 * lam ^ 2 - 24 * lam + 24) +
      x * (2 * lam ^ 5 - 8 * lam ^ 4 + 20 * lam ^ 3 - 36 * lam ^ 2 + 48 * lam - 48) +
      (4 * lam ^ 6 - 16 * lam ^ 5 + 40 * lam ^ 4 - 72 * lam ^ 3 + 96 * lam ^ 2 -
        96 * lam + 72) := by
  set A : ℝ := lam ^ 4 - 4 * lam ^ 3 + 12 * lam ^ 2 - 24 * lam + 24
  set B : ℝ := 2 * lam ^ 5 - 8 * lam ^ 4 + 20 * lam ^ 3 - 36 * lam ^ 2 + 48 * lam - 48
  set C : ℝ := 4 * lam ^ 6 - 16 * lam ^ 5 + 40 * lam ^ 4 - 72 * lam ^ 3 + 96 * lam ^ 2 -
    96 * lam + 72
  have hA_pos : 0 < A := by
    have hAsos : A = (lam ^ 2 - 2 * lam + 2) ^ 2 + 4 * (lam - 2) ^ 2 + 4 := by ring
    rw [hAsos]; positivity
  set b : ℝ := 3 / 2 - lam
  have hb : 0 ≤ b := by dsimp only [b]; linarith
  have hdisc : 0 ≤ (4 * A * C - B ^ 2) / 4 := by
    have hid : (4 * A * C - B ^ 2) / 4 =
        299 / 100 * ((lam - 97 / 50) ^ 2 + 4753 / 5000) * ((lam - 67 / 50) ^ 2 + 1287 / 5000) *
          ((lam - 31 / 50) ^ 2 + 5337 / 2500) * ((lam - 3 / 10) ^ 2 + 29 / 4) *
          ((lam + 1 / 5) ^ 2 + 20327 / 10000) +
        (85415124838046497 / 889892578125000000 * lam ^ 10 +
          585368717259875393 / 800903320312500000 * lam ^ 9 * b +
          5072777569947215347 / 1601806640625000000 * lam ^ 8 * b ^ 2 +
          1912746040768577929 / 200225830078125000 * lam ^ 7 * b ^ 3 +
          33605562899953447591 / 1601806640625000000 * lam ^ 6 * b ^ 4 +
          133042811512467362273 / 4004516601562500000 * lam ^ 5 * b ^ 5 +
          59907076131775842181 / 1601806640625000000 * lam ^ 4 * b ^ 6 +
          11751644180290084523 / 400451660156250000 * lam ^ 3 * b ^ 7 +
          3083509444347869789 / 200225830078125000 * lam ^ 2 * b ^ 8 +
          985875810544521337 / 200225830078125000 * lam * b ^ 9 +
          1490240320512663487 / 2002258300781250000 * b ^ 10) := by
      dsimp only [A, B, C, b]; ring
    rw [hid]; positivity
  have hquad : 4 * A * (x ^ 2 * A + x * B + C) = (2 * A * x + B) ^ 2 + (4 * A * C - B ^ 2) := by
    ring
  have h4pos : 0 ≤ 4 * A * (x ^ 2 * A + x * B + C) := by
    rw [hquad]; nlinarith [sq_nonneg (2 * A * x + B)]
  exact nonneg_of_mul_nonneg_right h4pos (by positivity)

/-- Exact necessary and sufficient CFL condition `λ^3 - 2 λ^2 + 3 λ - 3 ≤ 0` for fourth-order
DeC (`M = 4`) coupled with the first-order upwind stencil `δ_x^1` (`0 ≤ λ`). -/
theorem dec4_fourierSymbol1_stable_iff {lam : ℝ} (hlam : 0 ≤ lam) :
    (∀ θ : ℝ, ‖Dahlquist.expTaylorPoly 4 (-(lam : ℂ) * fourierSymbol1 θ)‖ ≤ 1) ↔
      lam ^ 3 - 2 * lam ^ 2 + 3 * lam - 3 ≤ 0 := by
  have hq4_pos : 0 < lam ^ 4 - 2 * lam ^ 3 + 3 * lam ^ 2 - 3 * lam + 3 := by
    have hid : lam ^ 4 - 2 * lam ^ 3 + 3 * lam ^ 2 - 3 * lam + 3 =
        (lam ^ 2 - lam) ^ 2 + 2 * (lam - 3 / 4) ^ 2 + 15 / 8 := by ring
    rw [hid]; positivity
  constructor
  · intro h
    have hpi := (norm_le_one_iff_sq_le_one _).mp (h Real.pi)
    rw [norm_sq_expTaylorPoly_four_fourierSymbol1, Real.cos_pi] at hpi
    have hfac : (lam * (1 - -1)) * ((lam * (1 - -1)) ^ 3 *
          (-lam ^ 4 + 4 * lam ^ 3 - 12 * lam ^ 2 + 24 * lam - 24) +
          (lam * (1 - -1)) ^ 2 * (4 * lam ^ 3 - 12 * lam ^ 2 + 48) -
          72 * (lam * (1 - -1)) + 72) / 36 =
        -(4 * lam / 9) * (lam ^ 3 - 2 * lam ^ 2 + 3 * lam - 3) *
          (lam ^ 4 - 2 * lam ^ 3 + 3 * lam ^ 2 - 3 * lam + 3) := by ring
    rw [hfac] at hpi
    by_contra hgt
    have hlt : 0 < lam ^ 3 - 2 * lam ^ 2 + 3 * lam - 3 := lt_of_not_ge hgt
    have hlam_pos : 0 < lam := by
      rcases eq_or_lt_of_le hlam with rfl | hp
      · norm_num at hlt
      · exact hp
    have hprod_pos : 0 < (4 * lam / 9) * (lam ^ 3 - 2 * lam ^ 2 + 3 * lam - 3) *
        (lam ^ 4 - 2 * lam ^ 3 + 3 * lam ^ 2 - 3 * lam + 3) := by positivity
    linarith
  · intro hcub θ
    have h32 : lam ≤ 3 / 2 := by
      by_contra hgt
      have hpos32 : 0 < (lam - 3 / 2) * ((lam - 1 / 4) ^ 2 + 35 / 16) + 3 / 8 := by
        have hsub : 0 < lam - 3 / 2 := by linarith
        positivity
      have hid32 : lam ^ 3 - 2 * lam ^ 2 + 3 * lam - 3 =
          (lam - 3 / 2) * ((lam - 1 / 4) ^ 2 + 35 / 16) + 3 / 8 := by ring
      linarith
    rw [norm_le_one_iff_sq_le_one, norm_sq_expTaylorPoly_four_fourierSymbol1]
    set x : ℝ := lam * (1 - Real.cos θ)
    have hx0 : 0 ≤ x := mul_nonneg hlam (by linarith [Real.cos_le_one θ])
    have hx2 : x ≤ 2 * lam := by
      dsimp only [x]; nlinarith [Real.neg_one_le_cos θ]
    have hM := g1_monotone_aux hlam h32 x
    have hQ2lam : 0 ≤ -8 * (lam ^ 3 - 2 * lam ^ 2 + 3 * lam - 3) *
        (lam ^ 4 - 2 * lam ^ 3 + 3 * lam ^ 2 - 3 * lam + 3) :=
      mul_nonneg (by linarith) hq4_pos.le
    have hQdecomp : x ^ 3 * (-lam ^ 4 + 4 * lam ^ 3 - 12 * lam ^ 2 + 24 * lam - 24) +
          x ^ 2 * (4 * lam ^ 3 - 12 * lam ^ 2 + 48) - 72 * x + 72 =
        -8 * (lam ^ 3 - 2 * lam ^ 2 + 3 * lam - 3) *
          (lam ^ 4 - 2 * lam ^ 3 + 3 * lam ^ 2 - 3 * lam + 3) +
        (2 * lam - x) * (x ^ 2 * (lam ^ 4 - 4 * lam ^ 3 + 12 * lam ^ 2 - 24 * lam + 24) +
          x * (2 * lam ^ 5 - 8 * lam ^ 4 + 20 * lam ^ 3 - 36 * lam ^ 2 + 48 * lam - 48) +
          (4 * lam ^ 6 - 16 * lam ^ 5 + 40 * lam ^ 4 - 72 * lam ^ 3 + 96 * lam ^ 2 -
            96 * lam + 72)) := by ring
    have hQpos : 0 ≤ x ^ 3 * (-lam ^ 4 + 4 * lam ^ 3 - 12 * lam ^ 2 + 24 * lam - 24) +
        x ^ 2 * (4 * lam ^ 3 - 12 * lam ^ 2 + 48) - 72 * x + 72 := by
      rw [hQdecomp]
      exact add_nonneg hQ2lam (mul_nonneg (by linarith) hM)
    have hgap : 0 ≤ x * (x ^ 3 * (-lam ^ 4 + 4 * lam ^ 3 - 12 * lam ^ 2 + 24 * lam - 24) +
        x ^ 2 * (4 * lam ^ 3 - 12 * lam ^ 2 + 48) - 72 * x + 72) / 36 :=
      div_nonneg (mul_nonneg hx0 hQpos) (by norm_num)
    linarith

/-- Fourth-order DeC (`M = 4`) coupled with `δ_x^1` is Fourier stable for all
`0 ≤ λ ≤ 139 / 100`. -/
theorem dec4_fourierSymbol1_stable_of_le_139_div_100 {lam : ℝ} (h0 : 0 ≤ lam)
    (hlam : lam ≤ 139 / 100) (θ : ℝ) :
    ‖Dahlquist.expTaylorPoly 4 (-(lam : ℂ) * fourierSymbol1 θ)‖ ≤ 1 := by
  refine (dec4_fourierSymbol1_stable_iff h0).mpr ?_ θ
  have hsub : lam - 139 / 100 ≤ 0 := by linarith
  have hq : 0 < (lam - 61 / 200) ^ 2 + 82363 / 40000 := by positivity
  have hid : lam ^ 3 - 2 * lam ^ 2 + 3 * lam - 3 =
      (lam - 139 / 100) * ((lam - 61 / 200) ^ 2 + 82363 / 40000) - 8581 / 1000000 := by ring
  rw [hid]
  have hle : (lam - 139 / 100) * ((lam - 61 / 200) ^ 2 + 82363 / 40000) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hsub hq.le
  linarith

/-- Instability of fourth-order DeC (`M = 4`) coupled with `δ_x^1` at `λ = 140 / 100`, witnessed
at `θ = π`. -/
theorem dec4_fourierSymbol1_unstable_at_140_div_100 :
    ∃ θ : ℝ, 1 < ‖Dahlquist.expTaylorPoly 4 (-(140 / 100 : ℂ) * fourierSymbol1 θ)‖ := by
  refine ⟨Real.pi, ?_⟩
  have hcast : (-(140 / 100 : ℂ)) = -(140 / 100 : ℝ) := by push_cast; ring
  rw [one_lt_norm_iff_one_lt_sq, hcast, norm_sq_expTaylorPoly_four_fourierSymbol1, Real.cos_pi]
  norm_num

private def dec4G2Poly (lam u : ℝ) : ℝ :=
  -256 * lam ^ 7 * u ^ 10 + 768 * lam ^ 7 * u ^ 9 + 3744 * lam ^ 7 * u ^ 8 -
    9936 * lam ^ 7 * u ^ 7 - 23409 * lam ^ 7 * u ^ 6 + 44712 * lam ^ 7 * u ^ 5 +
    75816 * lam ^ 7 * u ^ 4 - 69984 * lam ^ 7 * u ^ 3 - 104976 * lam ^ 7 * u ^ 2 -
    1536 * lam ^ 6 * u ^ 9 + 3456 * lam ^ 6 * u ^ 8 + 18144 * lam ^ 6 * u ^ 7 -
    30456 * lam ^ 6 * u ^ 6 - 81648 * lam ^ 6 * u ^ 5 + 69984 * lam ^ 6 * u ^ 4 +
    139968 * lam ^ 6 * u ^ 3 - 6912 * lam ^ 5 * u ^ 8 + 5760 * lam ^ 5 * u ^ 7 +
    68688 * lam ^ 5 * u ^ 6 + 7776 * lam ^ 5 * u ^ 5 - 231336 * lam ^ 5 * u ^ 4 -
    244944 * lam ^ 5 * u ^ 3 + 209952 * lam ^ 5 * u ^ 2 + 419904 * lam ^ 5 * u -
    20736 * lam ^ 4 * u ^ 7 - 5184 * lam ^ 4 * u ^ 6 + 124416 * lam ^ 4 * u ^ 5 +
    174960 * lam ^ 4 * u ^ 4 - 139968 * lam ^ 4 * u ^ 3 - 419904 * lam ^ 4 * u ^ 2 -
    31104 * lam ^ 3 * u ^ 6 + 186624 * lam ^ 2 * u ^ 4 - 839808 * lam * u ^ 2 + 2519424

private lemma norm_sq_expTaylorPoly_four_fourierSymbol2 (lam θ : ℝ) :
    let u := 1 - Real.cos θ
    ‖Dahlquist.expTaylorPoly 4 (-(lam : ℂ) * fourierSymbol2 θ)‖ ^ 2 =
      1 - lam * u ^ 2 * dec4G2Poly lam u / 3779136 := by
  dsimp only
  rw [norm_sq_expTaylorPoly_four]
  have hre : -( -(lam : ℂ) * fourierSymbol2 θ).re = lam * (1 - Real.cos θ) ^ 2 / 3 := by
    simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, fourierSymbol2_re, neg_neg]
    ring
  have hnorm : ‖-(lam : ℂ) * fourierSymbol2 θ‖ ^ 2 =
      lam ^ 2 * (1 - Real.cos θ) *
        (18 + 3 * (1 - Real.cos θ) - 4 * (1 - Real.cos θ) ^ 2) / 9 := by
    rw [norm_mul, norm_neg, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      norm_sq_fourierSymbol2]
    ring
  rw [hre, hnorm, dec4G2Poly]; ring

private lemma dec4G2Poly_top_nonneg {u : ℝ} (hu0 : 0 ≤ u) (hu2 : u ≤ 2) :
    0 ≤ dec4G2Poly (87 / 50) u := by
  set d : ℝ := 2 - u
  have hd : 0 ≤ d := by dsimp only [d]; linarith
  have hlin2 : 0 ≤ 4153 / 2000 - u := by linarith
  have hid : dec4G2Poly (87 / 50) u =
      (4153 / 2000 - u) * (1236189 * u / 100 + 750366723 / 200000) *
        ((u - 1681 / 1000) ^ 2 + 5449 / 2000) * ((u - 3081 / 2000) ^ 2 + 13 / 10000) *
        ((u + 4153 / 2000) ^ 2 + 963 / 2000) * ((u + 4511 / 2000) ^ 2 + 13 / 500) +
      (82310090717046082007101864765141496889 / 26214400000000000000000000000000000000 *
          u ^ 10 +
        202331300292203741902268528318131884489 / 2621440000000000000000000000000000000 *
          u ^ 9 * d +
        2157676909157398911748901315205915648801 / 5242880000000000000000000000000000000 *
          u ^ 8 * d ^ 2 +
        756764563178923092162568880934153179067 / 655360000000000000000000000000000000 *
          u ^ 7 * d ^ 3 +
        5280722816381966291931681891128576793069 / 2621440000000000000000000000000000000 *
          u ^ 6 * d ^ 4 +
        15047208890631272916300838495162950398007 / 6553600000000000000000000000000000000 *
          u ^ 5 * d ^ 5 +
        4530890954984410894013641329988292272269 / 2621440000000000000000000000000000000 *
          u ^ 4 * d ^ 6 +
        553987163288553052637277163828929030267 / 655360000000000000000000000000000000 *
          u ^ 3 * d ^ 7 +
        1338892323923587151235359626672406979201 / 5242880000000000000000000000000000000 *
          u ^ 2 * d ^ 8 +
        111496511477311661986975041693315785289 / 2621440000000000000000000000000000000 *
          u * d ^ 9 +
        76016733239910150171992685964121372889 / 26214400000000000000000000000000000000 *
          d ^ 10) := by
    dsimp only [dec4G2Poly, d]; ring
  rw [hid]; positivity

private lemma dec4G2Poly_ray_nonneg {t u : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hu0 : 0 ≤ u) (hu2 : u ≤ 2) :
    t ^ 7 * dec4G2Poly (87 / 50) u ≤ dec4G2Poly (87 / 50 * t) u := by
  set b : ℝ := 1 - t
  set d : ℝ := 2 - u
  have hb : 0 ≤ b := by dsimp only [b]; linarith
  have hd : 0 ≤ d := by dsimp only [d]; linarith
  set B0 : ℝ := (19683 / 4 : ℝ) * d ^ 9 + (177147 / 4) * (u * d ^ 8) + 177147 * (u ^ 2 * d ^ 7) +
    413343 * (u ^ 3 * d ^ 6) + (1240029 / 2) * (u ^ 4 * d ^ 5) +
    (1240029 / 2) * (u ^ 5 * d ^ 4) + 413343 * (u ^ 6 * d ^ 3) + 177147 * (u ^ 7 * d ^ 2) +
    (177147 / 4) * (u ^ 8 * d) + (19683 / 4) * u ^ 9
  set B1 : ℝ := (137781 / 4 : ℝ) * d ^ 9 + (1240029 / 4) * (u * d ^ 8) +
    (61430643 / 50) * (u ^ 2 * d ^ 7) + (140674401 / 50) * (u ^ 3 * d ^ 6) +
    (102509064 / 25) * (u ^ 4 * d ^ 5) + (19702683 / 5) * (u ^ 5 * d ^ 4) +
    (24938361 / 10) * (u ^ 6 * d ^ 3) + (50014503 / 50) * (u ^ 7 * d ^ 2) +
    (23009427 / 100) * (u ^ 8 * d) + (2302911 / 100) * u ^ 9
  set B2 : ℝ := (413343 / 4 : ℝ) * d ^ 9 + (3720087 / 4) * (u * d ^ 8) +
    (91289754 / 25) * (u ^ 2 * d ^ 7) + (205018128 / 25) * (u ^ 3 * d ^ 6) +
    (14499409779 / 1250) * (u ^ 4 * d ^ 5) + (2677799979 / 250) * (u ^ 5 * d ^ 4) +
    (807422904 / 125) * (u ^ 6 * d ^ 3) + (307277874 / 125) * (u ^ 7 * d ^ 2) +
    (269414343 / 500) * (u ^ 8 * d) + (131239683 / 2500) * u ^ 9
  set B3 : ℝ := (688905 / 4 : ℝ) * d ^ 9 + (6200145 / 4) * (u * d ^ 8) +
    (60289029 / 10) * (u ^ 2 * d ^ 7) + (132683103 / 10) * (u ^ 3 * d ^ 6) +
    (2274088527 / 125) * (u ^ 4 * d ^ 5) + (403711452 / 25) * (u ^ 5 * d ^ 4) +
    (291746799459 / 31250) * (u ^ 6 * d ^ 3) + (107045713377 / 31250) * (u ^ 7 * d ^ 2) +
    (45707462379 / 62500) * (u ^ 8 * d) + (4299180543 / 62500) * u ^ 9
  set B4 : ℝ := (688905 / 4 : ℝ) * d ^ 9 + (6200145 / 4) * (u * d ^ 8) +
    (74271899378079 / 12500000) * (u ^ 2 * d ^ 7) +
    (157977585231939 / 12500000) * (u ^ 3 * d ^ 6) +
    (20475823963851 / 1250000) * (u ^ 4 * d ^ 5) +
    (84754746654651 / 6250000) * (u ^ 5 * d ^ 4) +
    (93580264362267 / 12500000) * (u ^ 6 * d ^ 3) +
    (7141496566923 / 2500000) * (u ^ 7 * d ^ 2) +
    (265979226474 / 390625) * (u ^ 8 * d) + (88069031271 / 1562500) * u ^ 9
  set B5 : ℝ := (413343 / 4 : ℝ) * d ^ 9 + (1195228584107127 / 1250000000) * (u * d ^ 8) +
    (4617605257887843 / 1250000000) * (u ^ 2 * d ^ 7) +
    (4777805658540591 / 625000000) * (u ^ 3 * d ^ 6) +
    (5642950147581591 / 625000000) * (u ^ 4 * d ^ 5) +
    (7597875894793803 / 1250000000) * (u ^ 5 * d ^ 4) +
    (3106377745180047 / 1250000000) * (u ^ 6 * d ^ 3) +
    (15758060565681 / 15625000) * (u ^ 7 * d ^ 2) +
    (6312367910997 / 15625000) * (u ^ 8 * d) + (216761108589 / 7812500) * u ^ 9
  set B6 : ℝ := (137781 / 4 : ℝ) * d ^ 9 + (226455927857127 / 625000000) * (u * d ^ 8) +
    (970138451175993 / 625000000) * (u ^ 2 * d ^ 7) +
    (54565533808864983 / 15625000000) * (u ^ 3 * d ^ 6) +
    (68368548620913831 / 15625000000) * (u ^ 4 * d ^ 5) +
    (11279417465836827 / 3906250000) * (u ^ 5 * d ^ 4) +
    (3030925506240861 / 3906250000) * (u ^ 6 * d ^ 3) +
    (751892564641149 / 7812500000) * (u ^ 7 * d ^ 2) +
    (36835313960394 / 244140625) * (u ^ 8 * d) + (7933887957483 / 976562500) * u ^ 9
  have hB0 : 0 ≤ B0 := by dsimp only [B0]; positivity
  have hB1 : 0 ≤ B1 := by dsimp only [B1]; positivity
  have hB2 : 0 ≤ B2 := by dsimp only [B2]; positivity
  have hB3 : 0 ≤ B3 := by dsimp only [B3]; positivity
  have hB4 : 0 ≤ B4 := by dsimp only [B4]; positivity
  have hB5 : 0 ≤ B5 := by dsimp only [B5]; positivity
  have hB6 : 0 ≤ B6 := by dsimp only [B6]; positivity
  have hid : dec4G2Poly (87 / 50 * t) u - t ^ 7 * dec4G2Poly (87 / 50) u =
      b * (b ^ 6 * B0 + t * b ^ 5 * B1 + t ^ 2 * b ^ 4 * B2 + t ^ 3 * b ^ 3 * B3 +
        t ^ 4 * b ^ 2 * B4 + t ^ 5 * b * B5 + t ^ 6 * B6) := by
    dsimp only [dec4G2Poly, B0, B1, B2, B3, B4, B5, B6, b, d]; ring
  have hpos : 0 ≤ b * (b ^ 6 * B0 + t * b ^ 5 * B1 + t ^ 2 * b ^ 4 * B2 +
      t ^ 3 * b ^ 3 * B3 + t ^ 4 * b ^ 2 * B4 + t ^ 5 * b * B5 + t ^ 6 * B6) := by positivity
  linarith

/-- Fourth-order DeC (`M = 4`) coupled with `δ_x^2` is Fourier stable for all
`0 ≤ λ ≤ 174 / 100`. -/
theorem dec4_fourierSymbol2_stable_of_le_174_div_100 {lam : ℝ} (h0 : 0 ≤ lam)
    (hlam : lam ≤ 174 / 100) (θ : ℝ) :
    ‖Dahlquist.expTaylorPoly 4 (-(lam : ℂ) * fourierSymbol2 θ)‖ ≤ 1 := by
  rw [norm_le_one_iff_sq_le_one, norm_sq_expTaylorPoly_four_fourierSymbol2]
  set u : ℝ := 1 - Real.cos θ
  have hu0 : 0 ≤ u := by linarith [Real.cos_le_one θ]
  have hu2 : u ≤ 2 := by linarith [Real.neg_one_le_cos θ]
  set t : ℝ := lam / (87 / 50)
  have ht0 : 0 ≤ t := div_nonneg h0 (by norm_num)
  have ht1 : t ≤ 1 := (div_le_one (by norm_num)).mpr (by linarith)
  have hlam_eq : lam = 87 / 50 * t := by dsimp only [t]; ring
  have htop := dec4G2Poly_top_nonneg hu0 hu2
  have hray := dec4G2Poly_ray_nonneg ht0 ht1 hu0 hu2
  have hpoly : 0 ≤ dec4G2Poly lam u := by
    rw [hlam_eq]
    exact le_trans (mul_nonneg (by positivity) htop) hray
  have hgap : 0 ≤ lam * u ^ 2 * dec4G2Poly lam u / 3779136 :=
    div_nonneg (mul_nonneg (mul_nonneg h0 (sq_nonneg u)) hpoly) (by norm_num)
  linarith

/-- Instability of fourth-order DeC (`M = 4`) coupled with `δ_x^2` at `λ = 175 / 100`, witnessed
at `θ = arccos (-1 / 2)`. -/
theorem dec4_fourierSymbol2_unstable_at_175_div_100 :
    ∃ θ : ℝ, 1 < ‖Dahlquist.expTaylorPoly 4 (-(175 / 100 : ℂ) * fourierSymbol2 θ)‖ := by
  refine ⟨Real.arccos (-1 / 2), ?_⟩
  have hcos : Real.cos (Real.arccos (-1 / 2)) = -1 / 2 :=
    Real.cos_arccos (by norm_num) (by norm_num)
  have hcast : (-(175 / 100 : ℂ)) = -(175 / 100 : ℝ) := by push_cast; ring
  rw [one_lt_norm_iff_one_lt_sq, hcast, norm_sq_expTaylorPoly_four_fourierSymbol2, hcos]
  dsimp only [dec4G2Poly]
  norm_num

/-- **Super-Unit CFL Stability of Fourth-Order DeC**: for all three spatial discretizations
(`fourierSymbol1`, `fourierSymbol2`, `fourierSymbol4`), CFL numbers strictly exceeding `1`
(`λ = 139 / 100`, `λ = 174 / 100`, and `λ = 206 / 100` respectively) achieve Fourier stability
across all wavenumbers `θ : ℝ` for both `lobattoIIIC4` and `lobattoIIIA4` (`M = 4` iterations). -/
theorem dec4_exists_gt_one_stable_all_operators :
    (∃ lam : ℝ, 1 < lam ∧
      (∀ θ : ℝ, ‖∑ j : Fin 3, decTransportMatrix lobattoIIIC4 4
        (-(lam : ℂ) * fourierSymbol1 θ) 2 j‖ ≤ 1) ∧
      (∀ θ : ℝ, ‖∑ j : Fin 3, decTransportMatrix lobattoIIIA4 4
        (-(lam : ℂ) * fourierSymbol1 θ) 2 j‖ ≤ 1)) ∧
    (∃ lam : ℝ, 1 < lam ∧
      (∀ θ : ℝ, ‖∑ j : Fin 3, decTransportMatrix lobattoIIIC4 4
        (-(lam : ℂ) * fourierSymbol2 θ) 2 j‖ ≤ 1) ∧
      (∀ θ : ℝ, ‖∑ j : Fin 3, decTransportMatrix lobattoIIIA4 4
        (-(lam : ℂ) * fourierSymbol2 θ) 2 j‖ ≤ 1)) ∧
    (∃ lam : ℝ, 1 < lam ∧
      (∀ θ : ℝ, ‖∑ j : Fin 3, decTransportMatrix lobattoIIIC4 4
        (-(lam : ℂ) * fourierSymbol4 θ) 2 j‖ ≤ 1) ∧
      (∀ θ : ℝ, ‖∑ j : Fin 3, decTransportMatrix lobattoIIIA4 4
        (-(lam : ℂ) * fourierSymbol4 θ) 2 j‖ ≤ 1)) := by
  refine ⟨⟨139 / 100, by norm_num, fun θ ↦ ?_, fun θ ↦ ?_⟩,
    ⟨174 / 100, by norm_num, fun θ ↦ ?_, fun θ ↦ ?_⟩,
    ⟨206 / 100, by norm_num, fun θ ↦ ?_, fun θ ↦ ?_⟩⟩
  · rw [micalizziTorlo_lobattoIIIC4]
    exact dec4_fourierSymbol1_stable_of_le_139_div_100 (by norm_num) le_rfl θ
  · rw [micalizziTorlo_lobattoIIIA4]
    exact dec4_fourierSymbol1_stable_of_le_139_div_100 (by norm_num) le_rfl θ
  · rw [micalizziTorlo_lobattoIIIC4]
    exact dec4_fourierSymbol2_stable_of_le_174_div_100 (by norm_num) le_rfl θ
  · rw [micalizziTorlo_lobattoIIIA4]
    exact dec4_fourierSymbol2_stable_of_le_174_div_100 (by norm_num) le_rfl θ
  · rw [micalizziTorlo_lobattoIIIC4]
    exact dec4_fourierSymbol4_stable_of_le_206_div_100 (by norm_num) le_rfl θ
  · rw [micalizziTorlo_lobattoIIIA4]
    exact dec4_fourierSymbol4_stable_of_le_206_div_100 (by norm_num) le_rfl θ

end FourthOrderCFLBounds

end Papers.arxiv_2310_08356
