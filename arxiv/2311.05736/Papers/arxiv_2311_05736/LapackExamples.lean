module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weslley da Silva Pereira, "An algorithm for
   scaling vectors by the reciprocal of a complex number", arXiv:2311.05736,
   https://arxiv.org/abs/2311.05736. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Perturbation
public import Papers.arxiv_2311_05736.Algorithm

import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# LAPACK `CGETF2` Counterexamples and Resolution by Complex Reciprocal Scaling

Formalization of Section 4 of Weslley da Silva Pereira, *"An algorithm for scaling vectors by the
reciprocal of a complex number"* (`arXiv:2311.05736`), analyzing the two `2 × 2` complex matrices
where `CGETF2` from LAPACK 3.11.0 fails in IEEE-754 single precision (`binary32Format`)
and proving that the Section 2 reciprocal scaling algorithm resolves both examples exactly:

1. **Near-overflow well-conditioned matrix (Example 1)**:
   `ex1A = [[M + M*i, M], [M, 0]]` with `M = 2 ^ 127`. We prove the exact Euclidean condition
   number `ex1A.l2CondNumber = 2 + Real.sqrt 3 ∈ (3.7, 3.74)`, partial-pivoting pivot selection
   `‖ex1A 1 0‖ < ‖ex1A 0 0‖`, failure of naive single-precision `CGETF2` (`M ^ 2 + M ^ 2`
   overflows, yielding singular `ex1UNaive` and backward error `-(M : ℂ)` at `(1, 0)`), the exact
   LU factorization `(ex1L, ex1U)`, and exact recovery of `ex1L 1 0 = 0.5 - 0.5*i` via
   `classifyBranch = .case3cii` in `extRecipApply`.
2. **Ill-conditioned underflow-sensitive matrix (Example 2)**:
   `ex2A = [[b + i, b], [b, b]]` with `b = 2 ^ 75`. We prove `b < invSmallestNormal binary32Format`
   while `(b⁻¹) ^ 2` flushes to `0` in `binary32Format`, the exact LU factorization
   `(ex2L, ex2U)`, rounding of `x = b ^ 2 / (b ^ 2 + 1)` and `y = b / (b ^ 2 + 1)` to `1` and
   `b⁻¹`, the high-accuracy LU pair `(ex2LHigh, ex2UHigh)` with residual
   `mat2 0 0 (b⁻¹ : ℂ) (b⁻¹ : ℂ)`, failure of both naive `CGETF2` and `CLADIV`
   (`fl(fl(1/(b+i)) * b) = 1 ≠ 1 - i/b`), and exact recovery of
   `ex2LHigh 1 0 = 1 - (b⁻¹ : ℂ) * i` via `classifyBranch = .case3cii` in `extRecipApply`.

## Main declarations

- `mat2`, `mat2_def`, `mat2_00`, `mat2_01`, `mat2_10`, `mat2_11`, `mat2_mul`, `mat2_det`.
- Example 1: `ex1M`, `ex1A`, `ex1LNaive`, `ex1UNaive`, `ex1L`, `ex1U`, `ex1B`,
  `ex1M_binary32_props`, `ex1A_l2CondNumber_eq`, `ex1A_l2CondNumber_bounds`, `ex1A_pivot_ge`,
  `ex1_naive_lu_failure`, `ex1_exact_lu`, `ex1_extRecipScale_solves`.
- Example 2: `ex2B`, `ex2X`, `ex2Y`, `ex2A`, `ex2LNaive`, `ex2UNaive`, `ex2L`, `ex2U`, `ex2LHigh`,
  `ex2UHigh`, `ex2B_binary32_and_underflow`, `ex2A_pivot_ge`, `ex2_exact_lu`,
  `ex2_binary32_rounding_and_high_accuracy`, `ex2_naive_cladiv_failure`, `ex2_extRecipScale_solves`.

## Source correspondence

- `main.tex` (Section 4, `arXiv:2311.05736`).

## Formalization notes

None recorded in this module; see `## Formalization Notes` in `Papers/arxiv-2311.05736/README.md`.
-/

public section

namespace Papers.arxiv_2311_05736

open FloatingPoint

/-! ### Private `binary32Format` power-of-two rounding helpers -/

section Binary32ZpowHelpers

private lemma zpow_two_mul_eq (a b c : ℤ) (h : a + b = c) :
    (2 : ℝ) ^ a * (2 : ℝ) ^ b = (2 : ℝ) ^ c := by
  rw [← zpow_add₀ (by norm_num), h]

private lemma two_mul_zpow_two_eq (a b : ℤ) (h : 1 + a = b) :
    (2 : ℝ) * (2 : ℝ) ^ a = (2 : ℝ) ^ b := by
  rw [mul_comm, ← zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0), show a + 1 = b by omega]

private lemma half_zpow_two_eq (a b : ℤ) (h : a - 1 = b) :
    (2 : ℝ) ^ a / 2 = (2 : ℝ) ^ b := by
  rw [div_eq_mul_inv, ← zpow_neg_one, zpow_two_mul_eq a (-1) b (by omega)]

private lemma zpow_two_div_eq (a b c : ℤ) (h : a - b = c) :
    (2 : ℝ) ^ a / (2 : ℝ) ^ b = (2 : ℝ) ^ c := by
  rw [← zpow_sub₀ (by norm_num), h]

private lemma zpow_two_le (a b : ℤ) (h : a ≤ b) : (2 : ℝ) ^ a ≤ (2 : ℝ) ^ b :=
  zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h

private lemma binary32_norm_add_zpow_bounds (k : ℤ) (hklo : -126 ≤ k) (hkhi : k ≤ 125)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ (2 : ℝ) ^ k) :
    smallestNormal binary32Format ≤ |(2 : ℝ) ^ k + ε| ∧
      |(2 : ℝ) ^ k + ε| < overflowThreshold binary32Format := by
  rw [abs_of_pos (by positivity)]
  refine ⟨?_, ?_⟩
  · rw [smallestNormal_binary32]
    linarith [zpow_two_le (-126) k hklo]
  · rw [overflowThreshold_binary32]
    have h1 : (2 : ℝ) ^ k + ε ≤ (2 : ℝ) ^ (k + 1) := by
      have hk1 : (2 : ℝ) ^ k + (2 : ℝ) ^ k = (2 : ℝ) ^ (k + 1) := by
        rw [← two_mul, two_mul_zpow_two_eq k (k + 1) (by omega)]
      linarith
    have h2 : (2 : ℝ) ^ (k + 1) < (2 - (2 : ℝ) ^ (-24 : ℤ)) * (2 : ℝ) ^ (127 : ℤ) := by
      have hk1_le := zpow_two_le (k + 1) 127 (by omega)
      have h127_pos : (0 : ℝ) < (2 : ℝ) ^ (127 : ℤ) := by positivity
      nlinarith [show (1 : ℝ) < 2 - (2 : ℝ) ^ (-24 : ℤ) by norm_num]
    exact lt_of_le_of_lt h1 h2

end Binary32ZpowHelpers

/-! ### Explicit `2 × 2` complex matrix constructor and API -/

section Mat2Helper

open scoped Matrix

/-- Construct a `2 × 2` complex matrix from its four entries `(a, b; c, d)`. -/
def mat2 (a b c d : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => a | 0, _ => b | _, 0 => c | _, _ => d

/-- Definitional expansion of `mat2`. -/
theorem mat2_def (a b c d : ℂ) :
    mat2 a b c d = Matrix.of fun i j ↦ match i.1, j.1 with
      | 0, 0 => a | 0, _ => b | _, 0 => c | _, _ => d := by rfl

/-- Top-left entry of `mat2`. -/
@[simp, grind =] theorem mat2_00 (a b c d : ℂ) : mat2 a b c d 0 0 = a := by rfl
/-- Top-right entry of `mat2`. -/
@[simp, grind =] theorem mat2_01 (a b c d : ℂ) : mat2 a b c d 0 1 = b := by rfl
/-- Bottom-left entry of `mat2`. -/
@[simp, grind =] theorem mat2_10 (a b c d : ℂ) : mat2 a b c d 1 0 = c := by rfl
/-- Bottom-right entry of `mat2`. -/
@[simp, grind =] theorem mat2_11 (a b c d : ℂ) : mat2 a b c d 1 1 = d := by rfl

/-- Multiplication of two `2 × 2` complex matrices constructed with `mat2`. -/
theorem mat2_mul (a b c d a' b' c' d' : ℂ) :
    mat2 a b c d * mat2 a' b' c' d' =
      mat2 (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d') := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Determinant of `mat2 a b c d`. -/
theorem mat2_det (a b c d : ℂ) : (mat2 a b c d).det = a * d - b * c := by
  rw [Matrix.det_fin_two]; simp

/-- Conjugate transpose of `mat2 a b c d`. -/
theorem mat2_conjTranspose (a b c d : ℂ) :
    (mat2 a b c d)ᴴ = mat2 (star a) (star c) (star b) (star d) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Scalar multiplication on `mat2 a b c d`. -/
theorem mat2_smul (k a b c d : ℂ) :
    k • mat2 a b c d = mat2 (k * a) (k * b) (k * c) (k * d) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Subtraction of two `mat2` matrices. -/
theorem mat2_sub (a b c d a' b' c' d' : ℂ) :
    mat2 a b c d - mat2 a' b' c' d' = mat2 (a - a') (b - b') (c - c') (d - d') := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Identity matrix as `mat2 1 0 0 1`. -/
theorem mat2_one : (1 : Matrix (Fin 2) (Fin 2) ℂ) = mat2 1 0 0 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

end Mat2Helper

/-! ### Example 1: Near-overflow well-conditioned `2 × 2` matrix (`M = 2 ^ 127`) -/

section Example1

open scoped Matrix Matrix.Norms.L2Operator

/-- Scaling parameter `M = 2 ^ 127` near half the `binary32Format` overflow threshold. -/
noncomputable def ex1M : ℝ := (2 : ℝ) ^ (127 : ℤ)
/-- Definitional expansion of `ex1M`. -/
theorem ex1M_def : ex1M = (2 : ℝ) ^ (127 : ℤ) := by rfl

/-- Unscaled well-conditioned matrix `[[1 + i, 1], [1, 0]]`. -/
def ex1B : Matrix (Fin 2) (Fin 2) ℂ := mat2 (1 + Complex.I) 1 1 0
/-- Definitional expansion of `ex1B`. -/
theorem ex1B_def : ex1B = mat2 (1 + Complex.I) 1 1 0 := by rfl
@[simp, grind =] theorem ex1B_00 : ex1B 0 0 = 1 + Complex.I := by simp [ex1B_def]
@[simp, grind =] theorem ex1B_01 : ex1B 0 1 = 1 := by simp [ex1B_def]
@[simp, grind =] theorem ex1B_10 : ex1B 1 0 = 1 := by simp [ex1B_def]
@[simp, grind =] theorem ex1B_11 : ex1B 1 1 = 0 := by simp [ex1B_def]

/-- Near-overflow well-conditioned LAPACK `CGETF2` test matrix `[[M + M*i, M], [M, 0]]`. -/
noncomputable def ex1A : Matrix (Fin 2) (Fin 2) ℂ :=
  mat2 ((ex1M : ℂ) + (ex1M : ℂ) * Complex.I) ex1M ex1M 0
/-- Definitional expansion of `ex1A`. -/
theorem ex1A_def :
    ex1A = mat2 ((ex1M : ℂ) + (ex1M : ℂ) * Complex.I) ex1M ex1M 0 := by rfl
@[simp, grind =] theorem ex1A_00 : ex1A 0 0 = (ex1M : ℂ) + (ex1M : ℂ) * Complex.I := by
  simp [ex1A_def]
@[simp, grind =] theorem ex1A_01 : ex1A 0 1 = ex1M := by simp [ex1A_def]
@[simp, grind =] theorem ex1A_10 : ex1A 1 0 = ex1M := by simp [ex1A_def]
@[simp, grind =] theorem ex1A_11 : ex1A 1 1 = 0 := by simp [ex1A_def]

/-- Erroneous unit lower triangular factor returned by naive single-precision `CGETF2`. -/
def ex1LNaive : Matrix (Fin 2) (Fin 2) ℂ := (1 : Matrix (Fin 2) (Fin 2) ℂ)
/-- Definitional expansion of `ex1LNaive`. -/
theorem ex1LNaive_def : ex1LNaive = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by rfl
@[simp, grind =] theorem ex1LNaive_00 : ex1LNaive 0 0 = 1 := by simp [ex1LNaive_def]
@[simp, grind =] theorem ex1LNaive_01 : ex1LNaive 0 1 = 0 := by simp [ex1LNaive_def]
@[simp, grind =] theorem ex1LNaive_10 : ex1LNaive 1 0 = 0 := by simp [ex1LNaive_def]
@[simp, grind =] theorem ex1LNaive_11 : ex1LNaive 1 1 = 1 := by simp [ex1LNaive_def]

/-- Erroneous singular upper triangular factor returned by naive single-precision `CGETF2`. -/
noncomputable def ex1UNaive : Matrix (Fin 2) (Fin 2) ℂ :=
  mat2 ((ex1M : ℂ) + (ex1M : ℂ) * Complex.I) ex1M 0 0
/-- Definitional expansion of `ex1UNaive`. -/
theorem ex1UNaive_def :
    ex1UNaive = mat2 ((ex1M : ℂ) + (ex1M : ℂ) * Complex.I) ex1M 0 0 := by rfl
@[simp, grind =] theorem ex1UNaive_00 : ex1UNaive 0 0 = (ex1M : ℂ) + (ex1M : ℂ) * Complex.I := by
  simp [ex1UNaive_def]
@[simp, grind =] theorem ex1UNaive_01 : ex1UNaive 0 1 = ex1M := by simp [ex1UNaive_def]
@[simp, grind =] theorem ex1UNaive_10 : ex1UNaive 1 0 = 0 := by simp [ex1UNaive_def]
@[simp, grind =] theorem ex1UNaive_11 : ex1UNaive 1 1 = 0 := by simp [ex1UNaive_def]

/-- Exact unit lower triangular LU factor of `ex1A`. -/
def ex1L : Matrix (Fin 2) (Fin 2) ℂ := mat2 1 0 ((0.5 : ℂ) - 0.5 * Complex.I) 1
/-- Definitional expansion of `ex1L`. -/
theorem ex1L_def : ex1L = mat2 1 0 ((0.5 : ℂ) - 0.5 * Complex.I) 1 := by rfl
@[simp, grind =] theorem ex1L_00 : ex1L 0 0 = 1 := by simp [ex1L_def]
@[simp, grind =] theorem ex1L_01 : ex1L 0 1 = 0 := by simp [ex1L_def]
@[simp, grind =] theorem ex1L_10 : ex1L 1 0 = (0.5 : ℂ) - 0.5 * Complex.I := by simp [ex1L_def]
@[simp, grind =] theorem ex1L_11 : ex1L 1 1 = 1 := by simp [ex1L_def]

/-- Exact upper triangular LU factor of `ex1A`. -/
noncomputable def ex1U : Matrix (Fin 2) (Fin 2) ℂ :=
  mat2 ((ex1M : ℂ) + (ex1M : ℂ) * Complex.I) ex1M 0
    (-(ex1M : ℂ) * ((0.5 : ℂ) - 0.5 * Complex.I))
/-- Definitional expansion of `ex1U`. -/
theorem ex1U_def :
    ex1U = mat2 ((ex1M : ℂ) + (ex1M : ℂ) * Complex.I) ex1M 0
      (-(ex1M : ℂ) * ((0.5 : ℂ) - 0.5 * Complex.I)) := by rfl
@[simp, grind =] theorem ex1U_00 : ex1U 0 0 = (ex1M : ℂ) + (ex1M : ℂ) * Complex.I := by
  simp [ex1U_def]
@[simp, grind =] theorem ex1U_01 : ex1U 0 1 = ex1M := by simp [ex1U_def]
@[simp, grind =] theorem ex1U_10 : ex1U 1 0 = 0 := by simp [ex1U_def]
@[simp, grind =] theorem ex1U_11 : ex1U 1 1 = -(ex1M : ℂ) * ((0.5 : ℂ) - 0.5 * Complex.I) := by
  simp [ex1U_def]

/-- Single-precision representability and overflow properties of `ex1M = 2 ^ 127`. -/
theorem ex1M_binary32_props :
    IsFiniteBinaryFloat binary32Format ex1M ∧
      ex1M < largestFinite binary32Format ∧
      overflowThreshold binary32Format / 2 < ex1M ∧
      ex1M < overflowThreshold binary32Format ∧
      2 * ex1M = (2 : ℝ) ^ (128 : ℤ) ∧
      rnFormat binary32Format (ex1M ^ 2 + ex1M ^ 2) = .inf false := by
  have hfp : IsFiniteBinaryFloat binary32Format ex1M := by
    rw [ex1M_def]; exact isFiniteBinaryFloat_binary32_zpow 127 (by omega) (by omega)
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (127 : ℤ) := by positivity
  have hmax : ex1M < largestFinite binary32Format := by
    rw [ex1M_def, largestFinite_binary32]
    nlinarith [show (1 : ℝ) < 2 - (2 : ℝ) ^ (-23 : ℤ) by norm_num]
  have hov2 : overflowThreshold binary32Format / 2 < ex1M := by
    rw [ex1M_def, overflowThreshold_binary32]
    nlinarith [show (2 - (2 : ℝ) ^ (-24 : ℤ)) / 2 < 1 by norm_num]
  have hov : ex1M < overflowThreshold binary32Format :=
    lt_trans hmax (largestFinite_lt_overflowThreshold binary32Format)
  have h2m : 2 * ex1M = (2 : ℝ) ^ (128 : ℤ) := by
    rw [ex1M_def, two_mul_zpow_two_eq 127 128 (by omega)]
  have hsum : rnFormat binary32Format (ex1M ^ 2 + ex1M ^ 2) = .inf false := by
    rw [ex1M_def, sq, zpow_two_mul_eq 127 127 254 (by omega), ← two_mul,
      two_mul_zpow_two_eq 254 255 (by omega)]
    exact rnFormat_binary32_overflow_zpow 255 (by omega)
  exact ⟨hfp, hmax, hov2, hov, h2m, hsum⟩

private lemma ex1A_eq_smul_ex1B : ex1A = (ex1M : ℂ) • ex1B := by
  rw [ex1A_def, ex1B_def, mat2_smul]; congr 1 <;> ring

private lemma ex1B_det : ex1B.det = -1 := by rw [ex1B_def, mat2_det]; ring

private lemma isUnit_ex1B : IsUnit ex1B :=
  ex1B.isUnit_iff_isUnit_det.mpr (by rw [ex1B_det]; exact isUnit_neg_one)

private lemma ex1B_inv_eq : ex1B⁻¹ = mat2 0 1 1 (-(1 + Complex.I)) := by
  apply Matrix.inv_eq_right_inv; rw [ex1B_def, mat2_mul, mat2_one]; congr 1 <;> ring

private lemma ex1B_conjTranspose_mul_self :
    ex1Bᴴ * ex1B = mat2 3 (1 - Complex.I) (1 + Complex.I) 1 := by
  rw [ex1B_def, mat2_conjTranspose, mat2_mul]
  congr 1
  · simp only [Complex.star_def, map_add, map_one, Complex.conj_I]
    ring_nf; simp [Complex.I_sq]; norm_num
  · simp only [Complex.star_def, map_add, map_one, Complex.conj_I]; ring
  · simp
  · simp

private lemma ex1B_inv_conjTranspose_mul_self :
    (ex1B⁻¹)ᴴ * ex1B⁻¹ = mat2 1 (-(1 + Complex.I)) (-(1 - Complex.I)) 3 := by
  rw [ex1B_inv_eq, mat2_conjTranspose, mat2_mul]
  congr 1
  · simp
  · simp
  · simp only [Complex.star_def, map_neg, map_add, map_one, Complex.conj_I]; ring
  · simp only [Complex.star_def, map_neg, map_add, map_one, Complex.conj_I]
    ring_nf; simp [Complex.I_sq]; norm_num

private lemma algebraMap_real_mat2 (μ : ℝ) :
    algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℂ) μ = mat2 (μ : ℂ) 0 0 (μ : ℂ) := by
  rw [Algebra.algebraMap_eq_smul_one]; ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma norm_sq_eq_two_add_sqrt_three_of_gram {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hchar : ∀ μ : ℝ, (algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℂ) μ - Mᴴ * M).det =
      ((μ ^ 2 - 4 * μ + 1 : ℝ) : ℂ)) : ‖M‖ ^ 2 = 2 + Real.sqrt 3 := by
  have hS : ∀ μ : ℝ, μ ∈ spectrum ℝ (Mᴴ * M) ↔ μ ^ 2 - 4 * μ + 1 = 0 := fun μ ↦ by
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not, hchar μ,
      Complex.ofReal_eq_zero]
  have hgr2 : IsGreatest (spectrum ℝ (Mᴴ * M)) (2 + Real.sqrt 3) := by
    refine ⟨(hS _).mpr ?_, fun μ hμ ↦ ?_⟩
    · have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      linear_combination h3
    · have hsq : (μ - 2) ^ 2 = 3 := by linarith [(hS μ).mp hμ]
      by_contra hgt; push Not at hgt
      have hlt : Real.sqrt 3 ^ 2 < (μ - 2) ^ 2 := by
        nlinarith [Real.sqrt_nonneg 3, show Real.sqrt 3 < μ - 2 by linarith]
      rw [Real.sq_sqrt (by norm_num), hsq] at hlt
      exact lt_irrefl 3 hlt
  exact (Matrix.isGreatest_spectrum_conjTranspose_mul_self M).unique hgr2

private lemma ex1B_norm_sq : ‖ex1B‖ ^ 2 = 2 + Real.sqrt 3 :=
  norm_sq_eq_two_add_sqrt_three_of_gram fun μ ↦ by
    rw [algebraMap_real_mat2, ex1B_conjTranspose_mul_self, mat2_sub, mat2_det]
    push_cast; ring_nf; simp [Complex.I_sq]; ring

private lemma ex1B_inv_norm_sq : ‖ex1B⁻¹‖ ^ 2 = 2 + Real.sqrt 3 :=
  norm_sq_eq_two_add_sqrt_three_of_gram fun μ ↦ by
    rw [algebraMap_real_mat2, ex1B_inv_conjTranspose_mul_self, mat2_sub, mat2_det]
    push_cast; ring_nf; simp [Complex.I_sq]; ring

/-- Exact Euclidean condition number `ex1A.l2CondNumber = 2 + Real.sqrt 3`. -/
theorem ex1A_l2CondNumber_eq : ex1A.l2CondNumber = 2 + Real.sqrt 3 := by
  have hM_ne : (ex1M : ℂ) ≠ 0 := by rw [Complex.ofReal_ne_zero, ex1M_def]; positivity
  rw [ex1A_eq_smul_ex1B, Matrix.l2CondNumber_smul_of_ne_zero ex1B hM_ne, Matrix.l2CondNumber_def]
  have hsq : (‖ex1B‖ * ‖ex1B⁻¹‖) ^ 2 = (2 + Real.sqrt 3) ^ 2 := by
    rw [mul_pow, ex1B_norm_sq, ex1B_inv_norm_sq, sq]
  exact (sq_eq_sq₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)).mp hsq

/-- Numerical enclosure `3.7 < ex1A.l2CondNumber < 3.74`. -/
theorem ex1A_l2CondNumber_bounds : 3.7 < ex1A.l2CondNumber ∧ ex1A.l2CondNumber < 3.74 := by
  rw [ex1A_l2CondNumber_eq]
  have hlo : (1.7 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hhi : Real.sqrt 3 < (1.74 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  constructor <;> linarith

/-- Partial pivoting keeps row `0` as the strict pivot row for `ex1A`. -/
theorem ex1A_pivot_ge : ‖ex1A 1 0‖ < ‖ex1A 0 0‖ := by
  have hM_pos : 0 < ex1M := by rw [ex1M_def]; positivity
  have h10 : ‖ex1A 1 0‖ = ex1M := by
    rw [ex1A_10, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM_pos]
  have h00 : ‖ex1A 0 0‖ = ex1M * Real.sqrt 2 := by
    rw [ex1A_00, show (ex1M : ℂ) + (ex1M : ℂ) * Complex.I = (ex1M : ℂ) * (1 + Complex.I) by ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM_pos]
    congr 1; rw [Complex.norm_def, Complex.normSq_apply]; norm_num
  have hsqrt : (1 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  rw [h10, h00]; nlinarith

/-- Naive single-precision `CGETF2` failure on `ex1A`: `ex1UNaive` is singular,
`ex1LNaive * ex1UNaive ≠ ex1A` with entrywise backward error `-(ex1M : ℂ)` at `(1, 0)`, and the
naive denominator `M ^ 2 + M ^ 2` overflows to `+∞` in `binary32Format`. -/
theorem ex1_naive_lu_failure :
    ex1UNaive.det = 0 ∧
      ex1LNaive * ex1UNaive ≠ ex1A ∧
      (ex1LNaive * ex1UNaive - ex1A) 1 0 = -(ex1M : ℂ) ∧
      extAdd binary32Format
          (extMul binary32Format (.finite ex1M) (.finite ex1M))
          (extMul binary32Format (.finite ex1M) (.finite ex1M)) = .inf false := by
  have hdet : ex1UNaive.det = 0 := by rw [ex1UNaive_def, mat2_det]; ring
  have hdiff : (ex1LNaive * ex1UNaive - ex1A) 1 0 = -(ex1M : ℂ) := by
    rw [ex1LNaive_def, one_mul, Matrix.sub_apply, ex1UNaive_10, ex1A_10, zero_sub]
  have hne : ex1LNaive * ex1UNaive ≠ ex1A := by
    intro heq
    have h10 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 0) heq
    rw [ex1LNaive_def, one_mul, ex1UNaive_10, ex1A_10] at h10
    have hM_pos : 0 < ex1M := by rw [ex1M_def]; positivity
    exact hM_pos.ne' (Complex.ofReal_eq_zero.mp h10.symm)
  have hov :
      extAdd binary32Format
          (extMul binary32Format (.finite ex1M) (.finite ex1M))
          (extMul binary32Format (.finite ex1M) (.finite ex1M)) = .inf false := by
    have hmul : extMul binary32Format (.finite ex1M) (.finite ex1M) = .inf false := by
      rw [extMul_finite_finite, ex1M_def, zpow_two_mul_eq 127 127 254 (by omega)]
      exact rnFormat_binary32_overflow_zpow 254 (by omega)
    rw [hmul, extAdd_inf_inf]; simp
  exact ⟨hdet, hne, hdiff, hov⟩

/-- Exact LU factorization `ex1L * ex1U = ex1A` with nonsingular upper factor `ex1U`. -/
theorem ex1_exact_lu : ex1L * ex1U = ex1A ∧ ex1U.det ≠ 0 := by
  refine ⟨?_, ?_⟩
  · rw [ex1L_def, ex1U_def, ex1A_def, mat2_mul]
    congr 1
    · ring
    · ring
    · ring_nf; simp [Complex.I_sq]; ring
    · ring
  · rw [ex1U_def, mat2_det]
    have hdet : (((ex1M : ℂ) + (ex1M : ℂ) * Complex.I) *
        (-(ex1M : ℂ) * ((0.5 : ℂ) - 0.5 * Complex.I)) - (ex1M : ℂ) * 0) = -(ex1M : ℂ) ^ 2 := by
      ring_nf; simp [Complex.I_sq]; ring
    rw [hdet, neg_ne_zero, ne_eq, sq_eq_zero_iff, Complex.ofReal_eq_zero, ex1M_def]; positivity

/-- The two-step complex reciprocal scaling algorithm executes branch `.case3cii` on
`a = ex1A 0 0` and recovers `ex1L 1 0 = 0.5 - 0.5*i` exactly on `x = ex1A 1 0`. -/
theorem ex1_extRecipScale_solves :
    let a := ExtComplex.ofComplex (ex1A 0 0)
    let x := ExtComplex.ofComplex (ex1A 1 0)
    extUr binary32Format a.re a.im = .inf false ∧
      extUi binary32Format a.re a.im = .inf false ∧
      classifyBranch binary32Format a = .case3cii ∧
      extRecipApply binary32Format a x = ExtComplex.ofComplex (ex1L 1 0) := by
  intro a x
  have ha_re : a.re = .finite ex1M := by simp [a]
  have ha_im : a.im = .finite ex1M := by simp [a]
  have hx_re : x.re = .finite ex1M := by simp [x]
  have hx_im : x.im = .finite 0 := by simp [x]
  have hM_pos : 0 < ex1M := by rw [ex1M_def]; positivity
  have hur : extUr binary32Format a.re a.im = .inf false := by
    rw [ha_re, ha_im]
    have hdiv : extDiv binary32Format (.finite ex1M) (.finite ex1M) = .finite 1 := by
      rw [extDiv_finite_finite_of_ne_zero binary32Format ex1M hM_pos.ne', div_self hM_pos.ne',
        (rnFormat_eq_finite_self_iff binary32Format (by simp [binary32Format_def]) 1).mpr
          (isFiniteBinaryFloat_one (by simp [binary32Format_def]))]
    have hmul : extMul binary32Format (.finite ex1M) (.finite 1) = .finite ex1M := by
      rw [extMul_finite_finite, mul_one]
      exact (rnFormat_eq_finite_self_iff binary32Format (by simp [binary32Format_def]) ex1M).mpr
        ex1M_binary32_props.1
    have hov : overflowThreshold binary32Format ≤ |ex1M + ex1M| := by
      rw [abs_of_pos (by positivity), ← two_mul, ex1M_binary32_props.2.2.2.2.1]
      exact binary32_overflow_of_two_zpow_le le_rfl
    rw [extUr_eq_inf_of_add_overflow binary32Format hdiv hmul hov,
      decide_eq_false (not_lt.mpr (by positivity))]
  have hui : extUi binary32Format a.re a.im = .inf false := by
    rw [extUi_eq_extUr_swap, ha_re, ha_im]; simpa [ha_re, ha_im] using hur
  have hbr : classifyBranch binary32Format a = .case3cii := by
    refine classifyBranch_eq_case3cii binary32Format (by simp [ha_im, hM_pos.ne'])
      (by simp [ha_re, hM_pos.ne']) (fun ⟨h, _⟩ ↦ by simp [hur] at h) ?_
      (by simp [ha_re, ha_im]) (by simp [hur])
    simp [hur, hui]
  have hsf_mul :
      extMul binary32Format (.finite (smallestNormal binary32Format)) (.finite ex1M) =
        .finite 2 := by
    rw [extMul_finite_finite, smallestNormal_binary32, ex1M_def,
      zpow_two_mul_eq (-126) 127 1 (by omega)]
    exact (rnFormat_binary32_zpow 1 (by omega) (by omega)).trans (by norm_num)
  have hur_sc : extUrScaled binary32Format a.re a.im = .finite 4 := by
    rw [ha_re, ha_im, extUrScaled_def, hsf_mul,
      extDiv_finite_finite_of_ne_zero binary32Format 2 hM_pos.ne',
      show (2 : ℝ) / ex1M = smallestNormal binary32Format by
        rw [smallestNormal_binary32, ex1M_def, div_eq_iff (by positivity),
          zpow_two_mul_eq (-126) 127 1 (by omega), zpow_one],
      (rnFormat_eq_finite_self_iff binary32Format (by simp [binary32Format_def]) _).mpr
        (isFiniteBinaryFloat_smallestNormal (by simp [binary32Format_def])),
      extMul_finite_finite, mul_comm (smallestNormal binary32Format) ex1M,
      show ex1M * smallestNormal binary32Format = (2 : ℝ) ^ (1 : ℤ) by
        rw [smallestNormal_binary32, ex1M_def, zpow_two_mul_eq 127 (-126) 1 (by omega)],
      rnFormat_binary32_zpow 1 (by omega) (by omega), extAdd_finite_finite,
      show (2 : ℝ) + (2 : ℝ) ^ (1 : ℤ) = (2 : ℝ) ^ (2 : ℤ) by norm_num]
    exact (rnFormat_binary32_zpow 2 (by omega) (by omega)).trans (by norm_num)
  have hui_sc : extUiScaled binary32Format a.re a.im = .finite 4 := by
    rw [extUiScaled_eq_extUrScaled_swap, ha_re, ha_im]; simpa [ha_re, ha_im] using hur_sc
  have hdiv_four : extDiv binary32Format (.finite 1) (.finite 4) = .finite 0.25 := by
    rw [extDiv_finite_finite_of_ne_zero binary32Format 1 (by norm_num),
      show (1 : ℝ) / 4 = (2 : ℝ) ^ (-2 : ℤ) by norm_num]
    exact (rnFormat_binary32_zpow (-2) (by omega) (by omega)).trans (by norm_num)
  have happ : extRecipApply binary32Format a x = ExtComplex.ofComplex (ex1L 1 0) := by
    rw [extRecipApply_of_case3cii hbr, hur_sc, hui_sc, hdiv_four, ExtFloat.extNeg_finite,
      extRealComplexMul_def, hx_re, hx_im, hsf_mul, extMul_finite_finite, mul_zero, rnFormat_zero,
      extComplexMul_def]
    have hmul_pos : extMul binary32Format (.finite (0.25 : ℝ)) (.finite 2) = .finite 0.5 := by
      rw [extMul_finite_finite, show (0.25 : ℝ) * 2 = (2 : ℝ) ^ (-1 : ℤ) by norm_num]
      exact (rnFormat_binary32_zpow (-1) (by omega) (by omega)).trans (by norm_num)
    have hmul_neg :
        extMul binary32Format (.finite (-(0.25 : ℝ))) (.finite 2) = .finite (-0.5) := by
      rw [extMul_finite_finite, show -(0.25 : ℝ) * 2 = -((2 : ℝ) ^ (-1 : ℤ)) by norm_num,
        rnFormat_neg, rnFormat_binary32_zpow (-1) (by omega) (by omega), ExtFloat.extNeg_finite]
      norm_num
    have hhalf_fp : IsFiniteBinaryFloat binary32Format (0.5 : ℝ) := by
      rw [show (0.5 : ℝ) = (2 : ℝ) ^ (-1 : ℤ) by norm_num]
      exact isFiniteBinaryFloat_binary32_zpow (-1) (by omega) (by omega)
    rw [hmul_pos, hmul_neg, extMul_finite_finite, mul_zero, rnFormat_zero,
      extMul_finite_finite, mul_zero, rnFormat_zero, extSub_finite_finite, sub_zero,
      extAdd_finite_finite, zero_add,
      (rnFormat_eq_finite_self_iff binary32Format (by simp [binary32Format_def]) 0.5).mpr
        hhalf_fp,
      rnFormat_neg,
      (rnFormat_eq_finite_self_iff binary32Format (by simp [binary32Format_def]) 0.5).mpr
        hhalf_fp,
      ExtFloat.extNeg_finite]
    apply ExtComplex.ext <;> simp
  exact ⟨hur, hui, hbr, happ⟩

end Example1

/-! ### Example 2: Ill-conditioned underflow-sensitive `2 × 2` matrix (`b = 2 ^ 75`) -/

section Example2

/-- Matrix parameter `b = 2 ^ 75` (`b < invSmallestNormal binary32Format` while `1 / b ^ 2`
underflows to zero). -/
noncomputable def ex2B : ℝ := (2 : ℝ) ^ (75 : ℤ)
/-- Definitional expansion of `ex2B`. -/
theorem ex2B_def : ex2B = (2 : ℝ) ^ (75 : ℤ) := by rfl

/-- Exact real part `x = b ^ 2 / (b ^ 2 + 1)` of `ex2L 1 0`. -/
noncomputable def ex2X : ℝ := ex2B ^ 2 / (ex2B ^ 2 + 1)

/-- Definitional expansion of `ex2X`. -/
theorem ex2X_def : ex2X = ex2B ^ 2 / (ex2B ^ 2 + 1) := by rfl

/-- Exact negated imaginary part `y = b / (b ^ 2 + 1)` of `ex2L 1 0`. -/
noncomputable def ex2Y : ℝ := ex2B / (ex2B ^ 2 + 1)
/-- Definitional expansion of `ex2Y`. -/
theorem ex2Y_def : ex2Y = ex2B / (ex2B ^ 2 + 1) := by rfl

/-- Ill-conditioned underflow-sensitive LAPACK `CGETF2` test matrix `[[b + i, b], [b, b]]`. -/
noncomputable def ex2A : Matrix (Fin 2) (Fin 2) ℂ := mat2 ((ex2B : ℂ) + Complex.I) ex2B ex2B ex2B
/-- Definitional expansion of `ex2A`. -/
theorem ex2A_def : ex2A = mat2 ((ex2B : ℂ) + Complex.I) ex2B ex2B ex2B := by rfl
@[simp, grind =] theorem ex2A_00 : ex2A 0 0 = (ex2B : ℂ) + Complex.I := by simp [ex2A_def]
@[simp, grind =] theorem ex2A_01 : ex2A 0 1 = ex2B := by simp [ex2A_def]
@[simp, grind =] theorem ex2A_10 : ex2A 1 0 = ex2B := by simp [ex2A_def]
@[simp, grind =] theorem ex2A_11 : ex2A 1 1 = ex2B := by simp [ex2A_def]

/-- Erroneous unit lower triangular factor returned by naive single-precision `CGETF2`/`CLADIV`. -/
def ex2LNaive : Matrix (Fin 2) (Fin 2) ℂ := mat2 1 0 1 1
/-- Definitional expansion of `ex2LNaive`. -/
theorem ex2LNaive_def : ex2LNaive = mat2 1 0 1 1 := by rfl
@[simp, grind =] theorem ex2LNaive_00 : ex2LNaive 0 0 = 1 := by simp [ex2LNaive_def]
@[simp, grind =] theorem ex2LNaive_01 : ex2LNaive 0 1 = 0 := by simp [ex2LNaive_def]
@[simp, grind =] theorem ex2LNaive_10 : ex2LNaive 1 0 = 1 := by simp [ex2LNaive_def]
@[simp, grind =] theorem ex2LNaive_11 : ex2LNaive 1 1 = 1 := by simp [ex2LNaive_def]

/-- Erroneous singular upper triangular factor returned by naive single-precision `CGETF2`. -/
noncomputable def ex2UNaive : Matrix (Fin 2) (Fin 2) ℂ := mat2 ((ex2B : ℂ) + Complex.I) ex2B 0 0
/-- Definitional expansion of `ex2UNaive`. -/
theorem ex2UNaive_def : ex2UNaive = mat2 ((ex2B : ℂ) + Complex.I) ex2B 0 0 := by rfl
@[simp, grind =] theorem ex2UNaive_00 : ex2UNaive 0 0 = (ex2B : ℂ) + Complex.I := by
  simp [ex2UNaive_def]
@[simp, grind =] theorem ex2UNaive_01 : ex2UNaive 0 1 = ex2B := by simp [ex2UNaive_def]
@[simp, grind =] theorem ex2UNaive_10 : ex2UNaive 1 0 = 0 := by simp [ex2UNaive_def]
@[simp, grind =] theorem ex2UNaive_11 : ex2UNaive 1 1 = 0 := by simp [ex2UNaive_def]

/-- Exact unit lower triangular LU factor of `ex2A`. -/
noncomputable def ex2L : Matrix (Fin 2) (Fin 2) ℂ := mat2 1 0 ⟨ex2X, -ex2Y⟩ 1
/-- Definitional expansion of `ex2L`. -/
theorem ex2L_def : ex2L = mat2 1 0 ⟨ex2X, -ex2Y⟩ 1 := by rfl
@[simp, grind =] theorem ex2L_00 : ex2L 0 0 = 1 := by simp [ex2L_def]
@[simp, grind =] theorem ex2L_01 : ex2L 0 1 = 0 := by simp [ex2L_def]
@[simp, grind =] theorem ex2L_10 : ex2L 1 0 = ⟨ex2X, -ex2Y⟩ := by simp [ex2L_def]
@[simp, grind =] theorem ex2L_11 : ex2L 1 1 = 1 := by simp [ex2L_def]

/-- Exact upper triangular LU factor of `ex2A`. -/
noncomputable def ex2U : Matrix (Fin 2) (Fin 2) ℂ :=
  mat2 ((ex2B : ℂ) + Complex.I) ex2B 0 ⟨ex2Y, ex2X⟩
/-- Definitional expansion of `ex2U`. -/
theorem ex2U_def : ex2U = mat2 ((ex2B : ℂ) + Complex.I) ex2B 0 ⟨ex2Y, ex2X⟩ := by rfl
@[simp, grind =] theorem ex2U_00 : ex2U 0 0 = (ex2B : ℂ) + Complex.I := by simp [ex2U_def]
@[simp, grind =] theorem ex2U_01 : ex2U 0 1 = ex2B := by simp [ex2U_def]
@[simp, grind =] theorem ex2U_10 : ex2U 1 0 = 0 := by simp [ex2U_def]
@[simp, grind =] theorem ex2U_11 : ex2U 1 1 = ⟨ex2Y, ex2X⟩ := by simp [ex2U_def]

/-- High-accuracy single-precision unit lower triangular factor `[[1, 0], [1 - i/b, 1]]`. -/
noncomputable def ex2LHigh : Matrix (Fin 2) (Fin 2) ℂ :=
  mat2 1 0 (1 - (ex2B⁻¹ : ℂ) * Complex.I) 1
/-- Definitional expansion of `ex2LHigh`. -/
theorem ex2LHigh_def : ex2LHigh = mat2 1 0 (1 - (ex2B⁻¹ : ℂ) * Complex.I) 1 := by rfl
@[simp, grind =] theorem ex2LHigh_00 : ex2LHigh 0 0 = 1 := by simp [ex2LHigh_def]
@[simp, grind =] theorem ex2LHigh_01 : ex2LHigh 0 1 = 0 := by simp [ex2LHigh_def]
@[simp, grind =] theorem ex2LHigh_10 : ex2LHigh 1 0 = 1 - (ex2B⁻¹ : ℂ) * Complex.I := by
  simp [ex2LHigh_def]
@[simp, grind =] theorem ex2LHigh_11 : ex2LHigh 1 1 = 1 := by simp [ex2LHigh_def]

/-- High-accuracy single-precision upper triangular factor `[[b + i, b], [0, 1/b + i]]`. -/
noncomputable def ex2UHigh : Matrix (Fin 2) (Fin 2) ℂ :=
  mat2 ((ex2B : ℂ) + Complex.I) ex2B 0 ((ex2B⁻¹ : ℂ) + Complex.I)
/-- Definitional expansion of `ex2UHigh`. -/
theorem ex2UHigh_def :
    ex2UHigh = mat2 ((ex2B : ℂ) + Complex.I) ex2B 0 ((ex2B⁻¹ : ℂ) + Complex.I) := by rfl
@[simp, grind =] theorem ex2UHigh_00 : ex2UHigh 0 0 = (ex2B : ℂ) + Complex.I := by
  simp [ex2UHigh_def]
@[simp, grind =] theorem ex2UHigh_01 : ex2UHigh 0 1 = ex2B := by simp [ex2UHigh_def]
@[simp, grind =] theorem ex2UHigh_10 : ex2UHigh 1 0 = 0 := by simp [ex2UHigh_def]
@[simp, grind =] theorem ex2UHigh_11 : ex2UHigh 1 1 = (ex2B⁻¹ : ℂ) + Complex.I := by
  simp [ex2UHigh_def]

/-- Single-precision representability of `ex2B = 2 ^ 75`, flush-to-zero underflow of
`(ex2B⁻¹) ^ 2`, and nonsingularity of `ex2A`. -/
theorem ex2B_binary32_and_underflow :
    IsFiniteBinaryFloat binary32Format ex2B ∧
      ex2B < invSmallestNormal binary32Format ∧
      ex2B < overflowThreshold binary32Format ∧
      rnFormat binary32Format ((ex2B⁻¹) ^ 2) = .finite 0 ∧
      ex2A.det = (ex2B : ℂ) * Complex.I ∧
      ex2A.det ≠ 0 := by
  have hfp : IsFiniteBinaryFloat binary32Format ex2B := by
    rw [ex2B_def]; exact isFiniteBinaryFloat_binary32_zpow 75 (by omega) (by omega)
  have hinv : ex2B < invSmallestNormal binary32Format := by
    rw [ex2B_def, invSmallestNormal_binary32]
    exact zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega)
  have hov : ex2B < overflowThreshold binary32Format :=
    lt_trans hinv (invSmallestNormal_lt_overflowThreshold binary32Format)
  have hund : rnFormat binary32Format ((ex2B⁻¹) ^ 2) = .finite 0 := by
    rw [ex2B_def, ← zpow_neg, sq, zpow_two_mul_eq (-75) (-75) (-150) (by omega)]
    exact rnFormat_binary32_flush_zpow (-150) (by omega)
  have hdet : ex2A.det = (ex2B : ℂ) * Complex.I := by rw [ex2A_def, mat2_det]; ring
  have hdet_ne : ex2A.det ≠ 0 := by
    rw [hdet]
    exact mul_ne_zero (by rw [Complex.ofReal_ne_zero, ex2B_def]; positivity) Complex.I_ne_zero
  exact ⟨hfp, hinv, hov, hund, hdet, hdet_ne⟩

/-- Partial pivoting keeps row `0` as the strict pivot row for `ex2A`. -/
theorem ex2A_pivot_ge : ‖ex2A 1 0‖ < ‖ex2A 0 0‖ := by
  have hB_pos : 0 < ex2B := by rw [ex2B_def]; positivity
  have h10 : ‖ex2A 1 0‖ = ex2B := by
    rw [ex2A_10, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hB_pos]
  have h00 : ‖ex2A 0 0‖ = Real.sqrt (ex2B ^ 2 + 1) := by
    rw [ex2A_00, Complex.norm_def, Complex.normSq_apply]; simp [sq]
  rw [h10, h00]
  exact Real.lt_sqrt_of_sq_lt (by linarith)

/-- Exact LU factorization `ex2L * ex2U = ex2A` with nonsingular upper factor `ex2U`. -/
theorem ex2_exact_lu : ex2L * ex2U = ex2A ∧ ex2U.det ≠ 0 := by
  have hden : ex2B ^ 2 + 1 ≠ 0 := by positivity
  have hx_mul : ex2X * ex2B + ex2Y = ex2B := by rw [ex2X_def, ex2Y_def]; field_simp
  have hy_mul : ex2Y * ex2B - ex2X = 0 := by rw [ex2X_def, ex2Y_def]; field_simp; ring
  have hfac : ex2L * ex2U = ex2A := by
    rw [ex2L_def, ex2U_def, ex2A_def, mat2_mul]
    congr 1
    · ring
    · ring
    · apply Complex.ext <;> (simp; linarith)
    · apply Complex.ext <;> (simp; linarith)
  have hdet : ex2U.det = (ex2B : ℂ) * Complex.I := by
    rw [ex2U_def, mat2_det]; apply Complex.ext <;> (simp; linarith)
  have hdet_ne : ex2U.det ≠ 0 := by
    rw [hdet]
    exact mul_ne_zero (by rw [Complex.ofReal_ne_zero, ex2B_def]; positivity) Complex.I_ne_zero
  exact ⟨hfac, hdet_ne⟩

/-- Single-precision rounding of `ex2X` and `ex2Y` and exact high-accuracy backward residual of
`(ex2LHigh, ex2UHigh)`. -/
theorem ex2_binary32_rounding_and_high_accuracy :
    rnBinade 24 ex2X = 1 ∧
      rnFormat binary32Format ex2X = .finite 1 ∧
      rnBinade 24 ex2Y = ex2B⁻¹ ∧
      rnFormat binary32Format ex2Y = .finite (ex2B⁻¹) ∧
      ex2UHigh.det ≠ 0 ∧
      ex2LHigh * ex2UHigh - ex2A = mat2 0 0 (ex2B⁻¹ : ℂ) (ex2B⁻¹ : ℂ) := by
  have hB_pos : 0 < ex2B := by rw [ex2B_def]; positivity
  have hden_pos : 0 < ex2B ^ 2 + 1 := by positivity
  have hX_nn : 0 ≤ ex2X := by rw [ex2X_def]; positivity
  have hY_nn : 0 ≤ ex2Y := by rw [ex2Y_def]; positivity
  have hB_sq_ge : 1 ≤ ex2B ^ 2 := by
    rw [ex2B_def, sq, zpow_two_mul_eq 75 75 150 (by omega)]
    exact one_le_zpow₀ (by norm_num) (by omega)
  have hX_ge : (1 : ℝ) / 2 ≤ ex2X := by rw [ex2X_def, le_div_iff₀ hden_pos]; linarith
  have hX_sub : ex2X = 1 - (ex2B ^ 2 + 1)⁻¹ := by rw [ex2X_def]; field_simp; ring
  have hδle : (ex2B ^ 2 + 1)⁻¹ ≤ unitRoundoff 24 / 2 := by
    have hpow_ge : (2 : ℝ) ^ (25 : ℤ) ≤ ex2B ^ 2 + 1 := by
      rw [ex2B_def, sq, zpow_two_mul_eq 75 75 150 (by omega)]
      linarith [zpow_two_le 25 150 (by omega)]
    rw [unitRoundoff_def]
    have hdiv : (ex2B ^ 2 + 1)⁻¹ ≤ ((2 : ℝ) ^ (25 : ℤ))⁻¹ :=
      (inv_le_inv₀ hden_pos (by positivity)).mpr hpow_ge
    have hrhs : ((2 : ℝ) ^ (25 : ℤ))⁻¹ = (2 : ℝ) ^ (-(24 : ℤ)) / 2 := by
      rw [← zpow_neg, half_zpow_two_eq (-24) (-25) (by omega)]
    exact hdiv.trans_eq hrhs
  have hX_rn : rnBinade 24 ex2X = 1 := by
    rw [hX_sub]; exact rnBinade_one_sub_eq_one_of_le (by omega) (by positivity) hδle
  have hX_lo : smallestNormal binary32Format ≤ |ex2X| := by
    rw [abs_of_nonneg hX_nn, smallestNormal_binary32]
    exact le_trans (by norm_num : (2 : ℝ) ^ (-126 : ℤ) ≤ 1 / 2) hX_ge
  have hX_hi : |ex2X| < overflowThreshold binary32Format := by
    rw [abs_of_nonneg hX_nn]
    exact lt_trans (by rw [ex2X_def, div_lt_one hden_pos]; linarith)
      (lt_trans (one_lt_largestFinite (by simp [binary32Format_def]))
        (largestFinite_lt_overflowThreshold binary32Format))
  have hX_fmt : rnFormat binary32Format ex2X = .finite 1 := by
    rw [rnFormat_eq_finite_rnBinade binary32Format hX_lo hX_hi,
      binary32Format_precision, hX_rn]
  have hY_eq : ex2Y = ex2X * (2 : ℝ) ^ (-75 : ℤ) := by
    rw [ex2Y_def, ex2X_def, zpow_neg, ← ex2B_def]; field_simp
  have hY_rn : rnBinade 24 ex2Y = ex2B⁻¹ := by
    rw [hY_eq, rnBinade_mul_zpow_two, hX_rn, one_mul, ex2B_def, zpow_neg]
  have hY_lo : smallestNormal binary32Format ≤ |ex2Y| := by
    have hY_ge : (2 : ℝ) ^ (-76 : ℤ) ≤ ex2Y := by
      rw [hY_eq]
      calc (2 : ℝ) ^ (-76 : ℤ) = (1 / 2 : ℝ) * (2 : ℝ) ^ (-75 : ℤ) := by
            rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℤ) by norm_num,
              zpow_two_mul_eq (-1) (-75) (-76) (by omega)]
        _ ≤ ex2X * (2 : ℝ) ^ (-75 : ℤ) := by gcongr
    rw [abs_of_nonneg hY_nn, smallestNormal_binary32]
    exact le_trans (zpow_two_le (-126) (-76) (by omega)) hY_ge
  have hY_hi : |ex2Y| < overflowThreshold binary32Format := by
    have hY_lt : ex2Y < 1 := by
      rw [ex2Y_def, div_lt_one hden_pos]
      nlinarith [show (1 : ℝ) ≤ ex2B by rw [ex2B_def]; exact one_le_zpow₀ (by norm_num) (by omega)]
    rw [abs_of_nonneg hY_nn]
    exact lt_trans hY_lt
      (lt_trans (one_lt_largestFinite (by simp [binary32Format_def]))
        (largestFinite_lt_overflowThreshold binary32Format))
  have hY_fmt : rnFormat binary32Format ex2Y = .finite (ex2B⁻¹) := by
    rw [rnFormat_eq_finite_rnBinade binary32Format hY_lo hY_hi,
      binary32Format_precision, hY_rn]
  have hB_cne : (ex2B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hB_pos.ne'
  have hdet_ne : ex2UHigh.det ≠ 0 := by
    rw [ex2UHigh_def, mat2_det]
    have hmul : ((ex2B : ℂ) + Complex.I) * ((ex2B⁻¹ : ℂ) + Complex.I) - (ex2B : ℂ) * 0 =
        ((ex2B + ex2B⁻¹ : ℝ) : ℂ) * Complex.I := by
      have hbb : (ex2B : ℂ) * (ex2B : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hB_cne
      rw [Complex.ofReal_add, Complex.ofReal_inv]
      linear_combination hbb + Complex.I_sq
    rw [hmul]
    exact mul_ne_zero (by rw [Complex.ofReal_ne_zero]; positivity) Complex.I_ne_zero
  have hres : ex2LHigh * ex2UHigh - ex2A = mat2 0 0 (ex2B⁻¹ : ℂ) (ex2B⁻¹ : ℂ) := by
    rw [ex2LHigh_def, ex2UHigh_def, ex2A_def, mat2_mul, mat2_sub]
    have hbb : (ex2B : ℂ)⁻¹ * (ex2B : ℂ) = 1 := inv_mul_cancel₀ hB_cne
    congr 1
    · ring
    · ring
    · linear_combination -((ex2B : ℂ)⁻¹ * Complex.I_sq) - Complex.I * hbb
    · linear_combination -Complex.I * hbb
  exact ⟨hX_rn, hX_fmt, hY_rn, hY_fmt, hdet_ne, hres⟩

/-- Failure of naive `CGETF2` and `CLADIV` on `ex2A`: `1 / (b + i)` flushes its imaginary part
to `0` so `fl(fl(1/(b+i)) * b) = 1 ≠ 1 - i/b`, producing singular `ex2UNaive` and
`ex2LNaive * ex2UNaive ≠ ex2A`. -/
theorem ex2_naive_cladiv_failure :
    rnFormat binary32Format (ex2B / (ex2B ^ 2 + 1)) = .finite (ex2B⁻¹) ∧
      rnFormat binary32Format (-1 / (ex2B ^ 2 + 1)) = .finite 0 ∧
      extMul binary32Format (.finite (ex2B⁻¹)) (.finite ex2B) = .finite 1 ∧
      ex2LHigh 1 0 ≠ 1 ∧
      ex2UNaive.det = 0 ∧
      ex2LNaive * ex2UNaive ≠ ex2A := by
  have hB_pos : 0 < ex2B := by rw [ex2B_def]; positivity
  have hre : rnFormat binary32Format (ex2B / (ex2B ^ 2 + 1)) = .finite (ex2B⁻¹) := by
    rw [← ex2Y_def]; exact ex2_binary32_rounding_and_high_accuracy.2.2.2.1
  have him : rnFormat binary32Format (-1 / (ex2B ^ 2 + 1)) = .finite 0 := by
    refine rnFormat_eq_zero_of_abs_le_half_smallestSubnormal binary32Format ?_
    have hden : (2 : ℝ) ^ (150 : ℤ) ≤ ex2B ^ 2 + 1 := by
      rw [ex2B_def, sq, zpow_two_mul_eq 75 75 150 (by omega)]; linarith
    rw [neg_div, abs_neg, abs_div, abs_one, abs_of_pos (by positivity : 0 < ex2B ^ 2 + 1),
      smallestSubnormal_binary32, half_zpow_two_eq (-149) (-150) (by omega), one_div]
    calc (ex2B ^ 2 + 1)⁻¹ ≤ ((2 : ℝ) ^ (150 : ℤ))⁻¹ :=
          (inv_le_inv₀ (by positivity) (by positivity)).mpr hden
      _ = (2 : ℝ) ^ (-150 : ℤ) := (zpow_neg 2 150).symm
  have hmul : extMul binary32Format (.finite (ex2B⁻¹)) (.finite ex2B) = .finite 1 := by
    rw [extMul_finite_finite, inv_mul_cancel₀ hB_pos.ne',
      (rnFormat_eq_finite_self_iff binary32Format (by simp [binary32Format_def]) 1).mpr
        (isFiniteBinaryFloat_one (by simp [binary32Format_def]))]
  have hne_high : ex2LHigh 1 0 ≠ 1 := by
    intro heq
    have him0 := congr_arg Complex.im heq
    rw [ex2LHigh_10, Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.I_im, Complex.I_re,
      ← Complex.ofReal_inv, Complex.ofReal_re, Complex.ofReal_im] at him0
    simp only [mul_one, mul_zero, add_zero, zero_sub, neg_eq_zero] at him0
    exact (inv_pos.mpr hB_pos).ne' him0
  have hdet : ex2UNaive.det = 0 := by rw [ex2UNaive_def, mat2_det]; ring
  have hne_prod : ex2LNaive * ex2UNaive ≠ ex2A := by
    intro heq
    have h10 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 0) heq
    rw [ex2LNaive_def, ex2UNaive_def, mat2_mul, mat2_10, ex2A_10] at h10
    have him0 := congr_arg Complex.im h10
    simp at him0
  exact ⟨hre, him, hmul, hne_high, hdet, hne_prod⟩

/-- The two-step complex reciprocal scaling algorithm executes branch `.case3cii` on
`a = ex2A 0 0` and recovers `ex2LHigh 1 0 = 1 - (b⁻¹ : ℂ) * i` exactly on `x = ex2A 1 0`. -/
theorem ex2_extRecipScale_solves :
    let a := ExtComplex.ofComplex (ex2A 0 0)
    let x := ExtComplex.ofComplex (ex2A 1 0)
    extUr binary32Format a.re a.im = .finite ex2B ∧
      extUi binary32Format a.re a.im = .inf false ∧
      classifyBranch binary32Format a = .case3cii ∧
      extRecipApply binary32Format a x = ExtComplex.ofComplex (ex2LHigh 1 0) := by
  intro a x
  have ha_re : a.re = .finite ex2B := by simp [a]
  have ha_im : a.im = .finite 1 := by simp [a]
  have hx_re : x.re = .finite ex2B := by simp [x]
  have hx_im : x.im = .finite 0 := by simp [x]
  have hB_pos : 0 < ex2B := by rw [ex2B_def]; positivity
  have hur : extUr binary32Format a.re a.im = .finite ex2B := by
    rw [ha_re, ha_im, extUr_def,
      extDiv_finite_finite_of_ne_zero binary32Format 1 hB_pos.ne',
      show (1 : ℝ) / ex2B = (2 : ℝ) ^ (-75 : ℤ) by rw [ex2B_def, one_div, zpow_neg],
      rnFormat_binary32_zpow (-75) (by omega) (by omega), extMul_finite_finite, one_mul,
      rnFormat_binary32_zpow (-75) (by omega) (by omega), extAdd_finite_finite, ex2B_def]
    obtain ⟨hlo, hhi⟩ := binary32_norm_add_zpow_bounds 75 (by omega) (by omega)
      (by positivity : 0 ≤ (2 : ℝ) ^ (-75 : ℤ)) (zpow_two_le (-75) 75 (by omega))
    rw [rnFormat_eq_finite_rnBinade binary32Format hlo hhi, binary32Format_precision]
    congr 1
    refine rnBinade_zpow_two_add_eq_self_of_le (by omega) 75 (by positivity) ?_
    have h51 : (2 : ℝ) ^ (75 : ℤ) * unitRoundoff 24 = (2 : ℝ) ^ (51 : ℤ) := by
      rw [unitRoundoff_def, ← zpow_add₀ (by norm_num)]; congr 1
    rw [h51]; exact zpow_two_le (-75) 51 (by omega)
  have hui : extUi binary32Format a.re a.im = .inf false := by
    rw [ha_re, ha_im]
    have hdiv : extDiv binary32Format (.finite ex2B) (.finite 1) = .finite ex2B := by
      rw [extDiv_finite_finite_of_ne_zero binary32Format ex2B one_ne_zero, div_one]
      exact (rnFormat_eq_finite_self_iff binary32Format (by simp [binary32Format_def]) ex2B).mpr
        ex2B_binary32_and_underflow.1
    have hov : overflowThreshold binary32Format ≤ |ex2B * ex2B| := by
      rw [abs_of_pos (by positivity), ex2B_def, zpow_two_mul_eq 75 75 150 (by omega)]
      exact binary32_overflow_of_two_zpow_le (zpow_two_le 128 150 (by omega))
    rw [extUi_eq_inf_of_mul_overflow binary32Format hdiv hov,
      decide_eq_false (not_lt.mpr (by positivity))]
  have hbr : classifyBranch binary32Format a = .case3cii := by
    refine classifyBranch_eq_case3cii binary32Format (by simp [ha_im])
      (by simp [ha_re, hB_pos.ne']) (fun ⟨_, h⟩ ↦ by simp [hui] at h) ?_
      (by simp [ha_re, ha_im]) (by simp [hui])
    simp only [hur, hui, ExtFloat.isFinite_finite, ExtFloat.toReal_finite,
      ExtFloat.isFinite_inf, ExtFloat.toReal_inf, smallestNormal_binary32]
    rintro (⟨_, hlt⟩ | ⟨hf, _⟩)
    · rw [abs_of_pos hB_pos, ex2B_def] at hlt; linarith [zpow_two_le (-126) 75 (by omega)]
    · cases hf
  have hsf_B :
      extMul binary32Format (.finite (smallestNormal binary32Format)) (.finite ex2B) =
        .finite ((2 : ℝ) ^ (-51 : ℤ)) := by
    rw [extMul_finite_finite, smallestNormal_binary32, ex2B_def,
      zpow_two_mul_eq (-126) 75 (-51) (by omega)]
    exact rnFormat_binary32_zpow (-51) (by omega) (by omega)
  have hsf_1 :
      extMul binary32Format (.finite (smallestNormal binary32Format)) (.finite 1) =
        .finite ((2 : ℝ) ^ (-126 : ℤ)) := by
    rw [extMul_finite_finite, mul_one, smallestNormal_binary32]
    exact rnFormat_binary32_zpow (-126) (by omega) (by omega)
  have hur_sc : extUrScaled binary32Format a.re a.im = .finite ((2 : ℝ) ^ (-51 : ℤ)) := by
    rw [ha_re, ha_im, extUrScaled_def, hsf_B, hsf_1,
      extDiv_finite_finite_of_ne_zero binary32Format _ hB_pos.ne',
      show (2 : ℝ) ^ (-126 : ℤ) / ex2B = (2 : ℝ) ^ (-201 : ℤ) by
        rw [ex2B_def, zpow_two_div_eq (-126) 75 (-201) (by omega)],
      rnFormat_binary32_flush_zpow (-201) (by omega), extMul_finite_finite, zero_mul,
      rnFormat_zero, extAdd_finite_finite, add_zero]
    exact rnFormat_binary32_zpow (-51) (by omega) (by omega)
  have hui_sc : extUiScaled binary32Format a.re a.im = .finite ((2 : ℝ) ^ (24 : ℤ)) := by
    rw [ha_re, ha_im, extUiScaled_def, hsf_1, hsf_B,
      extDiv_finite_finite_of_ne_zero binary32Format _ one_ne_zero, div_one,
      rnFormat_binary32_zpow (-51) (by omega) (by omega), extMul_finite_finite,
      show (2 : ℝ) ^ (-51 : ℤ) * ex2B = (2 : ℝ) ^ (24 : ℤ) by
        rw [ex2B_def, zpow_two_mul_eq (-51) 75 24 (by omega)],
      rnFormat_binary32_zpow 24 (by omega) (by omega), extAdd_finite_finite,
      add_comm ((2 : ℝ) ^ (-126 : ℤ)) ((2 : ℝ) ^ (24 : ℤ))]
    obtain ⟨hlo, hhi⟩ := binary32_norm_add_zpow_bounds 24 (by omega) (by omega)
      (by positivity : 0 ≤ (2 : ℝ) ^ (-126 : ℤ)) (zpow_two_le (-126) 24 (by omega))
    rw [rnFormat_eq_finite_rnBinade binary32Format hlo hhi, binary32Format_precision]
    congr 1
    refine rnBinade_zpow_two_add_eq_self_of_le (by omega) 24 (by positivity) ?_
    have h0 : (2 : ℝ) ^ (24 : ℤ) * unitRoundoff 24 = 1 := by
      rw [unitRoundoff_def, ← zpow_add₀ (by norm_num),
        show (24 : ℤ) + -((24 : ℕ) : ℤ) = 0 by norm_num, zpow_zero]
    rw [h0]; exact le_trans (zpow_two_le (-126) 0 (by omega)) (by norm_num)
  have hdiv_ur : extDiv binary32Format (.finite 1) (.finite ((2 : ℝ) ^ (-51 : ℤ))) =
      .finite ((2 : ℝ) ^ (51 : ℤ)) := by
    rw [extDiv_finite_finite_of_ne_zero binary32Format 1 (by positivity), one_div, ← zpow_neg,
      show -(-51 : ℤ) = 51 by omega]
    exact rnFormat_binary32_zpow 51 (by omega) (by omega)
  have hdiv_ui : extDiv binary32Format (.finite 1) (.finite ((2 : ℝ) ^ (24 : ℤ))) =
      .finite ((2 : ℝ) ^ (-24 : ℤ)) := by
    rw [extDiv_finite_finite_of_ne_zero binary32Format 1 (by positivity), one_div, ← zpow_neg]
    exact rnFormat_binary32_zpow (-24) (by omega) (by omega)
  have happ : extRecipApply binary32Format a x = ExtComplex.ofComplex (ex2LHigh 1 0) := by
    rw [extRecipApply_of_case3cii hbr, hur_sc, hui_sc, hdiv_ur, hdiv_ui, ExtFloat.extNeg_finite,
      extRealComplexMul_def, hx_re, hx_im, hsf_B, extMul_finite_finite, mul_zero, rnFormat_zero,
      extComplexMul_def]
    have hmul_re : extMul binary32Format (.finite ((2 : ℝ) ^ (51 : ℤ)))
        (.finite ((2 : ℝ) ^ (-51 : ℤ))) = .finite 1 := by
      rw [extMul_finite_finite, zpow_two_mul_eq 51 (-51) 0 (by omega), zpow_zero,
        (rnFormat_eq_finite_self_iff binary32Format (by simp [binary32Format_def]) 1).mpr
          (isFiniteBinaryFloat_one (by simp [binary32Format_def]))]
    have hmul_im : extMul binary32Format (.finite (-((2 : ℝ) ^ (-24 : ℤ))))
        (.finite ((2 : ℝ) ^ (-51 : ℤ))) = .finite (-ex2B⁻¹) := by
      rw [extMul_finite_finite, neg_mul, zpow_two_mul_eq (-24) (-51) (-75) (by omega),
        rnFormat_neg, rnFormat_binary32_zpow (-75) (by omega) (by omega), ExtFloat.extNeg_finite,
        ex2B_def, zpow_neg]
    have hBinv_fp : IsFiniteBinaryFloat binary32Format (-ex2B⁻¹) := by
      rw [isFiniteBinaryFloat_neg_iff, ex2B_def, ← zpow_neg]
      exact isFiniteBinaryFloat_binary32_zpow (-75) (by omega) (by omega)
    rw [hmul_re, hmul_im, extMul_finite_finite, mul_zero, rnFormat_zero,
      extMul_finite_finite, mul_zero, rnFormat_zero, extSub_finite_finite, sub_zero,
      extAdd_finite_finite, zero_add,
      (rnFormat_eq_finite_self_iff binary32Format (by simp [binary32Format_def]) 1).mpr
        (isFiniteBinaryFloat_one (by simp [binary32Format_def])),
      (rnFormat_eq_finite_self_iff binary32Format
        (by simp [binary32Format_def]) (-ex2B⁻¹)).mpr hBinv_fp]
    apply ExtComplex.ext <;> simp [← Complex.ofReal_inv]
  exact ⟨hur, hui, hbr, happ⟩

end Example2

end Papers.arxiv_2311_05736
