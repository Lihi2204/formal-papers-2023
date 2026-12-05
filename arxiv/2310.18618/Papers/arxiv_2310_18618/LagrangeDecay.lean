module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haibo Li, "Subspace projection
   regularization for large-scale Bayesian linear inverse problems", arXiv:2310.18618 (v1),
   https://arxiv.org/abs/2310.18618. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Vandermonde

import PaperLib.Analysis.Matrix.CompactSVD

/-!
# Vandermonde-Lagrange Bounds and Exponential Discrete Picard Decay

This module formalizes the Vandermonde block factorization, Lagrange interpolation representation,
spectral norm bounds, and severely ill-posed exponential singular-value / discrete Picard condition
(DPC) decay estimates from Section 4 of Haibo Li, *"Subspace projection regularization for
large-scale Bayesian linear inverse problems"* (`arXiv:2310.18618v1`), proved in Lean with standard
axioms.

## Main declarations

* `Papers.«arxiv-2310.18618».sqVandermonde`, `Papers.«arxiv-2310.18618».sqVandermondeTop`,
  `Papers.«arxiv-2310.18618».sqVandermondeBot`, `Papers.«arxiv-2310.18618».modeDiag`,
  `Papers.«arxiv-2310.18618».modeDiagTop`, `Papers.«arxiv-2310.18618».modeDiagBot`,
  `Papers.«arxiv-2310.18618».subspaceDelta`:
  the squared-node Vandermonde matrix `H_k`, its top `k × k` block `H_{k1}` and bottom
  `(r - k) × k` block `H_{k2}`, the mode-weighted diagonal matrix `D = diag(σ_i c_i)` with blocks
  `D_1`, `D_2`, and the subspace tangency matrix `Δ_k = D_2 H_{k2} H_{k1}⁻¹ D_1⁻¹`.
* `Papers.«arxiv-2310.18618».isUnit_sqVandermondeTop`,
  `Papers.«arxiv-2310.18618».isUnit_modeDiagTop`,
  `Papers.«arxiv-2310.18618».modeDiag_mul_sqVandermonde_row_of_lt`,
  `Papers.«arxiv-2310.18618».modeDiag_mul_sqVandermonde_row_of_not_lt`,
  `Papers.«arxiv-2310.18618».modeDiag_mul_sqVandermonde_row`:
  invertibility of `H_{k1}` and `D_1` for distinct positive singular values and nonzero leading
  Fourier coefficients, together with the block row factorization of `D H_k`.
* `Papers.«arxiv-2310.18618».l2_opNorm_subspaceDelta_le_mul`,
  `Papers.«arxiv-2310.18618».l2_opNorm_diagonal_eq_sup'`,
  `Papers.«arxiv-2310.18618».l2_opNorm_modeDiagBot_le`,
  `Papers.«arxiv-2310.18618».l2_opNorm_inv_modeDiagTop_le`,
  `Papers.«arxiv-2310.18618».l2_opNorm_modeDiagBot_mul_inv_modeDiagTop_le`,
  `Papers.«arxiv-2310.18618».l2_opNorm_subspaceDelta_le`,
  `Papers.«arxiv-2310.18618».erratum_fnorm_strict_lt`:
  spectral norm submultiplicativity and diagonal extremum bounds for `Δ_k`, together with a
  concrete three-mode witness confirming that the second step of the spectral bound is `≤` rather
  than `=`.
* `Papers.«arxiv-2310.18618».lagrangeSqPoly`,
  `Papers.«arxiv-2310.18618».sqVandermondeBot_mul_inv_sqVandermondeTop_apply`,
  `Papers.«arxiv-2310.18618».abs_lagrangeSqPoly_eval_le`,
  `Papers.«arxiv-2310.18618».abs_lagrangeSqPoly_eval_bot_le_eval_zero`,
  `Papers.«arxiv-2310.18618».l2_opNorm_sqVandermondeBot_mul_inv_le`:
  Lagrange basis polynomials `L_i^{(k)}(λ)` at squared singular-value nodes, exact identification
  of `(H_{k2} H_{k1}⁻¹)_{m, i} = L_i^{(k)}(σ_{k+m}²)`, monotonicity of `|L_i^{(k)}(λ)|` on
  `[0, σ_k²]`, and the Frobenius/column bound `‖H_{k2} H_{k1}⁻¹‖₂ ≤ √(k(r - k)) max |L_i^{(k)}(0)|`.
* `Papers.«arxiv-2310.18618».expDecaySingularVal`, `Papers.«arxiv-2310.18618».dpcCoeff`,
  `Papers.«arxiv-2310.18618».expDecay_dpc_mode_ratio_eq`,
  `Papers.«arxiv-2310.18618».abs_lagrangeSqPoly_expDecay_eval_zero_eq`,
  `Papers.«arxiv-2310.18618».one_div_one_sub_exp_neg_le`,
  `Papers.«arxiv-2310.18618».abs_lagrangeSqPoly_expDecay_eval_zero_le_prod_mul_exp`,
  `Papers.«arxiv-2310.18618».log_prod_one_add_inv_two_mul_le`,
  `Papers.«arxiv-2310.18618».abs_lagrangeSqPoly_expDecay_eval_zero_le_closedForm`,
  `Papers.«arxiv-2310.18618».abs_lagrangeSqPoly_expDecay_eval_zero_le_prod`,
  `Papers.«arxiv-2310.18618».prod_one_div_one_sub_exp_le_exp`,
  `Papers.«arxiv-2310.18618».l2_opNorm_subspaceDelta_expDecay_dpc_le`:
  severely ill-posed exponential decay `σ_i = γ_0 e^{-α(i+1)}` and DPC model `|c_i| = γ_i^{1+β}`,
  exact `e^{-α(2+β)}` mode ratio, harmonic-logarithm and AM-GM closed-form bound, asymptotic
  large-`α` product bounds, and combined noiseless DPC upper bound on `‖Δ_k‖₂`.

## Source correspondence

Corresponds to `manuscript.tex` (lines 688–824):
* Equation `\label{dpc}` (lines 689–691): `dpcCoeff`, `dpcCoeff_def`, `dpcCoeff_apply`,
  `dpcCoeff_pos`, `antitone_dpcCoeff`.
* Theorem `\label{thm4.1}` and Equation `\label{delta_k}` (lines 694–736): `sqVandermonde`,
  `sqVandermondeTop`, `sqVandermondeBot`, `modeDiag`, `modeDiagTop`, `modeDiagBot`,
  `subspaceDelta`, `isUnit_sqVandermondeTop`, `isUnit_modeDiagTop`, `inv_modeDiagTop`,
  `subspaceDelta_mul_modeDiagTop_mul_sqVandermondeTop`,
  `modeDiag_mul_sqVandermonde_row_of_lt`, `modeDiag_mul_sqVandermonde_row_of_not_lt`,
  `modeDiag_mul_sqVandermonde_row`.
* Equation `\label{fnorm}` (lines 761–766): `l2_opNorm_subspaceDelta_le_mul`,
  `l2_opNorm_diagonal_eq_sup'`, `l2_opNorm_modeDiagBot_le`, `l2_opNorm_inv_modeDiagTop_le`,
  `l2_opNorm_modeDiagBot_mul_inv_modeDiagTop_le`, `l2_opNorm_subspaceDelta_le`,
  `erratumSigma`, `erratumCoeff`, `erratum_fnorm_strict_lt`.
* Equation `\label{bnd_H}` and Lagrange representation (lines 767–774): `lagrangeSqPoly`,
  `lagrangeSqPoly_eval`, `lagrangeSqPoly_eval_one`, `lagrangeSqPoly_eval_node`,
  `natDegree_lagrangeSqPoly_lt`, `inv_sqVandermondeTop_apply`,
  `sqVandermondeBot_mul_inv_sqVandermondeTop_apply`, `abs_lagrangeSqPoly_eval_le`,
  `antitoneOn_abs_lagrangeSqPoly_eval`, `abs_lagrangeSqPoly_eval_bot_le_eval_zero`,
  `l2_opNorm_le_sqrt_mul_max_col_norm`, `col_norm_sqVandermondeBot_mul_inv_le`,
  `l2_opNorm_sqVandermondeBot_mul_inv_le`.
* Exponential singular-value decay and DPC bounds (lines 776–823): `expDecaySingularVal`,
  `expDecaySingularVal_pos`, `strictAnti_expDecaySingularVal`, `expDecay_dpc_mode_ratio_eq`,
  `abs_lagrangeSqPoly_expDecay_eval_zero_eq`, `one_div_one_sub_exp_neg_le`,
  `abs_lagrangeSqPoly_expDecay_eval_zero_le_prod_mul_exp`, `log_prod_one_add_inv_two_mul_le`,
  `one_div_one_sub_exp_neg_two_mul_le_rpow`,
  `abs_lagrangeSqPoly_expDecay_eval_zero_le_closedForm`,
  `abs_lagrangeSqPoly_expDecay_last_eval_zero_eq_prod`,
  `abs_lagrangeSqPoly_expDecay_eval_zero_le_prod`,
  `abs_lagrangeSqPoly_expDecay_gt_prod_of_lt_log_two_div_two`,
  `prod_one_div_one_sub_exp_le_exp`, `abs_lagrangeSqPoly_expDecay_eval_zero_le_exp`,
  `l2_opNorm_subspaceDelta_expDecay_dpc_le`,
  `l2_opNorm_subspaceDelta_expDecay_dpc_le_closedForm`,
  `exists_expDecay_dpc_subspaceDelta_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2310_18618

open scoped Matrix.Norms.L2Operator

/-! ### 1. Vandermonde Block Matrices, Mode Diagonals, and `subspaceDelta` -/

/-- Rectangular `r × k` Vandermonde matrix `H_k` evaluated at the squared singular values `σ_i²`,
with `(i, j)`-entry `(σ_i²)^j`. -/
def sqVandermonde {r : ℕ} (k : ℕ) (σ : Fin r → ℝ) : Matrix (Fin r) (Fin k) ℝ :=
  Matrix.of fun i j ↦ (σ i ^ 2) ^ (j : ℕ)

/-- Definitional expansion of `sqVandermonde`. -/
theorem sqVandermonde_def {r : ℕ} (k : ℕ) (σ : Fin r → ℝ) :
    sqVandermonde k σ = Matrix.of fun (i : Fin r) (j : Fin k) ↦ (σ i ^ 2) ^ (j : ℕ) := rfl

@[simp, grind =]
theorem sqVandermonde_apply {r : ℕ} (k : ℕ) (σ : Fin r → ℝ) (i : Fin r) (j : Fin k) :
    sqVandermonde k σ i j = (σ i ^ 2) ^ (j : ℕ) := rfl

/-- Leading `k × k` square Vandermonde block `H_{k1}` at nodes `σ_0², …, σ_{k-1}²`. -/
def sqVandermondeTop {r k : ℕ} (hk : k ≤ r) (σ : Fin r → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.vandermonde fun i : Fin k ↦ σ (Fin.castLE hk i) ^ 2

/-- Definitional expansion of `sqVandermondeTop`. -/
theorem sqVandermondeTop_def {r k : ℕ} (hk : k ≤ r) (σ : Fin r → ℝ) :
    sqVandermondeTop hk σ = Matrix.vandermonde fun i : Fin k ↦ σ (Fin.castLE hk i) ^ 2 := rfl

@[simp, grind =]
theorem sqVandermondeTop_apply {r k : ℕ} (hk : k ≤ r) (σ : Fin r → ℝ) (i j : Fin k) :
    sqVandermondeTop hk σ i j = (σ (Fin.castLE hk i) ^ 2) ^ (j : ℕ) := rfl

/-- Trailing `(r - k) × k` Vandermonde block `H_{k2}` at nodes `σ_k², …, σ_{r-1}²`. -/
def sqVandermondeBot {r k : ℕ} (hk : k ≤ r) (σ : Fin r → ℝ) :
    Matrix (Fin (r - k)) (Fin k) ℝ :=
  Matrix.of fun m j ↦ (σ ⟨k + m.1, by omega⟩ ^ 2) ^ (j : ℕ)

/-- Definitional expansion of `sqVandermondeBot`. -/
theorem sqVandermondeBot_def {r k : ℕ} (hk : k ≤ r) (σ : Fin r → ℝ) :
    sqVandermondeBot hk σ =
      Matrix.of fun (m : Fin (r - k)) (j : Fin k) ↦ (σ ⟨k + m.1, by omega⟩ ^ 2) ^ (j : ℕ) := rfl

@[simp, grind =]
theorem sqVandermondeBot_apply {r k : ℕ} (hk : k ≤ r) (σ : Fin r → ℝ)
    (m : Fin (r - k)) (j : Fin k) :
    sqVandermondeBot hk σ m j = (σ ⟨k + m.1, by omega⟩ ^ 2) ^ (j : ℕ) := rfl

/-- Full `r × r` mode-weighted diagonal matrix `D = \mathrm{diag}(σ_i c_i)`. -/
def modeDiag {r : ℕ} (σ c : Fin r → ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.diagonal fun i ↦ σ i * c i

/-- Definitional expansion of `modeDiag`. -/
theorem modeDiag_def {r : ℕ} (σ c : Fin r → ℝ) :
    modeDiag σ c = Matrix.diagonal fun i ↦ σ i * c i := rfl

@[simp, grind =]
theorem modeDiag_apply {r : ℕ} (σ c : Fin r → ℝ) (i j : Fin r) :
    modeDiag σ c i j = if i = j then σ i * c i else 0 :=
  Matrix.diagonal_apply _ i j

/-- Leading `k × k` diagonal block `D_1 = \mathrm{diag}(σ_0 c_0, …, σ_{k-1} c_{k-1})`. -/
def modeDiagTop {r k : ℕ} (hk : k ≤ r) (σ c : Fin r → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.diagonal fun i ↦ σ (Fin.castLE hk i) * c (Fin.castLE hk i)

/-- Definitional expansion of `modeDiagTop`. -/
theorem modeDiagTop_def {r k : ℕ} (hk : k ≤ r) (σ c : Fin r → ℝ) :
    modeDiagTop hk σ c =
      Matrix.diagonal fun i ↦ σ (Fin.castLE hk i) * c (Fin.castLE hk i) := rfl

@[simp, grind =]
theorem modeDiagTop_apply {r k : ℕ} (hk : k ≤ r) (σ c : Fin r → ℝ) (i j : Fin k) :
    modeDiagTop hk σ c i j =
      if i = j then σ (Fin.castLE hk i) * c (Fin.castLE hk i) else 0 :=
  Matrix.diagonal_apply _ i j

/-- Trailing `(r - k) × (r - k)` diagonal block
`D_2 = \mathrm{diag}(σ_k c_k, …, σ_{r-1} c_{r-1})`. -/
def modeDiagBot {r k : ℕ} (hk : k ≤ r) (σ c : Fin r → ℝ) :
    Matrix (Fin (r - k)) (Fin (r - k)) ℝ :=
  Matrix.diagonal fun m ↦ σ ⟨k + m.1, by omega⟩ * c ⟨k + m.1, by omega⟩

/-- Definitional expansion of `modeDiagBot`. -/
theorem modeDiagBot_def {r k : ℕ} (hk : k ≤ r) (σ c : Fin r → ℝ) :
    modeDiagBot hk σ c =
      Matrix.diagonal fun m ↦ σ ⟨k + m.1, by omega⟩ * c ⟨k + m.1, by omega⟩ := rfl

@[simp, grind =]
theorem modeDiagBot_apply {r k : ℕ} (hk : k ≤ r) (σ c : Fin r → ℝ) (m n : Fin (r - k)) :
    modeDiagBot hk σ c m n =
      if m = n then σ ⟨k + m.1, by omega⟩ * c ⟨k + m.1, by omega⟩ else 0 :=
  Matrix.diagonal_apply _ m n

/-- Subspace tangency matrix `Δ_k = D_2 H_{k2} H_{k1}⁻¹ D_1⁻¹ ∈ ℝ^{(r - k) × k}` governing the
canonical-angle distance between the `k`-th Krylov solution subspace and the dominant GSVD
subspace. -/
noncomputable def subspaceDelta {r k : ℕ} (hk : k ≤ r) (σ c : Fin r → ℝ) :
    Matrix (Fin (r - k)) (Fin k) ℝ :=
  modeDiagBot hk σ c * sqVandermondeBot hk σ * (sqVandermondeTop hk σ)⁻¹ * (modeDiagTop hk σ c)⁻¹

/-- Definitional expansion of `subspaceDelta`. -/
theorem subspaceDelta_def {r k : ℕ} (hk : k ≤ r) (σ c : Fin r → ℝ) :
    subspaceDelta hk σ c =
      modeDiagBot hk σ c * sqVandermondeBot hk σ * (sqVandermondeTop hk σ)⁻¹ *
        (modeDiagTop hk σ c)⁻¹ := rfl

private theorem injective_sq_castLE {r k : ℕ} (hk : k ≤ r) {σ : Fin r → ℝ}
    (hσ_pos : ∀ i : Fin k, 0 < σ (Fin.castLE hk i))
    (hσ_inj : Function.Injective (fun i : Fin k ↦ σ (Fin.castLE hk i))) :
    Function.Injective (fun i : Fin k ↦ σ (Fin.castLE hk i) ^ 2) := fun i j hij ↦
  hσ_inj ((sq_eq_sq₀ (hσ_pos i).le (hσ_pos j).le).mp hij)

/-- The determinant of `sqVandermondeTop` is nonzero when the leading `k` singular values are
positive and pairwise distinct. -/
theorem det_sqVandermondeTop_ne_zero {r k : ℕ} (hk : k ≤ r) {σ : Fin r → ℝ}
    (hσ_pos : ∀ i : Fin k, 0 < σ (Fin.castLE hk i))
    (hσ_inj : Function.Injective (fun i : Fin k ↦ σ (Fin.castLE hk i))) :
    (sqVandermondeTop hk σ).det ≠ 0 := by
  rw [sqVandermondeTop_def, Matrix.det_vandermonde_ne_zero_iff]
  exact injective_sq_castLE hk hσ_pos hσ_inj

/-- `sqVandermondeTop` is invertible when the leading `k` singular values are positive and
pairwise distinct. -/
theorem isUnit_sqVandermondeTop {r k : ℕ} (hk : k ≤ r) {σ : Fin r → ℝ}
    (hσ_pos : ∀ i : Fin k, 0 < σ (Fin.castLE hk i))
    (hσ_inj : Function.Injective (fun i : Fin k ↦ σ (Fin.castLE hk i))) :
    IsUnit (sqVandermondeTop hk σ) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (det_sqVandermondeTop_ne_zero hk hσ_pos hσ_inj))

/-- The determinant of `modeDiagTop` is nonzero when the leading `k` singular values are positive
and the leading `k` Fourier coefficients are nonzero. -/
theorem det_modeDiagTop_ne_zero {r k : ℕ} (hk : k ≤ r) {σ c : Fin r → ℝ}
    (hσ_pos : ∀ i : Fin k, 0 < σ (Fin.castLE hk i))
    (hc_ne : ∀ i : Fin k, c (Fin.castLE hk i) ≠ 0) :
    (modeDiagTop hk σ c).det ≠ 0 := by
  rw [modeDiagTop_def, Matrix.det_diagonal, Finset.prod_ne_zero_iff]
  exact fun i _ ↦ mul_ne_zero (hσ_pos i).ne' (hc_ne i)

/-- `modeDiagTop` is invertible when the leading `k` singular values are positive and the leading
`k` Fourier coefficients are nonzero. -/
theorem isUnit_modeDiagTop {r k : ℕ} (hk : k ≤ r) {σ c : Fin r → ℝ}
    (hσ_pos : ∀ i : Fin k, 0 < σ (Fin.castLE hk i))
    (hc_ne : ∀ i : Fin k, c (Fin.castLE hk i) ≠ 0) :
    IsUnit (modeDiagTop hk σ c) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (det_modeDiagTop_ne_zero hk hσ_pos hc_ne))

/-- Explicit diagonal formula for `(modeDiagTop hk σ c)⁻¹` when all leading diagonal entries are
nonzero. -/
theorem inv_modeDiagTop {r k : ℕ} (hk : k ≤ r) {σ c : Fin r → ℝ}
    (hσ_pos : ∀ i : Fin k, 0 < σ (Fin.castLE hk i))
    (hc_ne : ∀ i : Fin k, c (Fin.castLE hk i) ≠ 0) :
    (modeDiagTop hk σ c)⁻¹ =
      Matrix.diagonal fun i : Fin k ↦ (σ (Fin.castLE hk i) * c (Fin.castLE hk i))⁻¹ := by
  let R := Matrix.diagonal fun i : Fin k ↦ (σ (Fin.castLE hk i) * c (Fin.castLE hk i))⁻¹
  have hmul : modeDiagTop hk σ c * R = 1 := by
    rw [modeDiagTop_def, Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one with i
    exact mul_inv_cancel₀ (mul_ne_zero (hσ_pos i).ne' (hc_ne i))
  have hD : IsUnit (modeDiagTop hk σ c).det :=
    isUnit_iff_ne_zero.mpr (det_modeDiagTop_ne_zero hk hσ_pos hc_ne)
  calc
    (modeDiagTop hk σ c)⁻¹ = (modeDiagTop hk σ c)⁻¹ * (modeDiagTop hk σ c * R) := by
      rw [hmul, Matrix.mul_one]
    _ = ((modeDiagTop hk σ c)⁻¹ * modeDiagTop hk σ c) * R := by rw [Matrix.mul_assoc]
    _ = R := by rw [Matrix.nonsing_inv_mul _ hD, Matrix.one_mul]

/-- Right-multiplication of `subspaceDelta` by `D_1 H_{k1}` recovers `D_2 H_{k2}` whenever
`H_{k1}` and `D_1` are invertible. -/
theorem subspaceDelta_mul_modeDiagTop_mul_sqVandermondeTop {r k : ℕ} (hk : k ≤ r)
    {σ c : Fin r → ℝ}
    (hσ_pos : ∀ i : Fin k, 0 < σ (Fin.castLE hk i))
    (hσ_inj : Function.Injective (fun i : Fin k ↦ σ (Fin.castLE hk i)))
    (hc_ne : ∀ i : Fin k, c (Fin.castLE hk i) ≠ 0) :
    subspaceDelta hk σ c * (modeDiagTop hk σ c * sqVandermondeTop hk σ) =
      modeDiagBot hk σ c * sqVandermondeBot hk σ := by
  have hH : IsUnit (sqVandermondeTop hk σ).det :=
    isUnit_iff_ne_zero.mpr (det_sqVandermondeTop_ne_zero hk hσ_pos hσ_inj)
  have hD : IsUnit (modeDiagTop hk σ c).det :=
    isUnit_iff_ne_zero.mpr (det_modeDiagTop_ne_zero hk hσ_pos hc_ne)
  calc
    subspaceDelta hk σ c * (modeDiagTop hk σ c * sqVandermondeTop hk σ)
      = modeDiagBot hk σ c * sqVandermondeBot hk σ * (sqVandermondeTop hk σ)⁻¹ *
          ((modeDiagTop hk σ c)⁻¹ * modeDiagTop hk σ c) * sqVandermondeTop hk σ := by
          simp only [subspaceDelta_def, Matrix.mul_assoc]
    _ = modeDiagBot hk σ c * sqVandermondeBot hk σ *
          ((sqVandermondeTop hk σ)⁻¹ * sqVandermondeTop hk σ) := by
          rw [Matrix.nonsing_inv_mul _ hD, Matrix.mul_one, Matrix.mul_assoc]
    _ = modeDiagBot hk σ c * sqVandermondeBot hk σ := by
          rw [Matrix.nonsing_inv_mul _ hH, Matrix.mul_one]

/-- Top-block row identity for `D H_k`: for `i < k`, row `i` of `D H_k` coincides with row `i` of
`D_1 H_{k1}`. -/
theorem modeDiag_mul_sqVandermonde_row_of_lt {r k : ℕ} (hk : k ≤ r) (σ c : Fin r → ℝ)
    (i : Fin r) (hi : i.1 < k) :
    (modeDiag σ c * sqVandermonde k σ) i =
      (modeDiagTop hk σ c * sqVandermondeTop hk σ) ⟨i.1, hi⟩ := by
  ext j
  rw [modeDiag_def, Matrix.diagonal_mul, modeDiagTop_def, Matrix.diagonal_mul]
  simp only [sqVandermonde_apply, sqVandermondeTop_apply, Fin.castLE_mk, Fin.eta]

/-- Bottom-block row identity for `D H_k`: for `k ≤ i < r`, row `i` of `D H_k` equals row `i - k`
of `Δ_k (D_1 H_{k1})`. -/
theorem modeDiag_mul_sqVandermonde_row_of_not_lt {r k : ℕ} (hk : k ≤ r) {σ c : Fin r → ℝ}
    (hσ_pos : ∀ l : Fin k, 0 < σ (Fin.castLE hk l))
    (hσ_inj : Function.Injective (fun l : Fin k ↦ σ (Fin.castLE hk l)))
    (hc_ne : ∀ l : Fin k, c (Fin.castLE hk l) ≠ 0)
    (i : Fin r) (hi : ¬ i.1 < k) :
    (modeDiag σ c * sqVandermonde k σ) i =
      (subspaceDelta hk σ c * (modeDiagTop hk σ c * sqVandermondeTop hk σ))
        ⟨i.1 - k, by omega⟩ := by
  rw [subspaceDelta_mul_modeDiagTop_mul_sqVandermondeTop hk hσ_pos hσ_inj hc_ne]
  ext j
  rw [modeDiag_def, Matrix.diagonal_mul, modeDiagBot_def, Matrix.diagonal_mul]
  simp only [sqVandermonde_apply, sqVandermondeBot_apply]
  have hidx : (⟨k + (i.1 - k), by omega⟩ : Fin r) = i := Fin.ext (by dsimp; omega)
  rw [hidx]

/-- Unified row-by-row block factorization of `D H_k` into `[I_k; Δ_k] (D_1 H_{k1})`. -/
theorem modeDiag_mul_sqVandermonde_row {r k : ℕ} (hk : k ≤ r) {σ c : Fin r → ℝ}
    (hσ_pos : ∀ l : Fin k, 0 < σ (Fin.castLE hk l))
    (hσ_inj : Function.Injective (fun l : Fin k ↦ σ (Fin.castLE hk l)))
    (hc_ne : ∀ l : Fin k, c (Fin.castLE hk l) ≠ 0) (i : Fin r) :
    (modeDiag σ c * sqVandermonde k σ) i =
      if hi : i.1 < k then
        (modeDiagTop hk σ c * sqVandermondeTop hk σ) ⟨i.1, hi⟩
      else
        (subspaceDelta hk σ c * (modeDiagTop hk σ c * sqVandermondeTop hk σ))
          ⟨i.1 - k, by omega⟩ := by
  split_ifs with hi
  · exact modeDiag_mul_sqVandermonde_row_of_lt hk σ c i hi
  · exact modeDiag_mul_sqVandermonde_row_of_not_lt hk hσ_pos hσ_inj hc_ne i hi

/-! ### 2. Spectral Norm Bounds and Standing-Assumption Erratum Counterexample -/

/-- Submultiplicativity of the spectral 2-norm on `Δ_k = D_2 (H_{k2} H_{k1}⁻¹) D_1⁻¹`. -/
theorem l2_opNorm_subspaceDelta_le_mul {r k : ℕ} (hk : k ≤ r) (σ c : Fin r → ℝ) :
    ‖subspaceDelta hk σ c‖ ≤
      ‖modeDiagBot hk σ c‖ * ‖sqVandermondeBot hk σ * (sqVandermondeTop hk σ)⁻¹‖ *
        ‖(modeDiagTop hk σ c)⁻¹‖ := by
  have hassoc : subspaceDelta hk σ c =
      (modeDiagBot hk σ c * (sqVandermondeBot hk σ * (sqVandermondeTop hk σ)⁻¹)) *
        (modeDiagTop hk σ c)⁻¹ := by
    simp only [subspaceDelta_def, Matrix.mul_assoc]
  rw [hassoc]
  exact (Matrix.l2_opNorm_mul _ _).trans
    (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))

/-- The spectral 2-norm of a real diagonal matrix on a nonempty `Fin n` equals the maximum absolute
diagonal entry. -/
theorem l2_opNorm_diagonal_eq_sup' {n : ℕ} (d : Fin n → ℝ)
    (hne : (Finset.univ : Finset (Fin n)).Nonempty) :
    ‖Matrix.diagonal d‖ = Finset.univ.sup' hne fun i ↦ |d i| := by
  rw [Matrix.l2_opNorm_diagonal]
  refine le_antisymm ?_ ?_
  · have ⟨i₀, hi₀⟩ := hne
    have hsup_nonneg : 0 ≤ Finset.univ.sup' hne fun i ↦ |d i| :=
      (abs_nonneg (d i₀)).trans (Finset.le_sup' (fun i ↦ |d i|) hi₀)
    refine (pi_norm_le_iff_of_nonneg hsup_nonneg).mpr fun i ↦ ?_
    simpa only [Real.norm_eq_abs] using Finset.le_sup' (fun j ↦ |d j|) (Finset.mem_univ i)
  · refine Finset.sup'_le hne _ fun i _ ↦ ?_
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm d i

/-- Upper bound on `‖D_2‖₂` for nonincreasing positive singular values:
`‖D_2‖₂ ≤ σ_k max_m |c_{k + m}|`. -/
theorem l2_opNorm_modeDiagBot_le {r k : ℕ} (hk : k ≤ r) (hkr : k < r) {σ c : Fin r → ℝ}
    (hbot_ne : (Finset.univ : Finset (Fin (r - k))).Nonempty)
    (hσ_anti : Antitone σ) (hσ_pos : ∀ i : Fin r, 0 < σ i) :
    ‖modeDiagBot hk σ c‖ ≤
      σ ⟨k, hkr⟩ * Finset.univ.sup' hbot_ne fun m : Fin (r - k) ↦ |c ⟨k + m.1, by omega⟩| := by
  rw [modeDiagBot_def, l2_opNorm_diagonal_eq_sup' _ hbot_ne]
  refine Finset.sup'_le hbot_ne _ fun m _ ↦ ?_
  rw [abs_mul, abs_of_pos (hσ_pos _)]
  have hm_le : σ ⟨k + m.1, by omega⟩ ≤ σ ⟨k, hkr⟩ := hσ_anti (by change k ≤ k + m.1; omega)
  exact mul_le_mul hm_le
    (Finset.le_sup' (fun m' : Fin (r - k) ↦ |c ⟨k + m'.1, by omega⟩|) (Finset.mem_univ m))
    (abs_nonneg _) (hσ_pos ⟨k, hkr⟩).le

/-- Upper bound on `‖D_1⁻¹‖₂` for nonincreasing positive singular values and nonzero leading
Fourier coefficients: `‖D_1⁻¹‖₂ ≤ (σ_{k-1} min_{i < k} |c_i|)⁻¹`. -/
theorem l2_opNorm_inv_modeDiagTop_le {r k : ℕ} (hk : k ≤ r) (hk1 : 1 ≤ k) {σ c : Fin r → ℝ}
    (htop_ne : (Finset.univ : Finset (Fin k)).Nonempty)
    (hσ_anti : Antitone σ) (hσ_pos : ∀ i : Fin r, 0 < σ i)
    (hc_ne : ∀ i : Fin k, c (Fin.castLE hk i) ≠ 0) :
    ‖(modeDiagTop hk σ c)⁻¹‖ ≤
      (σ ⟨k - 1, by omega⟩ *
        Finset.univ.inf' htop_ne fun i : Fin k ↦ |c (Fin.castLE hk i)|)⁻¹ := by
  rw [inv_modeDiagTop hk (fun i ↦ hσ_pos _) hc_ne, l2_opNorm_diagonal_eq_sup' _ htop_ne]
  have hinf_pos : 0 < Finset.univ.inf' htop_ne fun i : Fin k ↦ |c (Fin.castLE hk i)| :=
    (Finset.lt_inf'_iff htop_ne).mpr fun i _ ↦ abs_pos.mpr (hc_ne i)
  refine Finset.sup'_le htop_ne _ fun i _ ↦ ?_
  rw [abs_inv, abs_mul, abs_of_pos (hσ_pos _)]
  have hi_le : σ ⟨k - 1, by omega⟩ ≤ σ (Fin.castLE hk i) :=
    hσ_anti (by change i.1 ≤ k - 1; omega)
  have hc_le := Finset.inf'_le (fun j : Fin k ↦ |c (Fin.castLE hk j)|) (Finset.mem_univ i)
  exact inv_anti₀ (mul_pos (hσ_pos ⟨k - 1, by omega⟩) hinf_pos)
    (mul_le_mul hi_le hc_le hinf_pos.le (hσ_pos (Fin.castLE hk i)).le)

/-- Repaired spectral product inequality for the second step of the bound on `‖Δ_k‖₂`. -/
theorem l2_opNorm_modeDiagBot_mul_inv_modeDiagTop_le {r k : ℕ} (hk : k ≤ r) (hk1 : 1 ≤ k)
    (hkr : k < r) {σ c : Fin r → ℝ}
    (htop_ne : (Finset.univ : Finset (Fin k)).Nonempty)
    (hbot_ne : (Finset.univ : Finset (Fin (r - k))).Nonempty)
    (hσ_anti : Antitone σ) (hσ_pos : ∀ i : Fin r, 0 < σ i)
    (hc_ne : ∀ i : Fin k, c (Fin.castLE hk i) ≠ 0) :
    ‖modeDiagBot hk σ c‖ * ‖sqVandermondeBot hk σ * (sqVandermondeTop hk σ)⁻¹‖ *
        ‖(modeDiagTop hk σ c)⁻¹‖ ≤
      (σ ⟨k, hkr⟩ / σ ⟨k - 1, by omega⟩) *
        ((Finset.univ.sup' hbot_ne fun m : Fin (r - k) ↦ |c ⟨k + m.1, by omega⟩|) /
          (Finset.univ.inf' htop_ne fun i : Fin k ↦ |c (Fin.castLE hk i)|)) *
        ‖sqVandermondeBot hk σ * (sqVandermondeTop hk σ)⁻¹‖ := by
  set H := sqVandermondeBot hk σ * (sqVandermondeTop hk σ)⁻¹
  set cMax := Finset.univ.sup' hbot_ne fun m : Fin (r - k) ↦ |c ⟨k + m.1, by omega⟩|
  set cMin := Finset.univ.inf' htop_ne fun i : Fin k ↦ |c (Fin.castLE hk i)|
  have hD2 := l2_opNorm_modeDiagBot_le hk hkr hbot_ne hσ_anti hσ_pos (c := c)
  have hD1 := l2_opNorm_inv_modeDiagTop_le hk hk1 htop_ne hσ_anti hσ_pos hc_ne
  have ⟨m₀, hm₀⟩ := hbot_ne
  have hcMax_nonneg : 0 ≤ cMax :=
    (abs_nonneg _).trans (Finset.le_sup' (fun m : Fin (r - k) ↦ |c ⟨k + m.1, by omega⟩|) hm₀)
  calc
    ‖modeDiagBot hk σ c‖ * ‖H‖ * ‖(modeDiagTop hk σ c)⁻¹‖
      ≤ (σ ⟨k, hkr⟩ * cMax) * ‖H‖ * (σ ⟨k - 1, by omega⟩ * cMin)⁻¹ :=
          mul_le_mul (mul_le_mul_of_nonneg_right hD2 (norm_nonneg H)) hD1 (norm_nonneg _)
            (mul_nonneg (mul_nonneg (hσ_pos _).le hcMax_nonneg) (norm_nonneg H))
    _ = (σ ⟨k, hkr⟩ / σ ⟨k - 1, by omega⟩) * (cMax / cMin) * ‖H‖ := by
          simp only [div_eq_mul_inv, mul_inv]; ring

/-- Chained spectral norm upper bound on `subspaceDelta`:
`‖Δ_k‖₂ ≤ (σ_k / σ_{k-1}) (max_{m} |c_{k+m}| / min_{i < k} |c_i|) ‖H_{k2} H_{k1}⁻¹‖₂`. -/
theorem l2_opNorm_subspaceDelta_le {r k : ℕ} (hk : k ≤ r) (hk1 : 1 ≤ k) (hkr : k < r)
    {σ c : Fin r → ℝ}
    (htop_ne : (Finset.univ : Finset (Fin k)).Nonempty)
    (hbot_ne : (Finset.univ : Finset (Fin (r - k))).Nonempty)
    (hσ_anti : Antitone σ) (hσ_pos : ∀ i : Fin r, 0 < σ i)
    (hc_ne : ∀ i : Fin k, c (Fin.castLE hk i) ≠ 0) :
    ‖subspaceDelta hk σ c‖ ≤
      (σ ⟨k, hkr⟩ / σ ⟨k - 1, by omega⟩) *
        ((Finset.univ.sup' hbot_ne fun m : Fin (r - k) ↦ |c ⟨k + m.1, by omega⟩|) /
          (Finset.univ.inf' htop_ne fun i : Fin k ↦ |c (Fin.castLE hk i)|)) *
        ‖sqVandermondeBot hk σ * (sqVandermondeTop hk σ)⁻¹‖ :=
  (l2_opNorm_subspaceDelta_le_mul hk σ c).trans
    (l2_opNorm_modeDiagBot_mul_inv_modeDiagTop_le hk hk1 hkr htop_ne hbot_ne hσ_anti hσ_pos hc_ne)

/-- Concrete strictly decreasing singular-value vector `![3/4, 1/2, 1/4]` in `(0, 1)` used to
witness that the second step of the spectral bound on `Δ_k` is a strict inequality in general. -/
noncomputable def erratumSigma : Fin 3 → ℝ := ![3 / 4, 1 / 2, 1 / 4]

/-- Definitional expansion of `erratumSigma`. -/
theorem erratumSigma_def : erratumSigma = ![3 / 4, 1 / 2, 1 / 4] := rfl

/-- Concrete nonzero Fourier-coefficient vector `![1, 1, 3]` accompanying `erratumSigma`. -/
def erratumCoeff : Fin 3 → ℝ := ![1, 1, 3]

/-- Definitional expansion of `erratumCoeff`. -/
theorem erratumCoeff_def : erratumCoeff = ![1, 1, 3] := rfl

/-- **Erratum witness (`r = 3, k = 1`)**: `erratumSigma` and `erratumCoeff` satisfy all standing
assumptions (`1 > σ_0 > σ_1 > σ_2 > 0`, `StrictAnti σ`, `∀ i, c_i ≠ 0`), while
`‖D_2‖₂ ‖H_{k2} H_{k1}⁻¹‖₂ ‖D_1⁻¹‖₂ < (σ_1 / σ_0) (max |c_m| / min |c_i|) ‖H_{k2} H_{k1}⁻¹‖₂`
holds strictly (hence the two quantities are not equal). -/
theorem erratum_fnorm_strict_lt :
    let hk : 1 ≤ 3 := by decide
    let hkr : 1 < 3 := by decide
    let htop_ne : (Finset.univ : Finset (Fin 1)).Nonempty := ⟨0, Finset.mem_univ 0⟩
    let hbot_ne : (Finset.univ : Finset (Fin (3 - 1))).Nonempty := ⟨0, Finset.mem_univ 0⟩
    (∀ i : Fin 3, 0 < erratumSigma i ∧ erratumSigma i < 1) ∧
    StrictAnti erratumSigma ∧
    (∀ i : Fin 3, erratumCoeff i ≠ 0) ∧
    ‖modeDiagBot hk erratumSigma erratumCoeff‖ *
        ‖sqVandermondeBot hk erratumSigma * (sqVandermondeTop hk erratumSigma)⁻¹‖ *
        ‖(modeDiagTop hk erratumSigma erratumCoeff)⁻¹‖ <
      (erratumSigma ⟨1, hkr⟩ / erratumSigma ⟨0, by decide⟩) *
        ((Finset.univ.sup' hbot_ne fun m : Fin (3 - 1) ↦ |erratumCoeff ⟨1 + m.1, by omega⟩|) /
          (Finset.univ.inf' htop_ne fun i : Fin 1 ↦ |erratumCoeff (Fin.castLE hk i)|)) *
        ‖sqVandermondeBot hk erratumSigma * (sqVandermondeTop hk erratumSigma)⁻¹‖ := by
  dsimp only
  have hk : 1 ≤ 3 := by decide
  have htop_ne : (Finset.univ : Finset (Fin 1)).Nonempty := ⟨0, Finset.mem_univ 0⟩
  have hbot_ne : (Finset.univ : Finset (Fin 2)).Nonempty := ⟨0, Finset.mem_univ 0⟩
  have hσ_pos : ∀ i : Fin 3, 0 < erratumSigma i ∧ erratumSigma i < 1 := by
    intro i; fin_cases i <;> simp [erratumSigma] <;> norm_num
  have hc_ne : ∀ i : Fin 3, erratumCoeff i ≠ 0 := by
    intro i; fin_cases i <;> simp [erratumCoeff]
  refine ⟨hσ_pos, ?_, hc_ne, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [erratumSigma] <;> norm_num
  · set H := sqVandermondeBot hk erratumSigma * (sqVandermondeTop hk erratumSigma)⁻¹
    have hH_top : sqVandermondeTop hk erratumSigma = 1 := by
      ext i j; fin_cases i; fin_cases j; simp [sqVandermondeTop]
    have hH_ne : H ≠ 0 := fun h0 ↦ by
      have h1 : H 0 0 = 1 := by simp [H, hH_top, sqVandermondeBot]
      have h2 : H 0 0 = 0 := by simp [h0]
      linarith
    have hH_pos : 0 < ‖H‖ := norm_pos_iff.mpr hH_ne
    have hD2 : ‖modeDiagBot hk erratumSigma erratumCoeff‖ = 3 / 4 := by
      rw [modeDiagBot_def, l2_opNorm_diagonal_eq_sup' _ hbot_ne]
      refine le_antisymm
        (Finset.sup'_le hbot_ne _ fun m _ ↦ by
          fin_cases m <;> simp [erratumSigma, erratumCoeff] <;> norm_num) ?_
      refine le_trans ?_ (Finset.le_sup'
        (fun m : Fin 2 ↦ |erratumSigma ⟨1 + m.1, by omega⟩ * erratumCoeff ⟨1 + m.1, by omega⟩|)
        (Finset.mem_univ (1 : Fin 2)))
      simp [erratumSigma, erratumCoeff]; norm_num
    have hD1 : ‖(modeDiagTop hk erratumSigma erratumCoeff)⁻¹‖ = 4 / 3 := by
      rw [inv_modeDiagTop hk (fun i ↦ (hσ_pos _).1) (fun i ↦ hc_ne _),
        l2_opNorm_diagonal_eq_sup' _ htop_ne]
      have huniv : (Finset.univ : Finset (Fin 1)) = {0} := rfl
      simp only [huniv, Finset.sup'_singleton, Fin.castLE_zero, erratumSigma, erratumCoeff,
        Matrix.cons_val_zero]
      norm_num
    have hc_sup :
        (Finset.univ.sup' hbot_ne fun m : Fin 2 ↦ |erratumCoeff ⟨1 + m.1, by omega⟩|) = 3 := by
      refine le_antisymm
        (Finset.sup'_le hbot_ne _ fun m _ ↦ by fin_cases m <;> simp [erratumCoeff]) ?_
      refine le_trans ?_ (Finset.le_sup'
        (fun m : Fin 2 ↦ |erratumCoeff ⟨1 + m.1, by omega⟩|) (Finset.mem_univ (1 : Fin 2)))
      simp [erratumCoeff]
    have hc_inf :
        (Finset.univ.inf' htop_ne fun i : Fin 1 ↦ |erratumCoeff (Fin.castLE hk i)|) = 1 := by
      simp [erratumCoeff]
    have hsig : erratumSigma ⟨1, by decide⟩ / erratumSigma ⟨0, by decide⟩ = 2 / 3 := by
      simp [erratumSigma]; norm_num
    rw [hD2, hD1, hc_sup, hc_inf, hsig]
    linarith

/-! ### 3. Lagrange Interpolation Representation and Vandermonde Ratio Bound -/

/-- The `i`-th Lagrange fundamental polynomial `L_i^{(k)}(λ)` associated with the `k` squared
singular-value nodes `σ_0², …, σ_{k-1}²`. -/
noncomputable def lagrangeSqPoly {r k : ℕ} (hk : k ≤ r) (σ : Fin r → ℝ) (i : Fin k) :
    Polynomial ℝ :=
  ∏ j ∈ Finset.univ.erase i,
    Polynomial.C ((σ (Fin.castLE hk i) ^ 2 - σ (Fin.castLE hk j) ^ 2)⁻¹) *
      (Polynomial.X - Polynomial.C (σ (Fin.castLE hk j) ^ 2))

/-- Definitional expansion of `lagrangeSqPoly`. -/
theorem lagrangeSqPoly_def {r k : ℕ} (hk : k ≤ r) (σ : Fin r → ℝ) (i : Fin k) :
    lagrangeSqPoly hk σ i =
      ∏ j ∈ Finset.univ.erase i,
        Polynomial.C ((σ (Fin.castLE hk i) ^ 2 - σ (Fin.castLE hk j) ^ 2)⁻¹) *
          (Polynomial.X - Polynomial.C (σ (Fin.castLE hk j) ^ 2)) := rfl

@[simp, grind =]
theorem lagrangeSqPoly_eval {r k : ℕ} (hk : k ≤ r) (σ : Fin r → ℝ) (i : Fin k) (lam : ℝ) :
    (lagrangeSqPoly hk σ i).eval lam =
      ∏ j ∈ Finset.univ.erase i,
        (lam - σ (Fin.castLE hk j) ^ 2) /
          (σ (Fin.castLE hk i) ^ 2 - σ (Fin.castLE hk j) ^ 2) := by
  rw [lagrangeSqPoly_def, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
    div_eq_mul_inv, mul_comm]

/-- For `k = 1`, the unique Lagrange polynomial `L_0^{(1)}(λ)` evaluates identically to `1`. -/
theorem lagrangeSqPoly_eval_one {r k : ℕ} (hk : k ≤ r) (hk1 : k = 1) (σ : Fin r → ℝ)
    (i : Fin k) (lam : ℝ) :
    (lagrangeSqPoly hk σ i).eval lam = 1 := by
  subst hk1
  have hempty : (Finset.univ : Finset (Fin 1)).erase i = ∅ := by
    ext j; simp [Subsingleton.elim j i]
  rw [lagrangeSqPoly_eval, hempty, Finset.prod_empty]

/-- Kronecker-delta interpolation property of `lagrangeSqPoly` at `σ_j²`. -/
theorem lagrangeSqPoly_eval_node {r k : ℕ} (hk : k ≤ r) {σ : Fin r → ℝ}
    (hσ_pos : ∀ l : Fin k, 0 < σ (Fin.castLE hk l))
    (hσ_inj : Function.Injective (fun l : Fin k ↦ σ (Fin.castLE hk l)))
    (i j : Fin k) :
    (lagrangeSqPoly hk σ i).eval (σ (Fin.castLE hk j) ^ 2) = if j = i then 1 else 0 := by
  have hsq_inj := injective_sq_castLE hk hσ_pos hσ_inj
  rw [lagrangeSqPoly_eval]
  split_ifs with hji
  · subst hji
    exact Finset.prod_eq_one fun l hl ↦
      div_self (sub_ne_zero.mpr (hsq_inj.ne (Finset.mem_erase.mp hl).1.symm))
  · exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩) (by simp)

/-- Every Lagrange basis polynomial `lagrangeSqPoly hk σ i` has `natDegree < k`. -/
theorem natDegree_lagrangeSqPoly_lt {r k : ℕ} (hk : k ≤ r) (σ : Fin r → ℝ) (i : Fin k) :
    (lagrangeSqPoly hk σ i).natDegree < k := by
  have hk_pos : 0 < k := i.2.bot_lt
  rw [lagrangeSqPoly_def]
  refine (Polynomial.natDegree_prod_le _ _).trans_lt ?_
  calc
    (∑ j ∈ Finset.univ.erase i,
        (Polynomial.C ((σ (Fin.castLE hk i) ^ 2 - σ (Fin.castLE hk j) ^ 2)⁻¹) *
          (Polynomial.X - Polynomial.C (σ (Fin.castLE hk j) ^ 2))).natDegree)
      ≤ ∑ _j ∈ Finset.univ.erase i, 1 := by
          refine Finset.sum_le_sum fun j _ ↦ Polynomial.natDegree_mul_le.trans ?_
          rw [Polynomial.natDegree_C, zero_add]
          exact Polynomial.natDegree_X_sub_C_le (σ (Fin.castLE hk j) ^ 2)
    _ = k - 1 := by
          rw [Finset.sum_const, smul_eq_mul, mul_one,
            Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
    _ < k := Nat.sub_lt hk_pos Nat.one_pos

private theorem eval_eq_sum_fin_of_natDegree_lt {k : ℕ} {p : Polynomial ℝ}
    (hdeg : p.natDegree < k) (x : ℝ) :
    p.eval x = ∑ l : Fin k, x ^ (l : ℕ) * p.coeff (l : ℕ) := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  have hsub : p.support ⊆ Finset.range k := fun e he ↦
    Finset.mem_range.mpr ((Polynomial.le_natDegree_of_mem_supp e he).trans_lt hdeg)
  rw [Finset.sum_subset hsub (fun e _ he ↦ by rw [Polynomial.notMem_support_iff.mp he, zero_mul]),
    ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _

/-- The `(l, i)`-entry of `(sqVandermondeTop hk σ)⁻¹` is the `l`-th polynomial coefficient of
`lagrangeSqPoly hk σ i`. -/
theorem inv_sqVandermondeTop_apply {r k : ℕ} (hk : k ≤ r) {σ : Fin r → ℝ}
    (hσ_pos : ∀ l : Fin k, 0 < σ (Fin.castLE hk l))
    (hσ_inj : Function.Injective (fun l : Fin k ↦ σ (Fin.castLE hk l)))
    (l i : Fin k) :
    ((sqVandermondeTop hk σ)⁻¹) l i = (lagrangeSqPoly hk σ i).coeff (l : ℕ) := by
  let Lmat : Matrix (Fin k) (Fin k) ℝ :=
    Matrix.of fun l' i' ↦ (lagrangeSqPoly hk σ i').coeff (l' : ℕ)
  have hmul : sqVandermondeTop hk σ * Lmat = 1 := by
    ext j i'
    rw [Matrix.mul_apply]
    simp only [sqVandermondeTop_apply, Lmat, Matrix.of_apply]
    rw [← eval_eq_sum_fin_of_natDegree_lt (natDegree_lagrangeSqPoly_lt hk σ i'),
      lagrangeSqPoly_eval_node hk hσ_pos hσ_inj i' j, Matrix.one_apply]
  have hdet : IsUnit (sqVandermondeTop hk σ).det :=
    isUnit_iff_ne_zero.mpr (det_sqVandermondeTop_ne_zero hk hσ_pos hσ_inj)
  have hinv : (sqVandermondeTop hk σ)⁻¹ = Lmat := by
    calc
      (sqVandermondeTop hk σ)⁻¹
        = (sqVandermondeTop hk σ)⁻¹ * (sqVandermondeTop hk σ * Lmat) := by rw [hmul, Matrix.mul_one]
      _ = ((sqVandermondeTop hk σ)⁻¹ * sqVandermondeTop hk σ) * Lmat := by rw [Matrix.mul_assoc]
      _ = Lmat := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
  rw [hinv]; rfl

/-- **Lagrange representation of `H_{k2} H_{k1}⁻¹`**: the `(m, i)`-entry of
`sqVandermondeBot hk σ * (sqVandermondeTop hk σ)⁻¹` equals `L_i^{(k)}(σ_{k + m}²)`. -/
theorem sqVandermondeBot_mul_inv_sqVandermondeTop_apply {r k : ℕ} (hk : k ≤ r) {σ : Fin r → ℝ}
    (hσ_pos : ∀ l : Fin k, 0 < σ (Fin.castLE hk l))
    (hσ_inj : Function.Injective (fun l : Fin k ↦ σ (Fin.castLE hk l)))
    (m : Fin (r - k)) (i : Fin k) :
    (sqVandermondeBot hk σ * (sqVandermondeTop hk σ)⁻¹) m i =
      (lagrangeSqPoly hk σ i).eval (σ ⟨k + m.1, by omega⟩ ^ 2) := by
  rw [Matrix.mul_apply]
  simp_rw [sqVandermondeBot_apply, inv_sqVandermondeTop_apply hk hσ_pos hσ_inj]
  exact (eval_eq_sum_fin_of_natDegree_lt (natDegree_lagrangeSqPoly_lt hk σ i) _).symm

/-- Monotonicity of `|L_i^{(k)}(λ)|` below `σ_{k-1}²`: for `lam₁ ≤ lam₂ ≤ σ_{k-1}²`,
`|L_i^{(k)}(lam₂)| ≤ |L_i^{(k)}(lam₁)|`. -/
theorem abs_lagrangeSqPoly_eval_le {r k : ℕ} (hk : k ≤ r) {σ : Fin r → ℝ}
    (hσ_anti : Antitone σ) (hσ_pos : ∀ l : Fin r, 0 < σ l) (i : Fin k)
    {lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂)
    (hlam₂ : lam₂ ≤ σ ⟨k - 1, by have := i.isLt; omega⟩ ^ 2) :
    |(lagrangeSqPoly hk σ i).eval lam₂| ≤ |(lagrangeSqPoly hk σ i).eval lam₁| := by
  have hk_lt : k - 1 < r := by have := i.isLt; omega
  rw [lagrangeSqPoly_eval, lagrangeSqPoly_eval, Finset.abs_prod, Finset.abs_prod]
  refine Finset.prod_le_prod₀ (fun j _ ↦ abs_nonneg _) fun j _ ↦ ?_
  rw [abs_div, abs_div]
  have hj_le : σ ⟨k - 1, hk_lt⟩ ≤ σ (Fin.castLE hk j) :=
    hσ_anti (by change j.1 ≤ k - 1; omega)
  have hj_sq : σ ⟨k - 1, hk_lt⟩ ^ 2 ≤ σ (Fin.castLE hk j) ^ 2 :=
    pow_le_pow_left₀ (hσ_pos _).le hj_le 2
  rw [abs_of_nonpos (by linarith : lam₂ - σ (Fin.castLE hk j) ^ 2 ≤ 0),
    abs_of_nonpos (by linarith : lam₁ - σ (Fin.castLE hk j) ^ 2 ≤ 0)]
  exact div_le_div_of_nonneg_right (by linarith) (abs_nonneg _)

/-- `λ ↦ |L_i^{(k)}(λ)|` is antitone on `[0, σ_{k-1}²]`. -/
theorem antitoneOn_abs_lagrangeSqPoly_eval {r k : ℕ} (hk : k ≤ r) {σ : Fin r → ℝ}
    (hσ_anti : Antitone σ) (hσ_pos : ∀ l : Fin r, 0 < σ l) (i : Fin k) :
    AntitoneOn (fun lam ↦ |(lagrangeSqPoly hk σ i).eval lam|)
      (Set.Icc 0 (σ ⟨k - 1, by have := i.isLt; omega⟩ ^ 2)) :=
  fun _ _ _ hlam₂ hle ↦ abs_lagrangeSqPoly_eval_le hk hσ_anti hσ_pos i hle hlam₂.2

/-- Every trailing node evaluation `|L_i^{(k)}(σ_{k+m}²)|` is bounded above by `|L_i^{(k)}(0)|`. -/
theorem abs_lagrangeSqPoly_eval_bot_le_eval_zero {r k : ℕ} (hk : k ≤ r) {σ : Fin r → ℝ}
    (hσ_anti : Antitone σ) (hσ_pos : ∀ l : Fin r, 0 < σ l)
    (m : Fin (r - k)) (i : Fin k) :
    |(lagrangeSqPoly hk σ i).eval (σ ⟨k + m.1, by omega⟩ ^ 2)| ≤
      |(lagrangeSqPoly hk σ i).eval 0| := by
  have hk_lt : k - 1 < r := by have := i.isLt; omega
  have hm_le : σ ⟨k + m.1, by omega⟩ ≤ σ ⟨k - 1, hk_lt⟩ :=
    hσ_anti (by change k - 1 ≤ k + m.1; omega)
  exact abs_lagrangeSqPoly_eval_le hk hσ_anti hσ_pos i (sq_nonneg _)
    (pow_le_pow_left₀ (hσ_pos _).le hm_le 2)

/-- Spectral norm bound of an `m × k` real matrix in terms of its maximum Euclidean column norm:
`‖M‖₂ ≤ √k max_i ‖M_{:, i}‖₂`. -/
theorem l2_opNorm_le_sqrt_mul_max_col_norm {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ)
    (htop_ne : (Finset.univ : Finset (Fin k)).Nonempty) :
    ‖M‖ ≤ Real.sqrt (k : ℝ) *
      Finset.univ.sup' htop_ne fun i : Fin k ↦ ‖WithLp.toLp 2 (fun row ↦ M row i)‖ := by
  set cMax := Finset.univ.sup' htop_ne fun i : Fin k ↦ ‖WithLp.toLp 2 (fun row ↦ M row i)‖
  have ⟨i₀, hi₀⟩ := htop_ne
  have hcMax_nonneg : 0 ≤ cMax :=
    (norm_nonneg _).trans
      (Finset.le_sup' (fun i : Fin k ↦ ‖WithLp.toLp 2 (fun row ↦ M row i)‖) hi₀)
  calc
    ‖M‖ = ‖M.toEuclideanLin.toContinuousLinearMap‖ := Matrix.l2_opNorm_def M
    _ ≤ Real.sqrt (∑ row : Fin m, ∑ i : Fin k, M row i ^ 2) :=
        Matrix.l2_opNorm_le_sqrt_sum_sq_entries M
    _ = Real.sqrt (∑ i : Fin k, ∑ row : Fin m, M row i ^ 2) := by rw [Finset.sum_comm]
    _ ≤ Real.sqrt ((k : ℝ) * cMax ^ 2) := by
        refine Real.sqrt_le_sqrt ?_
        calc
          ∑ i : Fin k, ∑ row : Fin m, M row i ^ 2
            = ∑ i : Fin k, ‖WithLp.toLp 2 (fun row ↦ M row i)‖ ^ 2 := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs]
          _ ≤ ∑ _i : Fin k, cMax ^ 2 := Finset.sum_le_sum fun i _ ↦
                pow_le_pow_left₀ (norm_nonneg _)
                  (Finset.le_sup' (fun j : Fin k ↦ ‖WithLp.toLp 2 (fun row ↦ M row j)‖)
                    (Finset.mem_univ i)) 2
          _ = (k : ℝ) * cMax ^ 2 := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    _ = Real.sqrt (k : ℝ) * cMax := by
        rw [Real.sqrt_mul (Nat.cast_nonneg k), Real.sqrt_sq hcMax_nonneg]

/-- Euclidean 2-norm bound on the `i`-th column of `H_{k2} H_{k1}⁻¹`:
`‖[H_{k2} H_{k1}⁻¹]_i‖₂ ≤ √(r - k) |L_i^{(k)}(0)|`. -/
theorem col_norm_sqVandermondeBot_mul_inv_le {r k : ℕ} (hk : k ≤ r) {σ : Fin r → ℝ}
    (hσ_anti : Antitone σ) (hσ_pos : ∀ l : Fin r, 0 < σ l)
    (hσ_inj : Function.Injective (fun l : Fin k ↦ σ (Fin.castLE hk l))) (i : Fin k) :
    ‖WithLp.toLp 2
        (fun m : Fin (r - k) ↦ (sqVandermondeBot hk σ * (sqVandermondeTop hk σ)⁻¹) m i)‖ ≤
      Real.sqrt (r - k : ℝ) * |(lagrangeSqPoly hk σ i).eval 0| := by
  have hsq :
      ‖WithLp.toLp 2
          (fun m : Fin (r - k) ↦ (sqVandermondeBot hk σ * (sqVandermondeTop hk σ)⁻¹) m i)‖ ^ 2 ≤
        (r - k : ℝ) * |(lagrangeSqPoly hk σ i).eval 0| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      ∑ m : Fin (r - k), ‖(sqVandermondeBot hk σ * (sqVandermondeTop hk σ)⁻¹) m i‖ ^ 2
        = ∑ m : Fin (r - k), |(lagrangeSqPoly hk σ i).eval (σ ⟨k + m.1, by omega⟩ ^ 2)| ^ 2 := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [sqVandermondeBot_mul_inv_sqVandermondeTop_apply hk
              (fun l ↦ hσ_pos (Fin.castLE hk l)) hσ_inj, Real.norm_eq_abs]
      _ ≤ ∑ _m : Fin (r - k), |(lagrangeSqPoly hk σ i).eval 0| ^ 2 := Finset.sum_le_sum fun m _ ↦
            pow_le_pow_left₀ (abs_nonneg _)
              (abs_lagrangeSqPoly_eval_bot_le_eval_zero hk hσ_anti hσ_pos m i) 2
      _ = (r - k : ℝ) * |(lagrangeSqPoly hk σ i).eval 0| ^ 2 := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_sub hk]
  exact (Real.le_sqrt_of_sq_le hsq).trans_eq
    (by rw [Real.sqrt_mul (sub_nonneg.mpr (Nat.cast_le.mpr hk)), Real.sqrt_sq (abs_nonneg _)])

/-- **Vandermonde block ratio spectral bound**:
`‖H_{k2} H_{k1}⁻¹‖₂ ≤ √(k(r - k)) max_{i < k} |L_i^{(k)}(0)|`. -/
theorem l2_opNorm_sqVandermondeBot_mul_inv_le {r k : ℕ} (hk : k ≤ r) {σ : Fin r → ℝ}
    (htop_ne : (Finset.univ : Finset (Fin k)).Nonempty)
    (hσ_anti : Antitone σ) (hσ_pos : ∀ l : Fin r, 0 < σ l)
    (hσ_inj : Function.Injective (fun l : Fin k ↦ σ (Fin.castLE hk l))) :
    ‖sqVandermondeBot hk σ * (sqVandermondeTop hk σ)⁻¹‖ ≤
      Real.sqrt ((k : ℝ) * (r - k : ℝ)) *
        Finset.univ.sup' htop_ne fun i : Fin k ↦ |(lagrangeSqPoly hk σ i).eval 0| := by
  refine (l2_opNorm_le_sqrt_mul_max_col_norm _ htop_ne).trans ?_
  calc
    Real.sqrt (k : ℝ) * Finset.univ.sup' htop_ne (fun i : Fin k ↦
        ‖WithLp.toLp 2
          (fun m : Fin (r - k) ↦ (sqVandermondeBot hk σ * (sqVandermondeTop hk σ)⁻¹) m i)‖)
      ≤ Real.sqrt (k : ℝ) * (Real.sqrt (r - k : ℝ) *
          Finset.univ.sup' htop_ne fun i : Fin k ↦ |(lagrangeSqPoly hk σ i).eval 0|) := by
        refine mul_le_mul_of_nonneg_left (Finset.sup'_le htop_ne _ fun i _ ↦ ?_)
          (Real.sqrt_nonneg _)
        exact (col_norm_sqVandermondeBot_mul_inv_le hk hσ_anti hσ_pos hσ_inj i).trans
          (mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun j : Fin k ↦ |(lagrangeSqPoly hk σ j).eval 0|) (Finset.mem_univ i))
            (Real.sqrt_nonneg _))
    _ = Real.sqrt ((k : ℝ) * (r - k : ℝ)) *
          Finset.univ.sup' htop_ne fun i : Fin k ↦ |(lagrangeSqPoly hk σ i).eval 0| := by
        rw [← mul_assoc, ← Real.sqrt_mul (Nat.cast_nonneg k)]

/-! ### 4. Exponential Singular-Value Decay and Discrete Picard Condition Bounds -/

/-- Severely ill-posed exponential singular-value model `σ_i = γ_0 e^{-α(i + 1)}` for
`i ∈ Fin r` (corresponding to `1 ≤ i ≤ r` in 1-indexed notation). -/
noncomputable def expDecaySingularVal (γ₀ α : ℝ) (r : ℕ) : Fin r → ℝ :=
  fun i ↦ γ₀ * Real.exp (-α * ((i : ℕ) + 1))

/-- Definitional expansion of `expDecaySingularVal`. -/
theorem expDecaySingularVal_def (γ₀ α : ℝ) (r : ℕ) :
    expDecaySingularVal γ₀ α r = fun (i : Fin r) ↦ γ₀ * Real.exp (-α * ((i : ℕ) + 1)) := rfl

@[simp, grind =]
theorem expDecaySingularVal_apply (γ₀ α : ℝ) (r : ℕ) (i : Fin r) :
    expDecaySingularVal γ₀ α r i = γ₀ * Real.exp (-α * ((i : ℕ) + 1)) := rfl

/-- Discrete Picard condition (DPC) noiseless Fourier-coefficient model `c_i = γ_i^{1 + β}`. -/
noncomputable def dpcCoeff (β : ℝ) {r : ℕ} (γ : Fin r → ℝ) : Fin r → ℝ :=
  fun i ↦ (γ i) ^ (1 + β)

/-- Definitional expansion of `dpcCoeff`. -/
theorem dpcCoeff_def (β : ℝ) {r : ℕ} (γ : Fin r → ℝ) :
    dpcCoeff β γ = fun i ↦ (γ i) ^ (1 + β) := rfl

@[simp, grind =]
theorem dpcCoeff_apply (β : ℝ) {r : ℕ} (γ : Fin r → ℝ) (i : Fin r) :
    dpcCoeff β γ i = (γ i) ^ (1 + β) := rfl

/-- Positivity of `expDecaySingularVal` for `γ₀ > 0`. -/
theorem expDecaySingularVal_pos {γ₀ : ℝ} (hγ₀ : 0 < γ₀) (α : ℝ) (r : ℕ) (i : Fin r) :
    0 < expDecaySingularVal γ₀ α r i :=
  mul_pos hγ₀ (Real.exp_pos _)

/-- `expDecaySingularVal γ₀ α r` is strictly decreasing when `γ₀ > 0` and `α > 0`. -/
theorem strictAnti_expDecaySingularVal {γ₀ α : ℝ} (hγ₀ : 0 < γ₀) (hα : 0 < α) (r : ℕ) :
    StrictAnti (expDecaySingularVal γ₀ α r) := fun i j hij ↦ by
  simp only [expDecaySingularVal_apply]
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) hγ₀
  have hlt : ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) := Nat.cast_lt.mpr hij
  nlinarith

/-- `expDecaySingularVal γ₀ α r` is antitone when `γ₀ > 0` and `α > 0`. -/
theorem antitone_expDecaySingularVal {γ₀ α : ℝ} (hγ₀ : 0 < γ₀) (hα : 0 < α) (r : ℕ) :
    Antitone (expDecaySingularVal γ₀ α r) :=
  (strictAnti_expDecaySingularVal hγ₀ hα r).antitone

/-- Positivity of `dpcCoeff β γ` when `γ` has positive entries. -/
theorem dpcCoeff_pos (β : ℝ) {r : ℕ} {γ : Fin r → ℝ} (hγ : ∀ i, 0 < γ i) (i : Fin r) :
    0 < dpcCoeff β γ i :=
  Real.rpow_pos_of_pos (hγ i) (1 + β)

/-- `dpcCoeff β γ` is antitone when `γ` is positive and antitone and `0 < β`. -/
theorem antitone_dpcCoeff {β : ℝ} (hβ : 0 < β) {r : ℕ} {γ : Fin r → ℝ}
    (hγ_anti : Antitone γ) (hγ_pos : ∀ i, 0 < γ i) :
    Antitone (dpcCoeff β γ) := fun _ j hij ↦
  Real.rpow_le_rpow (hγ_pos j).le (hγ_anti hij) (by linarith)

/-- Exact noiseless DPC mode ratio for exponentially decaying singular values:
`(σ_k / σ_{k-1}) * (max_{m} |c_{k+m}| / min_{i < k} |c_i|) = e^{-α(2 + β)}`. -/
theorem expDecay_dpc_mode_ratio_eq {r k : ℕ} (hk : k ≤ r) (hk1 : 1 ≤ k) (hkr : k < r)
    {γ₀ α β : ℝ} (hγ₀ : 0 < γ₀) (hα : 0 < α) (hβ : 0 < β) {c : Fin r → ℝ}
    (hc : ∀ i : Fin r, |c i| = dpcCoeff β (expDecaySingularVal γ₀ α r) i)
    (htop_ne : (Finset.univ : Finset (Fin k)).Nonempty)
    (hbot_ne : (Finset.univ : Finset (Fin (r - k))).Nonempty) :
    let σ := expDecaySingularVal γ₀ α r
    (σ ⟨k, hkr⟩ / σ ⟨k - 1, by omega⟩) *
      ((Finset.univ.sup' hbot_ne fun m : Fin (r - k) ↦ |c ⟨k + m.1, by omega⟩|) /
        (Finset.univ.inf' htop_ne fun i : Fin k ↦ |c (Fin.castLE hk i)|)) =
      Real.exp (-α * (2 + β)) := by
  intro σ
  have hσ_pos : ∀ i, 0 < σ i := expDecaySingularVal_pos hγ₀ α r
  have hc_anti : Antitone (dpcCoeff β σ) :=
    antitone_dpcCoeff hβ (antitone_expDecaySingularVal hγ₀ hα r) hσ_pos
  have hsup :
      (Finset.univ.sup' hbot_ne fun m : Fin (r - k) ↦ |c ⟨k + m.1, by omega⟩|) =
        dpcCoeff β σ ⟨k, hkr⟩ := by
    refine le_antisymm (Finset.sup'_le hbot_ne _ fun m _ ↦ ?_) ?_
    · rw [hc]; exact hc_anti (by change k ≤ k + m.1; omega)
    · simpa only [Nat.add_zero, hc] using
        Finset.le_sup' (fun m : Fin (r - k) ↦ |c ⟨k + m.1, by omega⟩|)
          (Finset.mem_univ (⟨0, by omega⟩ : Fin (r - k)))
  have hinf :
      (Finset.univ.inf' htop_ne fun i : Fin k ↦ |c (Fin.castLE hk i)|) =
        dpcCoeff β σ ⟨k - 1, by omega⟩ := by
    refine le_antisymm ?_ (Finset.le_inf' htop_ne _ fun i _ ↦ ?_)
    · have h0 :
          (Finset.univ.inf' htop_ne fun i : Fin k ↦ |c (Fin.castLE hk i)|) ≤
            |c (Fin.castLE hk ⟨k - 1, by omega⟩)| :=
        Finset.inf'_le (fun i : Fin k ↦ |c (Fin.castLE hk i)|)
          (Finset.mem_univ (⟨k - 1, by omega⟩ : Fin k))
      rwa [Fin.castLE_mk, hc] at h0
    · rw [hc]; exact hc_anti (by change i.1 ≤ k - 1; omega)
  have hratio : σ ⟨k, hkr⟩ / σ ⟨k - 1, by omega⟩ = Real.exp (-α) := by
    simp only [σ, expDecaySingularVal_apply]
    rw [mul_div_mul_left _ _ hγ₀.ne', ← Real.exp_sub]
    congr 1
    have hk_cast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel hk1
    rw [hk_cast]; ring
  rw [hsup, hinf, dpcCoeff_apply, dpcCoeff_apply,
    ← Real.div_rpow (hσ_pos _).le (hσ_pos _).le, hratio, ← Real.exp_mul, ← Real.exp_add]
  congr 1; ring

private theorem Icc_one_succ_eq_insert (m : ℕ) :
    Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) ∧ m + 1 ∉ Finset.Icc 1 m := by
  refine ⟨?_, by simp only [Finset.mem_Icc]; omega⟩
  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

private theorem two_mul_sum_Icc_eq (N : ℕ) :
    2 * (∑ j ∈ Finset.Icc 1 N, (j : ℝ)) = (N : ℝ) * ((N + 1 : ℕ) : ℝ) := by
  induction N with
  | zero => simp
  | succ m ih =>
    obtain ⟨hins, hnot⟩ := Icc_one_succ_eq_insert m
    rw [hins, Finset.sum_insert hnot, mul_add, ih]
    push_cast; ring

private theorem sum_neg_two_mul_Icc {α : ℝ} (N : ℕ) :
    (∑ j ∈ Finset.Icc 1 N, -2 * (j : ℝ) * α) = -α * (N : ℝ) * ((N + 1 : ℕ) : ℝ) := by
  calc
    (∑ j ∈ Finset.Icc 1 N, -2 * (j : ℝ) * α)
      = (-α) * (2 * ∑ j ∈ Finset.Icc 1 N, (j : ℝ)) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = -α * (N : ℝ) * ((N + 1 : ℕ) : ℝ) := by rw [two_mul_sum_Icc_eq]; ring

private theorem one_div_one_sub_exp_two_mul_nonneg {α : ℝ} (hα : 0 < α) {N j : ℕ}
    (hj : j ∈ Finset.Icc 1 N) :
    0 ≤ 1 / (1 - Real.exp (-2 * (j : ℝ) * α)) := by
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hj_pos : 0 < 2 * (j : ℝ) * α := by positivity
  have hexp_lt : Real.exp (-2 * (j : ℝ) * α) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  exact div_nonneg zero_le_one (sub_pos.mpr hexp_lt).le

/-- Exact factored product formula for `|L_{i₀}^{(k)}(0)|` under exponential singular-value decay
`σ_i = γ_0 e^{-α(i + 1)}`. -/
theorem abs_lagrangeSqPoly_expDecay_eval_zero_eq {r k : ℕ} (hk : k ≤ r)
    {γ₀ α : ℝ} (hγ₀ : 0 < γ₀) (hα : 0 < α) (i₀ : Fin k) :
    |(lagrangeSqPoly hk (expDecaySingularVal γ₀ α r) i₀).eval 0| =
      (∏ j ∈ Finset.Icc 1 i₀.1, (1 / (1 - Real.exp (-2 * (j : ℝ) * α)))) *
        (∏ j ∈ Finset.Icc 1 (k - 1 - i₀.1), (1 / (1 - Real.exp (-2 * (j : ℝ) * α)))) *
        Real.exp (-α * ((k - 1 - i₀.1 : ℕ) : ℝ) * ((k - i₀.1 : ℕ) : ℝ)) := by
  set σ := expDecaySingularVal γ₀ α r
  have hsq : ∀ m : Fin k,
      σ (Fin.castLE hk m) ^ 2 = γ₀ ^ 2 * Real.exp (-2 * α * ((m : ℕ) + 1)) := fun m ↦ by
    simp only [σ, expDecaySingularVal_apply, Fin.val_castLE, mul_pow]
    rw [sq (Real.exp _), ← Real.exp_add]
    congr 2; ring
  let S_lt : Finset (Fin k) := Finset.univ.filter fun m ↦ m.1 < i₀.1
  let S_gt : Finset (Fin k) := Finset.univ.filter fun m ↦ i₀.1 < m.1
  have herase : (Finset.univ : Finset (Fin k)).erase i₀ = S_lt ∪ S_gt := by
    ext m
    simp only [S_lt, S_gt, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_filter, true_and, ne_iff_lt_or_gt, Fin.lt_def]
  have hdisj : Disjoint S_lt S_gt :=
    Finset.disjoint_left.mpr fun m hm1 hm2 ↦ by
      simp only [S_lt, S_gt, Finset.mem_filter] at hm1 hm2; omega
  rw [lagrangeSqPoly_eval, Finset.abs_prod, herase, Finset.prod_union hdisj]
  have hleft :
      (∏ m ∈ S_lt, |(0 - σ (Fin.castLE hk m) ^ 2) /
          (σ (Fin.castLE hk i₀) ^ 2 - σ (Fin.castLE hk m) ^ 2)|) =
        ∏ j ∈ Finset.Icc 1 i₀.1, (1 / (1 - Real.exp (-2 * (j : ℝ) * α))) := by
    refine Finset.prod_bij (fun (m : Fin k) _ ↦ i₀.1 - m.1)
      (fun m hm ↦ by have := (Finset.mem_filter.mp hm).2; simp only [Finset.mem_Icc]; omega)
      (fun m₁ hm₁ m₂ hm₂ heq ↦ by
        have := (Finset.mem_filter.mp hm₁).2; have := (Finset.mem_filter.mp hm₂).2
        exact Fin.ext (by omega))
      (fun j hj ↦ by
        rw [Finset.mem_Icc] at hj
        exact ⟨⟨i₀.1 - j, by omega⟩,
          by simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and]; omega,
          by dsimp; omega⟩) ?_
    intro m hm
    have hlt : m.1 < i₀.1 := (Finset.mem_filter.mp hm).2
    rw [abs_div, zero_sub, abs_neg, abs_of_nonneg (sq_nonneg _), hsq m, hsq i₀]
    have hexp_lt : Real.exp (-2 * α * ((i₀ : ℕ) + 1)) < Real.exp (-2 * α * ((m : ℕ) + 1)) := by
      have hm_lt : ((m : ℕ) : ℝ) < ((i₀ : ℕ) : ℝ) := Nat.cast_lt.mpr hlt
      exact Real.exp_lt_exp.mpr (by nlinarith)
    rw [abs_of_neg (by nlinarith [sq_pos_of_pos hγ₀]), neg_sub]
    have hexp_split :
        Real.exp (-2 * α * ((i₀ : ℕ) + 1)) =
          Real.exp (-2 * α * ((m : ℕ) + 1)) * Real.exp (-2 * ((i₀.1 - m.1 : ℕ) : ℝ) * α) := by
      rw [← Real.exp_add, Nat.cast_sub hlt.le]; congr 1; ring
    rw [hexp_split]
    set F := γ₀ ^ 2 * Real.exp (-2 * α * ((m : ℕ) + 1))
    have hF_ne : F ≠ 0 := mul_ne_zero (pow_ne_zero 2 hγ₀.ne') (Real.exp_ne_zero _)
    have hden :
        F - γ₀ ^ 2 * (Real.exp (-2 * α * ((m : ℕ) + 1)) *
            Real.exp (-2 * ((i₀.1 - m.1 : ℕ) : ℝ) * α)) =
          F * (1 - Real.exp (-2 * ((i₀.1 - m.1 : ℕ) : ℝ) * α)) := by dsimp only [F]; ring
    rw [hden, div_mul_eq_div_div, div_self hF_ne]
  have hright :
      (∏ m ∈ S_gt, |(0 - σ (Fin.castLE hk m) ^ 2) /
          (σ (Fin.castLE hk i₀) ^ 2 - σ (Fin.castLE hk m) ^ 2)|) =
        (∏ j ∈ Finset.Icc 1 (k - 1 - i₀.1), (1 / (1 - Real.exp (-2 * (j : ℝ) * α)))) *
          Real.exp (-α * ((k - 1 - i₀.1 : ℕ) : ℝ) * ((k - i₀.1 : ℕ) : ℝ)) := by
    have hbij :
        (∏ m ∈ S_gt, |(0 - σ (Fin.castLE hk m) ^ 2) /
            (σ (Fin.castLE hk i₀) ^ 2 - σ (Fin.castLE hk m) ^ 2)|) =
          ∏ j ∈ Finset.Icc 1 (k - 1 - i₀.1),
            ((1 / (1 - Real.exp (-2 * (j : ℝ) * α))) * Real.exp (-2 * (j : ℝ) * α)) := by
      refine Finset.prod_bij (fun (m : Fin k) _ ↦ m.1 - i₀.1)
        (fun m hm ↦ by have := (Finset.mem_filter.mp hm).2; simp only [Finset.mem_Icc]; omega)
        (fun m₁ hm₁ m₂ hm₂ heq ↦ by
          have := (Finset.mem_filter.mp hm₁).2; have := (Finset.mem_filter.mp hm₂).2
          exact Fin.ext (by omega))
        (fun j hj ↦ by
          rw [Finset.mem_Icc] at hj
          exact ⟨⟨i₀.1 + j, by omega⟩,
            by simp only [S_gt, Finset.mem_filter, Finset.mem_univ, true_and]; omega,
            by dsimp; omega⟩) ?_
      intro m hm
      have hgt : i₀.1 < m.1 := (Finset.mem_filter.mp hm).2
      rw [abs_div, zero_sub, abs_neg, abs_of_nonneg (sq_nonneg _), hsq m, hsq i₀]
      have hexp_lt : Real.exp (-2 * α * ((m : ℕ) + 1)) < Real.exp (-2 * α * ((i₀ : ℕ) + 1)) := by
        have hm_gt : ((i₀ : ℕ) : ℝ) < ((m : ℕ) : ℝ) := Nat.cast_lt.mpr hgt
        exact Real.exp_lt_exp.mpr (by nlinarith)
      rw [abs_of_pos (by nlinarith [sq_pos_of_pos hγ₀])]
      have hexp_split :
          Real.exp (-2 * α * ((m : ℕ) + 1)) =
            Real.exp (-2 * α * ((i₀ : ℕ) + 1)) * Real.exp (-2 * ((m.1 - i₀.1 : ℕ) : ℝ) * α) := by
        rw [← Real.exp_add, Nat.cast_sub hgt.le]; congr 1; ring
      rw [hexp_split]
      set F := γ₀ ^ 2 * Real.exp (-2 * α * ((i₀ : ℕ) + 1))
      set E := Real.exp (-2 * ((m.1 - i₀.1 : ℕ) : ℝ) * α)
      have hF_ne : F ≠ 0 := mul_ne_zero (pow_ne_zero 2 hγ₀.ne') (Real.exp_ne_zero _)
      calc
        γ₀ ^ 2 * (Real.exp (-2 * α * ((i₀ : ℕ) + 1)) * E) /
            (F - γ₀ ^ 2 * (Real.exp (-2 * α * ((i₀ : ℕ) + 1)) * E))
          = (F * E) / (F * (1 - E)) := by congr 1 <;> (dsimp only [F]; ring)
        _ = (1 / (1 - E)) * E := by rw [mul_div_mul_left _ _ hF_ne, one_div_mul_eq_div]
    rw [hbij, Finset.prod_mul_distrib, ← Real.exp_sum, sum_neg_two_mul_Icc]
    have hsucc : k - 1 - i₀.1 + 1 = k - i₀.1 := by omega
    rw [hsucc]
  rw [hleft, hright, ← mul_assoc]

/-- Elementary exponential inequality `1 / (1 - e^{-x}) ≤ 1 + 1 / x` for `x > 0`. -/
theorem one_div_one_sub_exp_neg_le {x : ℝ} (hx : 0 < x) :
    1 / (1 - Real.exp (-x)) ≤ 1 + 1 / x := by
  have hsub_pos : 0 < Real.exp x - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)
  have hlhs : 1 / (1 - Real.exp (-x)) = Real.exp x / (Real.exp x - 1) := by
    rw [Real.exp_neg]; field_simp
  have hrhs : 1 + 1 / x = (x + 1) / x := by field_simp
  rw [hlhs, hrhs, div_le_div_iff₀ hsub_pos hx]
  nlinarith [Real.add_one_le_exp x]

/-- Product upper bound on `|L_{i₀}^{(k)}(0)|` under exponential singular-value decay. -/
theorem abs_lagrangeSqPoly_expDecay_eval_zero_le_prod_mul_exp {r k : ℕ} (hk : k ≤ r)
    {γ₀ α : ℝ} (hγ₀ : 0 < γ₀) (hα : 0 < α) (i₀ : Fin k) :
    |(lagrangeSqPoly hk (expDecaySingularVal γ₀ α r) i₀).eval 0| ≤
      (∏ j ∈ Finset.Icc 1 i₀.1, (1 + 1 / (2 * (j : ℝ) * α))) *
        (∏ j ∈ Finset.Icc 1 (k - 1 - i₀.1), (1 + 1 / (2 * (j : ℝ) * α))) *
        Real.exp (-α * ((k - 1 - i₀.1 : ℕ) : ℝ) * ((k - i₀.1 : ℕ) : ℝ)) := by
  rw [abs_lagrangeSqPoly_expDecay_eval_zero_eq hk hγ₀ hα i₀]
  have hfac : ∀ N : ℕ,
      (∏ j ∈ Finset.Icc 1 N, (1 / (1 - Real.exp (-2 * (j : ℝ) * α)))) ≤
        ∏ j ∈ Finset.Icc 1 N, (1 + 1 / (2 * (j : ℝ) * α)) := fun N ↦
    Finset.prod_le_prod₀ (fun j hj ↦ one_div_one_sub_exp_two_mul_nonneg hα hj) fun j hj ↦ by
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      simpa only [neg_mul] using one_div_one_sub_exp_neg_le (by positivity : 0 < 2 * (j : ℝ) * α)
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  exact mul_le_mul (hfac i₀.1) (hfac (k - 1 - i₀.1))
    (Finset.prod_nonneg fun j hj ↦ one_div_one_sub_exp_two_mul_nonneg hα hj)
    (Finset.prod_nonneg fun j hj ↦ by have := (Finset.mem_Icc.mp hj).1; positivity)

private theorem harmonic_sum_le_one_add_log {M : ℕ} (hM : 1 ≤ M) :
    (∑ j ∈ Finset.Icc 1 M, (1 / (j : ℝ))) ≤ 1 + Real.log (M : ℝ) := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    obtain ⟨hins, hnot⟩ := Icc_one_succ_eq_insert m
    rw [hins, Finset.sum_insert hnot]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
    rw [Real.log_div hm_pos.ne' hm1_pos.ne'] at hlog
    have hsub : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -(1 / ((m + 1 : ℕ) : ℝ)) := by
      push_cast; field_simp; ring
    linarith

/-- Harmonic-integral logarithm bound: for `α > 0` and `M ≥ 1`,
`ln (∏_{j=1}^M (1 + 1 / (2 j α))) ≤ (1 + ln M) / (2 α)`. -/
theorem log_prod_one_add_inv_two_mul_le {α : ℝ} (hα : 0 < α) {M : ℕ} (hM : 1 ≤ M) :
    Real.log (∏ j ∈ Finset.Icc 1 M, (1 + 1 / (2 * (j : ℝ) * α))) ≤
      (1 + Real.log (M : ℝ)) / (2 * α) := by
  rw [Real.log_prod fun j hj ↦ by have := (Finset.mem_Icc.mp hj).1; positivity]
  calc
    ∑ j ∈ Finset.Icc 1 M, Real.log (1 + 1 / (2 * (j : ℝ) * α))
      ≤ ∑ j ∈ Finset.Icc 1 M, (1 / (2 * α)) * (1 / (j : ℝ)) := Finset.sum_le_sum fun j hj ↦ by
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
          have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / (2 * (j : ℝ) * α))
          have heq : 1 + 1 / (2 * (j : ℝ) * α) - 1 = (1 / (2 * α)) * (1 / (j : ℝ)) := by ring
          linarith
    _ = (1 / (2 * α)) * ∑ j ∈ Finset.Icc 1 M, (1 / (j : ℝ)) := (Finset.mul_sum _ _ _).symm
    _ ≤ (1 / (2 * α)) * (1 + Real.log (M : ℝ)) :=
          mul_le_mul_of_nonneg_left (harmonic_sum_le_one_add_log hM) (by positivity)
    _ = (1 + Real.log (M : ℝ)) / (2 * α) := by ring

private theorem exp_neg_le_inv_quad {x : ℝ} (hx : 0 < x) :
    Real.exp (-x) ≤ 1 / (1 + x + x ^ 2 / 2) := by
  have hpoly : 1 + x + x ^ 2 / 2 ≤ Real.exp x := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg hx.le 3)
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by positivity) hpoly

/-- Boundary inequality for `k = 2`: `1 / (1 - e^{-2α}) ≤ (e / 2)^{1 / α}` for all `α > 0`. -/
theorem one_div_one_sub_exp_neg_two_mul_le_rpow {α : ℝ} (hα : 0 < α) :
    1 / (1 - Real.exp (-2 * α)) ≤ (Real.exp 1 / 2) ^ (1 / α) := by
  have he7 : (2 : ℝ) ≤ Real.exp (7 / 10) := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (x := (7 / 10 : ℝ)) (by norm_num) 4)
    simp [Finset.sum_range_succ, Nat.factorial]; norm_num
  have he3 : Real.exp (3 / 10) ≤ Real.exp 1 / 2 := by
    have hmul : 2 * Real.exp (3 / 10) ≤ Real.exp 1 := by
      calc
        2 * Real.exp (3 / 10) ≤ Real.exp (7 / 10) * Real.exp (3 / 10) :=
          mul_le_mul_of_nonneg_right he7 (Real.exp_pos _).le
        _ = Real.exp 1 := by rw [← Real.exp_add]; norm_num
    linarith
  have hrpow : Real.exp ((3 / 10) / α) ≤ (Real.exp 1 / 2) ^ (1 / α) := by
    have hpow := Real.rpow_le_rpow (Real.exp_pos _).le he3 (by positivity : 0 ≤ 1 / α)
    rwa [← Real.exp_mul, show (3 / 10 : ℝ) * (1 / α) = (3 / 10) / α by ring] at hpow
  have hinv_le : ((Real.exp 1 / 2) ^ (1 / α))⁻¹ ≤ Real.exp (-((3 / 10) / α)) := by
    rw [Real.exp_neg]; exact inv_anti₀ (Real.exp_pos _) hrpow
  let u : ℝ := 2 * α
  let v : ℝ := (3 / 10) / α
  have hu_pos : 0 < u := by positivity
  have hv_pos : 0 < v := by positivity
  have huv : u * v = 3 / 5 := by dsimp only [u, v]; field_simp; norm_num
  have hu_exp := exp_neg_le_inv_quad hu_pos
  have hv_exp := exp_neg_le_inv_quad hv_pos
  have huv_sum : 3 / 2 ≤ u + v := by
    have hsq : (3 / 2 : ℝ) ^ 2 ≤ (u + v) ^ 2 := by nlinarith [sq_nonneg (u - v), huv]
    nlinarith
  have hsum_le_one : 1 / (1 + u + u ^ 2 / 2) + 1 / (1 + v + v ^ 2 / 2) ≤ 1 := by
    let A := u + u ^ 2 / 2
    let B := v + v ^ 2 / 2
    have hA : 0 < 1 + A := by positivity
    have hB : 0 < 1 + B := by positivity
    have hAB : 1 ≤ A * B := by
      have hexpand : A * B = u * v + (u + v) * (u * v) / 2 + (u * v) ^ 2 / 4 := by
        dsimp only [A, B]; ring
      rw [hexpand, huv]; linarith
    rw [add_assoc 1 u, add_assoc 1 v, div_add_div _ _ hA.ne' hB.ne', div_le_one (mul_pos hA hB)]
    linarith
  have hu_eq : Real.exp (-2 * α) = Real.exp (-u) := by dsimp only [u]; ring_nf
  have hsub_pos : 0 < 1 - Real.exp (-2 * α) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hrpow_pos : 0 < (Real.exp 1 / 2) ^ (1 / α) :=
    Real.rpow_pos_of_pos (div_pos (Real.exp_pos 1) zero_lt_two) _
  rw [div_le_iff₀ hsub_pos]
  have hmul := mul_le_mul_of_nonneg_left
    (show ((Real.exp 1 / 2) ^ (1 / α))⁻¹ ≤ 1 - Real.exp (-2 * α) by
      linarith [hu_eq, hu_exp, hv_exp, hinv_le, hsum_le_one]) hrpow_pos.le
  rwa [mul_inv_cancel₀ hrpow_pos.ne'] at hmul

private theorem prod_one_add_le_rpow_of_two_le {α : ℝ} (hα : 0 < α) {M : ℕ} (hM : 2 ≤ M) :
    (∏ j ∈ Finset.Icc 1 M, (1 + 1 / (2 * (j : ℝ) * α))) ≤
      (Real.exp 1 * (M : ℝ) / 2) ^ (1 / α) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbase_pos : 0 < Real.exp 1 * (M : ℝ) / 2 :=
    div_pos (mul_pos (Real.exp_pos 1) hM_pos) zero_lt_two
  have hprod_pos : 0 < ∏ j ∈ Finset.Icc 1 M, (1 + 1 / (2 * (j : ℝ) * α)) :=
    Finset.prod_pos fun j hj ↦ by have := (Finset.mem_Icc.mp hj).1; positivity
  rw [← Real.log_le_log_iff hprod_pos (Real.rpow_pos_of_pos hbase_pos _), Real.log_rpow hbase_pos]
  refine (log_prod_one_add_inv_two_mul_le hα (by omega)).trans ?_
  have hlog2_lt_one : Real.log 2 < 1 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log zero_lt_two (by linarith [Real.add_one_lt_exp one_ne_zero])
  have hlog2_le_M : Real.log 2 ≤ Real.log (M : ℝ) :=
    Real.log_le_log zero_lt_two (by exact_mod_cast hM)
  rw [Real.log_div (mul_pos (Real.exp_pos 1) hM_pos).ne' two_ne_zero,
    Real.log_mul (Real.exp_pos 1).ne' hM_pos.ne', Real.log_exp, div_le_iff₀ (by positivity)]
  have hsimp : (1 / α) * (1 + Real.log (M : ℝ) - Real.log 2) * (2 * α) =
      2 * (1 + Real.log (M : ℝ) - Real.log 2) := by field_simp
  linarith

/-- **Global closed-form upper bound on `|L_{i₀}^{(k)}(0)|` for `k ≥ 2`**:
`|L_{i₀}^{(k)}(0)| ≤ (e (k - 1) / 2)^{1 / α} e^{-α (k - 1 - i₀)(k - i₀)}` for all `k ≥ 2` and all
`i₀ : Fin k` (including boundary indices `i₀ = 0` and `i₀ = k - 1`). -/
theorem abs_lagrangeSqPoly_expDecay_eval_zero_le_closedForm {r k : ℕ} (hk : k ≤ r)
    (hk2 : 2 ≤ k) {γ₀ α : ℝ} (hγ₀ : 0 < γ₀) (hα : 0 < α) (i₀ : Fin k) :
    |(lagrangeSqPoly hk (expDecaySingularVal γ₀ α r) i₀).eval 0| ≤
      (Real.exp 1 * ((k - 1 : ℕ) : ℝ) / 2) ^ (1 / α) *
        Real.exp (-α * ((k - 1 - i₀.1 : ℕ) : ℝ) * ((k - i₀.1 : ℕ) : ℝ)) := by
  by_cases hk_eq2 : k = 2
  · subst hk_eq2
    rw [abs_lagrangeSqPoly_expDecay_eval_zero_eq hk hγ₀ hα i₀]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    rw [show ((2 - 1 : ℕ) : ℝ) = 1 by norm_num, mul_one]
    have hempty : Finset.Icc 1 0 = ∅ := rfl
    have hsingle : Finset.Icc 1 1 = {1} := rfl
    fin_cases i₀
    · simp only [Nat.sub_zero, hempty, hsingle, Finset.prod_empty, Finset.prod_singleton, one_mul,
        Nat.cast_one, mul_one]
      exact one_div_one_sub_exp_neg_two_mul_le_rpow hα
    · simp only [Nat.sub_self, hempty, hsingle, Finset.prod_empty, Finset.prod_singleton, mul_one,
        Nat.cast_one]
      exact one_div_one_sub_exp_neg_two_mul_le_rpow hα
  · refine (abs_lagrangeSqPoly_expDecay_eval_zero_le_prod_mul_exp hk hγ₀ hα i₀).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    set A := i₀.1
    set B := k - 1 - i₀.1
    have hAB : A + B = k - 1 := by omega
    by_cases hA0 : A = 0
    · have hB_eq : B = k - 1 := by omega
      rw [hA0, Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.prod_empty, one_mul, hB_eq]
      exact prod_one_add_le_rpow_of_two_le hα (by omega)
    · by_cases hB0 : B = 0
      · have hA_eq : A = k - 1 := by omega
        rw [hB0, Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.prod_empty, mul_one, hA_eq]
        exact prod_one_add_le_rpow_of_two_le hα (by omega)
      · have hPA_pos : 0 < ∏ j ∈ Finset.Icc 1 A, (1 + 1 / (2 * (j : ℝ) * α)) :=
          Finset.prod_pos fun j hj ↦ by have := (Finset.mem_Icc.mp hj).1; positivity
        have hPB_pos : 0 < ∏ j ∈ Finset.Icc 1 B, (1 + 1 / (2 * (j : ℝ) * α)) :=
          Finset.prod_pos fun j hj ↦ by have := (Finset.mem_Icc.mp hj).1; positivity
        have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) / 2 := by
          have : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          positivity
        have hbase_pos : 0 < Real.exp 1 * ((k - 1 : ℕ) : ℝ) / 2 := by
          rw [mul_div_assoc]; exact mul_pos (Real.exp_pos 1) hk1_pos
        rw [← Real.log_le_log_iff (mul_pos hPA_pos hPB_pos) (Real.rpow_pos_of_pos hbase_pos _),
          Real.log_mul hPA_pos.ne' hPB_pos.ne', Real.log_rpow hbase_pos]
        have hlogA := log_prod_one_add_inv_two_mul_le hα (by omega : 1 ≤ A)
        have hlogB := log_prod_one_add_inv_two_mul_le hα (by omega : 1 ≤ B)
        have hA_pos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr (by omega)
        have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by omega)
        have hamgm : (A : ℝ) * (B : ℝ) ≤ (((k - 1 : ℕ) : ℝ) / 2) ^ 2 := by
          have hcast : ((k - 1 : ℕ) : ℝ) = (A : ℝ) + (B : ℝ) := by exact_mod_cast hAB.symm
          rw [hcast]; linarith [sq_nonneg ((A : ℝ) - (B : ℝ))]
        have hlog_amgm :
            Real.log (A : ℝ) + Real.log (B : ℝ) ≤ 2 * Real.log (((k - 1 : ℕ) : ℝ) / 2) := by
          calc
            Real.log (A : ℝ) + Real.log (B : ℝ)
              = Real.log ((A : ℝ) * (B : ℝ)) := (Real.log_mul hA_pos.ne' hB_pos.ne').symm
            _ ≤ Real.log ((((k - 1 : ℕ) : ℝ) / 2) ^ 2) :=
                Real.log_le_log (mul_pos hA_pos hB_pos) hamgm
            _ = 2 * Real.log (((k - 1 : ℕ) : ℝ) / 2) := by rw [Real.log_pow, Nat.cast_ofNat]
        rw [mul_div_assoc, Real.log_mul (Real.exp_pos 1).ne' hk1_pos.ne', Real.log_exp]
        have hsum_bound :
            (1 + Real.log (A : ℝ)) / (2 * α) + (1 + Real.log (B : ℝ)) / (2 * α) ≤
              1 / α * (1 + Real.log (((k - 1 : ℕ) : ℝ) / 2)) := by
          rw [← add_div, div_le_iff₀ (by positivity)]
          have hmul : 1 / α * (1 + Real.log (((k - 1 : ℕ) : ℝ) / 2)) * (2 * α) =
              2 * (1 + Real.log (((k - 1 : ℕ) : ℝ) / 2)) := by field_simp
          linarith
        linarith

/-- At the trailing leading-block index `i₀ = k - 1`, `|L_{k-1}^{(k)}(0)|` equals
`∏_{j=1}^{k-1} 1 / (1 - e^{-2jα})` unconditionally for every `α > 0`. -/
theorem abs_lagrangeSqPoly_expDecay_last_eval_zero_eq_prod {r k : ℕ} (hk : k ≤ r)
    (hk1 : 1 ≤ k) {γ₀ α : ℝ} (hγ₀ : 0 < γ₀) (hα : 0 < α) :
    |(lagrangeSqPoly hk (expDecaySingularVal γ₀ α r) ⟨k - 1, by omega⟩).eval 0| =
      ∏ j ∈ Finset.Icc 1 (k - 1), (1 / (1 - Real.exp (-2 * (j : ℝ) * α))) := by
  rw [abs_lagrangeSqPoly_expDecay_eval_zero_eq hk hγ₀ hα ⟨k - 1, by omega⟩]
  simp only [Nat.sub_self, Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.prod_empty, mul_one,
    Nat.cast_zero, mul_zero, zero_mul, Real.exp_zero]

/-- Uniform product upper bound on `|L_{i₀}^{(k)}(0)|` in the asymptotic decay regime
`Real.log 2 / 2 ≤ α` (`e^{2α} ≥ 2`): for every `i₀ : Fin k`,
`|L_{i₀}^{(k)}(0)| ≤ ∏_{j=1}^{i₀} 1 / (1 - e^{-2jα})`. -/
theorem abs_lagrangeSqPoly_expDecay_eval_zero_le_prod {r k : ℕ} (hk : k ≤ r)
    {γ₀ α : ℝ} (hγ₀ : 0 < γ₀) (hα : Real.log 2 / 2 ≤ α) (i₀ : Fin k) :
    |(lagrangeSqPoly hk (expDecaySingularVal γ₀ α r) i₀).eval 0| ≤
      ∏ j ∈ Finset.Icc 1 i₀.1, (1 / (1 - Real.exp (-2 * (j : ℝ) * α))) := by
  have hα_pos : 0 < α := by linarith [Real.log_pos one_lt_two]
  rw [abs_lagrangeSqPoly_expDecay_eval_zero_eq hk hγ₀ hα_pos i₀, mul_assoc]
  have hleft_nonneg :
      0 ≤ ∏ j ∈ Finset.Icc 1 i₀.1, (1 / (1 - Real.exp (-2 * (j : ℝ) * α))) :=
    Finset.prod_nonneg fun j hj ↦ one_div_one_sub_exp_two_mul_nonneg hα_pos hj
  have hright_le_one :
      (∏ j ∈ Finset.Icc 1 (k - 1 - i₀.1), (1 / (1 - Real.exp (-2 * (j : ℝ) * α)))) *
          Real.exp (-α * ((k - 1 - i₀.1 : ℕ) : ℝ) * ((k - i₀.1 : ℕ) : ℝ)) ≤ 1 := by
    have hsum_eq :
        Real.exp (-α * ((k - 1 - i₀.1 : ℕ) : ℝ) * ((k - i₀.1 : ℕ) : ℝ)) =
          ∏ j ∈ Finset.Icc 1 (k - 1 - i₀.1), Real.exp (-2 * (j : ℝ) * α) := by
      rw [← Real.exp_sum, sum_neg_two_mul_Icc]
      have hsucc : k - 1 - i₀.1 + 1 = k - i₀.1 := by omega
      rw [hsucc]
    rw [hsum_eq, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_one₀
      (fun j hj ↦ mul_nonneg (one_div_one_sub_exp_two_mul_nonneg hα_pos hj) (Real.exp_pos _).le)
      fun j hj ↦ ?_
    have hj1 : 1 ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
    have hlog2 : Real.log 2 ≤ 2 * (j : ℝ) * α := by nlinarith
    have h2_le_exp : (2 : ℝ) ≤ Real.exp (2 * (j : ℝ) * α) := by
      calc
        (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log zero_lt_two).symm
        _ ≤ Real.exp (2 * (j : ℝ) * α) := Real.exp_le_exp.mpr hlog2
    have hexp_le_half : Real.exp (-2 * (j : ℝ) * α) ≤ 1 / 2 := by
      rw [show -2 * (j : ℝ) * α = -(2 * (j : ℝ) * α) by ring, Real.exp_neg, one_div]
      exact inv_anti₀ zero_lt_two h2_le_exp
    rw [one_div_mul_eq_div, div_le_one (by linarith)]
    linarith
  exact (mul_le_mul_of_nonneg_left hright_le_one hleft_nonneg).trans_eq (mul_one _)

/-- Sharpness of the threshold `Real.log 2 / 2 ≤ α` for dropping the trailing product: for
`r = 2, k = 2, γ₀ = 1 / 2, α = 1 / 4 < Real.log 2 / 2` and `i₀ = 0`, all singular values lie in
`(0, 1)` while `|L_0^{(2)}(0)| > ∏_{j ∈ Icc 1 0} 1 / (1 - e^{-2jα}) = 1`. -/
theorem abs_lagrangeSqPoly_expDecay_gt_prod_of_lt_log_two_div_two :
    let hk : 2 ≤ 2 := le_rfl
    let σ := expDecaySingularVal (1 / 2) (1 / 4) 2
    (∀ i : Fin 2, 0 < σ i ∧ σ i < 1) ∧
    (∏ j ∈ Finset.Icc 1 (0 : Fin 2).1, (1 / (1 - Real.exp (-2 * (j : ℝ) * (1 / 4))))) <
      |(lagrangeSqPoly hk σ 0).eval 0| := by
  dsimp only
  refine ⟨fun i ↦ ⟨expDecaySingularVal_pos (by norm_num) _ _ i, ?_⟩, ?_⟩
  · simp only [expDecaySingularVal_apply]
    have hi_nonneg : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg i
    have hexp_lt : Real.exp (-(1 / 4 : ℝ) * ((i : ℕ) + 1)) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  · rw [abs_lagrangeSqPoly_expDecay_eval_zero_eq le_rfl (by norm_num) (by norm_num) 0]
    have hempty : Finset.Icc 1 0 = ∅ := rfl
    have hsingle : Finset.Icc 1 (2 - 1 - 0) = {1} := rfl
    simp only [Fin.val_zero, hempty, hsingle, Finset.prod_empty, Finset.prod_singleton, one_mul,
      Nat.cast_one, Nat.sub_zero, Nat.cast_ofNat]
    have hexp_half_lt_two : Real.exp (1 / 2 : ℝ) < 2 := by
      have h := Real.exp_bound (x := (1 / 2 : ℝ)) (n := 3) (by norm_num) (by decide)
      rw [abs_le] at h
      have hsum : (∑ m ∈ Finset.range 3, (1 / 2 : ℝ) ^ m / m.factorial) = 13 / 8 := by
        simp [Finset.sum_range_succ, Nat.factorial]; norm_num
      have herr :
          |(1 / 2 : ℝ)| ^ 3 * ((Nat.succ 3 : ℝ) / ((Nat.factorial 3 : ℝ) * 3)) = 1 / 36 := by
        norm_num [Nat.factorial]
      linarith [h.2]
    have hexp_neg_gt_half : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
      rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos _), inv_div, div_one]
      exact hexp_half_lt_two
    have hexp_lt_one : Real.exp (-(1 / 2 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have h1 : -2 * (1 : ℝ) * (1 / 4 : ℝ) = -(1 / 2 : ℝ) := by norm_num
    have h2 : -(1 / 4 : ℝ) * ((2 - 1 : ℕ) : ℝ) * 2 = -(1 / 2 : ℝ) := by norm_num
    rw [h1, h2, one_div_mul_eq_div, one_lt_div (by linarith)]
    linarith

/-- Uniform `N`-independent upper bound on the `q`-Pochhammer reciprocal product: for all `α > 0`
and `N : ℕ`, `∏_{j=1}^N 1 / (1 - e^{-2jα}) ≤ exp (e^{-2α} / (1 - e^{-2α})²)`. -/
theorem prod_one_div_one_sub_exp_le_exp {α : ℝ} (hα : 0 < α) (N : ℕ) :
    (∏ j ∈ Finset.Icc 1 N, (1 / (1 - Real.exp (-2 * (j : ℝ) * α)))) ≤
      Real.exp (Real.exp (-2 * α) / (1 - Real.exp (-2 * α)) ^ 2) := by
  set q := Real.exp (-2 * α)
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt1
  have hpow_eq : ∀ j : ℕ, Real.exp (-2 * (j : ℝ) * α) = q ^ j := fun j ↦ by
    dsimp only [q]; rw [← Real.exp_nat_mul]; congr 1; ring
  calc
    (∏ j ∈ Finset.Icc 1 N, (1 / (1 - Real.exp (-2 * (j : ℝ) * α))))
      ≤ ∏ j ∈ Finset.Icc 1 N, Real.exp (q ^ j / (1 - q)) := by
          refine Finset.prod_le_prod₀
            (fun j hj ↦ one_div_one_sub_exp_two_mul_nonneg hα hj) fun j hj ↦ ?_
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
          rw [hpow_eq j]
          have hqj_le_q : q ^ j ≤ q := by
            simpa only [pow_one] using pow_le_pow_of_le_one hq_pos.le hq_lt1.le hj1
          have h1qj_pos : 0 < 1 - q ^ j := by linarith
          calc
            1 / (1 - q ^ j) = 1 + q ^ j / (1 - q ^ j) := by field_simp; ring
            _ ≤ 1 + q ^ j / (1 - q) := add_le_add_right
                (div_le_div_of_nonneg_left (pow_nonneg hq_pos.le j) h1q_pos (by linarith)) 1
            _ ≤ Real.exp (q ^ j / (1 - q)) := by linarith [Real.add_one_le_exp (q ^ j / (1 - q))]
    _ = Real.exp (∑ j ∈ Finset.Icc 1 N, q ^ j / (1 - q)) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (q / (1 - q) ^ 2) := by
          apply Real.exp_le_exp.mpr
          have hgeom : (1 - q) * (∑ j ∈ Finset.Icc 1 N, q ^ j) = q - q ^ (N + 1) := by
            induction N with
            | zero => simp
            | succ m ih =>
              obtain ⟨hins, hnot⟩ := Icc_one_succ_eq_insert m
              rw [hins, Finset.sum_insert hnot, mul_add, ih]; ring
          rw [← Finset.sum_div, div_le_div_iff₀ h1q_pos (sq_pos_of_pos h1q_pos)]
          nlinarith [hgeom, pow_pos hq_pos (N + 1)]

/-- Uniform `k`-independent upper bounds on `|L_{i₀}^{(k)}(0)|` in the regime
`Real.log 2 / 2 ≤ α`: bounded by `exp (e^{-2α} / (1 - e^{-2α})²)` and hence by
`exp (2 e^{-2α} / (1 - e^{-2α}))`. -/
theorem abs_lagrangeSqPoly_expDecay_eval_zero_le_exp {r k : ℕ} (hk : k ≤ r)
    {γ₀ α : ℝ} (hγ₀ : 0 < γ₀) (hα : Real.log 2 / 2 ≤ α) (i₀ : Fin k) :
    |(lagrangeSqPoly hk (expDecaySingularVal γ₀ α r) i₀).eval 0| ≤
      Real.exp (Real.exp (-2 * α) / (1 - Real.exp (-2 * α)) ^ 2) ∧
    |(lagrangeSqPoly hk (expDecaySingularVal γ₀ α r) i₀).eval 0| ≤
      Real.exp (2 * Real.exp (-2 * α) / (1 - Real.exp (-2 * α))) := by
  have hα_pos : 0 < α := by linarith [Real.log_pos one_lt_two]
  have h1 := (abs_lagrangeSqPoly_expDecay_eval_zero_le_prod hk hγ₀ hα i₀).trans
    (prod_one_div_one_sub_exp_le_exp hα_pos i₀.1)
  refine ⟨h1, h1.trans (Real.exp_le_exp.mpr ?_)⟩
  have hlog2 : Real.log 2 ≤ 2 * α := by linarith
  have h2_le : (2 : ℝ) ≤ Real.exp (2 * α) := by
    calc
      (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log zero_lt_two).symm
      _ ≤ Real.exp (2 * α) := Real.exp_le_exp.mpr hlog2
  have hq_le : Real.exp (-2 * α) ≤ 1 / 2 := by
    rw [show -2 * α = -(2 * α) by ring, Real.exp_neg, one_div]
    exact inv_anti₀ zero_lt_two h2_le
  have h1q : 1 / 2 ≤ 1 - Real.exp (-2 * α) := by linarith
  have h1q_pos : 0 < 1 - Real.exp (-2 * α) := by linarith
  rw [div_le_div_iff₀ (sq_pos_of_pos h1q_pos) h1q_pos]
  have hmul := mul_le_mul_of_nonneg_left h1q
    (mul_nonneg (mul_nonneg zero_le_two (Real.exp_pos (-2 * α)).le) h1q_pos.le)
  nlinarith

/-- **Combined noiseless DPC upper bound on `‖Δ_k‖₂`**: under `σ_i = γ_0 e^{-α(i + 1)}` and
`|c_i| = σ_i^{1 + β}`,
`‖Δ_k‖₂ ≤ √(k(r - k)) e^{-α(2 + β)} max_{i < k} |L_i^{(k)}(0)|`. -/
theorem l2_opNorm_subspaceDelta_expDecay_dpc_le {r k : ℕ} (hk : k ≤ r) (hk1 : 1 ≤ k)
    (hkr : k < r) {γ₀ α β : ℝ} (hγ₀ : 0 < γ₀) (hα : 0 < α) (hβ : 0 < β) {c : Fin r → ℝ}
    (hc : ∀ i : Fin r, |c i| = dpcCoeff β (expDecaySingularVal γ₀ α r) i)
    (htop_ne : (Finset.univ : Finset (Fin k)).Nonempty) :
    let σ := expDecaySingularVal γ₀ α r
    ‖subspaceDelta hk σ c‖ ≤
      Real.sqrt ((k : ℝ) * (r - k : ℝ)) * Real.exp (-α * (2 + β)) *
        Finset.univ.sup' htop_ne fun i : Fin k ↦ |(lagrangeSqPoly hk σ i).eval 0| := by
  intro σ
  have hbot_ne : (Finset.univ : Finset (Fin (r - k))).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hσ_pos : ∀ i : Fin r, 0 < σ i := expDecaySingularVal_pos hγ₀ α r
  have hσ_strict : StrictAnti σ := strictAnti_expDecaySingularVal hγ₀ hα r
  have hσ_inj : Function.Injective (fun i : Fin k ↦ σ (Fin.castLE hk i)) :=
    hσ_strict.injective.comp (Fin.castLE_injective hk)
  have hc_ne : ∀ i : Fin k, c (Fin.castLE hk i) ≠ 0 := fun i ↦ by
    rw [← abs_pos, hc]; exact dpcCoeff_pos β hσ_pos _
  have hstep1 :=
    l2_opNorm_subspaceDelta_le hk hk1 hkr htop_ne hbot_ne hσ_strict.antitone hσ_pos hc_ne
  have hratio := expDecay_dpc_mode_ratio_eq hk hk1 hkr hγ₀ hα hβ hc htop_ne hbot_ne
  dsimp only at hratio
  rw [hratio] at hstep1
  have hstep2 := l2_opNorm_sqVandermondeBot_mul_inv_le hk htop_ne hσ_strict.antitone hσ_pos hσ_inj
  calc
    ‖subspaceDelta hk σ c‖
      ≤ Real.exp (-α * (2 + β)) * ‖sqVandermondeBot hk σ * (sqVandermondeTop hk σ)⁻¹‖ := hstep1
    _ ≤ Real.exp (-α * (2 + β)) *
          (Real.sqrt ((k : ℝ) * (r - k : ℝ)) *
            Finset.univ.sup' htop_ne fun i : Fin k ↦ |(lagrangeSqPoly hk σ i).eval 0|) :=
        mul_le_mul_of_nonneg_left hstep2 (Real.exp_pos _).le
    _ = Real.sqrt ((k : ℝ) * (r - k : ℝ)) * Real.exp (-α * (2 + β)) *
          Finset.univ.sup' htop_ne fun i : Fin k ↦ |(lagrangeSqPoly hk σ i).eval 0| := by ring

/-- Closed-form noiseless DPC upper bound on `‖Δ_k‖₂` for `2 ≤ k < r`:
`‖Δ_k‖₂ ≤ √(k(r - k)) e^{-α(2 + β)} (e(k - 1) / 2)^{1 / α}`. -/
theorem l2_opNorm_subspaceDelta_expDecay_dpc_le_closedForm {r k : ℕ} (hk : k ≤ r)
    (hk2 : 2 ≤ k) (hkr : k < r) {γ₀ α β : ℝ} (hγ₀ : 0 < γ₀) (hα : 0 < α) (hβ : 0 < β)
    {c : Fin r → ℝ} (hc : ∀ i : Fin r, |c i| = dpcCoeff β (expDecaySingularVal γ₀ α r) i) :
    let σ := expDecaySingularVal γ₀ α r
    ‖subspaceDelta hk σ c‖ ≤
      Real.sqrt ((k : ℝ) * (r - k : ℝ)) * Real.exp (-α * (2 + β)) *
        (Real.exp 1 * ((k - 1 : ℕ) : ℝ) / 2) ^ (1 / α) := by
  intro σ
  have htop_ne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  refine (l2_opNorm_subspaceDelta_expDecay_dpc_le hk (by omega) hkr hγ₀ hα hβ hc htop_ne).trans ?_
  refine mul_le_mul_of_nonneg_left (Finset.sup'_le htop_ne _ fun i _ ↦ ?_)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)
  refine (abs_lagrangeSqPoly_expDecay_eval_zero_le_closedForm hk hk2 hγ₀ hα i).trans ?_
  have hrpow_nonneg : 0 ≤ (Real.exp 1 * ((k - 1 : ℕ) : ℝ) / 2) ^ (1 / α) := by
    have : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    exact Real.rpow_nonneg (by positivity) _
  have hexp_le_one :
      Real.exp (-α * ((k - 1 - i.1 : ℕ) : ℝ) * ((k - i.1 : ℕ) : ℝ)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have hnn : 0 ≤ α * ((k - 1 - i.1 : ℕ) : ℝ) * ((k - i.1 : ℕ) : ℝ) := by positivity
    linarith
  exact (mul_le_mul_of_nonneg_left hexp_le_one hrpow_nonneg).trans_eq (mul_one _)

/-- Joint intended-domain non-vacuity witness (`r = 3, k = 2, γ₀ = 1 / 2, α = 1, β = 1`):
exhibits strictly decreasing singular values in `(0, 1)` and DPC Fourier coefficients satisfying
every hypothesis of the exponential-decay `subspaceDelta` bound simultaneously. -/
theorem exists_expDecay_dpc_subspaceDelta_witness :
    ∃ (σ c : Fin 3 → ℝ),
      (∀ i : Fin 3, 0 < σ i ∧ σ i < 1) ∧
      StrictAnti σ ∧
      (∀ i : Fin 3, |c i| = dpcCoeff 1 σ i) ∧
      ‖subspaceDelta (by decide : 2 ≤ 3) σ c‖ ≤
        Real.sqrt 2 * Real.exp (-3) * (Real.exp 1 / 2) := by
  let σ := expDecaySingularVal (1 / 2) 1 3
  let c := dpcCoeff 1 σ
  refine ⟨σ, c, ?_, strictAnti_expDecaySingularVal (by norm_num) zero_lt_one 3, ?_, ?_⟩
  · intro i
    refine ⟨expDecaySingularVal_pos (by norm_num) 1 3 i, ?_⟩
    simp only [σ, expDecaySingularVal_apply]
    have hi : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg i
    have hexp : Real.exp (-1 * ((i : ℕ) + 1)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  · intro i
    exact abs_of_pos (dpcCoeff_pos 1 (expDecaySingularVal_pos (by norm_num) 1 3) i)
  · have hbnd := l2_opNorm_subspaceDelta_expDecay_dpc_le_closedForm
      (by decide : 2 ≤ 3) (by decide : 2 ≤ 2) (by decide : 2 < 3)
      (γ₀ := 1 / 2) (α := 1) (β := 1) (c := c) (by norm_num) zero_lt_one zero_lt_one
      (fun i ↦ abs_of_pos (dpcCoeff_pos 1 (expDecaySingularVal_pos (by norm_num) 1 3) i))
    dsimp only at hbnd
    exact hbnd.trans_eq (by norm_num)

end Papers.arxiv_2310_18618
