/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amol Sasane, "On a Banach algebra of entire
   functions with a weighted Hadamard multiplication", arXiv:2303.05316,
   https://arxiv.org/abs/2303.05316, DOI: https://doi.org/10.1016/j.jmaa.2023.128000. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2303_05316.Basic

import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Matricial Corona Solvability in $\mathcal{A}(\mathbf{p})$

This module formalizes the matricial solvability criterion for $A * x = b$ over the Banach
algebra $\mathcal{A}(\mathbf{p})$ of entire functions with weighted Hadamard multiplication,
following Section 7 of Amol Sasane, *On a Banach algebra of entire functions with a weighted
Hadamard multiplication* (`arXiv:2303.05316`, `6Entire_BA.tex`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2303_05316`.

* `EntireHadamardAlgebra.coeffMatrix`,
  `EntireHadamardAlgebra.coeffVec`: `k`-th Taylor-coefficient matrix and Euclidean
  coefficient vector helpers for matrices and vectors over $\mathcal{A}(\mathbf{p})$.
* `EntireHadamardAlgebra.coeffVec_mulVec`,
  `EntireHadamardAlgebra.coeffMatrix_mul`,
  `EntireHadamardAlgebra.coeffMatrix_one`,
  `EntireHadamardAlgebra.coeffMatrix_transpose`,
  `EntireHadamardAlgebra.coeffVec_col`: Taylor-coefficient formulas for
  matrix-vector and matrix-matrix products, identity, transpose, and columns over
  $\mathcal{A}(\mathbf{p})$.
* `EntireHadamardAlgebra.exists_mulVec_eq_norm_le`: finite-dimensional Euclidean
  solvability $Ax = b$ with norm bound $\|x\|_2 \le \delta^{-1}$ from the adjoint lower bound
  $\|A^* y\|_2 \ge \delta |\langle y, b\rangle_2|$.
* `EntireHadamardAlgebra.exists_mulVec_eq_iff`,
  `EntireHadamardAlgebra.exists_mul_col_eq_iff`: generalized corona-type
  solvability criterion for $A * x = b$ over $\mathcal{A}(\mathbf{p})$ in both vector and
  column-matrix forms.

## Source correspondence

* `6Entire_BA.tex` (`\section{Solvability of $Ax=b$}`,
  lines 740–833):
  - Theorem `\label{4320231947}` (lines 746–755):
    `EntireHadamardAlgebra.exists_mulVec_eq_iff`,
    `EntireHadamardAlgebra.exists_mul_col_eq_iff`.
  - Lemma `\label{4_3_2023_1958}` (lines 761–770):
    `EntireHadamardAlgebra.exists_mulVec_eq_norm_le`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2303_05316

namespace EntireHadamardAlgebra

section CoefficientHelpers

variable {p : EntireWeight}

/-- The `k`-th Taylor-coefficient matrix `((A i j).coeff k)_{i, j}` in `Matrix (Fin m) (Fin n) ℂ`
for a matrix `A` over `𝒜 p`. -/
noncomputable def coeffMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) (𝒜 p)) (k : ℕ) :
    Matrix (Fin m) (Fin n) ℂ :=
  Matrix.of fun i j ↦ (A i j).coeff k

/-- Definitional formula for `coeffMatrix A k`. -/
theorem coeffMatrix_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) (𝒜 p)) (k : ℕ) :
    coeffMatrix A k = Matrix.of fun i j ↦ (A i j).coeff k := rfl

/-- Entrywise evaluation of `coeffMatrix A k`. -/
@[simp, grind =] theorem coeffMatrix_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) (𝒜 p)) (k : ℕ)
    (i : Fin m) (j : Fin n) : coeffMatrix A k i j = (A i j).coeff k := rfl

/-- Taylor-coefficient matrix of the zero matrix. -/
@[simp] theorem coeffMatrix_zero {m n : ℕ} (k : ℕ) :
    coeffMatrix (0 : Matrix (Fin m) (Fin n) (𝒜 p)) k = 0 := by
  ext i j; simp

/-- Taylor-coefficient matrix commutes with addition. -/
@[simp] theorem coeffMatrix_add {m n : ℕ} (A B : Matrix (Fin m) (Fin n) (𝒜 p)) (k : ℕ) :
    coeffMatrix (A + B) k = coeffMatrix A k + coeffMatrix B k := by
  ext i j; simp

/-- Taylor-coefficient matrix commutes with negation. -/
@[simp] theorem coeffMatrix_neg {m n : ℕ} (A : Matrix (Fin m) (Fin n) (𝒜 p)) (k : ℕ) :
    coeffMatrix (-A) k = -coeffMatrix A k := by
  ext i j; simp

/-- Taylor-coefficient matrix commutes with subtraction. -/
@[simp] theorem coeffMatrix_sub {m n : ℕ} (A B : Matrix (Fin m) (Fin n) (𝒜 p)) (k : ℕ) :
    coeffMatrix (A - B) k = coeffMatrix A k - coeffMatrix B k := by
  ext i j; simp

/-- Taylor-coefficient matrix commutes with `ℂ`-scalar multiplication. -/
@[simp] theorem coeffMatrix_smul {m n : ℕ} (c : ℂ) (A : Matrix (Fin m) (Fin n) (𝒜 p)) (k : ℕ) :
    coeffMatrix (c • A) k = c • coeffMatrix A k := by
  ext i j; simp

/-- Taylor-coefficient matrix commutes with transpose. -/
@[simp] theorem coeffMatrix_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) (𝒜 p)) (k : ℕ) :
    coeffMatrix Aᵀ k = (coeffMatrix A k)ᵀ := rfl

/-- Taylor-coefficient matrix of the identity matrix over `𝒜 p`. -/
@[simp] theorem coeffMatrix_one {n : ℕ} (k : ℕ) :
    coeffMatrix (1 : Matrix (Fin n) (Fin n) (𝒜 p)) k =
      (p.weight k : ℂ)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  ext i j
  by_cases h : i = j <;> simp [h]

/-- The `k`-th Taylor-coefficient matrix of a matrix product `A * B` over `𝒜 p`. -/
theorem coeffMatrix_mul {m n l : ℕ} (A : Matrix (Fin m) (Fin n) (𝒜 p))
    (B : Matrix (Fin n) (Fin l) (𝒜 p)) (k : ℕ) :
    coeffMatrix (A * B) k = (p.weight k : ℂ) • (coeffMatrix A k * coeffMatrix B k) := by
  ext i j
  rw [coeffMatrix_apply, Matrix.mul_apply, map_sum, Finset.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, coeffMatrix_apply, coeff_mul,
    Finset.mul_sum, mul_assoc]

/-- The `k`-th Taylor-coefficient vector `((b i).coeff k)_i` in `EuclideanSpace ℂ (Fin m)` for a
vector `b : Fin m → 𝒜 p`. -/
noncomputable def coeffVec {m : ℕ} (b : Fin m → 𝒜 p) (k : ℕ) : EuclideanSpace ℂ (Fin m) :=
  WithLp.toLp 2 fun i ↦ (b i).coeff k

/-- Definitional formula for `coeffVec b k`. -/
theorem coeffVec_def {m : ℕ} (b : Fin m → 𝒜 p) (k : ℕ) :
    coeffVec b k = WithLp.toLp 2 fun i ↦ (b i).coeff k := rfl

/-- Coordinatewise evaluation of `coeffVec b k`. -/
@[simp, grind =] theorem coeffVec_apply {m : ℕ} (b : Fin m → 𝒜 p) (k : ℕ) (i : Fin m) :
    coeffVec b k i = (b i).coeff k := rfl

/-- Taylor-coefficient vector of the zero vector. -/
@[simp] theorem coeffVec_zero {m : ℕ} (k : ℕ) :
    coeffVec (0 : Fin m → 𝒜 p) k = 0 := by
  ext i; simp

/-- Taylor-coefficient vector commutes with addition. -/
@[simp] theorem coeffVec_add {m : ℕ} (b₁ b₂ : Fin m → 𝒜 p) (k : ℕ) :
    coeffVec (b₁ + b₂) k = coeffVec b₁ k + coeffVec b₂ k := by
  ext i; simp

/-- Taylor-coefficient vector commutes with negation. -/
@[simp] theorem coeffVec_neg {m : ℕ} (b : Fin m → 𝒜 p) (k : ℕ) :
    coeffVec (-b) k = -coeffVec b k := by
  ext i; simp

/-- Taylor-coefficient vector commutes with subtraction. -/
@[simp] theorem coeffVec_sub {m : ℕ} (b₁ b₂ : Fin m → 𝒜 p) (k : ℕ) :
    coeffVec (b₁ - b₂) k = coeffVec b₁ k - coeffVec b₂ k := by
  ext i; simp

/-- Taylor-coefficient vector commutes with `ℂ`-scalar multiplication. -/
@[simp] theorem coeffVec_smul {m : ℕ} (c : ℂ) (b : Fin m → 𝒜 p) (k : ℕ) :
    coeffVec (c • b) k = c • coeffVec b k := by
  ext i; simp

/-- The `k`-th Taylor-coefficient vector of the `j`-th column of a matrix `A` over `𝒜 p`. -/
theorem coeffVec_col {m n : ℕ} (A : Matrix (Fin m) (Fin n) (𝒜 p)) (k : ℕ) (j : Fin n) :
    coeffVec (A.col j) k = (EuclideanSpace.equiv (Fin m) ℂ).symm ((coeffMatrix A k).col j) :=
  rfl

/-- The `k`-th Taylor-coefficient vector of a matrix-vector product `A *ᵥ x` over `𝒜 p`. -/
theorem coeffVec_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) (𝒜 p)) (x : Fin n → 𝒜 p)
    (k : ℕ) :
    coeffVec (A *ᵥ x) k =
      (p.weight k : ℂ) •
        (EuclideanSpace.equiv (Fin m) ℂ).symm ((coeffMatrix A k) *ᵥ (coeffVec x k).ofLp) := by
  ext i
  rw [coeffVec_apply, Matrix.mulVec, dotProduct, map_sum, Finset.sum_apply, PiLp.smul_apply,
    smul_eq_mul, PiLp.coe_symm_continuousLinearEquiv]
  change ∑ j : Fin n, (A i j * x j).coeff k =
    (p.weight k : ℂ) * ∑ j : Fin n, coeffMatrix A k i j * coeffVec x k j
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [coeff_mul, coeffMatrix_apply, coeffVec_apply, mul_assoc]

end CoefficientHelpers

section CoronaSolvability

/-- If a complex `m × n` matrix `A` and vector `b ∈ EuclideanSpace ℂ (Fin m)` satisfy the adjoint
lower bound `δ * ‖inner ℂ y b‖ ≤ ‖(EuclideanSpace.equiv (Fin n) ℂ).symm (Aᴴ *ᵥ y.ofLp)‖` for
some `δ > 0` and all `y`, then there exists `x ∈ EuclideanSpace ℂ (Fin n)` solving `A x = b` with
`‖x‖ ≤ δ⁻¹`. -/
theorem exists_mulVec_eq_norm_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (b : EuclideanSpace ℂ (Fin m)) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ y : EuclideanSpace ℂ (Fin m),
      δ * ‖inner ℂ y b‖ ≤ ‖(EuclideanSpace.equiv (Fin n) ℂ).symm (Aᴴ *ᵥ y.ofLp)‖) :
    ∃ x : EuclideanSpace ℂ (Fin n),
      (EuclideanSpace.equiv (Fin m) ℂ).symm (A *ᵥ x.ofLp) = b ∧ ‖x‖ ≤ δ⁻¹ := by
  let T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin m) := A.toEuclideanLin
  have hT_adj : ∀ y : EuclideanSpace ℂ (Fin m),
      T.adjoint y = (EuclideanSpace.equiv (Fin n) ℂ).symm (Aᴴ *ᵥ y.ofLp) := fun y ↦ by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    rfl
  have hb_mem_ortho : b ∈ (LinearMap.range T)ᗮᗮ := by
    rw [Submodule.mem_orthogonal]
    intro y hy
    rw [LinearMap.orthogonal_range] at hy
    have hker : T.adjoint y = 0 := hy
    have hle : δ * ‖inner ℂ y b‖ ≤ 0 := by
      have hy' := h y
      rw [← hT_adj y, hker, norm_zero] at hy'
      exact hy'
    have hnorm0 : ‖inner ℂ y b‖ = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hle hδ) (norm_nonneg _)
    exact norm_eq_zero.mp hnorm0
  have hb_mem_range : b ∈ LinearMap.range T := by
    rwa [Submodule.orthogonal_orthogonal] at hb_mem_ortho
  rw [← LinearMap.range_self_comp_adjoint T] at hb_mem_range
  obtain ⟨y₀, hy₀⟩ := hb_mem_range
  let x : EuclideanSpace ℂ (Fin n) := T.adjoint y₀
  have hTx : (EuclideanSpace.equiv (Fin m) ℂ).symm (A *ᵥ x.ofLp) = b := hy₀
  refine ⟨x, hTx, ?_⟩
  have hinner_eq : inner ℂ x x = inner ℂ y₀ b := by
    change inner ℂ (T.adjoint y₀) x = inner ℂ y₀ b
    rw [LinearMap.adjoint_inner_left]
    exact congrArg (inner ℂ y₀) hy₀
  have hinner_norm : ‖inner ℂ y₀ b‖ = ‖x‖ ^ 2 := by
    rw [← hinner_eq, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm]
  have hquad : δ * ‖x‖ ^ 2 ≤ ‖x‖ := by
    have hy₀' := h y₀
    rw [← hT_adj y₀, hinner_norm] at hy₀'
    exact hy₀'
  by_cases hx : ‖x‖ = 0
  · rw [hx]
    exact inv_nonneg.mpr hδ.le
  · have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)
    have hmul : δ * ‖x‖ ≤ 1 := by nlinarith
    calc
      ‖x‖ = δ⁻¹ * (δ * ‖x‖) := by field_simp [hδ.ne']
      _ ≤ δ⁻¹ * 1 := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hδ.le)
      _ = δ⁻¹ := mul_one _

/-- Generalized corona-type solvability criterion for `A *ᵥ x = b` over `𝒜 p`. -/
theorem exists_mulVec_eq_iff {p : EntireWeight} {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (𝒜 p)) (b : Fin m → 𝒜 p) :
    (∃ x : Fin n → 𝒜 p, A *ᵥ x = b) ↔
      ∃ δ : ℝ, 0 < δ ∧ ∀ (k : ℕ) (y : EuclideanSpace ℂ (Fin m)),
        δ * ‖inner ℂ y (coeffVec b k)‖ ≤
          ‖(EuclideanSpace.equiv (Fin n) ℂ).symm ((coeffMatrix A k)ᴴ *ᵥ y.ofLp)‖ := by
  constructor
  · rintro ⟨x, rfl⟩
    let C : ℝ := √(∑ j : Fin n, ‖x j‖ ^ 2) + 1
    have hC_pos : 0 < C := by positivity
    refine ⟨C⁻¹, inv_pos.mpr hC_pos, fun k y ↦ ?_⟩
    have hbound_k : p.weight k * ‖coeffVec x k‖ ≤ C := by
      have hsq : (p.weight k * ‖coeffVec x k‖) ^ 2 ≤ ∑ j : Fin n, ‖x j‖ ^ 2 := by
        rw [mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [coeffVec_apply, ← mul_pow]
        exact pow_le_pow_left₀ (mul_nonneg (p.nonneg k) (norm_nonneg _))
          (weight_mul_norm_coeff_le_norm (x j) k) 2
      have hsqrt : p.weight k * ‖coeffVec x k‖ ≤ √(∑ j : Fin n, ‖x j‖ ^ 2) :=
        Real.le_sqrt_of_sq_le hsq
      linarith
    have hinner :
        inner ℂ y (coeffVec (A *ᵥ x) k) =
          (p.weight k : ℂ) *
            inner ℂ ((EuclideanSpace.equiv (Fin n) ℂ).symm ((coeffMatrix A k)ᴴ *ᵥ y.ofLp))
              (coeffVec x k) := by
      rw [coeffVec_mulVec, inner_smul_right]
      congr 1
      have hlin :
          (EuclideanSpace.equiv (Fin m) ℂ).symm ((coeffMatrix A k) *ᵥ (coeffVec x k).ofLp) =
            (coeffMatrix A k).toEuclideanLin (coeffVec x k) := rfl
      have hadj :
          (coeffMatrix A k).toEuclideanLin.adjoint y =
            (EuclideanSpace.equiv (Fin n) ℂ).symm ((coeffMatrix A k)ᴴ *ᵥ y.ofLp) := by
        rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
        rfl
      rw [hlin, ← hadj, LinearMap.adjoint_inner_left]
    have hcs :
        ‖inner ℂ y (coeffVec (A *ᵥ x) k)‖ ≤
          ‖(EuclideanSpace.equiv (Fin n) ℂ).symm ((coeffMatrix A k)ᴴ *ᵥ y.ofLp)‖ * C := by
      rw [hinner, norm_mul, Complex.norm_real, Real.norm_of_nonneg (p.nonneg k)]
      calc
        p.weight k *
            ‖inner ℂ ((EuclideanSpace.equiv (Fin n) ℂ).symm ((coeffMatrix A k)ᴴ *ᵥ y.ofLp))
              (coeffVec x k)‖
            ≤ p.weight k *
              (‖(EuclideanSpace.equiv (Fin n) ℂ).symm ((coeffMatrix A k)ᴴ *ᵥ y.ofLp)‖ *
                ‖coeffVec x k‖) :=
          mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (p.nonneg k)
        _ = ‖(EuclideanSpace.equiv (Fin n) ℂ).symm ((coeffMatrix A k)ᴴ *ᵥ y.ofLp)‖ *
              (p.weight k * ‖coeffVec x k‖) := by ring
        _ ≤ ‖(EuclideanSpace.equiv (Fin n) ℂ).symm ((coeffMatrix A k)ᴴ *ᵥ y.ofLp)‖ * C :=
          mul_le_mul_of_nonneg_left hbound_k (norm_nonneg _)
    calc
      C⁻¹ * ‖inner ℂ y (coeffVec (A *ᵥ x) k)‖
          ≤ C⁻¹ * (‖(EuclideanSpace.equiv (Fin n) ℂ).symm ((coeffMatrix A k)ᴴ *ᵥ y.ofLp)‖ * C) :=
        mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hC_pos.le)
      _ = ‖(EuclideanSpace.equiv (Fin n) ℂ).symm ((coeffMatrix A k)ᴴ *ᵥ y.ofLp)‖ := by
        field_simp [hC_pos.ne']
  · rintro ⟨δ, hδ, h⟩
    choose v hv_eq hv_norm using fun k : ℕ ↦
      exists_mulVec_eq_norm_le (coeffMatrix A k) (coeffVec b k) hδ (h k)
    let c : Fin n → ℕ → ℂ := fun j k ↦ (p.weight k : ℂ)⁻¹ * v k j
    have hbdd : ∀ j : Fin n, BddAbove (Set.range fun k : ℕ ↦ p.weight k * ‖c j k‖) := by
      intro j
      refine ⟨δ⁻¹, fun _ ⟨k, hk⟩ ↦ ?_⟩
      rw [← hk]
      dsimp only [c]
      have hpos : 0 < p.weight k := p.pos k
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le,
        ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
      exact (PiLp.norm_apply_le (v k) j).trans (hv_norm k)
    let x : Fin n → 𝒜 p := fun j ↦ ofSeq (c j) (hbdd j)
    refine ⟨x, funext fun i ↦ ext_coeff fun k ↦ ?_⟩
    have hx_vec : coeffVec x k = (p.weight k : ℂ)⁻¹ • v k := by
      ext j
      rw [coeffVec_apply, PiLp.smul_apply, smul_eq_mul]
      exact coeff_ofSeq (c j) (hbdd j) k
    have hcoeff_vec : coeffVec (A *ᵥ x) k = coeffVec b k := by
      have hp : (p.weight k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (p.ne_zero k)
      rw [coeffVec_mulVec, hx_vec]
      have hmul_smul :
          (coeffMatrix A k) *ᵥ ((p.weight k : ℂ)⁻¹ • (v k).ofLp) =
            (p.weight k : ℂ)⁻¹ • ((coeffMatrix A k) *ᵥ (v k).ofLp) := by
        simpa using Matrix.mulVec_smul (coeffMatrix A k) (p.weight k : ℂ)⁻¹ (v k).ofLp
      rw [WithLp.ofLp_smul, hmul_smul, map_smul, hv_eq k, smul_smul, mul_inv_cancel₀ hp, one_smul]
    exact congrArg (fun u : EuclideanSpace ℂ (Fin m) ↦ u i) hcoeff_vec

/-- Column-matrix specialization of the generalized corona-type solvability criterion for
`A * x = b` over `𝒜 p`. -/
theorem exists_mul_col_eq_iff {p : EntireWeight} {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (𝒜 p)) (b : Matrix (Fin m) (Fin 1) (𝒜 p)) :
    (∃ x : Matrix (Fin n) (Fin 1) (𝒜 p), A * x = b) ↔
      ∃ δ : ℝ, 0 < δ ∧ ∀ (k : ℕ) (y : EuclideanSpace ℂ (Fin m)),
        δ * ‖inner ℂ y (coeffVec (b.col 0) k)‖ ≤
          ‖(EuclideanSpace.equiv (Fin n) ℂ).symm ((coeffMatrix A k)ᴴ *ᵥ y.ofLp)‖ := by
  have hcol_iff :
      (∃ x : Matrix (Fin n) (Fin 1) (𝒜 p), A * x = b) ↔
        ∃ x : Fin n → 𝒜 p, A *ᵥ x = b.col 0 := by
    refine ⟨fun ⟨x, hx⟩ ↦ ⟨x.col 0, ?_⟩, fun ⟨x, hx⟩ ↦ ⟨Matrix.of fun i _ ↦ x i, ?_⟩⟩
    · rw [← Matrix.col_mul_eq_mulVec_col, hx]
    · refine Matrix.ext fun i j ↦ ?_
      rw [Fin.eq_zero j]
      exact congrFun hx i
  exact hcol_iff.trans (exists_mulVec_eq_iff A (b.col 0))

end CoronaSolvability

end EntireHadamardAlgebra

end Papers.arxiv_2303_05316
