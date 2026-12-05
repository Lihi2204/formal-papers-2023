module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Stotsky, "Richardson Approach or
   Direct Methods? What to Apply in the Ill-Conditioned Least Squares Problem",
   arXiv:2302.08868, https://arxiv.org/abs/2302.08868. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2302_08868.MovingWindow
public import Papers.arxiv_2302_08868.SpectralBridges
public import Papers.arxiv_2302_08868.WindowWitnesses

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Spectral Invariance of the Moving Window and Rank-Two Update Eigenvalues

Formalization of Section 4 (*Properties of the Moving Window*, Lemma and Proof, lines 324–335) of
Alexander Stotsky, *Richardson Approach or Direct Methods? What to Apply in the Ill-Conditioned
Least Squares Problem* (`arXiv:2302.08868`), proved under standard Lean axioms:

1. **Orthogonal shift determinant and spectral invariance of `A_k`**:
   - `(windowShiftMatrix h q).det = 1`, showing `windowShiftMatrix h q ∈ SO(2(h + 1))`.
   - Step-wise characteristic polynomial invariance
     `(windowInfoMatrix h q w k).charpoly = (windowInfoMatrix h q w (k - 1)).charpoly` for
     `w + 1 ≤ k`, and full-window invariance
     `(windowInfoMatrix h q w k).charpoly = (windowInfoMatrix h q w w).charpoly` for `w ≤ k`.
   - Consequent invariance of the real `spectrum`, sorted eigenvalues `eigenvalues₀`, extremal
     eigenvalues `minEigenvalue` and `maxEigenvalue`, determinant `det`, trace `trace`, positive
     definiteness `PosDef` (in `RecursiveUpdate`), and Euclidean spectral condition number
     `PosDef.spectralCond`.
2. **Characteristic polynomial and exact spectrum of the rank-two update `R_k`**:
   - Equal-norm rank-two difference characteristic polynomial formula
     `(u uᵀ - v vᵀ).charpoly = X ^ (n - 2) * (X ^ 2 - C ((1 / 2) * ‖u uᵀ - v vᵀ‖_F ^ 2))` for
     `2 ≤ n` and `u ⬝ᵥ u = v ⬝ᵥ v` (using canonical `Matrix.Norms.Frobenius`).
   - Application to `R_k = φ_k φ_kᵀ - φ_{k - w} φ_{k - w}ᵀ` (using `‖φ_k‖² = ‖φ_{k - w}‖² = h + 1`),
     yielding `(windowRankTwoUpdate h q w k).charpoly = X ^ (2 * h) * (X - C r) * (X + C r)` with
     `r = ‖R_k‖_F / √2`, exact characterization of `spectrum ℝ (windowRankTwoUpdate h q w k)` as
     `{±‖R_k‖_F / √2}` (for `h = 0`) or `{±‖R_k‖_F / √2, 0}` (for `h ≠ 0`), extremal eigenvalues
     `eigenvalues₀ 0 = ‖R_k‖_F / √2` and `eigenvalues₀ (2(h + 1) - 1) = -‖R_k‖_F / √2`, and
     canonical spectral radius `(Matrix.isHermitian_iff_isSymm.mpr _).spectralRadius = ‖R_k‖_F / √2`
     (as well as `spectralRadius ℝ` and `spectralRadius ℂ`).
3. **Concrete moving-window witnesses**:
   - `h = 0` (`harmonicWindowFourMat` window step `k = 4 → 5` at frequency `π / 3`), verifying
     preservation of eigenvalues `3 / 2` and `5 / 2`, determinant, trace, and condition number
     `5 / 3`, alongside rank-two update eigenvalues `±√3 / 2`.
   - `h = 1` (4-dimensional harmonic regressor at frequencies `(π / 2, π / 2)`), verifying that `0`
     is a multiplicity-2 eigenvalue of `R_k` alongside `±‖R_k‖_F / √2 = ±2`.

## Main declarations

- `Papers.arxiv_2302_08868.det_windowShiftMatrix`,
  `Papers.arxiv_2302_08868.windowInfoMatrix_succ_charpoly`,
  `Papers.arxiv_2302_08868.windowInfoMatrix_charpoly_eq`,
  `Papers.arxiv_2302_08868.windowInfoMatrix_spectrum_eq`,
  `Papers.arxiv_2302_08868.windowInfoMatrix_eigenvalues₀_eq`,
  `Papers.arxiv_2302_08868.windowInfoMatrix_minEigenvalue_eq`,
  `Papers.arxiv_2302_08868.windowInfoMatrix_maxEigenvalue_eq`,
  `Papers.arxiv_2302_08868.windowInfoMatrix_det_eq`,
  `Papers.arxiv_2302_08868.windowInfoMatrix_trace_eq`,
  `Papers.arxiv_2302_08868.windowInfoMatrix_spectralCond_eq`.
- `Papers.arxiv_2302_08868.charpoly_vecMulVec_sub_vecMulVec`,
  `Papers.arxiv_2302_08868.windowRankTwoUpdate_charpoly`,
  `Papers.arxiv_2302_08868.windowRankTwoUpdate_charpoly_factored`,
  `Papers.arxiv_2302_08868.windowRankTwoUpdate_mem_spectrum_iff`,
  `Papers.arxiv_2302_08868.windowRankTwoUpdate_eigenvalues₀_extremal`,
  `Papers.arxiv_2302_08868.windowRankTwoUpdate_minEigenvalue`,
  `Papers.arxiv_2302_08868.windowRankTwoUpdate_maxEigenvalue`,
  `Papers.arxiv_2302_08868.spectralRadius_windowRankTwoUpdate`,
  `Papers.arxiv_2302_08868.spectralRadius_real_windowRankTwoUpdate`,
  `Papers.arxiv_2302_08868.spectralRadius_complex_windowRankTwoUpdate`.
- `Papers.arxiv_2302_08868.exists_harmonicWindowFourMat_step_eigenvalue_preservation`,
  `Papers.arxiv_2302_08868.exists_rankTwoUpdate_zero_eigenvalue_witness`.

## Source correspondence

- `ifacconf_10.tex`, Section 4 (*Properties of the Moving Window*,
  lines 324–335):
  - Lemma (lines 327–328): `det_windowShiftMatrix`, `windowInfoMatrix_succ_charpoly`,
    `windowInfoMatrix_charpoly_eq`, `windowInfoMatrix_spectrum_eq`,
    `windowInfoMatrix_eigenvalues₀_eq`, `windowInfoMatrix_minEigenvalue_eq`,
    `windowInfoMatrix_maxEigenvalue_eq`, `windowInfoMatrix_det_eq`, `windowInfoMatrix_trace_eq`,
    `windowInfoMatrix_spectralCond_eq` (alongside `windowInfoMatrix_posDef_of_initial` in
    `RecursiveUpdate`).
  - Proof (lines 329–332): `charpoly_vecMulVec_sub_vecMulVec`, `windowRankTwoUpdate_charpoly`,
    `windowRankTwoUpdate_charpoly_factored`, `windowRankTwoUpdate_mem_spectrum_iff`,
    `windowRankTwoUpdate_eigenvalues₀_extremal`, `windowRankTwoUpdate_minEigenvalue`,
    `windowRankTwoUpdate_maxEigenvalue`, `spectralRadius_windowRankTwoUpdate`,
    `spectralRadius_real_windowRankTwoUpdate`, `spectralRadius_complex_windowRankTwoUpdate`.

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2302_08868

/-! ### 1. Orthogonal Shift Determinant and Spectral Invariance of `A_k` -/

section WindowInfoInvariance

private def shiftProdEquiv (h : ℕ) : Fin 2 × Fin (h + 1) ≃ Fin (2 * (h + 1)) where
  toFun p := ⟨2 * p.2.val + p.1.val, by omega⟩
  invFun i :=
    (⟨i.val % 2, Nat.mod_lt _ two_pos⟩, ⟨i.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩)
  left_inv p := by ext <;> dsimp <;> omega
  right_inv i := by ext; dsimp; omega

private noncomputable def rotBlock (h : ℕ) (q : Fin (h + 1) → ℝ) (r : Fin (h + 1)) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![Real.cos (q r), -Real.sin (q r)], ![Real.sin (q r), Real.cos (q r)]]

private lemma submatrix_windowShiftMatrix_eq_blockDiagonal (h : ℕ) (q : Fin (h + 1) → ℝ) :
    (windowShiftMatrix h q).submatrix (shiftProdEquiv h) (shiftProdEquiv h) =
      Matrix.blockDiagonal (rotBlock h q) := by
  ext ⟨a, r₁⟩ ⟨b, r₂⟩
  rw [Matrix.submatrix_apply]
  rcases eq_or_ne r₁ r₂ with rfl | hr
  · rw [Matrix.blockDiagonal_apply_eq]
    fin_cases a <;> fin_cases b <;>
      simp [shiftProdEquiv, rotBlock, windowShiftMatrix_two_mul_two_mul,
        windowShiftMatrix_two_mul_two_mul_add_one, windowShiftMatrix_two_mul_add_one_two_mul,
        windowShiftMatrix_two_mul_add_one_two_mul_add_one]
  · rw [Matrix.blockDiagonal_apply_ne _ _ _ hr]
    refine windowShiftMatrix_of_div_ne h q ?_
    have hrval : r₁.val ≠ r₂.val := fun hv ↦ hr (Fin.ext hv)
    dsimp [shiftProdEquiv]
    omega

/-- The orthogonal time-shift matrix `windowShiftMatrix h q` has determinant `1`
(`windowShiftMatrix h q ∈ SO(2(h + 1))`). -/
theorem det_windowShiftMatrix (h : ℕ) (q : Fin (h + 1) → ℝ) :
    (windowShiftMatrix h q).det = 1 := by
  rw [← Matrix.det_submatrix_equiv_self (shiftProdEquiv h),
    submatrix_windowShiftMatrix_eq_blockDiagonal, Matrix.det_blockDiagonal]
  refine Finset.prod_eq_one fun r _ ↦ ?_
  rw [rotBlock, Matrix.det_fin_two_of]
  nlinarith [Real.cos_sq_add_sin_sq (q r)]

/-- One-step characteristic polynomial invariance of the moving-window information matrix:
`charpoly(A_k) = charpoly(A_{k - 1})` for `w + 1 ≤ k`. -/
theorem windowInfoMatrix_succ_charpoly (h : ℕ) (q : Fin (h + 1) → ℝ)
    {w k : ℕ} (hk : w + 1 ≤ k) :
    (windowInfoMatrix h q w k).charpoly = (windowInfoMatrix h q w (k - 1)).charpoly := by
  rw [windowInfoMatrix_succ_eq_conj h q hk,
    Matrix.charpoly_mul_comm (windowShiftMatrix h q * windowInfoMatrix h q w (k - 1))
      (windowShiftMatrix h q)ᵀ,
    ← mul_assoc, windowShiftMatrix_transpose_mul_self h q, one_mul]

/-- Characteristic polynomial invariance along the moving window:
`charpoly(A_k) = charpoly(A_w)` for all `w ≤ k`. -/
theorem windowInfoMatrix_charpoly_eq (h : ℕ) (q : Fin (h + 1) → ℝ)
    {w k : ℕ} (hk : w ≤ k) :
    (windowInfoMatrix h q w k).charpoly = (windowInfoMatrix h q w w).charpoly := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [windowInfoMatrix_succ_charpoly h q (by omega), Nat.add_sub_cancel, ih]

/-- Real spectrum invariance along the moving window:
`spectrum ℝ A_k = spectrum ℝ A_w` for all `w ≤ k`. -/
theorem windowInfoMatrix_spectrum_eq (h : ℕ) (q : Fin (h + 1) → ℝ)
    {w k : ℕ} (hk : w ≤ k) :
    spectrum ℝ (windowInfoMatrix h q w k) = spectrum ℝ (windowInfoMatrix h q w w) := by
  ext μ
  simp only [Matrix.mem_spectrum_iff_isRoot_charpoly, windowInfoMatrix_charpoly_eq h q hk]

/-- Ordered eigenvalue tuple invariance along the moving window:
`eigenvalues₀(A_k) = eigenvalues₀(A_w)` for all `w ≤ k`. -/
theorem windowInfoMatrix_eigenvalues₀_eq (h : ℕ) (q : Fin (h + 1) → ℝ)
    {w k : ℕ} (hk : w ≤ k) :
    (Matrix.isHermitian_iff_isSymm.mpr (windowInfoMatrix_isSymm h q w k)).eigenvalues₀ =
      (Matrix.isHermitian_iff_isSymm.mpr (windowInfoMatrix_isSymm h q w w)).eigenvalues₀ := by
  rw [← List.ofFn_inj,
    ← (Matrix.isHermitian_iff_isSymm.mpr
      (windowInfoMatrix_isSymm h q w k)).sort_roots_charpoly_eq_eigenvalues₀,
    ← (Matrix.isHermitian_iff_isSymm.mpr
      (windowInfoMatrix_isSymm h q w w)).sort_roots_charpoly_eq_eigenvalues₀,
    windowInfoMatrix_charpoly_eq h q hk]

/-- Smallest eigenvalue invariance along the moving window:
`λ_min(A_k) = λ_min(A_w)` for all `w ≤ k`. -/
theorem windowInfoMatrix_minEigenvalue_eq (h : ℕ) (q : Fin (h + 1) → ℝ)
    {w k : ℕ} (hk : w ≤ k) :
    (windowInfoMatrix_isSymm h q w k).minEigenvalue =
      (windowInfoMatrix_isSymm h q w w).minEigenvalue := by
  let hHk := Matrix.isHermitian_iff_isSymm.mpr (windowInfoMatrix_isSymm h q w k)
  let hHw := Matrix.isHermitian_iff_isSymm.mpr (windowInfoMatrix_isSymm h q w w)
  rw [show windowInfoMatrix_isSymm h q w k = hHk.isSymm from rfl,
    show windowInfoMatrix_isSymm h q w w = hHw.isSymm from rfl,
    isSymm_minEigenvalue_eq hHk, isSymm_minEigenvalue_eq hHw,
    Matrix.IsHermitian.minEigenvalue_eq_eigenvalues₀_last,
    Matrix.IsHermitian.minEigenvalue_eq_eigenvalues₀_last,
    windowInfoMatrix_eigenvalues₀_eq h q hk]

/-- Largest eigenvalue invariance along the moving window:
`λ_max(A_k) = λ_max(A_w)` for all `w ≤ k`. -/
theorem windowInfoMatrix_maxEigenvalue_eq (h : ℕ) (q : Fin (h + 1) → ℝ)
    {w k : ℕ} (hk : w ≤ k) :
    (windowInfoMatrix_isSymm h q w k).maxEigenvalue =
      (windowInfoMatrix_isSymm h q w w).maxEigenvalue := by
  let hHk := Matrix.isHermitian_iff_isSymm.mpr (windowInfoMatrix_isSymm h q w k)
  let hHw := Matrix.isHermitian_iff_isSymm.mpr (windowInfoMatrix_isSymm h q w w)
  rw [show windowInfoMatrix_isSymm h q w k = hHk.isSymm from rfl,
    show windowInfoMatrix_isSymm h q w w = hHw.isSymm from rfl,
    isSymm_maxEigenvalue_eq hHk, isSymm_maxEigenvalue_eq hHw,
    Matrix.IsHermitian.maxEigenvalue_def, Matrix.IsHermitian.maxEigenvalue_def,
    windowInfoMatrix_eigenvalues₀_eq h q hk]

/-- Determinant invariance along the moving window:
`det(A_k) = det(A_w)` for all `w ≤ k`. -/
theorem windowInfoMatrix_det_eq (h : ℕ) (q : Fin (h + 1) → ℝ)
    {w k : ℕ} (hk : w ≤ k) :
    (windowInfoMatrix h q w k).det = (windowInfoMatrix h q w w).det := by
  rw [Matrix.det_eq_sign_charpoly_coeff, Matrix.det_eq_sign_charpoly_coeff,
    windowInfoMatrix_charpoly_eq h q hk]

/-- Trace invariance along the moving window:
`trace(A_k) = trace(A_w)` for all `w ≤ k`. -/
theorem windowInfoMatrix_trace_eq (h : ℕ) (q : Fin (h + 1) → ℝ)
    {w k : ℕ} (hk : w ≤ k) :
    (windowInfoMatrix h q w k).trace = (windowInfoMatrix h q w w).trace := by
  rw [Matrix.trace_eq_neg_charpoly_nextCoeff, Matrix.trace_eq_neg_charpoly_nextCoeff,
    windowInfoMatrix_charpoly_eq h q hk]

/-- Euclidean spectral condition number invariance along the moving window:
`κ₂(A_k) = κ₂(A_w)` for all `w ≤ k`. -/
theorem windowInfoMatrix_spectralCond_eq (h : ℕ) (q : Fin (h + 1) → ℝ)
    {w k : ℕ} (hle : w ≤ k)
    (hk : (windowInfoMatrix h q w k).PosDef)
    (hw0 : (windowInfoMatrix h q w w).PosDef) :
    hk.spectralCond = hw0.spectralCond := by
  rw [Matrix.PosDef.spectralCond_def, Matrix.PosDef.spectralCond_def,
    windowInfoMatrix_maxEigenvalue_eq h q hle,
    windowInfoMatrix_minEigenvalue_eq h q hle]

end WindowInfoInvariance

/-! ### 2. Characteristic Polynomial and Eigenvalues of the Rank-Two Update `R_k` -/

section RankTwoSpectrum

open scoped Matrix.Norms.Frobenius in
/-- Characteristic polynomial of an equal-norm symmetric rank-two difference `u uᵀ - v vᵀ` in
dimension `n ≥ 2`:
`(u uᵀ - v vᵀ).charpoly = X ^ (n - 2) * (X ^ 2 - C ((1 / 2) * ‖u uᵀ - v vᵀ‖_F ^ 2))`. -/
theorem charpoly_vecMulVec_sub_vecMulVec {n : ℕ} (hn : 2 ≤ n) (u v : Fin n → ℝ)
    (hnorm : dotProduct u u = dotProduct v v) :
    (Matrix.vecMulVec u u - Matrix.vecMulVec v v).charpoly =
      Polynomial.X ^ (n - 2) *
        (Polynomial.X ^ 2 -
          Polynomial.C ((1 / 2 : ℝ) *
            ‖Matrix.vecMulVec u u - Matrix.vecMulVec v v‖ ^ 2)) := by
  let U : Matrix (Fin n) (Fin 2) ℝ := Matrix.of fun i a ↦ if a = 0 then u i else v i
  let V : Matrix (Fin 2) (Fin n) ℝ := Matrix.of fun a j ↦ if a = 0 then u j else -v j
  have hUV : U * V = Matrix.vecMulVec u u - Matrix.vecMulVec v v := by
    ext i j
    simp only [U, V, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two, Fin.isValue,
      ↓reduceIte, Fin.reduceEq, Matrix.sub_apply, Matrix.vecMulVec_apply]
    ring
  have hVU00 : (V * U) 0 0 = dotProduct u u := by
    simp [V, U, Matrix.mul_apply, dotProduct]
  have hVU01 : (V * U) 0 1 = dotProduct u v := by
    simp [V, U, Matrix.mul_apply, dotProduct]
  have hVU10 : (V * U) 1 0 = -dotProduct u v := by
    simp [V, U, Matrix.mul_apply, dotProduct, Finset.sum_neg_distrib, mul_comm]
  have hVU11 : (V * U) 1 1 = -dotProduct u u := by
    rw [hnorm]
    simp [V, U, Matrix.mul_apply, dotProduct, neg_mul, Finset.sum_neg_distrib]
  have hVU_charpoly : (V * U).charpoly =
      Polynomial.X ^ 2 - Polynomial.C ((dotProduct u u) ^ 2 - (dotProduct u v) ^ 2) := by
    rw [Matrix.charpoly, Matrix.det_fin_two]
    have h00 : (V * U).charmatrix 0 0 = Polynomial.X - Polynomial.C (dotProduct u u) := by
      rw [Matrix.charmatrix_apply_eq, hVU00]
    have h11 : (V * U).charmatrix 1 1 = Polynomial.X + Polynomial.C (dotProduct u u) := by
      rw [Matrix.charmatrix_apply_eq, hVU11, map_neg, sub_neg_eq_add]
    have h01 : (V * U).charmatrix 0 1 = -Polynomial.C (dotProduct u v) := by
      rw [Matrix.charmatrix_apply_ne _ _ _ (by decide), hVU01]
    have h10 : (V * U).charmatrix 1 0 = Polynomial.C (dotProduct u v) := by
      rw [Matrix.charmatrix_apply_ne _ _ _ (by decide), hVU10, map_neg, neg_neg]
    rw [h00, h11, h01, h10, map_sub, map_pow, map_pow]
    ring
  have hfrob : (1 / 2 : ℝ) * ‖Matrix.vecMulVec u u - Matrix.vecMulVec v v‖ ^ 2 =
      (dotProduct u u) ^ 2 - (dotProduct u v) ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_sq]
    have h1 : (∑ i : Fin n, ∑ j : Fin n, (u i * u j) ^ 2) = (dotProduct u u) ^ 2 := by
      rw [sq, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have h2 : (∑ i : Fin n, ∑ j : Fin n, 2 * (u i * u j) * (v i * v j)) =
        2 * (dotProduct u v) ^ 2 := by
      rw [sq, dotProduct, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have h3 : (∑ i : Fin n, ∑ j : Fin n, (v i * v j) ^ 2) = (dotProduct v v) ^ 2 := by
      rw [sq, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hsum : (∑ i : Fin n, ∑ j : Fin n,
        (Matrix.vecMulVec u u - Matrix.vecMulVec v v) i j ^ 2) =
        (dotProduct u u) ^ 2 - 2 * (dotProduct u v) ^ 2 + (dotProduct v v) ^ 2 := by
      simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, sub_sq, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, h1, h2, h3]
    rw [hsum, ← hnorm]
    ring
  rw [← hUV, Matrix.charpoly_mul_comm_of_le U V (by simp [hn]),
    Fintype.card_fin, Fintype.card_fin, hVU_charpoly, ← hfrob, hUV]

open scoped Matrix.Norms.Frobenius in
/-- Characteristic polynomial of the moving-window rank-two update `R_k`:
`charpoly(R_k) = X ^ (2 * h) * (X ^ 2 - C ((1 / 2) * ‖R_k‖_F ^ 2))`. -/
theorem windowRankTwoUpdate_charpoly (h : ℕ) (q : Fin (h + 1) → ℝ) (w k : ℕ) :
    (windowRankTwoUpdate h q w k).charpoly =
      Polynomial.X ^ (2 * h) *
        (Polynomial.X ^ 2 -
          Polynomial.C ((1 / 2 : ℝ) * ‖windowRankTwoUpdate h q w k‖ ^ 2)) := by
  have hnorm : dotProduct (harmonicRegressorVec h q k) (harmonicRegressorVec h q k) =
      dotProduct (harmonicRegressorVec h q (k - w)) (harmonicRegressorVec h q (k - w)) := by
    rw [dotProduct_harmonicRegressorVec_self, dotProduct_harmonicRegressorVec_self]
  have hdim : 2 * (h + 1) - 2 = 2 * h := by omega
  rw [windowRankTwoUpdate_def,
    charpoly_vecMulVec_sub_vecMulVec (n := 2 * (h + 1)) (by omega) _ _ hnorm, hdim]

open scoped Matrix.Norms.Frobenius in
/-- Completely factored characteristic polynomial of `R_k`:
`charpoly(R_k) = X ^ (2 * h) * (X - C (‖R_k‖_F / √2)) * (X + C (‖R_k‖_F / √2))`. -/
theorem windowRankTwoUpdate_charpoly_factored (h : ℕ) (q : Fin (h + 1) → ℝ) (w k : ℕ) :
    (windowRankTwoUpdate h q w k).charpoly =
      Polynomial.X ^ (2 * h) *
        (Polynomial.X -
          Polynomial.C (‖windowRankTwoUpdate h q w k‖ / Real.sqrt 2)) *
        (Polynomial.X +
          Polynomial.C (‖windowRankTwoUpdate h q w k‖ / Real.sqrt 2)) := by
  have hr2 : (‖windowRankTwoUpdate h q w k‖ / Real.sqrt 2) ^ 2 =
      (1 / 2 : ℝ) * ‖windowRankTwoUpdate h q w k‖ ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    ring
  rw [windowRankTwoUpdate_charpoly, ← hr2, map_pow]
  ring

open scoped Matrix.Norms.Frobenius in
/-- Complete characterization of the real spectrum of `R_k`:
`μ ∈ spectrum ℝ R_k` if and only if `μ = ±‖R_k‖_F / √2` or (`h ≠ 0` and `μ = 0`). -/
theorem windowRankTwoUpdate_mem_spectrum_iff (h : ℕ) (q : Fin (h + 1) → ℝ) (w k : ℕ)
    (μ : ℝ) :
    μ ∈ spectrum ℝ (windowRankTwoUpdate h q w k) ↔
      μ = ‖windowRankTwoUpdate h q w k‖ / Real.sqrt 2 ∨
      μ = -(‖windowRankTwoUpdate h q w k‖ / Real.sqrt 2) ∨
      (h ≠ 0 ∧ μ = 0) := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot,
    windowRankTwoUpdate_charpoly_factored]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
  by_cases hh : h = 0
  · subst hh
    simp
  · rw [pow_eq_zero_iff (by omega)]
    tauto

open scoped Matrix.Norms.Frobenius in
/-- The largest and smallest eigenvalues of `R_k` in its descending eigenvalue tuple `eigenvalues₀`
are `‖R_k‖_F / √2` and `-‖R_k‖_F / √2`, respectively. -/
theorem windowRankTwoUpdate_eigenvalues₀_extremal (h : ℕ) (q : Fin (h + 1) → ℝ) (w k : ℕ) :
    (Matrix.isHermitian_iff_isSymm.mpr (windowRankTwoUpdate_isSymm h q w k)).eigenvalues₀
        ⟨0, by simp⟩ =
      ‖windowRankTwoUpdate h q w k‖ / Real.sqrt 2 ∧
    (Matrix.isHermitian_iff_isSymm.mpr (windowRankTwoUpdate_isSymm h q w k)).eigenvalues₀
        ⟨2 * (h + 1) - 1, by simp⟩ =
      -(‖windowRankTwoUpdate h q w k‖ / Real.sqrt 2) := by
  set R := windowRankTwoUpdate h q w k
  set hH := Matrix.isHermitian_iff_isSymm.mpr (windowRankTwoUpdate_isSymm h q w k)
  set r := ‖R‖ / Real.sqrt 2
  have hr_nonneg : 0 ≤ r := div_nonneg (norm_nonneg R) (Real.sqrt_nonneg 2)
  let e : Fin (Fintype.card (Fin (2 * (h + 1)))) ≃ Fin (2 * (h + 1)) :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (2 * (h + 1)))))
  have hbound : ∀ i : Fin (Fintype.card (Fin (2 * (h + 1)))),
      -r ≤ hH.eigenvalues₀ i ∧ hH.eigenvalues₀ i ≤ r := by
    intro i
    have hmem : hH.eigenvalues₀ i ∈ spectrum ℝ R := by
      have hi : hH.eigenvalues (e i) = hH.eigenvalues₀ i := by
        change hH.eigenvalues₀ (e.symm (e i)) = hH.eigenvalues₀ i
        rw [e.symm_apply_apply]
      rw [← hi]
      exact hH.eigenvalues_mem_spectrum_real (e i)
    rw [windowRankTwoUpdate_mem_spectrum_iff] at hmem
    rcases hmem with hpos | hneg | ⟨_, hzero⟩
    · rw [hpos]
      exact ⟨by linarith, le_rfl⟩
    · rw [hneg]
      exact ⟨le_rfl, by linarith⟩
    · rw [hzero]
      exact ⟨by linarith, hr_nonneg⟩
  have hmem_pos : r ∈ spectrum ℝ R :=
    (windowRankTwoUpdate_mem_spectrum_iff h q w k r).mpr (Or.inl rfl)
  have hmem_neg : -r ∈ spectrum ℝ R :=
    (windowRankTwoUpdate_mem_spectrum_iff h q w k (-r)).mpr (Or.inr (Or.inl rfl))
  rw [hH.spectrum_real_eq_range_eigenvalues] at hmem_pos hmem_neg
  obtain ⟨j_pos, hj_pos⟩ := hmem_pos
  obtain ⟨j_neg, hj_neg⟩ := hmem_neg
  let idx0 : Fin (Fintype.card (Fin (2 * (h + 1)))) := ⟨0, by simp⟩
  let idxLast : Fin (Fintype.card (Fin (2 * (h + 1)))) := ⟨2 * (h + 1) - 1, by simp⟩
  have hmax_le : hH.eigenvalues₀ idx0 ≤ r := (hbound idx0).2
  have hle_max : r ≤ hH.eigenvalues₀ idx0 := by
    have h0le : idx0 ≤ e.symm j_pos := Fin.zero_le _
    have hant := hH.eigenvalues₀_antitone h0le
    have heq : hH.eigenvalues₀ (e.symm j_pos) = r := hj_pos
    linarith
  have hneg_le_min : -r ≤ hH.eigenvalues₀ idxLast := (hbound idxLast).1
  have hmin_le_neg : hH.eigenvalues₀ idxLast ≤ -r := by
    have hle_last : e.symm j_neg ≤ idxLast := by
      change (e.symm j_neg).val ≤ 2 * (h + 1) - 1
      have hlt := (e.symm j_neg).isLt
      have hcard : Fintype.card (Fin (2 * (h + 1))) = 2 * (h + 1) := Fintype.card_fin _
      omega
    have hant := hH.eigenvalues₀_antitone hle_last
    have heq : hH.eigenvalues₀ (e.symm j_neg) = -r := hj_neg
    linarith
  exact ⟨le_antisymm hmax_le hle_max, le_antisymm hmin_le_neg hneg_le_min⟩

open scoped Matrix.Norms.Frobenius in
/-- The largest eigenvalue `λ_max(R_k)` of the rank-two update `R_k` equals `‖R_k‖_F / √2`. -/
theorem windowRankTwoUpdate_maxEigenvalue (h : ℕ) (q : Fin (h + 1) → ℝ) (w k : ℕ) :
    (windowRankTwoUpdate_isSymm h q w k).maxEigenvalue =
      ‖windowRankTwoUpdate h q w k‖ / Real.sqrt 2 := by
  let hH := Matrix.isHermitian_iff_isSymm.mpr (windowRankTwoUpdate_isSymm h q w k)
  rw [show windowRankTwoUpdate_isSymm h q w k = hH.isSymm from rfl,
    isSymm_maxEigenvalue_eq hH, Matrix.IsHermitian.maxEigenvalue_def]
  exact (windowRankTwoUpdate_eigenvalues₀_extremal h q w k).1

open scoped Matrix.Norms.Frobenius in
/-- The smallest eigenvalue `λ_min(R_k)` of the rank-two update `R_k` equals `-‖R_k‖_F / √2`. -/
theorem windowRankTwoUpdate_minEigenvalue (h : ℕ) (q : Fin (h + 1) → ℝ) (w k : ℕ) :
    (windowRankTwoUpdate_isSymm h q w k).minEigenvalue =
      -(‖windowRankTwoUpdate h q w k‖ / Real.sqrt 2) := by
  let hH := Matrix.isHermitian_iff_isSymm.mpr (windowRankTwoUpdate_isSymm h q w k)
  rw [show windowRankTwoUpdate_isSymm h q w k = hH.isSymm from rfl,
    isSymm_minEigenvalue_eq hH, Matrix.IsHermitian.minEigenvalue_eq_eigenvalues₀_last]
  simpa only [Fintype.card_fin] using (windowRankTwoUpdate_eigenvalues₀_extremal h q w k).2

open scoped Matrix.Norms.Frobenius in
/-- The Hermitian spectral radius of `R_k` equals `‖R_k‖_F / √2`. -/
theorem spectralRadius_windowRankTwoUpdate (h : ℕ) (q : Fin (h + 1) → ℝ) (w k : ℕ) :
    (Matrix.isHermitian_iff_isSymm.mpr (windowRankTwoUpdate_isSymm h q w k)).spectralRadius =
      ‖windowRankTwoUpdate h q w k‖ / Real.sqrt 2 := by
  rw [isSymm_spectralRadius_eq_max (windowRankTwoUpdate_isSymm h q w k),
    windowRankTwoUpdate_minEigenvalue, windowRankTwoUpdate_maxEigenvalue, abs_neg,
    abs_of_nonneg (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg 2)), max_self]

open scoped Matrix.Norms.Frobenius in
/-- The real algebra spectral radius `spectralRadius ℝ R_k` equals
`ENNReal.ofReal (‖R_k‖_F / √2)`. -/
theorem spectralRadius_real_windowRankTwoUpdate (h : ℕ) (q : Fin (h + 1) → ℝ) (w k : ℕ) :
    spectralRadius ℝ (windowRankTwoUpdate h q w k) =
      ENNReal.ofReal (‖windowRankTwoUpdate h q w k‖ / Real.sqrt 2) := by
  rw [spectralRadius_real_of_isSymm (windowRankTwoUpdate_isSymm h q w k),
    spectralRadius_windowRankTwoUpdate]

open scoped Matrix.Norms.Frobenius in
/-- The complex algebra spectral radius `spectralRadius ℂ (R_k.map Complex.ofReal)` equals
`ENNReal.ofReal (‖R_k‖_F / √2)`. -/
theorem spectralRadius_complex_windowRankTwoUpdate (h : ℕ) (q : Fin (h + 1) → ℝ) (w k : ℕ) :
    spectralRadius ℂ ((windowRankTwoUpdate h q w k).map Complex.ofReal) =
      ENNReal.ofReal (‖windowRankTwoUpdate h q w k‖ / Real.sqrt 2) := by
  rw [spectralRadius_complex_of_isSymm (windowRankTwoUpdate_isSymm h q w k),
    spectralRadius_windowRankTwoUpdate]

end RankTwoSpectrum

/-! ### 3. Concrete Witnesses on `h = 0` and `h = 1` -/

section ConcreteWitnesses

private lemma isSymm_minEigenvalue_congr {I : Type*} [Fintype I] {A B : Matrix I I ℝ}
    (hAB : A = B) (hA : A.IsSymm) (hB : B.IsSymm) :
    hA.minEigenvalue = hB.minEigenvalue := by
  subst hAB
  rfl

private lemma isSymm_maxEigenvalue_congr {I : Type*} [Fintype I] {A B : Matrix I I ℝ}
    (hAB : A = B) (hA : A.IsSymm) (hB : B.IsSymm) :
    hA.maxEigenvalue = hB.maxEigenvalue := by
  subst hAB
  rfl

open scoped Matrix.Norms.Frobenius in
/-- Concrete `h = 0` moving-window witness (`harmonicWindowFourMat`, `q = π / 3`, `w = 4`, step
`k = 4 → 5`): verifies that `A_5` preserves the characteristic polynomial, determinant `15 / 4`,
trace `4`, eigenvalues `3 / 2` and `5 / 2`, and spectral condition number `5 / 3` of `A_4`, while
the rank-two update `R_5` has eigenvalues `±‖R_5‖_F / √2 = ±√3 / 2`. -/
theorem exists_harmonicWindowFourMat_step_eigenvalue_preservation :
    let q : Fin 1 → ℝ := fun _ ↦ Real.pi / 3
    windowInfoMatrix 0 q 4 4 = harmonicWindowFourMat ∧
    (windowInfoMatrix 0 q 4 5).charpoly = (windowInfoMatrix 0 q 4 4).charpoly ∧
    (windowInfoMatrix_isSymm 0 q 4 4).minEigenvalue = 3 / 2 ∧
    (windowInfoMatrix_isSymm 0 q 4 4).maxEigenvalue = 5 / 2 ∧
    (windowInfoMatrix_isSymm 0 q 4 5).minEigenvalue = 3 / 2 ∧
    (windowInfoMatrix_isSymm 0 q 4 5).maxEigenvalue = 5 / 2 ∧
    spectrum ℝ (windowInfoMatrix 0 q 4 5) = {3 / 2, 5 / 2} ∧
    (windowInfoMatrix 0 q 4 5).det = 15 / 4 ∧
    (windowInfoMatrix 0 q 4 4).det = 15 / 4 ∧
    (windowInfoMatrix 0 q 4 5).trace = 4 ∧
    (windowInfoMatrix 0 q 4 4).trace = 4 ∧
    (∃ (hk5 : (windowInfoMatrix 0 q 4 5).PosDef) (hk4 : (windowInfoMatrix 0 q 4 4).PosDef),
      hk5.spectralCond = 5 / 3 ∧ hk4.spectralCond = 5 / 3) ∧
    ‖windowRankTwoUpdate 0 q 4 5‖ / Real.sqrt 2 = Real.sqrt 3 / 2 ∧
    spectrum ℝ (windowRankTwoUpdate 0 q 4 5) = {Real.sqrt 3 / 2, -(Real.sqrt 3 / 2)} := by
  dsimp only
  set q : Fin 1 → ℝ := fun _ ↦ Real.pi / 3
  have h4_eq : windowInfoMatrix 0 q 4 4 = harmonicWindowFourMat :=
    windowInfoMatrix_pi_div_three_four_eq
  have hchar : (windowInfoMatrix 0 q 4 5).charpoly = (windowInfoMatrix 0 q 4 4).charpoly :=
    windowInfoMatrix_charpoly_eq 0 q (by decide)
  have hmin4 : (windowInfoMatrix_isSymm 0 q 4 4).minEigenvalue = 3 / 2 :=
    (isSymm_minEigenvalue_congr h4_eq (windowInfoMatrix_isSymm 0 q 4 4)
      harmonicWindowFourMat_posDef.isHermitian.isSymm).trans
      harmonicWindowFourMat_minEigenvalue
  have hmax4 : (windowInfoMatrix_isSymm 0 q 4 4).maxEigenvalue = 5 / 2 :=
    (isSymm_maxEigenvalue_congr h4_eq (windowInfoMatrix_isSymm 0 q 4 4)
      harmonicWindowFourMat_posDef.isHermitian.isSymm).trans
      harmonicWindowFourMat_maxEigenvalue
  have hmin5 : (windowInfoMatrix_isSymm 0 q 4 5).minEigenvalue = 3 / 2 :=
    (windowInfoMatrix_minEigenvalue_eq 0 q (by decide)).trans hmin4
  have hmax5 : (windowInfoMatrix_isSymm 0 q 4 5).maxEigenvalue = 5 / 2 :=
    (windowInfoMatrix_maxEigenvalue_eq 0 q (by decide)).trans hmax4
  have h4_char : harmonicWindowFourMat.charpoly =
      (Polynomial.X - Polynomial.C (3 / 2 : ℝ)) * (Polynomial.X - Polynomial.C (5 / 2 : ℝ)) := by
    rw [Matrix.charpoly, Matrix.det_fin_two]
    have h00 : harmonicWindowFourMat.charmatrix 0 0 = Polynomial.X - Polynomial.C (7 / 4 : ℝ) := by
      rw [Matrix.charmatrix_apply_eq, harmonicWindowFourMat_zero_zero]
    have h11 : harmonicWindowFourMat.charmatrix 1 1 = Polynomial.X - Polynomial.C (9 / 4 : ℝ) := by
      rw [Matrix.charmatrix_apply_eq, harmonicWindowFourMat_one_one]
    have h01 : harmonicWindowFourMat.charmatrix 0 1 = -Polynomial.C (Real.sqrt 3 / 4) := by
      rw [Matrix.charmatrix_apply_ne _ _ _ (by decide), harmonicWindowFourMat_zero_one]
    have h10 : harmonicWindowFourMat.charmatrix 1 0 = -Polynomial.C (Real.sqrt 3 / 4) := by
      rw [Matrix.charmatrix_apply_ne _ _ _ (by decide), harmonicWindowFourMat_one_zero]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have htr : (7 / 4 : ℝ) + 9 / 4 = 3 / 2 + 5 / 2 := by norm_num
    have hdet : (7 / 4 : ℝ) * (9 / 4) - Real.sqrt 3 / 4 * (Real.sqrt 3 / 4) =
        (3 / 2 : ℝ) * (5 / 2) := by
      rw [show Real.sqrt 3 / 4 * (Real.sqrt 3 / 4) = Real.sqrt 3 ^ 2 / 16 by ring, hsq3]
      norm_num
    rw [h00, h11, h01, h10]
    calc (Polynomial.X - Polynomial.C (7 / 4 : ℝ)) * (Polynomial.X - Polynomial.C (9 / 4 : ℝ)) -
          -Polynomial.C (Real.sqrt 3 / 4) * -Polynomial.C (Real.sqrt 3 / 4)
        = Polynomial.X ^ 2 - Polynomial.C ((7 / 4 : ℝ) + 9 / 4) * Polynomial.X +
            Polynomial.C ((7 / 4 : ℝ) * (9 / 4) - Real.sqrt 3 / 4 * (Real.sqrt 3 / 4)) := by
          simp only [map_add, map_sub, map_mul]
          ring
      _ = Polynomial.X ^ 2 - Polynomial.C ((3 / 2 : ℝ) + 5 / 2) * Polynomial.X +
            Polynomial.C ((3 / 2 : ℝ) * (5 / 2)) := by
          rw [htr, hdet]
      _ = (Polynomial.X - Polynomial.C (3 / 2 : ℝ)) *
            (Polynomial.X - Polynomial.C (5 / 2 : ℝ)) := by
          simp only [map_add, map_mul]
          ring
  have hspec5 : spectrum ℝ (windowInfoMatrix 0 q 4 5) = {3 / 2, 5 / 2} := by
    ext μ
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, hchar, h4_eq, h4_char]
    simp [mul_eq_zero, sub_eq_zero]
  have hdet4 : (windowInfoMatrix 0 q 4 4).det = 15 / 4 := by
    rw [h4_eq, Matrix.det_fin_two, harmonicWindowFourMat_zero_zero,
      harmonicWindowFourMat_one_one, harmonicWindowFourMat_zero_one,
      harmonicWindowFourMat_one_zero]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rw [show Real.sqrt 3 / 4 * (Real.sqrt 3 / 4) = Real.sqrt 3 ^ 2 / 16 by ring, hsq3]
    norm_num
  have hdet5 : (windowInfoMatrix 0 q 4 5).det = 15 / 4 :=
    (windowInfoMatrix_det_eq 0 q (by decide)).trans hdet4
  have htr4 : (windowInfoMatrix 0 q 4 4).trace = 4 := by
    rw [h4_eq, Matrix.trace, Fin.sum_univ_two]
    simp only [Matrix.diag_apply, harmonicWindowFourMat_zero_zero, harmonicWindowFourMat_one_one]
    norm_num
  have htr5 : (windowInfoMatrix 0 q 4 5).trace = 4 :=
    (windowInfoMatrix_trace_eq 0 q (by decide)).trans htr4
  have hk4 : (windowInfoMatrix 0 q 4 4).PosDef := by
    rw [h4_eq]
    exact harmonicWindowFourMat_posDef
  have hk5 : (windowInfoMatrix 0 q 4 5).PosDef := by
    rw [windowInfoMatrix_succ_eq_conj 0 q (by decide)]
    have hstar : (windowShiftMatrix 0 q)ᵀ = star (windowShiftMatrix 0 q) := by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [show 5 - 1 = 4 by decide, hstar]
    exact (Matrix.IsUnit.posDef_star_right_conjugate_iff (isUnit_windowShiftMatrix 0 q)).mpr hk4
  have hcond4 : hk4.spectralCond = 5 / 3 := by
    rw [Matrix.PosDef.spectralCond_def]
    change (windowInfoMatrix_isSymm 0 q 4 4).maxEigenvalue /
        (windowInfoMatrix_isSymm 0 q 4 4).minEigenvalue = 5 / 3
    rw [hmax4, hmin4]
    norm_num
  have hcond5 : hk5.spectralCond = 5 / 3 :=
    (windowInfoMatrix_spectralCond_eq 0 q (by decide) hk5 hk4).trans hcond4
  have hc1 : Real.cos (Real.pi / 3 * ((5 - 4 : ℕ) : ℝ)) = 1 / 2 := by
    norm_num [Real.cos_pi_div_three]
  have hs1 : Real.sin (Real.pi / 3 * ((5 - 4 : ℕ) : ℝ)) = Real.sqrt 3 / 2 := by
    norm_num [Real.sin_pi_div_three]
  have hc5 : Real.cos (Real.pi / 3 * ((5 : ℕ) : ℝ)) = 1 / 2 := by
    rw [show Real.pi / 3 * ((5 : ℕ) : ℝ) = 2 * Real.pi - Real.pi / 3 by ring,
      Real.cos_two_pi_sub, Real.cos_pi_div_three]
  have hs5 : Real.sin (Real.pi / 3 * ((5 : ℕ) : ℝ)) = -(Real.sqrt 3 / 2) := by
    rw [show Real.pi / 3 * ((5 : ℕ) : ℝ) = 2 * Real.pi - Real.pi / 3 by ring,
      Real.sin_two_pi_sub, Real.sin_pi_div_three]
  have hφ0 (m : ℕ) : harmonicRegressorVec 0 q m 0 = Real.cos (Real.pi / 3 * (m : ℝ)) :=
    harmonicRegressorVec_two_mul 0 q m 0
  have hφ1 (m : ℕ) : harmonicRegressorVec 0 q m 1 = Real.sin (Real.pi / 3 * (m : ℝ)) :=
    harmonicRegressorVec_two_mul_add_one 0 q m 0
  have hfrobSq : ‖windowRankTwoUpdate 0 q 4 5‖ ^ 2 = 3 / 2 := by
    rw [frobenius_norm_sq_eq_sum_sq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [windowRankTwoUpdate_apply, hφ0, hφ1, hc1, hs1, hc5, hs5]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    calc (1 / 2 * (1 / 2) - 1 / 2 * (1 / 2)) ^ 2 +
          (1 / 2 * -(Real.sqrt 3 / 2) - 1 / 2 * (Real.sqrt 3 / 2)) ^ 2 +
          ((-(Real.sqrt 3 / 2) * (1 / 2) - Real.sqrt 3 / 2 * (1 / 2)) ^ 2 +
            (-(Real.sqrt 3 / 2) * -(Real.sqrt 3 / 2) -
              Real.sqrt 3 / 2 * (Real.sqrt 3 / 2)) ^ 2)
        = Real.sqrt 3 ^ 2 / 2 := by ring
      _ = 3 / 2 := by rw [hsq3]
  have hr_eq : ‖windowRankTwoUpdate 0 q 4 5‖ / Real.sqrt 2 = Real.sqrt 3 / 2 := by
    have hnorm : ‖windowRankTwoUpdate 0 q 4 5‖ = Real.sqrt (3 / 2) := by
      rw [← hfrobSq, Real.sqrt_sq (norm_nonneg _)]
    rw [hnorm]
    have hpos2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    rw [div_eq_iff hpos2.ne']
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hprod : Real.sqrt ((Real.sqrt 3 / 2 * Real.sqrt 2) ^ 2) = Real.sqrt (3 / 2) := by
      congr 1
      calc (Real.sqrt 3 / 2 * Real.sqrt 2) ^ 2
          = Real.sqrt 3 ^ 2 * Real.sqrt 2 ^ 2 / 4 := by ring
        _ = 3 / 2 := by rw [hsq3, hsq2]; norm_num
    rw [Real.sqrt_sq (by positivity)] at hprod
    exact hprod.symm
  have hspecR : spectrum ℝ (windowRankTwoUpdate 0 q 4 5) =
      {Real.sqrt 3 / 2, -(Real.sqrt 3 / 2)} := by
    ext μ
    rw [windowRankTwoUpdate_mem_spectrum_iff, hr_eq]
    simp
  exact ⟨h4_eq, hchar, hmin4, hmax4, hmin5, hmax5, hspec5, hdet5, hdet4, htr5, htr4,
    ⟨hk5, hk4, hcond5, hcond4⟩, hr_eq, hspecR⟩

open scoped Matrix.Norms.Frobenius in
/-- Concrete `h = 1` rank-two update witness (`q = (π / 2, π / 2)`, `w = 3`, `k = 4`): verifies
that `‖R_4‖_F / √2 = 2 ≠ 0`, `spectrum ℝ R_4 = {2, -2, 0}`, and `R_4` has `0` as a multiplicity-2
eigenvalue (`eigenvalues₀ = (2, 0, 0, -2)`) alongside `±‖R_4‖_F / √2 = ±2` and explicit null
eigenvector `(1, 0, -1, 0)`. -/
theorem exists_rankTwoUpdate_zero_eigenvalue_witness :
    let q : Fin 2 → ℝ := fun _ ↦ Real.pi / 2
    let R := windowRankTwoUpdate 1 q 3 4
    let hH := Matrix.isHermitian_iff_isSymm.mpr (windowRankTwoUpdate_isSymm 1 q 3 4)
    ‖R‖ / Real.sqrt 2 = 2 ∧
    (0 : ℝ) ∈ spectrum ℝ R ∧
    (2 : ℝ) ∈ spectrum ℝ R ∧
    (-2 : ℝ) ∈ spectrum ℝ R ∧
    spectrum ℝ R = {2, -2, 0} ∧
    hH.eigenvalues₀ ⟨0, by decide⟩ = 2 ∧
    hH.eigenvalues₀ ⟨1, by decide⟩ = 0 ∧
    hH.eigenvalues₀ ⟨2, by decide⟩ = 0 ∧
    hH.eigenvalues₀ ⟨3, by decide⟩ = -2 ∧
    (∃ v : Fin 4 → ℝ, v ≠ 0 ∧ R *ᵥ v = 0) := by
  dsimp only
  set q : Fin 2 → ℝ := fun _ ↦ Real.pi / 2
  set R := windowRankTwoUpdate 1 q 3 4
  set hH := Matrix.isHermitian_iff_isSymm.mpr (windowRankTwoUpdate_isSymm 1 q 3 4)
  have hc4 : Real.cos (Real.pi / 2 * ((4 : ℕ) : ℝ)) = 1 := by
    rw [show Real.pi / 2 * ((4 : ℕ) : ℝ) = 2 * Real.pi by ring, Real.cos_two_pi]
  have hs4 : Real.sin (Real.pi / 2 * ((4 : ℕ) : ℝ)) = 0 := by
    rw [show Real.pi / 2 * ((4 : ℕ) : ℝ) = 2 * Real.pi by ring, Real.sin_two_pi]
  have hc1 : Real.cos (Real.pi / 2 * ((4 - 3 : ℕ) : ℝ)) = 0 := by
    norm_num [Real.cos_pi_div_two]
  have hs1 : Real.sin (Real.pi / 2 * ((4 - 3 : ℕ) : ℝ)) = 1 := by
    norm_num [Real.sin_pi_div_two]
  have hφ4_0 : harmonicRegressorVec 1 q 4 0 = 1 := by
    change harmonicRegressorVec 1 q 4 ⟨2 * (0 : Fin 2).val, by omega⟩ = 1
    rw [harmonicRegressorVec_two_mul, hc4]
  have hφ4_1 : harmonicRegressorVec 1 q 4 1 = 0 := by
    change harmonicRegressorVec 1 q 4 ⟨2 * (0 : Fin 2).val + 1, by omega⟩ = 0
    rw [harmonicRegressorVec_two_mul_add_one, hs4]
  have hφ4_2 : harmonicRegressorVec 1 q 4 2 = 1 := by
    change harmonicRegressorVec 1 q 4 ⟨2 * (1 : Fin 2).val, by omega⟩ = 1
    rw [harmonicRegressorVec_two_mul, hc4]
  have hφ4_3 : harmonicRegressorVec 1 q 4 3 = 0 := by
    change harmonicRegressorVec 1 q 4 ⟨2 * (1 : Fin 2).val + 1, by omega⟩ = 0
    rw [harmonicRegressorVec_two_mul_add_one, hs4]
  have hφ1_0 : harmonicRegressorVec 1 q (4 - 3) 0 = 0 := by
    change harmonicRegressorVec 1 q (4 - 3) ⟨2 * (0 : Fin 2).val, by omega⟩ = 0
    rw [harmonicRegressorVec_two_mul, hc1]
  have hφ1_1 : harmonicRegressorVec 1 q (4 - 3) 1 = 1 := by
    change harmonicRegressorVec 1 q (4 - 3) ⟨2 * (0 : Fin 2).val + 1, by omega⟩ = 1
    rw [harmonicRegressorVec_two_mul_add_one, hs1]
  have hφ1_2 : harmonicRegressorVec 1 q (4 - 3) 2 = 0 := by
    change harmonicRegressorVec 1 q (4 - 3) ⟨2 * (1 : Fin 2).val, by omega⟩ = 0
    rw [harmonicRegressorVec_two_mul, hc1]
  have hφ1_3 : harmonicRegressorVec 1 q (4 - 3) 3 = 1 := by
    change harmonicRegressorVec 1 q (4 - 3) ⟨2 * (1 : Fin 2).val + 1, by omega⟩ = 1
    rw [harmonicRegressorVec_two_mul_add_one, hs1]
  have hfrobSq : ‖R‖ ^ 2 = 8 := by
    rw [frobenius_norm_sq_eq_sum_sq]
    change (∑ i : Fin 4, ∑ j : Fin 4, R i j ^ 2) = 8
    simp only [Fin.sum_univ_four, R, windowRankTwoUpdate_apply, hφ4_0, hφ4_1, hφ4_2, hφ4_3,
      hφ1_0, hφ1_1, hφ1_2, hφ1_3]
    norm_num
  have hr_eq : ‖R‖ / Real.sqrt 2 = 2 := by
    have hnorm : ‖R‖ = Real.sqrt 8 := by
      rw [← hfrobSq, Real.sqrt_sq (norm_nonneg _)]
    rw [hnorm]
    have hpos2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    rw [div_eq_iff hpos2.ne']
    have h8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
      rw [show (8 : ℝ) = (2 * Real.sqrt 2) ^ 2 by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num, Real.sqrt_sq (by positivity)]
    exact h8
  have hspec : spectrum ℝ R = {2, -2, 0} := by
    ext μ
    rw [windowRankTwoUpdate_mem_spectrum_iff, hr_eq]
    simp
  have h0_mem : (0 : ℝ) ∈ spectrum ℝ R := by rw [hspec]; simp
  have h2_mem : (2 : ℝ) ∈ spectrum ℝ R := by rw [hspec]; simp
  have hm2_mem : (-2 : ℝ) ∈ spectrum ℝ R := by rw [hspec]; simp
  have hext := windowRankTwoUpdate_eigenvalues₀_extremal 1 q 3 4
  have heig0 : hH.eigenvalues₀ ⟨0, by decide⟩ = 2 := by
    simpa [hH, R, hr_eq] using hext.1
  have heig3 : hH.eigenvalues₀ ⟨3, by decide⟩ = -2 := by
    simpa [hH, R, hr_eq] using hext.2
  have hchar : R.charpoly =
      Polynomial.X ^ 2 * (Polynomial.X - Polynomial.C 2) * (Polynomial.X - Polynomial.C (-2)) := by
    rw [show R = windowRankTwoUpdate 1 q 3 4 from rfl, windowRankTwoUpdate_charpoly, hfrobSq]
    have hfour : (1 / 2 : ℝ) * 8 = 4 := by norm_num
    rw [hfour]
    simp only [map_neg, map_ofNat]
    ring
  have hroots : R.charpoly.roots =
      Multiset.replicate 2 (0 : ℝ) + {(2 : ℝ)} + {(-2 : ℝ)} := by
    have hne1 : Polynomial.X ^ 2 * (Polynomial.X - Polynomial.C (2 : ℝ)) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 Polynomial.X_ne_zero) (Polynomial.X_sub_C_ne_zero 2)
    have hne2 : Polynomial.X - Polynomial.C (-2 : ℝ) ≠ 0 := Polynomial.X_sub_C_ne_zero (-2)
    rw [hchar, Polynomial.roots_mul (mul_ne_zero hne1 hne2), Polynomial.roots_mul hne1,
      Polynomial.roots_pow, Polynomial.roots_X, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
      Multiset.nsmul_singleton]
  have hmap_roots : Multiset.map hH.eigenvalues₀ Finset.univ.val = R.charpoly.roots :=
    hH.roots_charpoly_eq_eigenvalues₀.symm
  have hcount : Multiset.count (0 : ℝ) (Multiset.map hH.eigenvalues₀ Finset.univ.val) = 2 := by
    rw [hmap_roots, hroots, Multiset.count_add, Multiset.count_add, Multiset.count_replicate_self]
    simp
  have heig12 : hH.eigenvalues₀ ⟨1, by decide⟩ = 0 ∧ hH.eigenvalues₀ ⟨2, by decide⟩ = 0 := by
    let f : Fin 4 ≃ Fin (Fintype.card (Fin (2 * (1 + 1)))) :=
      Equiv.cast (congrArg Fin (Fintype.card_fin 4).symm)
    have huniv : (Finset.univ : Finset (Fin (Fintype.card (Fin (2 * (1 + 1)))))).val =
        Multiset.map f (Finset.univ : Finset (Fin 4)).val :=
      (congrArg Finset.val (Finset.map_univ_equiv f)).symm
    have huniv4 : (Finset.univ : Finset (Fin 4)).val =
        (0 : Fin 4) ::ₘ (1 : Fin 4) ::ₘ (2 : Fin 4) ::ₘ (3 : Fin 4) ::ₘ 0 := rfl
    rw [huniv, huniv4, Multiset.map_map, Multiset.map_cons, Multiset.map_cons,
      Multiset.map_cons, Multiset.map_cons, Multiset.map_zero] at hcount
    have hf0 : (hH.eigenvalues₀ ∘ f) 0 = 2 := heig0
    have hf3 : (hH.eigenvalues₀ ∘ f) 3 = -2 := heig3
    rw [Multiset.count_cons_of_ne (by rw [hf0]; norm_num)] at hcount
    have h1 : (hH.eigenvalues₀ ∘ f) 1 = 0 := by
      by_contra hne
      rw [Multiset.count_cons_of_ne (Ne.symm hne), Multiset.count_cons,
        Multiset.count_cons_of_ne (by rw [hf3]; norm_num), Multiset.count_zero] at hcount
      split_ifs at hcount <;> omega
    have h2 : (hH.eigenvalues₀ ∘ f) 2 = 0 := by
      by_contra hne
      rw [Multiset.count_cons, Multiset.count_cons_of_ne (Ne.symm hne),
        Multiset.count_cons_of_ne (by rw [hf3]; norm_num), Multiset.count_zero] at hcount
      split_ifs at hcount <;> omega
    exact ⟨h1, h2⟩
  refine ⟨hr_eq, h0_mem, h2_mem, hm2_mem, hspec, heig0, heig12.1, heig12.2, heig3,
    ![1, 0, -1, 0], ?_, ?_⟩
  · intro hv0
    have h0 : (![1, 0, -1, 0] : Fin 4 → ℝ) 0 = 0 := congrFun hv0 0
    norm_num at h0
  · ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, windowRankTwoUpdate_apply,
        hφ4_0, hφ4_1, hφ4_2, hφ4_3, hφ1_0, hφ1_1, hφ1_2, hφ1_3]

end ConcreteWitnesses

end Papers.arxiv_2302_08868
