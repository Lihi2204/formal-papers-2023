module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anindya Bijoy Das, Aditya Ramamoorthy,
   David J. Love, Christopher G. Brinton, "Distributed Matrix Computations with Low-weight
   Encodings", arXiv:2301.12685 (v3), https://arxiv.org/abs/2301.12685v3. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Copula.Measure
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2301_12685.CyclicWindow
public import Papers.arxiv_2301_12685.RandomCoefficients
public import Papers.arxiv_2301_12685.WorkerClasses

import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Tactic.Ring
import Papers.arxiv_2301_12685.RearrangedClasses
import Papers.arxiv_2301_12685.WorkerRearrangement

/-!
# Homogeneous Low-Weight Cyclic Distributed Matrix-Matrix Multiplication

This module formalizes Section IV-A of Anindya Bijoy Das, Aditya
Ramamoorthy, David J. Love, and Christopher G. Brinton, *"Distributed Matrix Computations with
Low-weight Encodings"* (`arXiv:2301.12685v3`), proved under standard Lean axioms.

Building on `Papers.arxiv_2301_12685.WorkerClasses`, we formalize Algorithm 2 bilinear encoding,
worker evaluation, masked system matrix, and linear decoding; Theorem 2 perfect matchings,
row-wise factorized `(R_A, R_B)` realizations, universal and finite-grid Schwartz-Zippel encodings,
almost-sure straggler resilience under atomless product measures on `ℝ` (together with a concrete
`[0, 1]` uniform witness), Remark 6 weight-swap symmetry and the WLOG transpose extension for
`s ≤ max k_A k_B`; and Example 3 / Figure 3.

## Main declarations

* `matMatEncodedA`, `matMatEncodedB`, `workerMatMatOutput`, `matMatSystemMatrix`,
  `workerMatMatOutput_eq_sum_support`, `workerMatMatOutput_eq_sum`, `decodeMatMatBlock`,
  `decodeMatMatMatrix`, `matmat_straggler_resilience_recovery`, `matmat_full_matrix_recovery`:
  cyclic matrix-matrix encoding, worker evaluation, masked bilinear system matrix, and block
  and full matrix recovery.
* `exists_matmat_matching`, `matMatMatchingSystemMatrix`, `matMatMatchingRA`, `matMatMatchingRB`,
  `matMatSystemMatrix_matching_eq`, `exists_matmat_factorized_isUnit_det`: Hall matchings and
  row-wise factorized `(R_A, R_B)` realizations with unit (`±1`) submatrix determinant.
* `thm_matmat_exists_universal_encoding`, `thm_matmat_exists_grid_encoding`,
  `thm_matmat_ae_straggler_resilience`, `thm_matmat_ae_straggler_resilience_unitInterval`,
  `thm_matmat_unitInterval_witness`, `thm_matmat_exists_universal_encoding_of_unordered_weights`,
  `thm_matmat_exists_universal_encoding_of_s_le_max`: universal, finite-grid, and almost-sure
  resilience over `ℝ` with exact supports, full `(assembleBlockCols A)^T * assembleBlockCols B`
  recovery, least threshold `k_A * k_B`, and WLOG weight/transpose reductions.
* `example3_matmat_n27`: `27`-worker scheme (`k_A = 6, k_B = 4, s = 3, ω_A = ω_B = 2`) matching
  Example 3 and Figure 3.

## Source correspondence

* `\label{Alg:New_matmat}` (Algorithm 2) -> `matMatEncodedA`, `matMatEncodedB`,
  `workerMatMatOutput`, `matMatSystemMatrix`, `matMatSystemMatrix_eq_zero_of_notMem`,
  `workerMatMatOutput_eq_sum_support`, `workerMatMatOutput_eq_sum`, `decodeMatMatBlock`,
  `decodeMatMatMatrix`, `matmat_straggler_resilience_recovery`, `matmat_full_matrix_recovery`.
* `\label{thm:matmat}` (Theorem 2) -> `exists_matmat_matching`, `matMatMatchingSystemMatrix`,
  `det_matMatMatchingSystemMatrix_submatrix`, `isUnit_det_matMatMatchingSystemMatrix_submatrix`,
  `matMatMatchingRA`, `matMatMatchingRB`, `matMatSystemMatrix_matching_eq`,
  `exists_matmat_factorized_isUnit_det`, `thm_matmat_exists_universal_encoding`,
  `thm_matmat_exists_grid_encoding`, `thm_matmat_ae_straggler_resilience`,
  `thm_matmat_ae_straggler_resilience_unitInterval`, `thm_matmat_unitInterval_witness`,
  `thm_matmat_exists_universal_encoding_of_unordered_weights`,
  `thm_matmat_exists_universal_encoding_of_s_le_max`.
* `\label{ex:matmat}`, `\label{fig:matmat27}` (Example 3, Figure 3) -> `example3_matmat_n27`.

## Formalization Notes

* Algorithm 2 (`longer_version_for_arxiv.tex`, line 598) prints `γ_A = 1 / k_B` for the second
  storage fraction instead of `γ_B = 1 / k_B` (logged in `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2301_12685

open MeasureTheory
open scoped BigOperators

/-! ### Section IV-A: Algorithm 2 Encoding, System Matrix & Decoding -/

/-- Encoded `A`-submatrix `∑_{u ∈ matMatSupportA w} R_A w u • A u` assigned to worker `w`. -/
def matMatEncodedA {R : Type*} [CommRing R] {t r_A : ℕ} (k_A k_B s ω_A : ℕ) [NeZero k_A]
    (A : Fin k_A → Matrix (Fin t) (Fin r_A) R) (R_A : Matrix (Fin (k_A * k_B + s)) (Fin k_A) R)
    (w : Fin (k_A * k_B + s)) : Matrix (Fin t) (Fin r_A) R :=
  ∑ u ∈ matMatSupportA k_A k_B s ω_A w, R_A w u • A u
/-- Definitional expansion of `matMatEncodedA`. -/
theorem matMatEncodedA_def {R : Type*} [CommRing R] {t r_A : ℕ} (k_A k_B s ω_A : ℕ) [NeZero k_A]
    (A : Fin k_A → Matrix (Fin t) (Fin r_A) R) (R_A : Matrix (Fin (k_A * k_B + s)) (Fin k_A) R)
    (w : Fin (k_A * k_B + s)) : matMatEncodedA k_A k_B s ω_A A R_A w =
      ∑ u ∈ matMatSupportA k_A k_B s ω_A w, R_A w u • A u := by rfl

/-- Encoded `B`-submatrix `∑_{v ∈ matMatSupportB w} R_B w v • B v` assigned to worker `w`. -/
def matMatEncodedB {R : Type*} [CommRing R] {t w_B : ℕ} (k_A k_B s ω_B : ℕ) [NeZero k_B]
    (B : Fin k_B → Matrix (Fin t) (Fin w_B) R) (R_B : Matrix (Fin (k_A * k_B + s)) (Fin k_B) R)
    (w : Fin (k_A * k_B + s)) : Matrix (Fin t) (Fin w_B) R :=
  ∑ v ∈ matMatSupportB k_A k_B s ω_B w, R_B w v • B v
/-- Definitional expansion of `matMatEncodedB`. -/
theorem matMatEncodedB_def {R : Type*} [CommRing R] {t w_B : ℕ} (k_A k_B s ω_B : ℕ) [NeZero k_B]
    (B : Fin k_B → Matrix (Fin t) (Fin w_B) R) (R_B : Matrix (Fin (k_A * k_B + s)) (Fin k_B) R)
    (w : Fin (k_A * k_B + s)) : matMatEncodedB k_A k_B s ω_B B R_B w =
      ∑ v ∈ matMatSupportB k_A k_B s ω_B w, R_B w v • B v := by rfl

/-- Local matrix-matrix product `(matMatEncodedA w)^T * matMatEncodedB w` computed by worker `w`. -/
def workerMatMatOutput {R : Type*} [CommRing R] {t r_A w_B : ℕ}
    (k_A k_B s ω_A ω_B : ℕ) [NeZero k_A] [NeZero k_B]
    (A : Fin k_A → Matrix (Fin t) (Fin r_A) R) (B : Fin k_B → Matrix (Fin t) (Fin w_B) R)
    (R_A : Matrix (Fin (k_A * k_B + s)) (Fin k_A) R)
    (R_B : Matrix (Fin (k_A * k_B + s)) (Fin k_B) R) (w : Fin (k_A * k_B + s)) :
    Matrix (Fin r_A) (Fin w_B) R :=
  (matMatEncodedA k_A k_B s ω_A A R_A w).transpose * matMatEncodedB k_A k_B s ω_B B R_B w
/-- Definitional expansion of `workerMatMatOutput`. -/
theorem workerMatMatOutput_def {R : Type*} [CommRing R] {t r_A w_B : ℕ}
    (k_A k_B s ω_A ω_B : ℕ) [NeZero k_A] [NeZero k_B]
    (A : Fin k_A → Matrix (Fin t) (Fin r_A) R) (B : Fin k_B → Matrix (Fin t) (Fin w_B) R)
    (R_A : Matrix (Fin (k_A * k_B + s)) (Fin k_A) R)
    (R_B : Matrix (Fin (k_A * k_B + s)) (Fin k_B) R) (w : Fin (k_A * k_B + s)) :
    workerMatMatOutput k_A k_B s ω_A ω_B A B R_A R_B w =
      (matMatEncodedA k_A k_B s ω_A A R_A w).transpose *
        matMatEncodedB k_A k_B s ω_B B R_B w := by rfl

/-- Masked `(k_A * k_B + s) × (k_A × k_B)` bilinear system matrix with entry `(w, (u, v))` equal to
`R_A w u * R_B w v` on `matMatUnknownSupport k_A k_B s ω_A ω_B w` and `0` outside. -/
def matMatSystemMatrix {R : Type*} [CommRing R] (k_A k_B s ω_A ω_B : ℕ) [NeZero k_A] [NeZero k_B]
    (R_A : Matrix (Fin (k_A * k_B + s)) (Fin k_A) R)
    (R_B : Matrix (Fin (k_A * k_B + s)) (Fin k_B) R) :
    Matrix (Fin (k_A * k_B + s)) (Fin k_A × Fin k_B) R :=
  Matrix.of fun w p ↦
    if p ∈ matMatUnknownSupport k_A k_B s ω_A ω_B w then R_A w p.1 * R_B w p.2 else 0
/-- Definitional expansion of `matMatSystemMatrix`. -/
theorem matMatSystemMatrix_def {R : Type*} [CommRing R]
    (k_A k_B s ω_A ω_B : ℕ) [NeZero k_A] [NeZero k_B]
    (R_A : Matrix (Fin (k_A * k_B + s)) (Fin k_A) R)
    (R_B : Matrix (Fin (k_A * k_B + s)) (Fin k_B) R) :
    matMatSystemMatrix k_A k_B s ω_A ω_B R_A R_B = Matrix.of fun w p ↦
      if p ∈ matMatUnknownSupport k_A k_B s ω_A ω_B w then R_A w p.1 * R_B w p.2 else 0 := by rfl
/-- Entrywise evaluation of `matMatSystemMatrix`. -/
@[simp, grind =] theorem matMatSystemMatrix_apply {R : Type*} [CommRing R]
    (k_A k_B s ω_A ω_B : ℕ) [NeZero k_A] [NeZero k_B]
    (R_A : Matrix (Fin (k_A * k_B + s)) (Fin k_A) R)
    (R_B : Matrix (Fin (k_A * k_B + s)) (Fin k_B) R)
    (w : Fin (k_A * k_B + s)) (p : Fin k_A × Fin k_B) :
    matMatSystemMatrix k_A k_B s ω_A ω_B R_A R_B w p =
      if p ∈ matMatUnknownSupport k_A k_B s ω_A ω_B w then R_A w p.1 * R_B w p.2 else 0 := by rfl

/-- Outside `matMatUnknownSupport k_A k_B s ω_A ω_B w`, entry `(w, p)` of `matMatSystemMatrix`
vanishes. -/
theorem matMatSystemMatrix_eq_zero_of_notMem {R : Type*} [CommRing R]
    (k_A k_B s ω_A ω_B : ℕ) [NeZero k_A] [NeZero k_B]
    (R_A : Matrix (Fin (k_A * k_B + s)) (Fin k_A) R)
    (R_B : Matrix (Fin (k_A * k_B + s)) (Fin k_B) R)
    (w : Fin (k_A * k_B + s)) (p : Fin k_A × Fin k_B)
    (hp : p ∉ matMatUnknownSupport k_A k_B s ω_A ω_B w) :
    matMatSystemMatrix k_A k_B s ω_A ω_B R_A R_B w p = 0 := by simp [hp]

/-- Expansion of worker `w`'s local product at `(row, col)` as a bilinear combination of the
uncoded block products `(A u)^T * B v` over `(u, v) ∈ matMatUnknownSupport k_A k_B s ω_A ω_B w`. -/
theorem workerMatMatOutput_eq_sum_support {R : Type*} [CommRing R] {t r_A w_B : ℕ}
    (k_A k_B s ω_A ω_B : ℕ) [NeZero k_A] [NeZero k_B]
    (A : Fin k_A → Matrix (Fin t) (Fin r_A) R) (B : Fin k_B → Matrix (Fin t) (Fin w_B) R)
    (R_A : Matrix (Fin (k_A * k_B + s)) (Fin k_A) R)
    (R_B : Matrix (Fin (k_A * k_B + s)) (Fin k_B) R)
    (w : Fin (k_A * k_B + s)) (row : Fin r_A) (col : Fin w_B) :
    workerMatMatOutput k_A k_B s ω_A ω_B A B R_A R_B w row col =
      ∑ p ∈ matMatUnknownSupport k_A k_B s ω_A ω_B w,
        (R_A w p.1 * R_B w p.2) * ((A p.1).transpose * B p.2) row col := by
  simp only [workerMatMatOutput_def, matMatEncodedA_def, matMatEncodedB_def,
    matMatUnknownSupport_def, Matrix.mul_apply, Matrix.transpose_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.sum_product]
  trans ∑ idx : Fin t, ∑ u ∈ matMatSupportA k_A k_B s ω_A w,
    ∑ v ∈ matMatSupportB k_A k_B s ω_B w, (R_A w u * R_B w v) * (A u idx row * B v idx col)
  · refine Finset.sum_congr rfl fun idx _ ↦ ?_; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_; ring
  · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← Finset.mul_sum]

/-- Entrywise expansion of worker `w`'s output over all `p : Fin k_A × Fin k_B` weighted by row `w`
of `matMatSystemMatrix`. -/
theorem workerMatMatOutput_eq_sum {R : Type*} [CommRing R] {t r_A w_B : ℕ}
    (k_A k_B s ω_A ω_B : ℕ) [NeZero k_A] [NeZero k_B]
    (A : Fin k_A → Matrix (Fin t) (Fin r_A) R) (B : Fin k_B → Matrix (Fin t) (Fin w_B) R)
    (R_A : Matrix (Fin (k_A * k_B + s)) (Fin k_A) R)
    (R_B : Matrix (Fin (k_A * k_B + s)) (Fin k_B) R)
    (w : Fin (k_A * k_B + s)) (row : Fin r_A) (col : Fin w_B) :
    workerMatMatOutput k_A k_B s ω_A ω_B A B R_A R_B w row col =
      ∑ p : Fin k_A × Fin k_B,
        matMatSystemMatrix k_A k_B s ω_A ω_B R_A R_B w p *
          ((A p.1).transpose * B p.2) row col := by
  rw [workerMatMatOutput_eq_sum_support]
  simp only [matMatSystemMatrix_apply, ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]

/-- Central-node linear decoding operator recovering the `p`-th block-matrix product
`(A p.1)^T * B p.2` from `k_A * k_B` surviving worker outputs `Y` via `(M.submatrix e id)⁻¹`. -/
noncomputable def decodeMatMatBlock {R : Type*} [CommRing R] {r_A w_B k_A k_B s : ℕ}
    (M : Matrix (Fin (k_A * k_B + s)) (Fin k_A × Fin k_B) R)
    (e : (Fin k_A × Fin k_B) ↪ Fin (k_A * k_B + s))
    (Y : (Fin k_A × Fin k_B) → Matrix (Fin r_A) (Fin w_B) R)
    (p : Fin k_A × Fin k_B) : Matrix (Fin r_A) (Fin w_B) R :=
  Matrix.of fun row col ↦ ((M.submatrix e id)⁻¹.mulVec (fun q ↦ Y q row col)) p
/-- Definitional expansion of `decodeMatMatBlock`. -/
theorem decodeMatMatBlock_def {R : Type*} [CommRing R] {r_A w_B k_A k_B s : ℕ}
    (M : Matrix (Fin (k_A * k_B + s)) (Fin k_A × Fin k_B) R)
    (e : (Fin k_A × Fin k_B) ↪ Fin (k_A * k_B + s))
    (Y : (Fin k_A × Fin k_B) → Matrix (Fin r_A) (Fin w_B) R) (p : Fin k_A × Fin k_B) :
    decodeMatMatBlock M e Y p =
      Matrix.of fun row col ↦ ((M.submatrix e id)⁻¹.mulVec (fun q ↦ Y q row col)) p := by rfl
/-- Entrywise evaluation of `decodeMatMatBlock` at `(row, col)`. -/
@[simp, grind =] theorem decodeMatMatBlock_apply {R : Type*} [CommRing R] {r_A w_B k_A k_B s : ℕ}
    (M : Matrix (Fin (k_A * k_B + s)) (Fin k_A × Fin k_B) R)
    (e : (Fin k_A × Fin k_B) ↪ Fin (k_A * k_B + s))
    (Y : (Fin k_A × Fin k_B) → Matrix (Fin r_A) (Fin w_B) R)
    (p : Fin k_A × Fin k_B) (row : Fin r_A) (col : Fin w_B) :
    decodeMatMatBlock M e Y p row col =
      ((M.submatrix e id)⁻¹.mulVec (fun q ↦ Y q row col)) p := by rfl

/-- Full `(k_A * r_A) × (k_B * w_B)` product assembled by the central node from decoded blocks. -/
noncomputable def decodeMatMatMatrix {R : Type*} [CommRing R] {r_A w_B k_A k_B s : ℕ}
    (M : Matrix (Fin (k_A * k_B + s)) (Fin k_A × Fin k_B) R)
    (e : (Fin k_A × Fin k_B) ↪ Fin (k_A * k_B + s))
    (Y : (Fin k_A × Fin k_B) → Matrix (Fin r_A) (Fin w_B) R) :
    Matrix (Fin k_A × Fin r_A) (Fin k_B × Fin w_B) R :=
  Matrix.of fun ur vc ↦ decodeMatMatBlock M e Y (ur.1, vc.1) ur.2 vc.2
/-- Definitional expansion of `decodeMatMatMatrix`. -/
theorem decodeMatMatMatrix_def {R : Type*} [CommRing R] {r_A w_B k_A k_B s : ℕ}
    (M : Matrix (Fin (k_A * k_B + s)) (Fin k_A × Fin k_B) R)
    (e : (Fin k_A × Fin k_B) ↪ Fin (k_A * k_B + s))
    (Y : (Fin k_A × Fin k_B) → Matrix (Fin r_A) (Fin w_B) R) :
    decodeMatMatMatrix M e Y =
      Matrix.of fun ur vc ↦ decodeMatMatBlock M e Y (ur.1, vc.1) ur.2 vc.2 := by rfl
/-- Entrywise evaluation of `decodeMatMatMatrix`. -/
@[simp, grind =] theorem decodeMatMatMatrix_apply {R : Type*} [CommRing R]
    {r_A w_B k_A k_B s : ℕ} (M : Matrix (Fin (k_A * k_B + s)) (Fin k_A × Fin k_B) R)
    (e : (Fin k_A × Fin k_B) ↪ Fin (k_A * k_B + s))
    (Y : (Fin k_A × Fin k_B) → Matrix (Fin r_A) (Fin w_B) R)
    (ur : Fin k_A × Fin r_A) (vc : Fin k_B × Fin w_B) :
    decodeMatMatMatrix M e Y ur vc = decodeMatMatBlock M e Y (ur.1, vc.1) ur.2 vc.2 := by rfl

/-- Exact blockwise recovery from any `k_A * k_B` surviving workers: whenever the surviving-worker
submatrix `(matMatSystemMatrix k_A k_B s ω_A ω_B R_A R_B).submatrix e id` has unit determinant,
`decodeMatMatBlock` recovers every pairwise block product `(A p.1)^T * B p.2`. -/
theorem matmat_straggler_resilience_recovery {R : Type*} [CommRing R]
    {t r_A w_B k_A k_B s ω_A ω_B : ℕ} [NeZero k_A] [NeZero k_B]
    (A : Fin k_A → Matrix (Fin t) (Fin r_A) R) (B : Fin k_B → Matrix (Fin t) (Fin w_B) R)
    (R_A : Matrix (Fin (k_A * k_B + s)) (Fin k_A) R)
    (R_B : Matrix (Fin (k_A * k_B + s)) (Fin k_B) R)
    (e : (Fin k_A × Fin k_B) ↪ Fin (k_A * k_B + s))
    (hdet : IsUnit ((matMatSystemMatrix k_A k_B s ω_A ω_B R_A R_B).submatrix e id).det)
    (p : Fin k_A × Fin k_B) :
    decodeMatMatBlock (matMatSystemMatrix k_A k_B s ω_A ω_B R_A R_B) e
      (fun q ↦ workerMatMatOutput k_A k_B s ω_A ω_B A B R_A R_B (e q)) p =
      (A p.1).transpose * B p.2 := by
  ext row col; rw [decodeMatMatBlock_apply]
  set M := matMatSystemMatrix k_A k_B s ω_A ω_B R_A R_B
  have hvec : (fun q : Fin k_A × Fin k_B ↦
      workerMatMatOutput k_A k_B s ω_A ω_B A B R_A R_B (e q) row col) =
      (M.submatrix e id).mulVec
        (fun p' : Fin k_A × Fin k_B ↦ ((A p'.1).transpose * B p'.2) row col) := by
    ext q; rw [workerMatMatOutput_eq_sum]; rfl
  rw [hvec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Full matrix-matrix product recovery: whenever the surviving-worker submatrix of
`matMatSystemMatrix k_A k_B s ω_A ω_B R_A R_B` has unit determinant, `decodeMatMatMatrix`
recovers the full product `(assembleBlockCols A)^T * assembleBlockCols B`. -/
theorem matmat_full_matrix_recovery {R : Type*} [CommRing R]
    {t r_A w_B k_A k_B s ω_A ω_B : ℕ} [NeZero k_A] [NeZero k_B]
    (A : Fin k_A → Matrix (Fin t) (Fin r_A) R) (B : Fin k_B → Matrix (Fin t) (Fin w_B) R)
    (R_A : Matrix (Fin (k_A * k_B + s)) (Fin k_A) R)
    (R_B : Matrix (Fin (k_A * k_B + s)) (Fin k_B) R)
    (e : (Fin k_A × Fin k_B) ↪ Fin (k_A * k_B + s))
    (hdet : IsUnit ((matMatSystemMatrix k_A k_B s ω_A ω_B R_A R_B).submatrix e id).det) :
    decodeMatMatMatrix (matMatSystemMatrix k_A k_B s ω_A ω_B R_A R_B) e
      (fun q ↦ workerMatMatOutput k_A k_B s ω_A ω_B A B R_A R_B (e q)) =
      (assembleBlockCols A).transpose * assembleBlockCols B := by
  ext ⟨u, row⟩ ⟨v, col⟩
  rw [decodeMatMatMatrix_apply, assembleBlockCols_transpose_mul,
    matmat_straggler_resilience_recovery A B R_A R_B e hdet (u, v)]

/-! ### Section IV-A: Theorem 2 — Perfect Matchings & Realizations -/

/-- Perfect matching existence for cyclic matrix-matrix supports: for `k_B ≤ k_A`, `s ≤ k_A`,
`1 < ω_A < k_A`, `1 < ω_B < k_B`, `ω_B ≤ ω_A`, `s < ω_A * ω_B`, and any `k_A * k_B` surviving
workers `e : (Fin k_A × Fin k_B) ↪ Fin (k_A * k_B + s)`, there exists a permutation
`σ : Equiv.Perm (Fin k_A × Fin k_B)` with `σ p ∈ matMatUnknownSupport k_A k_B s ω_A ω_B (e p)` for
every `p`. -/
theorem exists_matmat_matching {k_A k_B s ω_A ω_B : ℕ} [NeZero k_A] [NeZero k_B]
    (hk_AB : k_B ≤ k_A) (hs : s ≤ k_A) (hω_A_gt : 1 < ω_A) (hω_A_lt : ω_A < k_A)
    (hω_B_gt : 1 < ω_B) (hω_B_lt : ω_B < k_B) (hω_AB : ω_B ≤ ω_A) (hs_ω : s < ω_A * ω_B)
    (e : (Fin k_A × Fin k_B) ↪ Fin (k_A * k_B + s)) :
    ∃ σ : Equiv.Perm (Fin k_A × Fin k_B),
      ∀ p : Fin k_A × Fin k_B, σ p ∈ matMatUnknownSupport k_A k_B s ω_A ω_B (e p) := by
  let t : (Fin k_A × Fin k_B) → Finset (Fin k_A × Fin k_B) :=
    fun p ↦ matMatUnknownSupport k_A k_B s ω_A ω_B (e p)
  have hHall : ∀ A : Finset (Fin k_A × Fin k_B), A.card ≤ (A.biUnion t).card := fun A ↦ by
    have hcard : (A.map e).card ≤ k_A * k_B := by
      rw [Finset.card_map]
      exact (Finset.card_le_univ A).trans_eq (by simp [Fintype.card_prod])
    have hcond :=
      lemma_no_of_unknowns hk_AB hs hω_A_gt hω_A_lt hω_B_gt hω_B_lt hω_AB hs_ω (A.map e) hcard
    have hbi : (A.map e).biUnion (matMatUnknownSupport k_A k_B s ω_A ω_B) = A.biUnion t := by
      ext x; simp [t]
    rwa [Finset.card_map, hbi] at hcond
  obtain ⟨f, hfinj, hfmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hHall
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj), hfmem⟩

/-- Permutation-specialized `(k_A * k_B + s) × (k_A × k_B)` system matrix placing `1` at entry
`(e q, σ q)` for each `q : Fin k_A × Fin k_B` and `0` elsewhere. -/
def matMatMatchingSystemMatrix (R : Type*) [CommRing R] {k_A k_B s : ℕ}
    (e : (Fin k_A × Fin k_B) ↪ Fin (k_A * k_B + s)) (σ : Equiv.Perm (Fin k_A × Fin k_B)) :
    Matrix (Fin (k_A * k_B + s)) (Fin k_A × Fin k_B) R :=
  Matrix.of fun w p ↦ if ∃ q : Fin k_A × Fin k_B, e q = w ∧ σ q = p then 1 else 0

/-- Definitional expansion of `matMatMatchingSystemMatrix`. -/
theorem matMatMatchingSystemMatrix_def (R : Type*) [CommRing R] {k_A k_B s : ℕ}
    (e : (Fin k_A × Fin k_B) ↪ Fin (k_A * k_B + s)) (σ : Equiv.Perm (Fin k_A × Fin k_B)) :
    matMatMatchingSystemMatrix R e σ =
      Matrix.of fun w p ↦ if ∃ q : Fin k_A × Fin k_B, e q = w ∧ σ q = p then 1 else 0 := by rfl

/-- Determinant of the `(k_A × k_B) × (k_A × k_B)` surviving-worker submatrix of
`matMatMatchingSystemMatrix R e σ`, equal to the permutation sign `(Equiv.Perm.sign σ : R)`. -/
theorem det_matMatMatchingSystemMatrix_submatrix (R : Type*) [CommRing R] {k_A k_B s : ℕ}
    (e : (Fin k_A × Fin k_B) ↪ Fin (k_A * k_B + s)) (σ : Equiv.Perm (Fin k_A × Fin k_B)) :
    ((matMatMatchingSystemMatrix R e σ).submatrix e id).det = (Equiv.Perm.sign σ : R) := by
  have hsub : (matMatMatchingSystemMatrix R e σ).submatrix e id =
      (1 : Matrix (Fin k_A × Fin k_B) (Fin k_A × Fin k_B) R).submatrix σ id := by
    ext q p
    simp only [matMatMatchingSystemMatrix_def, Matrix.submatrix_apply, Matrix.of_apply, id_eq,
      e.injective.eq_iff, exists_eq_left, Matrix.one_apply]
  rw [hsub, Matrix.det_permute, Matrix.det_one, mul_one]

private lemma det_matMatMatchingSystemMatrix_eq_one_or_neg_one (R : Type*) [CommRing R]
    {k_A k_B s : ℕ} (e : (Fin k_A × Fin k_B) ↪ Fin (k_A * k_B + s))
    (σ : Equiv.Perm (Fin k_A × Fin k_B)) :
    ((matMatMatchingSystemMatrix R e σ).submatrix e id).det = 1 ∨
      ((matMatMatchingSystemMatrix R e σ).submatrix e id).det = -1 := by
  rw [det_matMatMatchingSystemMatrix_submatrix]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

/-- The surviving-worker submatrix of `matMatMatchingSystemMatrix R e σ` has unit determinant in
any commutative ring `R`. -/
theorem isUnit_det_matMatMatchingSystemMatrix_submatrix (R : Type*) [CommRing R] {k_A k_B s : ℕ}
    (e : (Fin k_A × Fin k_B) ↪ Fin (k_A * k_B + s)) (σ : Equiv.Perm (Fin k_A × Fin k_B)) :
    IsUnit ((matMatMatchingSystemMatrix R e σ).submatrix e id).det := by
  rcases det_matMatMatchingSystemMatrix_eq_one_or_neg_one R e σ with h | h
  · rw [h]; exact isUnit_one
  · rw [h]; exact IsUnit.neg isUnit_one

/-- Row-wise specialized `A`-encoding matrix placing `1` at `(e q, (σ q).1)` and `0` elsewhere. -/
def matMatMatchingRA (R : Type*) [CommRing R] {k_A k_B s : ℕ}
    (e : (Fin k_A × Fin k_B) ↪ Fin (k_A * k_B + s)) (σ : Equiv.Perm (Fin k_A × Fin k_B)) :
    Matrix (Fin (k_A * k_B + s)) (Fin k_A) R :=
  Matrix.of fun w u ↦ if ∃ q : Fin k_A × Fin k_B, e q = w ∧ (σ q).1 = u then 1 else 0
/-- Definitional expansion of `matMatMatchingRA`. -/
theorem matMatMatchingRA_def (R : Type*) [CommRing R] {k_A k_B s : ℕ}
    (e : (Fin k_A × Fin k_B) ↪ Fin (k_A * k_B + s)) (σ : Equiv.Perm (Fin k_A × Fin k_B)) :
    matMatMatchingRA R e σ =
      Matrix.of fun w u ↦ if ∃ q : Fin k_A × Fin k_B, e q = w ∧ (σ q).1 = u then 1 else 0 := by rfl
/-- When `σ q ∈ matMatUnknownSupport k_A k_B s ω_A ω_B (e q)` for all `q`, `matMatMatchingRA R e σ`
vanishes outside `matMatSupportA k_A k_B s ω_A`. -/
theorem matMatMatchingRA_eq_zero_of_notMem (R : Type*) [CommRing R]
    {k_A k_B s ω_A ω_B : ℕ} [NeZero k_A] [NeZero k_B]
    {e : (Fin k_A × Fin k_B) ↪ Fin (k_A * k_B + s)} {σ : Equiv.Perm (Fin k_A × Fin k_B)}
    (hσ : ∀ q : Fin k_A × Fin k_B, σ q ∈ matMatUnknownSupport k_A k_B s ω_A ω_B (e q))
    (w : Fin (k_A * k_B + s)) (u : Fin k_A) (hu : u ∉ matMatSupportA k_A k_B s ω_A w) :
    matMatMatchingRA R e σ w u = 0 := by
  rw [matMatMatchingRA_def, Matrix.of_apply, ite_eq_right_iff]
  rintro ⟨q, rfl, rfl⟩; exact False.elim (hu (mem_matMatUnknownSupport_iff.mp (hσ q)).1)

/-- Row-wise specialized `B`-encoding matrix placing `1` at `(e q, (σ q).2)` and `0` elsewhere. -/
def matMatMatchingRB (R : Type*) [CommRing R] {k_A k_B s : ℕ}
    (e : (Fin k_A × Fin k_B) ↪ Fin (k_A * k_B + s)) (σ : Equiv.Perm (Fin k_A × Fin k_B)) :
    Matrix (Fin (k_A * k_B + s)) (Fin k_B) R :=
  Matrix.of fun w v ↦ if ∃ q : Fin k_A × Fin k_B, e q = w ∧ (σ q).2 = v then 1 else 0
/-- Definitional expansion of `matMatMatchingRB`. -/
theorem matMatMatchingRB_def (R : Type*) [CommRing R] {k_A k_B s : ℕ}
    (e : (Fin k_A × Fin k_B) ↪ Fin (k_A * k_B + s)) (σ : Equiv.Perm (Fin k_A × Fin k_B)) :
    matMatMatchingRB R e σ =
      Matrix.of fun w v ↦ if ∃ q : Fin k_A × Fin k_B, e q = w ∧ (σ q).2 = v then 1 else 0 := by rfl
/-- When `σ q ∈ matMatUnknownSupport k_A k_B s ω_A ω_B (e q)` for all `q`, `matMatMatchingRB R e σ`
vanishes outside `matMatSupportB k_A k_B s ω_B`. -/
theorem matMatMatchingRB_eq_zero_of_notMem (R : Type*) [CommRing R]
    {k_A k_B s ω_A ω_B : ℕ} [NeZero k_A] [NeZero k_B]
    {e : (Fin k_A × Fin k_B) ↪ Fin (k_A * k_B + s)} {σ : Equiv.Perm (Fin k_A × Fin k_B)}
    (hσ : ∀ q : Fin k_A × Fin k_B, σ q ∈ matMatUnknownSupport k_A k_B s ω_A ω_B (e q))
    (w : Fin (k_A * k_B + s)) (v : Fin k_B) (hv : v ∉ matMatSupportB k_A k_B s ω_B w) :
    matMatMatchingRB R e σ w v = 0 := by
  rw [matMatMatchingRB_def, Matrix.of_apply, ite_eq_right_iff]
  rintro ⟨q, rfl, rfl⟩; exact False.elim (hv (mem_matMatUnknownSupport_iff.mp (hσ q)).2)

/-- Bilinear factorization of `matMatMatchingSystemMatrix R e σ`: because `e` is injective, each
surviving worker row `e q` has a single nonzero entry in `matMatMatchingRA R e σ` at `(σ q).1` and
a single nonzero entry in `matMatMatchingRB R e σ` at `(σ q).2`, so their masked outer product
equals `matMatMatchingSystemMatrix R e σ`. -/
theorem matMatSystemMatrix_matching_eq (R : Type*) [CommRing R]
    {k_A k_B s ω_A ω_B : ℕ} [NeZero k_A] [NeZero k_B]
    {e : (Fin k_A × Fin k_B) ↪ Fin (k_A * k_B + s)} {σ : Equiv.Perm (Fin k_A × Fin k_B)}
    (hσ : ∀ q : Fin k_A × Fin k_B, σ q ∈ matMatUnknownSupport k_A k_B s ω_A ω_B (e q)) :
    matMatSystemMatrix k_A k_B s ω_A ω_B (matMatMatchingRA R e σ) (matMatMatchingRB R e σ) =
      matMatMatchingSystemMatrix R e σ := by
  ext w p; rw [matMatSystemMatrix_apply, matMatMatchingRA_def, matMatMatchingRB_def,
    matMatMatchingSystemMatrix_def, Matrix.of_apply, Matrix.of_apply, Matrix.of_apply]
  by_cases hex : ∃ q : Fin k_A × Fin k_B, e q = w ∧ σ q = p
  · obtain ⟨q, rfl, rfl⟩ := hex
    have hp : σ q ∈ matMatUnknownSupport k_A k_B s ω_A ω_B (e q) := hσ q
    have h1 : ∃ q' : Fin k_A × Fin k_B, e q' = e q ∧ (σ q').1 = (σ q).1 := ⟨q, rfl, rfl⟩
    have h2 : ∃ q' : Fin k_A × Fin k_B, e q' = e q ∧ (σ q').2 = (σ q).2 := ⟨q, rfl, rfl⟩
    have h3 : ∃ q' : Fin k_A × Fin k_B, e q' = e q ∧ σ q' = σ q := ⟨q, rfl, rfl⟩
    simp only [hp, h1, h2, h3, ↓reduceIte, mul_one]
  · simp only [hex, ↓reduceIte]
    by_cases hp : p ∈ matMatUnknownSupport k_A k_B s ω_A ω_B w
    · simp only [hp, ↓reduceIte]; split_ifs with h1 h2
      · obtain ⟨q₁, hq₁w, hq₁1⟩ := h1; obtain ⟨q₂, hq₂w, hq₂2⟩ := h2
        have hq : q₁ = q₂ := e.injective (hq₁w.trans hq₂w.symm); subst hq
        exact False.elim (hex ⟨q₁, hq₁w, Prod.ext hq₁1 hq₂2⟩)
      · exact mul_zero _
      · exact zero_mul _
      · exact zero_mul _
    · simp only [hp, ↓reduceIte]

/-- Factorized nonsingular specialization over any commutative ring `R`: for any selection of
`k_A * k_B` surviving workers `e`, there exist encoding matrices `(R_A, R_B)` supported on
`matMatSupportA` and `matMatSupportB` whose bilinear system submatrix has determinant `1` or `-1`
(hence a unit in `R`). -/
theorem exists_matmat_factorized_isUnit_det (R : Type*) [CommRing R]
    {k_A k_B s ω_A ω_B : ℕ} [NeZero k_A] [NeZero k_B]
    (hk_AB : k_B ≤ k_A) (hs : s ≤ k_A) (hω_A_gt : 1 < ω_A) (hω_A_lt : ω_A < k_A)
    (hω_B_gt : 1 < ω_B) (hω_B_lt : ω_B < k_B) (hω_AB : ω_B ≤ ω_A) (hs_ω : s < ω_A * ω_B)
    (e : (Fin k_A × Fin k_B) ↪ Fin (k_A * k_B + s)) :
    ∃ (R_A : Matrix (Fin (k_A * k_B + s)) (Fin k_A) R)
      (R_B : Matrix (Fin (k_A * k_B + s)) (Fin k_B) R),
      (∀ w u, u ∉ matMatSupportA k_A k_B s ω_A w → R_A w u = 0) ∧
      (∀ w v, v ∉ matMatSupportB k_A k_B s ω_B w → R_B w v = 0) ∧
      (((matMatSystemMatrix k_A k_B s ω_A ω_B R_A R_B).submatrix e id).det = 1 ∨
        ((matMatSystemMatrix k_A k_B s ω_A ω_B R_A R_B).submatrix e id).det = -1) ∧
      IsUnit ((matMatSystemMatrix k_A k_B s ω_A ω_B R_A R_B).submatrix e id).det := by
  obtain ⟨σ, hσ⟩ := exists_matmat_matching hk_AB hs hω_A_gt hω_A_lt hω_B_gt hω_B_lt hω_AB hs_ω e
  refine ⟨matMatMatchingRA R e σ, matMatMatchingRB R e σ,
    matMatMatchingRA_eq_zero_of_notMem R hσ, matMatMatchingRB_eq_zero_of_notMem R hσ, ?_, ?_⟩ <;>
    rw [matMatSystemMatrix_matching_eq R hσ]
  · exact det_matMatMatchingSystemMatrix_eq_one_or_neg_one R e σ
  · exact isUnit_det_matMatMatchingSystemMatrix_submatrix R e σ

/-! ### Section IV-A: Universal, Grid & Almost-Sure Matrix-Matrix Resilience -/

private noncomputable def matMatSymbolicSubmatrix (R : Type*) [CommRing R]
    (k_A k_B s ω_A ω_B : ℕ) [NeZero k_A] [NeZero k_B]
    (e : (Fin k_A × Fin k_B) ↪ Fin (k_A * k_B + s)) :
    Matrix (Fin k_A × Fin k_B) (Fin k_A × Fin k_B)
      (MvPolynomial ((Fin (k_A * k_B + s) × Fin k_A) ⊕ (Fin (k_A * k_B + s) × Fin k_B)) R) :=
  Matrix.of fun q p ↦ if p ∈ matMatUnknownSupport k_A k_B s ω_A ω_B (e q) then
    MvPolynomial.X (Sum.inl (e q, p.1)) * MvPolynomial.X (Sum.inr (e q, p.2)) else 0

private lemma eval_mapMatrix_matMatSymbolicSubmatrix {R : Type*} [CommRing R]
    (k_A k_B s ω_A ω_B : ℕ) [NeZero k_A] [NeZero k_B]
    (rA : Fin (k_A * k_B + s) × Fin k_A → R) (rB : Fin (k_A * k_B + s) × Fin k_B → R)
    (e : (Fin k_A × Fin k_B) ↪ Fin (k_A * k_B + s)) :
    (MvPolynomial.eval (Sum.elim rA rB)).mapMatrix
      (matMatSymbolicSubmatrix R k_A k_B s ω_A ω_B e) =
      (matMatSystemMatrix k_A k_B s ω_A ω_B (Matrix.of fun w u ↦ rA (w, u))
        (Matrix.of fun w v ↦ rB (w, v))).submatrix e id := by
  ext q p; simp only [matMatSymbolicSubmatrix, RingHom.mapMatrix_apply, Matrix.map_apply,
    Matrix.of_apply, matMatSystemMatrix_apply, Matrix.submatrix_apply, id_eq]; split_ifs <;> simp

private lemma exists_eval_det_matMatSymbolicSubmatrix_ne_zero (R : Type*) [CommRing R]
    [Nontrivial R] {k_A k_B s ω_A ω_B : ℕ} [NeZero k_A] [NeZero k_B]
    (hk_AB : k_B ≤ k_A) (hs : s ≤ k_A) (hω_A_gt : 1 < ω_A) (hω_A_lt : ω_A < k_A)
    (hω_B_gt : 1 < ω_B) (hω_B_lt : ω_B < k_B) (hω_AB : ω_B ≤ ω_A) (hs_ω : s < ω_A * ω_B)
    (e : (Fin k_A × Fin k_B) ↪ Fin (k_A * k_B + s)) :
    ∃ x₀ : (Fin (k_A * k_B + s) × Fin k_A) ⊕ (Fin (k_A * k_B + s) × Fin k_B) → R,
      ((MvPolynomial.eval x₀).mapMatrix (matMatSymbolicSubmatrix R k_A k_B s ω_A ω_B e)).det ≠ 0 :=
  by
  obtain ⟨R_A, R_B, -, -, -, hunit⟩ :=
    exists_matmat_factorized_isUnit_det R hk_AB hs hω_A_gt hω_A_lt hω_B_gt hω_B_lt hω_AB hs_ω e
  refine ⟨Sum.elim (fun p ↦ R_A p.1 p.2) (fun p ↦ R_B p.1 p.2), ?_⟩
  have hRA : (Matrix.of fun w u ↦ R_A w u) = R_A := Matrix.ext fun _ _ ↦ rfl
  have hRB : (Matrix.of fun w v ↦ R_B w v) = R_B := Matrix.ext fun _ _ ↦ rfl
  rw [eval_mapMatrix_matMatSymbolicSubmatrix, hRA, hRB]
  exact hunit.ne_zero

private noncomputable def matMatSymbolicFamily (K : Type*) [Field K]
    (k_A k_B s ω_A ω_B : ℕ) [NeZero k_A] [NeZero k_B] :
    ((Fin k_A × Fin k_B) ↪ Fin (k_A * k_B + s)) ⊕
        ((Fin (k_A * k_B + s) × Fin k_A) ⊕ (Fin (k_A * k_B + s) × Fin k_B)) →
      MvPolynomial ((Fin (k_A * k_B + s) × Fin k_A) ⊕ (Fin (k_A * k_B + s) × Fin k_B)) K
  | Sum.inl emb => (matMatSymbolicSubmatrix K k_A k_B s ω_A ω_B emb).det
  | Sum.inr (Sum.inl wu) => MvPolynomial.X (Sum.inl wu)
  | Sum.inr (Sum.inr wv) => MvPolynomial.X (Sum.inr wv)

private lemma matMatSymbolicFamily_ne_zero (K : Type*) [Field K]
    {k_A k_B s ω_A ω_B : ℕ} [NeZero k_A] [NeZero k_B]
    (hk_AB : k_B ≤ k_A) (hs : s ≤ k_A) (hω_A_gt : 1 < ω_A) (hω_A_lt : ω_A < k_A)
    (hω_B_gt : 1 < ω_B) (hω_B_lt : ω_B < k_B) (hω_AB : ω_B ≤ ω_A) (hs_ω : s < ω_A * ω_B) :
    ∀ idx, matMatSymbolicFamily K k_A k_B s ω_A ω_B idx ≠ 0 := by
  rintro (e | wu | wv)
  · exact det_ne_zero_of_exists_eval_det_ne_zero
      (exists_eval_det_matMatSymbolicSubmatrix_ne_zero K
        hk_AB hs hω_A_gt hω_A_lt hω_B_gt hω_B_lt hω_AB hs_ω e)
  · intro h0; simpa [matMatSymbolicFamily] using congr_arg (MvPolynomial.eval (fun _ ↦ (1 : K))) h0
  · intro h0; simpa [matMatSymbolicFamily] using congr_arg (MvPolynomial.eval (fun _ ↦ (1 : K))) h0

private lemma matMat_isUnit_det_of_eval_ne_zero {K : Type*} [Field K]
    {k_A k_B s ω_A ω_B : ℕ} [NeZero k_A] [NeZero k_B]
    {rA : Fin (k_A * k_B + s) × Fin k_A → K} {rB : Fin (k_A * k_B + s) × Fin k_B → K}
    {e : (Fin k_A × Fin k_B) ↪ Fin (k_A * k_B + s)}
    (he : MvPolynomial.eval (Sum.elim rA rB)
      (matMatSymbolicSubmatrix K k_A k_B s ω_A ω_B e).det ≠ 0) :
    IsUnit ((matMatSystemMatrix k_A k_B s ω_A ω_B (Matrix.of fun w u ↦ rA (w, u))
      (Matrix.of fun w v ↦ rB (w, v))).submatrix e id).det := by
  rw [RingHom.map_det (MvPolynomial.eval (Sum.elim rA rB)),
    eval_mapMatrix_matMatSymbolicSubmatrix] at he
  exact isUnit_iff_ne_zero.mpr he

private lemma matMatSystemMatrix_masked_eq {R : Type*} [CommRing R]
    (k_A k_B s ω_A ω_B : ℕ) [NeZero k_A] [NeZero k_B]
    (rA : Fin (k_A * k_B + s) × Fin k_A → R) (rB : Fin (k_A * k_B + s) × Fin k_B → R) :
    matMatSystemMatrix k_A k_B s ω_A ω_B
        (Matrix.of fun w u ↦ if u ∈ matMatSupportA k_A k_B s ω_A w then rA (w, u) else 0)
        (Matrix.of fun w v ↦ if v ∈ matMatSupportB k_A k_B s ω_B w then rB (w, v) else 0) =
      matMatSystemMatrix k_A k_B s ω_A ω_B (Matrix.of fun w u ↦ rA (w, u))
        (Matrix.of fun w v ↦ rB (w, v)) := by
  ext w p
  by_cases hp : p ∈ matMatUnknownSupport k_A k_B s ω_A ω_B w
  · obtain ⟨hp1, hp2⟩ := mem_matMatUnknownSupport_iff.mp hp; simp [hp, hp1, hp2]
  · simp [hp]

/-- Universal low-weight encoding existence over any infinite field `K`: there exists a single pair
of encoding matrices `(R_A, R_B)` with exact supports `matMatSupportA` and `matMatSupportB`
(and exact bilinear support `matMatUnknownSupport`) simultaneously making every surviving-worker
submatrix nonsingular, recovering all block products `(A p.1)^T * B p.2` and the full matrix product
`(assembleBlockCols A)^T * assembleBlockCols B`, and achieving least threshold `k_A * k_B`. -/
theorem thm_matmat_exists_universal_encoding (K : Type*) [Field K] [Infinite K]
    {k_A k_B s ω_A ω_B : ℕ} [NeZero k_A] [NeZero k_B]
    (hk_AB : k_B ≤ k_A) (hs : s ≤ k_A) (hω_A_gt : 1 < ω_A) (hω_A_lt : ω_A < k_A)
    (hω_B_gt : 1 < ω_B) (hω_B_lt : ω_B < k_B) (hω_AB : ω_B ≤ ω_A) (hs_ω : s < ω_A * ω_B) :
    ∃ (R_A : Matrix (Fin (k_A * k_B + s)) (Fin k_A) K)
      (R_B : Matrix (Fin (k_A * k_B + s)) (Fin k_B) K),
      (∀ w u, R_A w u ≠ 0 ↔ u ∈ matMatSupportA k_A k_B s ω_A w) ∧
      (∀ w v, R_B w v ≠ 0 ↔ v ∈ matMatSupportB k_A k_B s ω_B w) ∧
      (∀ w p, matMatSystemMatrix k_A k_B s ω_A ω_B R_A R_B w p ≠ 0 ↔
        p ∈ matMatUnknownSupport k_A k_B s ω_A ω_B w) ∧
      (∀ e : (Fin k_A × Fin k_B) ↪ Fin (k_A * k_B + s),
        IsUnit ((matMatSystemMatrix k_A k_B s ω_A ω_B R_A R_B).submatrix e id).det ∧
        (∀ {t r_A w_B : ℕ} (A : Fin k_A → Matrix (Fin t) (Fin r_A) K)
          (B : Fin k_B → Matrix (Fin t) (Fin w_B) K) (p : Fin k_A × Fin k_B),
          decodeMatMatBlock (matMatSystemMatrix k_A k_B s ω_A ω_B R_A R_B) e
            (fun q ↦ workerMatMatOutput k_A k_B s ω_A ω_B A B R_A R_B (e q)) p =
            (A p.1).transpose * B p.2) ∧
        (∀ {t r_A w_B : ℕ} (A : Fin k_A → Matrix (Fin t) (Fin r_A) K)
          (B : Fin k_B → Matrix (Fin t) (Fin w_B) K),
          decodeMatMatMatrix (matMatSystemMatrix k_A k_B s ω_A ω_B R_A R_B) e
            (fun q ↦ workerMatMatOutput k_A k_B s ω_A ω_B A B R_A R_B (e q)) =
            (assembleBlockCols A).transpose * assembleBlockCols B)) ∧
      IsLeast
        {q : ℕ | GuaranteesTaskRecovery (matMatSystemMatrix k_A k_B s ω_A ω_B R_A R_B) q}
        (k_A * k_B) := by
  obtain ⟨x, hx⟩ := exists_eval_forall_ne_zero
    (matMatSymbolicFamily_ne_zero K hk_AB hs hω_A_gt hω_A_lt hω_B_gt hω_B_lt hω_AB hs_ω)
  let rA : Fin (k_A * k_B + s) × Fin k_A → K := fun p ↦ x (Sum.inl p)
  let rB : Fin (k_A * k_B + s) × Fin k_B → K := fun p ↦ x (Sum.inr p)
  have hx_sum : Sum.elim rA rB = x := by ext z; cases z <;> rfl
  let R_A : Matrix (Fin (k_A * k_B + s)) (Fin k_A) K :=
    Matrix.of fun w u ↦ if u ∈ matMatSupportA k_A k_B s ω_A w then rA (w, u) else 0
  let R_B : Matrix (Fin (k_A * k_B + s)) (Fin k_B) K :=
    Matrix.of fun w v ↦ if v ∈ matMatSupportB k_A k_B s ω_B w then rB (w, v) else 0
  have hsuppA : ∀ w u, R_A w u ≠ 0 ↔ u ∈ matMatSupportA k_A k_B s ω_A w := fun w u ↦ by
    have hnz : rA (w, u) ≠ 0 := by
      simpa [matMatSymbolicFamily, rA] using hx (Sum.inr (Sum.inl (w, u)))
    by_cases hu : u ∈ matMatSupportA k_A k_B s ω_A w <;> simp [R_A, hu, hnz]
  have hsuppB : ∀ w v, R_B w v ≠ 0 ↔ v ∈ matMatSupportB k_A k_B s ω_B w := fun w v ↦ by
    have hnz : rB (w, v) ≠ 0 := by
      simpa [matMatSymbolicFamily, rB] using hx (Sum.inr (Sum.inr (w, v)))
    by_cases hv : v ∈ matMatSupportB k_A k_B s ω_B w <;> simp [R_B, hv, hnz]
  have hsuppM : ∀ w p, matMatSystemMatrix k_A k_B s ω_A ω_B R_A R_B w p ≠ 0 ↔
      p ∈ matMatUnknownSupport k_A k_B s ω_A ω_B w := fun w p ↦ by
    by_cases hp : p ∈ matMatUnknownSupport k_A k_B s ω_A ω_B w
    · obtain ⟨hp1, hp2⟩ := mem_matMatUnknownSupport_iff.mp hp
      simp [hp, (hsuppA w p.1).mpr hp1, (hsuppB w p.2).mpr hp2]
    · simp [hp]
  have hdet : ∀ e : (Fin k_A × Fin k_B) ↪ Fin (k_A * k_B + s),
      IsUnit ((matMatSystemMatrix k_A k_B s ω_A ω_B R_A R_B).submatrix e id).det := fun e ↦ by
    rw [show matMatSystemMatrix k_A k_B s ω_A ω_B R_A R_B =
      matMatSystemMatrix k_A k_B s ω_A ω_B (Matrix.of fun w u ↦ rA (w, u))
        (Matrix.of fun w v ↦ rB (w, v)) from matMatSystemMatrix_masked_eq k_A k_B s ω_A ω_B rA rB]
    exact matMat_isUnit_det_of_eval_ne_zero
      (by simpa only [matMatSymbolicFamily, hx_sum] using hx (Sum.inl e))
  refine ⟨R_A, R_B, hsuppA, hsuppB, hsuppM, fun e ↦ ⟨hdet e,
    fun A B p ↦ matmat_straggler_resilience_recovery A B R_A R_B e (hdet e) p,
    fun A B ↦ matmat_full_matrix_recovery A B R_A R_B e (hdet e)⟩, ?_⟩
  simpa [Fintype.card_prod] using isLeast_guaranteesTaskRecovery (by simp [Fintype.card_prod]) hdet

private lemma totalDegree_det_matMatSymbolicSubmatrix_le (R : Type*) [CommRing R]
    (k_A k_B s ω_A ω_B : ℕ) [NeZero k_A] [NeZero k_B]
    (e : (Fin k_A × Fin k_B) ↪ Fin (k_A * k_B + s)) :
    (matMatSymbolicSubmatrix R k_A k_B s ω_A ω_B e).det.totalDegree ≤ 2 * (k_A * k_B) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · simp [Subsingleton.elim (matMatSymbolicSubmatrix R k_A k_B s ω_A ω_B e).det 0]
  · rw [Matrix.det_apply]
    refine MvPolynomial.totalDegree_finsetSum_le fun σ _ ↦
      (MvPolynomial.totalDegree_smul_le _ _).trans
        ((MvPolynomial.totalDegree_finsetProd _ _).trans ?_)
    have hsum : ∑ q : Fin k_A × Fin k_B,
        (matMatSymbolicSubmatrix R k_A k_B s ω_A ω_B e (σ q) q).totalDegree ≤
        ∑ _q : Fin k_A × Fin k_B, 2 := Finset.sum_le_sum fun q _ ↦ by
      simp only [matMatSymbolicSubmatrix, Matrix.of_apply]; split_ifs
      · exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
      · simp
    simpa [Fintype.card_prod, Nat.mul_comm] using hsum

/-- Finite-grid Schwartz-Zippel encoding existence over any field `K`: for any finite subset
`S : Finset K` avoiding `0` with
`Fintype.card ((Fin k_A × Fin k_B) ↪ Fin (k_A * k_B + s)) * (2 * (k_A * k_B)) < S.card`, there
exist `(R_A, R_B)` with support entries in `S`, exact supports, full matrix recovery, and least
threshold `k_A * k_B`. -/
theorem thm_matmat_exists_grid_encoding {K : Type*} [Field K]
    {k_A k_B s ω_A ω_B : ℕ} [NeZero k_A] [NeZero k_B]
    (hk_AB : k_B ≤ k_A) (hs : s ≤ k_A) (hω_A_gt : 1 < ω_A) (hω_A_lt : ω_A < k_A)
    (hω_B_gt : 1 < ω_B) (hω_B_lt : ω_B < k_B) (hω_AB : ω_B ≤ ω_A) (hs_ω : s < ω_A * ω_B)
    {S : Finset K} (hS_nz : (0 : K) ∉ S)
    (hS : Fintype.card ((Fin k_A × Fin k_B) ↪ Fin (k_A * k_B + s)) * (2 * (k_A * k_B)) < S.card) :
    ∃ (R_A : Matrix (Fin (k_A * k_B + s)) (Fin k_A) K)
      (R_B : Matrix (Fin (k_A * k_B + s)) (Fin k_B) K),
      (∀ w u, u ∈ matMatSupportA k_A k_B s ω_A w → R_A w u ∈ S) ∧
      (∀ w v, v ∈ matMatSupportB k_A k_B s ω_B w → R_B w v ∈ S) ∧
      (∀ w u, R_A w u ≠ 0 ↔ u ∈ matMatSupportA k_A k_B s ω_A w) ∧
      (∀ w v, R_B w v ≠ 0 ↔ v ∈ matMatSupportB k_A k_B s ω_B w) ∧
      (∀ w p, matMatSystemMatrix k_A k_B s ω_A ω_B R_A R_B w p ≠ 0 ↔
        p ∈ matMatUnknownSupport k_A k_B s ω_A ω_B w) ∧
      (∀ e : (Fin k_A × Fin k_B) ↪ Fin (k_A * k_B + s),
        IsUnit ((matMatSystemMatrix k_A k_B s ω_A ω_B R_A R_B).submatrix e id).det ∧
        (∀ {t r_A w_B : ℕ} (A : Fin k_A → Matrix (Fin t) (Fin r_A) K)
          (B : Fin k_B → Matrix (Fin t) (Fin w_B) K) (p : Fin k_A × Fin k_B),
          decodeMatMatBlock (matMatSystemMatrix k_A k_B s ω_A ω_B R_A R_B) e
            (fun q ↦ workerMatMatOutput k_A k_B s ω_A ω_B A B R_A R_B (e q)) p =
            (A p.1).transpose * B p.2) ∧
        (∀ {t r_A w_B : ℕ} (A : Fin k_A → Matrix (Fin t) (Fin r_A) K)
          (B : Fin k_B → Matrix (Fin t) (Fin w_B) K),
          decodeMatMatMatrix (matMatSystemMatrix k_A k_B s ω_A ω_B R_A R_B) e
            (fun q ↦ workerMatMatOutput k_A k_B s ω_A ω_B A B R_A R_B (e q)) =
            (assembleBlockCols A).transpose * assembleBlockCols B)) ∧
      IsLeast
        {q : ℕ | GuaranteesTaskRecovery (matMatSystemMatrix k_A k_B s ω_A ω_B R_A R_B) q}
        (k_A * k_B) := by
  let P : ((Fin k_A × Fin k_B) ↪ Fin (k_A * k_B + s)) →
      MvPolynomial ((Fin (k_A * k_B + s) × Fin k_A) ⊕ (Fin (k_A * k_B + s) × Fin k_B)) K :=
    fun e ↦ (matMatSymbolicSubmatrix K k_A k_B s ω_A ω_B e).det
  have hP : ∀ e, P e ≠ 0 := fun e ↦ det_ne_zero_of_exists_eval_det_ne_zero
    (exists_eval_det_matMatSymbolicSubmatrix_ne_zero K
      hk_AB hs hω_A_gt hω_A_lt hω_B_gt hω_B_lt hω_AB hs_ω e)
  have hdeg : (∑ e, (P e).totalDegree) < S.card := lt_of_le_of_lt
    (Finset.sum_le_sum fun e _ ↦ totalDegree_det_matMatSymbolicSubmatrix_le K k_A k_B s ω_A ω_B e)
    (by simpa using hS)
  obtain ⟨x, hxS, hx⟩ := schwartz_zippel_exists_forall_ne_zero_fintype hP hdeg
  let rA : Fin (k_A * k_B + s) × Fin k_A → K := fun p ↦ x (Sum.inl p)
  let rB : Fin (k_A * k_B + s) × Fin k_B → K := fun p ↦ x (Sum.inr p)
  have hx_sum : Sum.elim rA rB = x := by ext z; cases z <;> rfl
  let R_A : Matrix (Fin (k_A * k_B + s)) (Fin k_A) K :=
    Matrix.of fun w u ↦ if u ∈ matMatSupportA k_A k_B s ω_A w then rA (w, u) else 0
  let R_B : Matrix (Fin (k_A * k_B + s)) (Fin k_B) K :=
    Matrix.of fun w v ↦ if v ∈ matMatSupportB k_A k_B s ω_B w then rB (w, v) else 0
  have hmemA : ∀ w u, u ∈ matMatSupportA k_A k_B s ω_A w → R_A w u ∈ S := fun w u hu ↦ by
    simpa [R_A, hu, rA] using hxS (Sum.inl (w, u))
  have hmemB : ∀ w v, v ∈ matMatSupportB k_A k_B s ω_B w → R_B w v ∈ S := fun w v hv ↦ by
    simpa [R_B, hv, rB] using hxS (Sum.inr (w, v))
  have hsuppA : ∀ w u, R_A w u ≠ 0 ↔ u ∈ matMatSupportA k_A k_B s ω_A w := fun w u ↦
    ⟨fun hne ↦ by_contra fun hu ↦ hne (by simp [R_A, hu]),
      fun hu h0 ↦ hS_nz (h0 ▸ hmemA w u hu)⟩
  have hsuppB : ∀ w v, R_B w v ≠ 0 ↔ v ∈ matMatSupportB k_A k_B s ω_B w := fun w v ↦
    ⟨fun hne ↦ by_contra fun hv ↦ hne (by simp [R_B, hv]),
      fun hv h0 ↦ hS_nz (h0 ▸ hmemB w v hv)⟩
  have hsuppM : ∀ w p, matMatSystemMatrix k_A k_B s ω_A ω_B R_A R_B w p ≠ 0 ↔
      p ∈ matMatUnknownSupport k_A k_B s ω_A ω_B w := fun w p ↦ by
    by_cases hp : p ∈ matMatUnknownSupport k_A k_B s ω_A ω_B w
    · obtain ⟨hp1, hp2⟩ := mem_matMatUnknownSupport_iff.mp hp
      simp [hp, (hsuppA w p.1).mpr hp1, (hsuppB w p.2).mpr hp2]
    · simp [hp]
  have hdet : ∀ e : (Fin k_A × Fin k_B) ↪ Fin (k_A * k_B + s),
      IsUnit ((matMatSystemMatrix k_A k_B s ω_A ω_B R_A R_B).submatrix e id).det := fun e ↦ by
    rw [show matMatSystemMatrix k_A k_B s ω_A ω_B R_A R_B =
      matMatSystemMatrix k_A k_B s ω_A ω_B (Matrix.of fun w u ↦ rA (w, u))
        (Matrix.of fun w v ↦ rB (w, v)) from matMatSystemMatrix_masked_eq k_A k_B s ω_A ω_B rA rB]
    exact matMat_isUnit_det_of_eval_ne_zero (by simpa only [P, hx_sum] using hx e)
  refine ⟨R_A, R_B, hmemA, hmemB, hsuppA, hsuppB, hsuppM, fun e ↦ ⟨hdet e,
    fun A B p ↦ matmat_straggler_resilience_recovery A B R_A R_B e (hdet e) p,
    fun A B ↦ matmat_full_matrix_recovery A B R_A R_B e (hdet e)⟩, ?_⟩
  simpa [Fintype.card_prod] using isLeast_guaranteesTaskRecovery (by simp [Fintype.card_prod]) hdet

/-- Almost-sure simultaneous straggler resilience over `ℝ`: when the entries of `R_A` and `R_B` are
drawn independently from atomless probability distributions on `ℝ`, almost every draw yields a
bilinear system matrix `M` with exact support `matMatUnknownSupport k_A k_B s ω_A ω_B` whose
surviving-worker submatrices all have unit determinant, recovering every `(A p.1)^T * B p.2` and
`(assembleBlockCols A)^T * assembleBlockCols B` with least threshold `k_A * k_B`. -/
theorem thm_matmat_ae_straggler_resilience {k_A k_B s ω_A ω_B : ℕ} [NeZero k_A] [NeZero k_B]
    (hk_AB : k_B ≤ k_A) (hs : s ≤ k_A) (hω_A_gt : 1 < ω_A) (hω_A_lt : ω_A < k_A)
    (hω_B_gt : 1 < ω_B) (hω_B_lt : ω_B < k_B) (hω_AB : ω_B ≤ ω_A) (hs_ω : s < ω_A * ω_B)
    (μA : Fin (k_A * k_B + s) × Fin k_A → MeasureTheory.Measure ℝ)
    (μB : Fin (k_A * k_B + s) × Fin k_B → MeasureTheory.Measure ℝ)
    [∀ i, MeasureTheory.IsProbabilityMeasure (μA i)]
    [∀ i, MeasureTheory.NullSingletonClass (μA i)]
    [∀ j, MeasureTheory.IsProbabilityMeasure (μB j)]
    [∀ j, MeasureTheory.NullSingletonClass (μB j)] :
    ∀ᵐ r ∂((MeasureTheory.Measure.pi μA).prod (MeasureTheory.Measure.pi μB)),
      let R_A := Matrix.of fun w u ↦ r.1 (w, u)
      let R_B := Matrix.of fun w v ↦ r.2 (w, v)
      let M := matMatSystemMatrix k_A k_B s ω_A ω_B R_A R_B
      (∀ e : (Fin k_A × Fin k_B) ↪ Fin (k_A * k_B + s),
        IsUnit (M.submatrix e id).det ∧
        (∀ {t r_A w_B : ℕ} (A : Fin k_A → Matrix (Fin t) (Fin r_A) ℝ)
          (B : Fin k_B → Matrix (Fin t) (Fin w_B) ℝ) (p : Fin k_A × Fin k_B),
          decodeMatMatBlock M e
            (fun q ↦ workerMatMatOutput k_A k_B s ω_A ω_B A B R_A R_B (e q)) p =
            (A p.1).transpose * B p.2) ∧
        (∀ {t r_A w_B : ℕ} (A : Fin k_A → Matrix (Fin t) (Fin r_A) ℝ)
          (B : Fin k_B → Matrix (Fin t) (Fin w_B) ℝ),
          decodeMatMatMatrix M e
            (fun q ↦ workerMatMatOutput k_A k_B s ω_A ω_B A B R_A R_B (e q)) =
            (assembleBlockCols A).transpose * assembleBlockCols B)) ∧
      IsLeast {q : ℕ | GuaranteesTaskRecovery M q} (k_A * k_B) ∧
      (∀ w p, M w p ≠ 0 ↔ p ∈ matMatUnknownSupport k_A k_B s ω_A ω_B w) := by
  filter_upwards [ae_prod_pi_forall_eval_ne_zero
    (matMatSymbolicFamily_ne_zero ℝ hk_AB hs hω_A_gt hω_A_lt hω_B_gt hω_B_lt hω_AB hs_ω)
    μA μB] with r hr
  dsimp only
  let R_A : Matrix (Fin (k_A * k_B + s)) (Fin k_A) ℝ := Matrix.of fun w u ↦ r.1 (w, u)
  let R_B : Matrix (Fin (k_A * k_B + s)) (Fin k_B) ℝ := Matrix.of fun w v ↦ r.2 (w, v)
  let M := matMatSystemMatrix k_A k_B s ω_A ω_B R_A R_B
  have hdet : ∀ e : (Fin k_A × Fin k_B) ↪ Fin (k_A * k_B + s), IsUnit (M.submatrix e id).det :=
    fun e ↦ matMat_isUnit_det_of_eval_ne_zero
      (by simpa only [matMatSymbolicFamily] using hr (Sum.inl e))
  have hsupp : ∀ w p, M w p ≠ 0 ↔ p ∈ matMatUnknownSupport k_A k_B s ω_A ω_B w := fun w p ↦ by
    by_cases hp : p ∈ matMatUnknownSupport k_A k_B s ω_A ω_B w
    · have h1 : r.1 (w, p.1) ≠ 0 := by
        simpa [matMatSymbolicFamily] using hr (Sum.inr (Sum.inl (w, p.1)))
      have h2 : r.2 (w, p.2) ≠ 0 := by
        simpa [matMatSymbolicFamily] using hr (Sum.inr (Sum.inr (w, p.2)))
      simp [M, R_A, R_B, hp, h1, h2]
    · simp [M, hp]
  exact ⟨fun e ↦ ⟨hdet e,
    fun A B p ↦ matmat_straggler_resilience_recovery A B R_A R_B e (hdet e) p,
    fun A B ↦ matmat_full_matrix_recovery A B R_A R_B e (hdet e)⟩,
    by simpa [Fintype.card_prod] using
      isLeast_guaranteesTaskRecovery (by simp [Fintype.card_prod]) hdet, hsupp⟩

/-- Almost-sure simultaneous straggler resilience under i.i.d. uniform `[0, 1]` draws on the
entries of `(R_A, R_B)`, jointly with all entries lying in `[0, 1]`. -/
theorem thm_matmat_ae_straggler_resilience_unitInterval {k_A k_B s ω_A ω_B : ℕ}
    [NeZero k_A] [NeZero k_B]
    (hk_AB : k_B ≤ k_A) (hs : s ≤ k_A) (hω_A_gt : 1 < ω_A) (hω_A_lt : ω_A < k_A)
    (hω_B_gt : 1 < ω_B) (hω_B_lt : ω_B < k_B) (hω_AB : ω_B ≤ ω_A) (hs_ω : s < ω_A * ω_B) :
    ∀ᵐ r ∂((Measure.pi fun _ : Fin (k_A * k_B + s) × Fin k_A ↦
        ProbabilityTheory.unitUniformMeasure).prod
        (Measure.pi fun _ : Fin (k_A * k_B + s) × Fin k_B ↦
          ProbabilityTheory.unitUniformMeasure)),
      let R_A := Matrix.of fun w u ↦ r.1 (w, u)
      let R_B := Matrix.of fun w v ↦ r.2 (w, v)
      let M := matMatSystemMatrix k_A k_B s ω_A ω_B R_A R_B
      (∀ p, r.1 p ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ q, r.2 q ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ e : (Fin k_A × Fin k_B) ↪ Fin (k_A * k_B + s),
        IsUnit (M.submatrix e id).det ∧
        (∀ {t r_A w_B : ℕ} (A : Fin k_A → Matrix (Fin t) (Fin r_A) ℝ)
          (B : Fin k_B → Matrix (Fin t) (Fin w_B) ℝ) (p : Fin k_A × Fin k_B),
          decodeMatMatBlock M e
            (fun q ↦ workerMatMatOutput k_A k_B s ω_A ω_B A B R_A R_B (e q)) p =
            (A p.1).transpose * B p.2) ∧
        (∀ {t r_A w_B : ℕ} (A : Fin k_A → Matrix (Fin t) (Fin r_A) ℝ)
          (B : Fin k_B → Matrix (Fin t) (Fin w_B) ℝ),
          decodeMatMatMatrix M e
            (fun q ↦ workerMatMatOutput k_A k_B s ω_A ω_B A B R_A R_B (e q)) =
            (assembleBlockCols A).transpose * assembleBlockCols B)) ∧
      IsLeast {q : ℕ | GuaranteesTaskRecovery M q} (k_A * k_B) ∧
      (∀ w p, M w p ≠ 0 ↔ p ∈ matMatUnknownSupport k_A k_B s ω_A ω_B w) := by
  have haeA :
      ∀ᵐ r ∂((Measure.pi fun _ : Fin (k_A * k_B + s) × Fin k_A ↦
          ProbabilityTheory.unitUniformMeasure).prod
          (Measure.pi fun _ : Fin (k_A * k_B + s) × Fin k_B ↦
            ProbabilityTheory.unitUniformMeasure)),
        ∀ p, r.1 p ∈ Set.Icc (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae
      (ae_pi_mem_Icc_unitUniformMeasure (Fin (k_A * k_B + s) × Fin k_A))
  have haeB :
      ∀ᵐ r ∂((Measure.pi fun _ : Fin (k_A * k_B + s) × Fin k_A ↦
          ProbabilityTheory.unitUniformMeasure).prod
          (Measure.pi fun _ : Fin (k_A * k_B + s) × Fin k_B ↦
            ProbabilityTheory.unitUniformMeasure)),
        ∀ q, r.2 q ∈ Set.Icc (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_snd.ae
      (ae_pi_mem_Icc_unitUniformMeasure (Fin (k_A * k_B + s) × Fin k_B))
  have haeR := thm_matmat_ae_straggler_resilience
    hk_AB hs hω_A_gt hω_A_lt hω_B_gt hω_B_lt hω_AB hs_ω
    (fun _ ↦ ProbabilityTheory.unitUniformMeasure) (fun _ ↦ ProbabilityTheory.unitUniformMeasure)
  filter_upwards [haeA, haeB, haeR] with r hA hB hR
  exact ⟨hA, hB, hR.1, hR.2.1, hR.2.2⟩

/-- Explicit `[0, 1]` product witness extracted from
`thm_matmat_ae_straggler_resilience_unitInterval`, showing joint non-vacuity of the probabilistic
matrix-matrix resilience hypotheses. -/
theorem thm_matmat_unitInterval_witness {k_A k_B s ω_A ω_B : ℕ} [NeZero k_A] [NeZero k_B]
    (hk_AB : k_B ≤ k_A) (hs : s ≤ k_A) (hω_A_gt : 1 < ω_A) (hω_A_lt : ω_A < k_A)
    (hω_B_gt : 1 < ω_B) (hω_B_lt : ω_B < k_B) (hω_AB : ω_B ≤ ω_A) (hs_ω : s < ω_A * ω_B) :
    ∃ r : (Fin (k_A * k_B + s) × Fin k_A → ℝ) × (Fin (k_A * k_B + s) × Fin k_B → ℝ),
      let R_A := Matrix.of fun w u ↦ if u ∈ matMatSupportA k_A k_B s ω_A w then r.1 (w, u) else 0
      let R_B := Matrix.of fun w v ↦ if v ∈ matMatSupportB k_A k_B s ω_B w then r.2 (w, v) else 0
      let M := matMatSystemMatrix k_A k_B s ω_A ω_B R_A R_B
      (∀ p, r.1 p ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ q, r.2 q ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ e : (Fin k_A × Fin k_B) ↪ Fin (k_A * k_B + s), IsUnit (M.submatrix e id).det) ∧
      IsLeast {q : ℕ | GuaranteesTaskRecovery M q} (k_A * k_B) ∧
      (∀ w p, M w p ≠ 0 ↔ p ∈ matMatUnknownSupport k_A k_B s ω_A ω_B w) := by
  obtain ⟨r, hA, hB, hrec, hleast, hsupp⟩ := (thm_matmat_ae_straggler_resilience_unitInterval
    hk_AB hs hω_A_gt hω_A_lt hω_B_gt hω_B_lt hω_AB hs_ω).exists
  have hMeq : matMatSystemMatrix k_A k_B s ω_A ω_B
      (Matrix.of fun w u ↦ if u ∈ matMatSupportA k_A k_B s ω_A w then r.1 (w, u) else 0)
      (Matrix.of fun w v ↦ if v ∈ matMatSupportB k_A k_B s ω_B w then r.2 (w, v) else 0) =
      matMatSystemMatrix k_A k_B s ω_A ω_B (Matrix.of fun w u ↦ r.1 (w, u))
        (Matrix.of fun w v ↦ r.2 (w, v)) :=
    matMatSystemMatrix_masked_eq k_A k_B s ω_A ω_B r.1 r.2
  refine ⟨r, hA, hB, fun e ↦ ?_, ?_, ?_⟩
  · simpa only [hMeq] using (hrec e).1
  · simpa only [hMeq] using hleast
  · simpa only [hMeq] using hsupp

/-- Remark 6 weight-swap corollary: for `k_B ≤ k_A`, `s ≤ k_A`, and `1 < ω_A < k_A`, `1 < ω_B < k_B`
with `s < ω_A * ω_B` (without requiring `ω_B ≤ ω_A`), swapping `(ω_A, ω_B)` to `(max ω_A ω_B, min
ω_A ω_B)` yields universal low-weight encoding matrices `(R_A, R_B)` with the same weight product
`ω_A * ω_B` and full `(assembleBlockCols A)^T * assembleBlockCols B` recovery. -/
theorem thm_matmat_exists_universal_encoding_of_unordered_weights (K : Type*) [Field K]
    [Infinite K] {k_A k_B s ω_A ω_B : ℕ} [NeZero k_A] [NeZero k_B]
    (hk_AB : k_B ≤ k_A) (hs : s ≤ k_A) (hω_A_gt : 1 < ω_A) (hω_A_lt : ω_A < k_A)
    (hω_B_gt : 1 < ω_B) (hω_B_lt : ω_B < k_B) (hs_ω : s < ω_A * ω_B) :
    let ω'_A := max ω_A ω_B
    let ω'_B := min ω_A ω_B
    1 < ω'_A ∧ ω'_A < k_A ∧ 1 < ω'_B ∧ ω'_B < k_B ∧ ω'_A * ω'_B = ω_A * ω_B ∧
      ∃ (R_A : Matrix (Fin (k_A * k_B + s)) (Fin k_A) K)
        (R_B : Matrix (Fin (k_A * k_B + s)) (Fin k_B) K),
        (∀ w u, R_A w u ≠ 0 ↔ u ∈ matMatSupportA k_A k_B s ω'_A w) ∧
        (∀ w v, R_B w v ≠ 0 ↔ v ∈ matMatSupportB k_A k_B s ω'_B w) ∧
        (∀ e : (Fin k_A × Fin k_B) ↪ Fin (k_A * k_B + s),
          IsUnit ((matMatSystemMatrix k_A k_B s ω'_A ω'_B R_A R_B).submatrix e id).det ∧
          ∀ {t r_A w_B : ℕ} (A : Fin k_A → Matrix (Fin t) (Fin r_A) K)
            (B : Fin k_B → Matrix (Fin t) (Fin w_B) K),
            decodeMatMatMatrix (matMatSystemMatrix k_A k_B s ω'_A ω'_B R_A R_B) e
              (fun q ↦ workerMatMatOutput k_A k_B s ω'_A ω'_B A B R_A R_B (e q)) =
              (assembleBlockCols A).transpose * assembleBlockCols B) ∧
        IsLeast
          {q : ℕ | GuaranteesTaskRecovery (matMatSystemMatrix k_A k_B s ω'_A ω'_B R_A R_B) q}
          (k_A * k_B) := by
  have hswap := alg2_weight_swap_symmetry hk_AB hω_A_gt hω_A_lt hω_B_gt hω_B_lt hs_ω
  dsimp only at hswap ⊢
  obtain ⟨R_A, R_B, hA, hB, -, hall, hleast⟩ := thm_matmat_exists_universal_encoding K
    hk_AB hs hswap.1 hswap.2.1 hswap.2.2.1 hswap.2.2.2.1 hswap.2.2.2.2.1 hswap.2.2.2.2.2
  have hprod : max ω_A ω_B * min ω_A ω_B = ω_A * ω_B := by
    rcases le_total ω_A ω_B with h | h
    · rw [max_eq_right h, min_eq_left h, Nat.mul_comm]
    · rw [max_eq_left h, min_eq_right h]
  exact ⟨hswap.1, hswap.2.1, hswap.2.2.1, hswap.2.2.2.1, hprod, R_A, R_B, hA, hB,
    fun e ↦ ⟨(hall e).1, fun A B ↦ (hall e).2.2 A B⟩, hleast⟩

/-- Full Theorem 2 WLOG formulation: for arbitrary `3 ≤ k_A`, `3 ≤ k_B`, and
`s ≤ max k_A k_B`, when `k_B ≤ k_A` there exist valid weights and `(R_A, R_B)` recovering
`(assembleBlockCols A)^T * assembleBlockCols B`; when `k_A < k_B` applying Algorithm 2 to `(B, A)`
recovers `(assembleBlockCols B)^T * assembleBlockCols A` whose transpose equals
`(assembleBlockCols A)^T * assembleBlockCols B`. -/
theorem thm_matmat_exists_universal_encoding_of_s_le_max (K : Type*) [Field K] [Infinite K]
    {k_A k_B s : ℕ} [NeZero k_A] [NeZero k_B]
    (hk_A : 3 ≤ k_A) (hk_B : 3 ≤ k_B) (hs : s ≤ max k_A k_B) :
    (k_B ≤ k_A → ∃ ω_A ω_B : ℕ, 1 < ω_A ∧ ω_A < k_A ∧ 1 < ω_B ∧ ω_B < k_B ∧ s < ω_A * ω_B ∧
      ∃ (R_A : Matrix (Fin (k_A * k_B + s)) (Fin k_A) K)
        (R_B : Matrix (Fin (k_A * k_B + s)) (Fin k_B) K),
        (∀ w u, R_A w u ≠ 0 ↔ u ∈ matMatSupportA k_A k_B s ω_A w) ∧
        (∀ w v, R_B w v ≠ 0 ↔ v ∈ matMatSupportB k_A k_B s ω_B w) ∧
        (∀ e : (Fin k_A × Fin k_B) ↪ Fin (k_A * k_B + s),
          IsUnit ((matMatSystemMatrix k_A k_B s ω_A ω_B R_A R_B).submatrix e id).det ∧
          ∀ {t r_A w_B : ℕ} (A : Fin k_A → Matrix (Fin t) (Fin r_A) K)
            (B : Fin k_B → Matrix (Fin t) (Fin w_B) K),
            decodeMatMatMatrix (matMatSystemMatrix k_A k_B s ω_A ω_B R_A R_B) e
              (fun q ↦ workerMatMatOutput k_A k_B s ω_A ω_B A B R_A R_B (e q)) =
              (assembleBlockCols A).transpose * assembleBlockCols B) ∧
        IsLeast
          {q : ℕ | GuaranteesTaskRecovery (matMatSystemMatrix k_A k_B s ω_A ω_B R_A R_B) q}
          (k_A * k_B)) ∧
    (k_A < k_B → ∃ ω_B ω_A : ℕ, 1 < ω_B ∧ ω_B < k_B ∧ 1 < ω_A ∧ ω_A < k_A ∧ s < ω_B * ω_A ∧
      ∃ (R_B : Matrix (Fin (k_B * k_A + s)) (Fin k_B) K)
        (R_A : Matrix (Fin (k_B * k_A + s)) (Fin k_A) K),
        (∀ w v, R_B w v ≠ 0 ↔ v ∈ matMatSupportA k_B k_A s ω_B w) ∧
        (∀ w u, R_A w u ≠ 0 ↔ u ∈ matMatSupportB k_B k_A s ω_A w) ∧
        (∀ e : (Fin k_B × Fin k_A) ↪ Fin (k_B * k_A + s),
          IsUnit ((matMatSystemMatrix k_B k_A s ω_B ω_A R_B R_A).submatrix e id).det ∧
          ∀ {t r_A w_B : ℕ} (A : Fin k_A → Matrix (Fin t) (Fin r_A) K)
            (B : Fin k_B → Matrix (Fin t) (Fin w_B) K),
            (decodeMatMatMatrix (matMatSystemMatrix k_B k_A s ω_B ω_A R_B R_A) e
              (fun q ↦ workerMatMatOutput k_B k_A s ω_B ω_A B A R_B R_A (e q))).transpose =
              (assembleBlockCols A).transpose * assembleBlockCols B) ∧
        IsLeast
          {q : ℕ | GuaranteesTaskRecovery (matMatSystemMatrix k_B k_A s ω_B ω_A R_B R_A) q}
          (k_B * k_A)) := by
  refine ⟨fun hk ↦ ?_, fun hk ↦ ?_⟩
  · have hs' : s ≤ k_A := hs.trans_eq (max_eq_left hk)
    obtain ⟨ω_A, ω_B, h1, h2, h3, h4, h5, h6⟩ := exists_alg2_weights hk_B hk hs'
    obtain ⟨R_A, R_B, hA, hB, -, hall, hleast⟩ :=
      thm_matmat_exists_universal_encoding K hk hs' h1 h2 h3 h4 h5 h6
    exact ⟨ω_A, ω_B, h1, h2, h3, h4, h6, R_A, R_B, hA, hB,
      fun e ↦ ⟨(hall e).1, fun A B ↦ (hall e).2.2 A B⟩, hleast⟩
  · have hk' : k_A ≤ k_B := hk.le
    have hs' : s ≤ k_B := hs.trans_eq (max_eq_right hk')
    obtain ⟨ω_B, ω_A, h1, h2, h3, h4, h5, h6⟩ := exists_alg2_weights hk_A hk' hs'
    obtain ⟨R_B, R_A, hB, hA, -, hall, hleast⟩ :=
      thm_matmat_exists_universal_encoding K hk' hs' h1 h2 h3 h4 h5 h6
    refine ⟨ω_B, ω_A, h1, h2, h3, h4, h6, R_B, R_A, hB, hA, fun e ↦ ⟨(hall e).1, fun A B ↦ ?_⟩,
      hleast⟩
    rw [(hall e).2.2 B A, assembleBlockCols_transpose_mul_transpose B A]

/-! ### Section IV-A: Example 3 and Figure 3 -/

/-- Concrete verification of the `27`-worker homogeneous scheme (`k_A = 6, k_B = 4, s = 3,
ω_A = ω_B = 2`) matching Example 3 and Figure 3: uniform encoding weights `2`, worker class `0`,
representative `A`- and `B`-supports across all `5` worker rows `0, 5, 6, 12, 18, 24, 26`, Hall
condition across all subsets of size `≤ 24`, perfect matchings, and universal `(R_A, R_B)` with
exact supports, full `(assembleBlockCols A)^T * assembleBlockCols B` recovery, and least
recovery threshold `24`. -/
theorem example3_matmat_n27 :
    6 * 4 + 3 = 27 ∧
      HasUniformEncodingWeight (matMatSupportA 6 4 3 2) 2 ∧
      HasUniformEncodingWeight (matMatSupportB 6 4 3 2) 2 ∧
      workerClass 6 4 3 0 = ({0, 6, 12, 18, 24} : Finset (Fin (6 * 4 + 3))) ∧
      (cyclicWindow 6 2 0 ∪ cyclicWindow 6 2 1 ∪ cyclicWindow 6 2 3).card = 5 ∧
      (matMatSupportA 6 4 3 2 0 = {0, 1} ∧ matMatSupportB 6 4 3 2 0 = {0, 1}) ∧
      (matMatSupportA 6 4 3 2 5 = {5, 0} ∧ matMatSupportB 6 4 3 2 5 = {0, 1}) ∧
      (matMatSupportA 6 4 3 2 6 = {0, 1} ∧ matMatSupportB 6 4 3 2 6 = {1, 2}) ∧
      (matMatSupportA 6 4 3 2 12 = {0, 1} ∧ matMatSupportB 6 4 3 2 12 = {2, 3}) ∧
      (matMatSupportA 6 4 3 2 18 = {0, 1} ∧ matMatSupportB 6 4 3 2 18 = {3, 0}) ∧
      (matMatSupportA 6 4 3 2 24 = {0, 1} ∧ matMatSupportB 6 4 3 2 24 = {0, 1}) ∧
      (matMatSupportA 6 4 3 2 26 = {2, 3} ∧ matMatSupportB 6 4 3 2 26 = {0, 1}) ∧
      (∀ W : Finset (Fin (6 * 4 + 3)), W.card ≤ 24 →
        W.card ≤ (W.biUnion (matMatUnknownSupport 6 4 3 2 2)).card) ∧
      (∀ e : (Fin 6 × Fin 4) ↪ Fin (6 * 4 + 3),
        ∃ σ : Equiv.Perm (Fin 6 × Fin 4),
          ∀ p : Fin 6 × Fin 4, σ p ∈ matMatUnknownSupport 6 4 3 2 2 (e p)) ∧
      ∃ (R_A : Matrix (Fin (6 * 4 + 3)) (Fin 6) ℝ)
        (R_B : Matrix (Fin (6 * 4 + 3)) (Fin 4) ℝ),
        (∀ w u, R_A w u ≠ 0 ↔ u ∈ matMatSupportA 6 4 3 2 w) ∧
        (∀ w v, R_B w v ≠ 0 ↔ v ∈ matMatSupportB 6 4 3 2 w) ∧
        (∀ w p, matMatSystemMatrix 6 4 3 2 2 R_A R_B w p ≠ 0 ↔
          p ∈ matMatUnknownSupport 6 4 3 2 2 w) ∧
        (∀ e : (Fin 6 × Fin 4) ↪ Fin (6 * 4 + 3),
          IsUnit ((matMatSystemMatrix 6 4 3 2 2 R_A R_B).submatrix e id).det ∧
          ∀ {t r_A w_B : ℕ} (A : Fin 6 → Matrix (Fin t) (Fin r_A) ℝ)
            (B : Fin 4 → Matrix (Fin t) (Fin w_B) ℝ),
            decodeMatMatMatrix (matMatSystemMatrix 6 4 3 2 2 R_A R_B) e
              (fun q ↦ workerMatMatOutput 6 4 3 2 2 A B R_A R_B (e q)) =
              (assembleBlockCols A).transpose * assembleBlockCols B) ∧
        IsLeast
          {q : ℕ | GuaranteesTaskRecovery (matMatSystemMatrix 6 4 3 2 2 R_A R_B) q} 24 := by
  obtain ⟨R_A, R_B, hA, hB, hM, hall, hleast⟩ :=
    thm_matmat_exists_universal_encoding ℝ (k_A := 6) (k_B := 4) (s := 3) (ω_A := 2) (ω_B := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)
  refine ⟨by decide, hasUniformEncodingWeight_matMatSupportA 6 4 3 2,
    hasUniformEncodingWeight_matMatSupportB 6 4 3 2, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩,
    ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_,
    ⟨R_A, R_B, hA, hB, hM, fun e ↦ ⟨(hall e).1, fun A B ↦ (hall e).2.2 A B⟩, hleast⟩⟩
  · rw [workerClass_def]; decide
  · simp only [cyclicWindow_def]; decide
  · rw [matMatSupportA_def, cyclicWindow_def]; decide
  · rw [matMatSupportB_def, cyclicWindow_def]; decide
  · rw [matMatSupportA_def, cyclicWindow_def]; decide
  · rw [matMatSupportB_def, cyclicWindow_def]; decide
  · rw [matMatSupportA_def, cyclicWindow_def]; decide
  · rw [matMatSupportB_def, cyclicWindow_def]; decide
  · rw [matMatSupportA_def, cyclicWindow_def]; decide
  · rw [matMatSupportB_def, cyclicWindow_def]; decide
  · rw [matMatSupportA_def, cyclicWindow_def]; decide
  · rw [matMatSupportB_def, cyclicWindow_def]; decide
  · rw [matMatSupportA_def, cyclicWindow_def]; decide
  · rw [matMatSupportB_def, cyclicWindow_def]; decide
  · rw [matMatSupportA_def, cyclicWindow_def]; decide
  · rw [matMatSupportB_def, cyclicWindow_def]; decide
  · exact fun W hW ↦ cor_toy_example (by decide) (by decide) (by decide) W hW
  · exact fun e ↦ exists_matmat_matching (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) e

end Papers.arxiv_2301_12685
