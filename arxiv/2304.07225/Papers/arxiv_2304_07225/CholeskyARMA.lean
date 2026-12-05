/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João Domingos, João Xavier, "Distributed
   detection of ARMA signals", arXiv:2304.07225 (v1), https://arxiv.org/abs/2304.07225. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.BlockBorder
public import Papers.arxiv_2304_07225.Defs

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Variance
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Cholesky Factorization of ARMA Noise Covariance and Constant-Memory Whitening

Formalizes Sections 5.2–5.3 of João Domingos and João Xavier,
*"Distributed detection of ARMA signals"* (`arXiv:2304.07225v1`):
1. Bordered AR/MA matrices (`armaARVec`, `armaMAVec`, `armaARMat`, `armaMAMat`, `armaCholeskyMat`).
2. Theorem 1 (`theorem1_armaCholesky_cov`, `theorem1_armaCholesky_posDef`,
   `theorem1_armaCholesky_factor`, `armaNoiseSeq_hasSpatiallyIndepGaussianNoise`).
3. Theorem 2 (`armaWhiteningFilter`, `causalExtend_armaWhiteningFilter`,
   `theorem2_armaWhiteningFilter`, `theorem2_armaWhiteningFilter_step`,
   `armaWhiteningFilter_armaNoiseSeq`, `armaWhiteningFilter_armaSignalSeq_eq_armaTransferCoeff`,
   `armaWhiteningFilter_armaSignalSeq_eq_armaTransferCoeff_of_mul`).

General Cholesky whitening nesting and single-agent LLR recursion live in
`Papers.arxiv_2304_07225.GaussianWhitening`.

## Source correspondence

* Section 5.2, Theorem 1 (`\label{theorem:computation_covariance}`, eqs. (584)–(611)):
  `armaARVec`, `armaMAVec`, `armaARMat`, `armaMAMat`, `armaCholeskyMat`,
  `armaARMat_reindex_symm_succ`, `armaMAMat_reindex_symm_succ`,
  `theorem1_armaCholesky_cov`, `theorem1_armaCholesky_posDef`, `theorem1_armaCholesky_factor`.
* Section 5.3, Theorem 2 (`\label{theorem:convolution_structure}`, eqs. (659)–(673)):
  `armaWhiteningFilter`, `causalExtend_armaWhiteningFilter`, `theorem2_armaWhiteningFilter`,
  `theorem2_armaWhiteningFilter_step`, `armaWhiteningFilter_armaNoiseSeq`,
  `armaWhiteningFilter_armaSignalSeq_eq_armaTransferCoeff`.

## Formalization Notes

None for Sections 5.2–5.3.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_07225

open MeasureTheory Matrix ProbabilityTheory
open scoped Topology NNReal

/-! ### 1. Bordered AR and MA Matrices -/

/-- Border row vector $\pmb{\alpha}(k) \in \mathbb{R}^k$ of AR coefficients (eq. (598)). -/
def armaARVec (p : ℕ) (ar : ℕ → ℝ) (k : ℕ) : Fin k → ℝ :=
  fun r ↦ if k - r.1 ≤ p then ar (k - r.1) else 0

/-- Definitional equation for `armaARVec`. -/
theorem armaARVec_def (p : ℕ) (ar : ℕ → ℝ) (k : ℕ) :
    armaARVec p ar k = fun r : Fin k ↦ if k - r.1 ≤ p then ar (k - r.1) else 0 := by rfl

/-- Entrywise evaluation of `armaARVec`. -/
@[simp] theorem armaARVec_apply (p : ℕ) (ar : ℕ → ℝ) (k : ℕ) (r : Fin k) :
    armaARVec p ar k r = if k - r.1 ≤ p then ar (k - r.1) else 0 := by rfl

/-- First piecewise branch of eq. (598): when $k \le p$, `armaARVec p ar k r = ar (k - r)`. -/
theorem armaARVec_of_le {p k : ℕ} (ar : ℕ → ℝ) (hkp : k ≤ p) (r : Fin k) :
    armaARVec p ar k r = ar (k - r.1) := by
  rw [armaARVec_apply, ite_eq_left_iff.mpr fun h ↦ absurd (Nat.sub_le k r.1 |>.trans hkp) h]

/-- Second piecewise branch of eq. (598): when $p < k$, the leading $k - p$ entries are $0$ and
the trailing $p$ entries are $a(p), \dots, a(1)$. -/
theorem armaARVec_of_gt {p k : ℕ} (ar : ℕ → ℝ) (hpk : p < k) (r : Fin k) :
    armaARVec p ar k r = if r.1 < k - p then 0 else ar (k - r.1) := by
  rw [armaARVec_apply]
  by_cases hr : r.1 < k - p
  · have hgt : ¬ k - r.1 ≤ p := by omega
    simp [hr, hgt]
  · have hle : k - r.1 ≤ p := by omega
    simp [hr, hle]

/-- Border row vector $\pmb{\beta}(k) \in \mathbb{R}^k$ of MA coefficients (eq. (604)). -/
def armaMAVec (q : ℕ) (ma : ℕ → ℝ) (k : ℕ) : Fin k → ℝ :=
  fun r ↦ if k - r.1 ≤ q then ma (k - r.1) else 0

/-- Definitional equation for `armaMAVec`. -/
theorem armaMAVec_def (q : ℕ) (ma : ℕ → ℝ) (k : ℕ) :
    armaMAVec q ma k = fun r : Fin k ↦ if k - r.1 ≤ q then ma (k - r.1) else 0 := by rfl

/-- Entrywise evaluation of `armaMAVec`. -/
@[simp] theorem armaMAVec_apply (q : ℕ) (ma : ℕ → ℝ) (k : ℕ) (r : Fin k) :
    armaMAVec q ma k r = if k - r.1 ≤ q then ma (k - r.1) else 0 := by rfl

/-- First piecewise branch of eq. (604): when $k \le q$, `armaMAVec q ma k r = ma (k - r)`. -/
theorem armaMAVec_of_le {q k : ℕ} (ma : ℕ → ℝ) (hkq : k ≤ q) (r : Fin k) :
    armaMAVec q ma k r = ma (k - r.1) := by
  rw [armaMAVec_apply, ite_eq_left_iff.mpr fun h ↦ absurd (Nat.sub_le k r.1 |>.trans hkq) h]

/-- Second piecewise branch of eq. (604): when $q < k$, the leading $k - q$ entries are $0$ and
the trailing $q$ entries are $b(q), \dots, b(1)$. -/
theorem armaMAVec_of_gt {q k : ℕ} (ma : ℕ → ℝ) (hqk : q < k) (r : Fin k) :
    armaMAVec q ma k r = if r.1 < k - q then 0 else ma (k - r.1) := by
  rw [armaMAVec_apply]
  by_cases hr : r.1 < k - q
  · have hgt : ¬ k - r.1 ≤ q := by omega
    simp [hr, hgt]
  · have hle : k - r.1 ≤ q := by omega
    simp [hr, hle]

/-- Strictly lower-triangular Toeplitz autoregressive matrix $\pmb{A}(k)$. -/
def armaARMat (p : ℕ) (ar : ℕ → ℝ) (k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.of fun r s ↦ if s.1 < r.1 ∧ r.1 - s.1 ≤ p then ar (r.1 - s.1) else 0

/-- Definitional equation for `armaARMat`. -/
theorem armaARMat_def (p : ℕ) (ar : ℕ → ℝ) (k : ℕ) :
    armaARMat p ar k = Matrix.of fun r s : Fin (k + 1) ↦
      if s.1 < r.1 ∧ r.1 - s.1 ≤ p then ar (r.1 - s.1) else 0 := by rfl

/-- Entrywise evaluation of `armaARMat`. -/
@[simp] theorem armaARMat_apply (p : ℕ) (ar : ℕ → ℝ) (k : ℕ) (r s : Fin (k + 1)) :
    armaARMat p ar k r s = if s.1 < r.1 ∧ r.1 - s.1 ≤ p then ar (r.1 - s.1) else 0 := by rfl

/-- Base case $\pmb{A}(0) = 0$. -/
@[simp] theorem armaARMat_zero (p : ℕ) (ar : ℕ → ℝ) : armaARMat p ar 0 = 0 := by
  ext r s; fin_cases r; fin_cases s; simp [armaARMat_apply]

/-- Unit lower-triangular Toeplitz moving-average matrix $\pmb{B}(k)$. -/
def armaMAMat (q : ℕ) (ma : ℕ → ℝ) (k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.of fun r s ↦
    if r = s then 1 else if s.1 < r.1 ∧ r.1 - s.1 ≤ q then ma (r.1 - s.1) else 0

/-- Definitional equation for `armaMAMat`. -/
theorem armaMAMat_def (q : ℕ) (ma : ℕ → ℝ) (k : ℕ) :
    armaMAMat q ma k = Matrix.of fun r s : Fin (k + 1) ↦
      if r = s then 1 else if s.1 < r.1 ∧ r.1 - s.1 ≤ q then ma (r.1 - s.1) else 0 := by rfl

/-- Entrywise evaluation of `armaMAMat`. -/
@[simp] theorem armaMAMat_apply (q : ℕ) (ma : ℕ → ℝ) (k : ℕ) (r s : Fin (k + 1)) :
    armaMAMat q ma k r s =
      if r = s then 1 else if s.1 < r.1 ∧ r.1 - s.1 ≤ q then ma (r.1 - s.1) else 0 := by rfl

/-- Base case $\pmb{B}(0) = 1$. -/
@[simp] theorem armaMAMat_zero (q : ℕ) (ma : ℕ → ℝ) : armaMAMat q ma 0 = 1 := by
  ext r s; fin_cases r; fin_cases s; simp [armaMAMat_apply]

/-- Bordered block recursion (587)–(611) for $\pmb{A}(k+1)$ via `TauCeti.finSumUnitEquiv`. -/
theorem armaARMat_reindex_symm_succ (p : ℕ) (ar : ℕ → ℝ) (k : ℕ) :
    (armaARMat p ar (k + 1)).reindex
        (TauCeti.finSumUnitEquiv (k + 1)).symm (TauCeti.finSumUnitEquiv (k + 1)).symm =
      Matrix.fromBlocks (armaARMat p ar k) 0
        (Matrix.replicateRow Unit (armaARVec p ar (k + 1))) 0 := by
  ext (r | ⟨⟩) (s | ⟨⟩)
  · simp [armaARMat_apply]
  · simp [armaARMat_apply, not_lt.mpr r.2.le]
  · simp [armaARMat_apply, armaARVec_apply, Nat.le_of_lt_succ s.2]
  · simp [armaARMat_apply]

/-- Bordered block reconstruction for $\pmb{A}(k+1)$ on `Fin (k + 2)`. -/
theorem armaARMat_succ (p : ℕ) (ar : ℕ → ℝ) (k : ℕ) :
    armaARMat p ar (k + 1) =
      (Matrix.fromBlocks (armaARMat p ar k) 0
        (Matrix.replicateRow Unit (armaARVec p ar (k + 1))) 0).reindex
        (TauCeti.finSumUnitEquiv (k + 1)) (TauCeti.finSumUnitEquiv (k + 1)) := by
  rw [← armaARMat_reindex_symm_succ]; simp

/-- Bordered block recursion (590)–(611) for $\pmb{B}(k+1)$ via `TauCeti.finSumUnitEquiv`. -/
theorem armaMAMat_reindex_symm_succ (q : ℕ) (ma : ℕ → ℝ) (k : ℕ) :
    (armaMAMat q ma (k + 1)).reindex
        (TauCeti.finSumUnitEquiv (k + 1)).symm (TauCeti.finSumUnitEquiv (k + 1)).symm =
      Matrix.fromBlocks (armaMAMat q ma k) 0
        (Matrix.replicateRow Unit (armaMAVec q ma (k + 1))) 1 := by
  ext (r | ⟨⟩) (s | ⟨⟩)
  · simp [armaMAMat_apply]
  · simp [armaMAMat_apply, Fin.ext_iff, r.2.ne, not_lt.mpr r.2.le]
  · simp [armaMAMat_apply, armaMAVec_apply, Fin.ext_iff, s.2.ne', Nat.le_of_lt_succ s.2]
  · simp [armaMAMat_apply]

/-- Bordered block reconstruction for $\pmb{B}(k+1)$ on `Fin (k + 2)`. -/
theorem armaMAMat_succ (q : ℕ) (ma : ℕ → ℝ) (k : ℕ) :
    armaMAMat q ma (k + 1) =
      (Matrix.fromBlocks (armaMAMat q ma k) 0
        (Matrix.replicateRow Unit (armaMAVec q ma (k + 1))) 1).reindex
        (TauCeti.finSumUnitEquiv (k + 1)) (TauCeti.finSumUnitEquiv (k + 1)) := by
  rw [← armaMAMat_reindex_symm_succ]; simp

/-- Leading principal submatrix of `armaARMat p ar (k + 1)` recovers `armaARMat p ar k`. -/
theorem armaARMat_submatrix_castSucc (p : ℕ) (ar : ℕ → ℝ) (k : ℕ) :
    (armaARMat p ar (k + 1)).submatrix Fin.castSucc Fin.castSucc = armaARMat p ar k := by
  ext r s; simp [armaARMat_apply]

/-- Leading principal submatrix of `armaMAMat q ma (k + 1)` recovers `armaMAMat q ma k`. -/
theorem armaMAMat_submatrix_castSucc (q : ℕ) (ma : ℕ → ℝ) (k : ℕ) :
    (armaMAMat q ma (k + 1)).submatrix Fin.castSucc Fin.castSucc = armaMAMat q ma k := by
  ext r s; simp [armaMAMat_apply]

/-- `1 - armaARMat p ar k` is lower triangular with unit (positive) diagonal. -/
theorem one_sub_armaARMat_isPosDiagLowerTriangular (p : ℕ) (ar : ℕ → ℝ) (k : ℕ) :
    (1 - armaARMat p ar k).IsPosDiagLowerTriangular := by
  refine ⟨fun r s hrs ↦ ?_, fun r ↦ by simp [armaARMat_apply]⟩
  have hlt : r < s := OrderDual.toDual_lt_toDual.mp hrs
  simp [Matrix.one_apply_ne hlt.ne, armaARMat_apply, not_lt.mpr (Fin.le_def.mp hlt.le)]

/-- `armaMAMat q ma k` is lower triangular with unit (positive) diagonal. -/
theorem armaMAMat_isPosDiagLowerTriangular (q : ℕ) (ma : ℕ → ℝ) (k : ℕ) :
    (armaMAMat q ma k).IsPosDiagLowerTriangular := by
  refine ⟨fun r s hrs ↦ ?_, fun r ↦ by simp [armaMAMat_apply]⟩
  have hlt : r < s := OrderDual.toDual_lt_toDual.mp hrs
  simp [armaMAMat_apply, hlt.ne, not_lt.mpr (Fin.le_def.mp hlt.le)]

/-- Closed-form ARMA Cholesky factor $\pmb{L}(k) = \sigma (I_{k+1} - \pmb{A}(k))^{-1} \pmb{B}(k)$
(eq. (584)). -/
def armaCholeskyMat (σ : ℝ) (p : ℕ) (ar : ℕ → ℝ) (q : ℕ) (ma : ℕ → ℝ) (k : ℕ) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  σ • ((1 - armaARMat p ar k)⁻¹ * armaMAMat q ma k)

/-- Definitional equation for `armaCholeskyMat`. -/
theorem armaCholeskyMat_def (σ : ℝ) (p : ℕ) (ar : ℕ → ℝ) (q : ℕ) (ma : ℕ → ℝ) (k : ℕ) :
    armaCholeskyMat σ p ar q ma k = σ • ((1 - armaARMat p ar k)⁻¹ * armaMAMat q ma k) := by rfl

/-- For $\sigma > 0$, `armaCholeskyMat` is lower triangular with strictly positive diagonal. -/
theorem armaCholeskyMat_isPosDiagLowerTriangular {σ : ℝ} (hσ : 0 < σ) (p : ℕ) (ar : ℕ → ℝ)
    (q : ℕ) (ma : ℕ → ℝ) (k : ℕ) :
    (armaCholeskyMat σ p ar q ma k).IsPosDiagLowerTriangular := by
  rw [armaCholeskyMat_def]
  exact (((one_sub_armaARMat_isPosDiagLowerTriangular p ar k).inv).mul
    (armaMAMat_isPosDiagLowerTriangular q ma k)).smul hσ

/-! ### 2. Matrix-Vector ARMA Equivalence and Theorem 1 -/

private lemma sum_fin_lt_sub_le_eq_sum_Icc {k m : ℕ} (c f : ℕ → ℝ) (r : Fin (k + 1)) :
    (∑ s : Fin (k + 1), (if s.1 < r.1 ∧ r.1 - s.1 ≤ m then c (r.1 - s.1) else 0) * f s.1) =
      ∑ j ∈ Finset.Icc 1 m, if j ≤ r.1 then c j * f (r.1 - j) else 0 := by
  have hL : (∑ s : Fin (k + 1),
      (if s.1 < r.1 ∧ r.1 - s.1 ≤ m then c (r.1 - s.1) else 0) * f s.1) =
      ∑ s ∈ Finset.univ.filter (fun s : Fin (k + 1) ↦ s.1 < r.1 ∧ r.1 - s.1 ≤ m),
        c (r.1 - s.1) * f s.1 := by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  have hR : (∑ j ∈ Finset.Icc 1 m, if j ≤ r.1 then c j * f (r.1 - j) else 0) =
      ∑ j ∈ (Finset.Icc 1 m).filter (fun j ↦ j ≤ r.1), c j * f (r.1 - j) :=
    (Finset.sum_filter _ _).symm
  rw [hL, hR]
  refine Finset.sum_bij (fun s _ ↦ r.1 - s.1)
    (fun s hs ↦ by
      have := (Finset.mem_filter.mp hs).2; simp only [Finset.mem_filter, Finset.mem_Icc]; omega)
    (fun s₁ hs₁ s₂ hs₂ _ ↦ Fin.ext (by
      have := (Finset.mem_filter.mp hs₁).2; have := (Finset.mem_filter.mp hs₂).2; omega))
    (fun j hj ↦ by
      obtain ⟨hjm, _⟩ := Finset.mem_filter.mp hj; have := Finset.mem_Icc.mp hjm
      exact ⟨⟨r.1 - j, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩,
        by dsimp; omega⟩)
    (fun s hs ↦ by have := (Finset.mem_filter.mp hs).2; rw [show r.1 - (r.1 - s.1) = s.1 by omega])

private lemma armaMAMat_mulVec_apply (q : ℕ) (ma : ℕ → ℝ) (x : ℕ → ℝ) (k : ℕ)
    (r : Fin (k + 1)) :
    (armaMAMat q ma k *ᵥ fun s : Fin (k + 1) ↦ x s.1) r =
      x r.1 + ∑ j ∈ Finset.Icc 1 q, if j ≤ r.1 then ma j * x (r.1 - j) else 0 := by
  have hsplit : (armaMAMat q ma k *ᵥ fun s : Fin (k + 1) ↦ x s.1) r = ∑ s : Fin (k + 1),
      ((if r = s then (1 : ℝ) else 0) * x s.1 +
        (if s.1 < r.1 ∧ r.1 - s.1 ≤ q then ma (r.1 - s.1) else 0) * x s.1) := by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun s _ ↦ by by_cases hrs : r = s <;> simp [armaMAMat_apply, hrs]
  rw [hsplit, Finset.sum_add_distrib, sum_fin_lt_sub_le_eq_sum_Icc]
  congr 1
  rw [Finset.sum_eq_single r (fun s _ hsr ↦ by simp [Ne.symm hsr])
    (fun hr ↦ absurd (Finset.mem_univ r) hr)]; simp

private lemma one_sub_armaARMat_mulVec_apply (p : ℕ) (ar : ℕ → ℝ) (y : ℕ → ℝ) (k : ℕ)
    (r : Fin (k + 1)) :
    ((1 - armaARMat p ar k) *ᵥ fun s : Fin (k + 1) ↦ y s.1) r =
      y r.1 - ∑ j ∈ Finset.Icc 1 p, if j ≤ r.1 then ar j * y (r.1 - j) else 0 := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]; congr 1
  simpa [Matrix.mulVec, dotProduct, armaARMat_apply] using sum_fin_lt_sub_le_eq_sum_Icc ar y r

/-- Matrix-vector equivalence for causal ARMA$(p, q)$ recursions (eq. (616)):
$(I_{k+1} - \pmb{A}(k)) \pmb{y}(k) = \pmb{B}(k) \pmb{x}(k)$. -/
theorem one_sub_armaARMat_mulVec_armaRec (p q : ℕ) (ar ma x : ℕ → ℝ) (k : ℕ) :
    (1 - armaARMat p ar k) *ᵥ (fun r : Fin (k + 1) ↦ armaRec p q ar ma x r) =
      armaMAMat q ma k *ᵥ (fun r : Fin (k + 1) ↦ x r) := by
  ext r; rw [one_sub_armaARMat_mulVec_apply, armaMAMat_mulVec_apply, armaRec_apply]; ring

/-- Explicit triangular solve $\pmb{y}(k) = (I_{k+1} - \pmb{A}(k))^{-1} \pmb{B}(k) \pmb{x}(k)$. -/
theorem armaRec_eq_inv_mulVec (p q : ℕ) (ar ma x : ℕ → ℝ) (k : ℕ) :
    (fun r : Fin (k + 1) ↦ armaRec p q ar ma x r) =
      (1 - armaARMat p ar k)⁻¹ *ᵥ (armaMAMat q ma k *ᵥ (fun r : Fin (k + 1) ↦ x r)) := by
  have hinv := (one_sub_armaARMat_isPosDiagLowerTriangular p ar k).inv_mul
  rw [← one_sub_armaARMat_mulVec_armaRec, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]

/-- Cholesky-matrix representation for scaled inputs $\sigma x$:
$\pmb{y}(k) = \pmb{L}(k) \pmb{x}(k)$ (eq. (621)). -/
theorem armaRec_smul_eq_armaCholeskyMat_mulVec (σ : ℝ) (p q : ℕ) (ar ma x : ℕ → ℝ) (k : ℕ) :
    (fun r : Fin (k + 1) ↦ armaRec p q ar ma (fun t ↦ σ * x t) r) =
      armaCholeskyMat σ p ar q ma k *ᵥ (fun r : Fin (k + 1) ↦ x r) := by
  rw [armaCholeskyMat_def, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_smul, ← Matrix.mulVec_smul]
  exact armaRec_eq_inv_mulVec p q ar ma (fun t ↦ σ * x t) k

/-- Sample-path linear representation $\pmb{n}_i(k) = \pmb{L}_i(k) \pmb{\epsilon}_i(k)$. -/
theorem armaNoiseSeq_eq_armaCholeskyMat_mulVec {N : ℕ} {Ω : Type*} (M : DistributedARMA N)
    (eps : Fin N → ℕ → Ω → ℝ) (i : Fin N) (k : ℕ) (ω : Ω) :
    (fun r : Fin (k + 1) ↦ armaNoiseSeq M eps i r ω) =
      armaCholeskyMat M.sigma (M.p i) (M.a i) (M.q i) (M.b i) k *ᵥ
        (fun r : Fin (k + 1) ↦ eps i r ω) := by
  simp only [armaNoiseSeq_def]
  exact armaRec_smul_eq_armaCholeskyMat_mulVec M.sigma (M.p i) (M.q i) (M.a i) (M.b i)
    (fun t ↦ eps i t ω) k

private lemma armaNoiseSeq_vec_eq_mulVec {N : ℕ} {Ω : Type*} (M : DistributedARMA N)
    (eps : Fin N → ℕ → Ω → ℝ) (i : Fin N) (k : ℕ) :
    (fun ω (r : Fin (k + 1)) ↦ armaNoiseSeq M eps i r ω) =
      fun ω ↦ armaCholeskyMat M.sigma (M.p i) (M.a i) (M.q i) (M.b i) k *ᵥ
        (fun r : Fin (k + 1) ↦ eps i r ω) := by
  ext ω r; exact congrFun (armaNoiseSeq_eq_armaCholeskyMat_mulVec M eps i k ω) r

/-- Coordinate independence projection of `IsStandardGaussianWGN`. -/
theorem IsStandardGaussianWGN.iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {eps : Fin N → ℕ → Ω → ℝ} (heps : IsStandardGaussianWGN P eps) :
    iIndepFun (fun (ik : Fin N × ℕ) ω ↦ eps ik.1 ik.2 ω) P := by
  rw [isStandardGaussianWGN_def] at heps; exact heps.1

/-- Standard normal marginal law projection of `IsStandardGaussianWGN`. -/
theorem IsStandardGaussianWGN.hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {eps : Fin N → ℕ → Ω → ℝ} (heps : IsStandardGaussianWGN P eps)
    (i : Fin N) (k : ℕ) : HasLaw (fun ω ↦ eps i k ω) (gaussianReal 0 1) P := by
  rw [isStandardGaussianWGN_def] at heps; exact heps.2 i k

/-- Joint Gaussian law of a finite-horizon standard WGN vector for agent $i$. -/
theorem isStandardGaussianWGN_hasGaussianLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {eps : Fin N → ℕ → Ω → ℝ} (heps : IsStandardGaussianWGN P eps)
    (i : Fin N) (k : ℕ) : HasGaussianLaw (fun ω (r : Fin (k + 1)) ↦ eps i r ω) P :=
  iIndepFun.hasGaussianLaw (fun r ↦ (heps.hasLaw i r.1).hasGaussianLaw) <|
    heps.iIndepFun.precomp (g := fun r : Fin (k + 1) ↦ (i, r.1)) fun _ _ h ↦
      Fin.ext (congrArg Prod.snd h)

/-- Mean vector of a finite-horizon standard WGN vector is zero. -/
theorem isStandardGaussianWGN_vecMean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {eps : Fin N → ℕ → Ω → ℝ} (heps : IsStandardGaussianWGN P eps)
    (i : Fin N) (k : ℕ) : vecMean P (fun ω (r : Fin (k + 1)) ↦ eps i r ω) = 0 := by
  ext r
  rw [vecMean_apply, (heps.hasLaw i r.1).integral_eq, integral_id_gaussianReal, Pi.zero_apply]

/-- Covariance matrix of a finite-horizon standard WGN vector is the identity matrix. -/
theorem isStandardGaussianWGN_vecCov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {eps : Fin N → ℕ → Ω → ℝ} (heps : IsStandardGaussianWGN P eps)
    (i : Fin N) (k : ℕ) : vecCov P (fun ω (r : Fin (k + 1)) ↦ eps i r ω) = 1 := by
  ext r s; rw [vecCov_apply]
  by_cases hrs : r = s
  · subst hrs
    have hg : HasGaussianLaw (fun ω ↦ eps i r.1 ω) P := (heps.hasLaw i r.1).hasGaussianLaw
    have hvm : Var[fun ω ↦ eps i r.1 ω; P] = Var[id; P.map (fun ω ↦ eps i r.1 ω)] :=
      (variance_map measurable_id'.aemeasurable hg.aemeasurable).symm
    rw [Matrix.one_apply_eq, covariance_self hg.aemeasurable, hvm, (heps.hasLaw i r.1).map_eq,
      variance_id_gaussianReal]; rfl
  · rw [Matrix.one_apply_ne hrs]
    exact (heps.iIndepFun.indepFun (i := (i, r.1)) (j := (i, s.1))
      fun h ↦ hrs (Fin.ext (congrArg Prod.snd h))).covariance_eq_zero
      (heps.hasLaw i r.1).hasGaussianLaw.memLp_two (heps.hasLaw i s.1).hasGaussianLaw.memLp_two

/-- Under standard Gaussian WGN, each agent's finite-horizon ARMA noise vector is Gaussian. -/
theorem armaNoiseSeq_hasGaussianLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} (M : DistributedARMA N) {eps : Fin N → ℕ → Ω → ℝ}
    (heps : IsStandardGaussianWGN P eps) (i : Fin N) (k : ℕ) :
    HasGaussianLaw (fun ω (r : Fin (k + 1)) ↦ armaNoiseSeq M eps i r ω) P := by
  let L := armaCholeskyMat M.sigma (M.p i) (M.a i) (M.q i) (M.b i) k
  have hfun : (fun ω (r : Fin (k + 1)) ↦ armaNoiseSeq M eps i r ω) =
      (L.mulVecLin.toContinuousLinearMap : (Fin (k + 1) → ℝ) →L[ℝ] (Fin (k + 1) → ℝ)) ∘
        (fun ω (r : Fin (k + 1)) ↦ eps i r ω) := armaNoiseSeq_vec_eq_mulVec M eps i k
  rw [hfun]; exact (isStandardGaussianWGN_hasGaussianLaw heps i k).map _

/-- Under standard Gaussian WGN, each ARMA noise variable has zero mean. -/
theorem armaNoiseSeq_integral_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} (M : DistributedARMA N) {eps : Fin N → ℕ → Ω → ℝ}
    (heps : IsStandardGaussianWGN P eps) (i : Fin N) (k : ℕ) :
    ∫ ω, armaNoiseSeq M eps i k ω ∂P = 0 := by
  let L := armaCholeskyMat M.sigma (M.p i) (M.a i) (M.q i) (M.b i) k
  have hmean : vecMean P (fun ω (r : Fin (k + 1)) ↦ armaNoiseSeq M eps i r ω) = 0 := by
    rw [armaNoiseSeq_vec_eq_mulVec M eps i k,
      vecMean_mulVec L (fun r ↦ (heps.hasLaw i r.1).hasGaussianLaw.integrable),
      isStandardGaussianWGN_vecMean heps i k, Matrix.mulVec_zero]
  simpa [vecMean_apply] using congrFun hmean (Fin.last k)

/-- **Theorem 1 (Covariance factorization)**: $\pmb{\Sigma}_i(k) = \pmb{L}_i(k) \pmb{L}_i(k)^T$. -/
theorem theorem1_armaCholesky_cov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} (M : DistributedARMA N) {eps : Fin N → ℕ → Ω → ℝ}
    (heps : IsStandardGaussianWGN P eps) (i : Fin N) (k : ℕ) :
    noiseCov P (armaNoiseSeq M eps) i k =
      armaCholeskyMat M.sigma (M.p i) (M.a i) (M.q i) (M.b i) k *
        (armaCholeskyMat M.sigma (M.p i) (M.a i) (M.q i) (M.b i) k)ᵀ := by
  let : IsProbabilityMeasure P := heps.iIndepFun.isProbabilityMeasure
  let L := armaCholeskyMat M.sigma (M.p i) (M.a i) (M.q i) (M.b i) k
  rw [noiseCov_def, armaNoiseSeq_vec_eq_mulVec M eps i k,
    vecCov_mulVec L (fun r ↦ (heps.hasLaw i r.1).hasGaussianLaw.memLp_two),
    isStandardGaussianWGN_vecCov heps i k, Matrix.mul_one]

/-- **Theorem 1 (Positive definiteness)**: $\pmb{\Sigma}_i(k)$ is strictly positive definite. -/
theorem theorem1_armaCholesky_posDef {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} (M : DistributedARMA N) {eps : Fin N → ℕ → Ω → ℝ}
    (heps : IsStandardGaussianWGN P eps) (i : Fin N) (k : ℕ) :
    (noiseCov P (armaNoiseSeq M eps) i k).PosDef := by
  rw [theorem1_armaCholesky_cov M heps i k]
  exact (armaCholeskyMat_isPosDiagLowerTriangular M.sigma_pos (M.p i) (M.a i) (M.q i) (M.b i)
    k).posDef_mul_transpose

/-- **Theorem 1 (Exact Cholesky identification)**: `armaCholeskyMat` equals `choleskyFactor`. -/
theorem theorem1_armaCholesky_factor {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} (M : DistributedARMA N) {eps : Fin N → ℕ → Ω → ℝ}
    (heps : IsStandardGaussianWGN P eps) (i : Fin N) (k : ℕ) :
    armaCholeskyMat M.sigma (M.p i) (M.a i) (M.q i) (M.b i) k =
      choleskyFactor P (armaNoiseSeq M eps) i k (theorem1_armaCholesky_posDef M heps i k) :=
  eq_choleskyFactor_of_isPosDiagLowerTriangular P (armaNoiseSeq M eps) i k
    (theorem1_armaCholesky_posDef M heps i k)
    (armaCholeskyMat_isPosDiagLowerTriangular M.sigma_pos (M.p i) (M.a i) (M.q i) (M.b i) k)
    (theorem1_armaCholesky_cov M heps i k).symm

private lemma measurable_armaRec (p q : ℕ) (ar ma : ℕ → ℝ) :
    Measurable fun x : ℕ → ℝ ↦ armaRec p q ar ma x := by
  rw [measurable_pi_iff]; intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hfun : (fun x : ℕ → ℝ ↦ armaRec p q ar ma x k) = fun x ↦
        (∑ j ∈ Finset.Icc 1 p, if j ≤ k then ar j * armaRec p q ar ma x (k - j) else 0) +
          x k + (∑ j ∈ Finset.Icc 1 q, if j ≤ k then ma j * x (k - j) else 0) := by
      ext x; exact armaRec_apply p q ar ma x k
    rw [hfun]
    refine ((Finset.measurable_sum _ fun j hj ↦ ?_).add (measurable_pi_apply k)).add
      (Finset.measurable_sum _ fun j _ ↦ ?_)
    · by_cases hjk : j ≤ k
      · simp only [hjk, ↓reduceIte]
        exact measurable_const.mul
          (ih (k - j) (Nat.sub_lt (by have := (Finset.mem_Icc.mp hj).1; omega)
            (Finset.mem_Icc.mp hj).1))
      · simp [hjk]
    · by_cases hjk : j ≤ k
      · simp only [hjk, ↓reduceIte]; exact measurable_const.mul (measurable_pi_apply (k - j))
      · simp [hjk]

private lemma isStandardGaussianWGN_iIndepFun_traj {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℕ} {eps : Fin N → ℕ → Ω → ℝ} (heps : IsStandardGaussianWGN P eps) :
    iIndepFun (fun (i : Fin N) ω (k : ℕ) ↦ eps i k ω) P := by
  let : IsProbabilityMeasure P := heps.iIndepFun.isProbabilityMeasure
  have hae_ik : ∀ ik : Fin N × ℕ, AEMeasurable (fun ω ↦ eps ik.1 ik.2 ω) P :=
    fun ik ↦ (heps.hasLaw ik.1 ik.2).aemeasurable
  have hae_i : ∀ i : Fin N, AEMeasurable (fun ω (k : ℕ) ↦ eps i k ω) P :=
    fun i ↦ aemeasurable_pi_iff.mpr fun k ↦ (heps.hasLaw i k).aemeasurable
  have hcurry : P.map (fun ω (i : Fin N) (k : ℕ) ↦ eps i k ω) =
      Measure.infinitePi (fun i : Fin N ↦
        Measure.infinitePi (fun k : ℕ ↦ P.map (fun ω ↦ eps i k ω))) := by
    have hcomp : ((MeasurableEquiv.curry (Fin N) ℕ ℝ) ∘
        (fun ω (ik : Fin N × ℕ) ↦ eps ik.1 ik.2 ω)) = fun ω i k ↦ eps i k ω := rfl
    rw [← hcomp, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop)
      (aemeasurable_pi_iff.mpr hae_ik), heps.iIndepFun.map_fun_eq_infinitePi_map₀' hae_ik]
    exact Measure.infinitePi_map_curry (fun i k ↦ P.map (fun ω ↦ eps i k ω))
  have heval : ∀ i : Fin N, P.map (fun ω (k : ℕ) ↦ eps i k ω) =
      Measure.infinitePi (fun k : ℕ ↦ P.map (fun ω ↦ eps i k ω)) := fun i ↦ by
    have hfi : ((fun x : Fin N → ℕ → ℝ ↦ x i) ∘ (fun ω j k ↦ eps j k ω)) =
        fun ω k ↦ eps i k ω := rfl
    rw [← hfi, ← AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable
      (aemeasurable_pi_iff.mpr hae_i), hcurry, Measure.infinitePi_map_eval]
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map₀' hae_i, hcurry]; simp_rw [heval]

/-- **Process-level spatial independence**: ARMA noise driven by standard Gaussian WGN satisfies
`HasSpatiallyIndepGaussianNoise`. -/
theorem armaNoiseSeq_hasSpatiallyIndepGaussianNoise {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℕ} (M : DistributedARMA N) {eps : Fin N → ℕ → Ω → ℝ}
    (heps : IsStandardGaussianWGN P eps) :
    HasSpatiallyIndepGaussianNoise P (armaNoiseSeq M eps) := by
  let : IsProbabilityMeasure P := heps.iIndepFun.isProbabilityMeasure
  have hfilter : ∀ i : Fin N, Measurable
      (fun x : ℕ → ℝ ↦ armaRec (M.p i) (M.q i) (M.a i) (M.b i) (fun t ↦ M.sigma * x t)) :=
    fun i ↦ (measurable_armaRec (M.p i) (M.q i) (M.a i) (M.b i)).comp
      (measurable_pi_iff.mpr fun t ↦ measurable_const.mul (measurable_pi_apply t))
  have hindep : iIndepFun (fun i ω k ↦ armaNoiseSeq M eps i k ω) P := by
    have hcomp := (isStandardGaussianWGN_iIndepFun_traj heps).comp₀
      (fun i (x : ℕ → ℝ) ↦ armaRec (M.p i) (M.q i) (M.a i) (M.b i) (fun t ↦ M.sigma * x t))
      (fun i ↦ aemeasurable_pi_iff.mpr fun k ↦ (heps.hasLaw i k).aemeasurable)
      (fun i ↦ (hfilter i).aemeasurable)
    simpa only [Function.comp_def, armaNoiseSeq_def] using hcomp
  rw [hasSpatiallyIndepGaussianNoise_def]
  exact ⟨hindep, armaNoiseSeq_hasGaussianLaw M heps, armaNoiseSeq_integral_eq_zero M heps,
    theorem1_armaCholesky_posDef M heps⟩

/-! ### 3. Theorem 2: Constant-Memory ARMA Whitening Filter Equivalence -/

/-- Constant-memory causal $\mathrm{ARMA}(p, q)$ whitening filter (eq. (659)). -/
def armaWhiteningFilter (σ : ℝ) (p q : ℕ) (ar ma : ℕ → ℝ) (z : ℕ → ℝ) : ℕ → ℝ
  | k =>
    -(∑ j ∈ Finset.Icc 1 q,
        if _h : 1 ≤ j ∧ j ≤ k then ma j * armaWhiteningFilter σ p q ar ma z (k - j) else 0) +
      z k / σ -
      (∑ j ∈ Finset.Icc 1 p, if j ≤ k then (ar j / σ) * z (k - j) else 0)
termination_by k => k
decreasing_by
  exact Nat.sub_lt (lt_of_lt_of_le (by omega : 0 < j) _h.2) _h.1

/-- Unfolding recurrence equation (659) for `armaWhiteningFilter`. -/
theorem armaWhiteningFilter_apply (σ : ℝ) (p q : ℕ) (ar ma : ℕ → ℝ) (z : ℕ → ℝ) (k : ℕ) :
    armaWhiteningFilter σ p q ar ma z k =
      -(∑ j ∈ Finset.Icc 1 q,
          if j ≤ k then ma j * armaWhiteningFilter σ p q ar ma z (k - j) else 0) +
        z k / σ -
        (∑ j ∈ Finset.Icc 1 p, if j ≤ k then (ar j / σ) * z (k - j) else 0) := by
  rw [armaWhiteningFilter]; congr 2; congr 1
  exact Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_Icc.mp hj).1]

/-- Integer-time recurrence equation (659)–(661) with zero initial conditions
$\widehat{z}(t) = z(t) = 0$ for $t < 0$. -/
theorem causalExtend_armaWhiteningFilter (σ : ℝ) (p q : ℕ) (ar ma z : ℕ → ℝ) (k : ℕ) :
    causalExtend (armaWhiteningFilter σ p q ar ma z) (k : ℤ) =
      -(∑ j ∈ Finset.Icc 1 q,
          ma j * causalExtend (armaWhiteningFilter σ p q ar ma z) ((k : ℤ) - (j : ℤ))) +
        causalExtend z (k : ℤ) / σ -
        (∑ j ∈ Finset.Icc 1 p, (ar j / σ) * causalExtend z ((k : ℤ) - (j : ℤ))) := by
  rw [causalExtend_natCast, armaWhiteningFilter_apply, causalExtend_natCast]
  refine congrArg₂ (· - ·) (congrArg₂ (· + ·) (congrArg Neg.neg ?_) rfl) ?_
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hjk : j ≤ k
    · have htoNat : ((k : ℤ) - (j : ℤ)).toNat = k - j := by omega
      simp [hjk, causalExtend_def, htoNat]
    · have hneg : (k : ℤ) - (j : ℤ) < 0 := by omega
      simp [hjk, causalExtend_of_neg _ hneg]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hjk : j ≤ k
    · have htoNat : ((k : ℤ) - (j : ℤ)).toNat = k - j := by omega
      simp [hjk, causalExtend_def, htoNat]
    · have hneg : (k : ℤ) - (j : ℤ) < 0 := by omega
      simp [hjk, causalExtend_of_neg _ hneg]

/-- Matrix-vector whitening identity (eq. (671)):
$\pmb{B}(k) \widehat{\pmb{z}}(k) = \frac{1}{\sigma} (I_{k+1} - \pmb{A}(k)) \pmb{z}(k)$. -/
theorem armaMAMat_mulVec_armaWhiteningFilter (σ : ℝ) (p q : ℕ) (ar ma z : ℕ → ℝ) (k : ℕ) :
    armaMAMat q ma k *ᵥ (fun r : Fin (k + 1) ↦ armaWhiteningFilter σ p q ar ma z r) =
      σ⁻¹ • ((1 - armaARMat p ar k) *ᵥ (fun r : Fin (k + 1) ↦ z r)) := by
  ext r
  rw [armaMAMat_mulVec_apply, Pi.smul_apply, smul_eq_mul, one_sub_armaARMat_mulVec_apply,
    armaWhiteningFilter_apply]
  have hsum : (∑ j ∈ Finset.Icc 1 p, if j ≤ r.1 then (ar j / σ) * z (r.1 - j) else 0) =
      σ⁻¹ * (∑ j ∈ Finset.Icc 1 p, if j ≤ r.1 then ar j * z (r.1 - j) else 0) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  rw [hsum, div_eq_mul_inv]; ring

/-- **Theorem 2 (ARMA filter interpretation)**: for $\sigma > 0$, $\pmb{L}(k)^{-1} \pmb{z}(k)$
coincides with the first $k + 1$ outputs of `armaWhiteningFilter`. -/
theorem theorem2_armaWhiteningFilter {σ : ℝ} (hσ : 0 < σ) (p q : ℕ) (ar ma z : ℕ → ℝ) (k : ℕ) :
    whitenVec (armaCholeskyMat σ p ar q ma k) z =
      fun r : Fin (k + 1) ↦ armaWhiteningFilter σ p q ar ma z r := by
  let L := armaCholeskyMat σ p ar q ma k
  have hL : L.IsPosDiagLowerTriangular := armaCholeskyMat_isPosDiagLowerTriangular hσ p ar q ma k
  have hLmul : L *ᵥ (fun r : Fin (k + 1) ↦ armaWhiteningFilter σ p q ar ma z r) =
      fun r : Fin (k + 1) ↦ z r := by
    change (σ • ((1 - armaARMat p ar k)⁻¹ * armaMAMat q ma k)) *ᵥ _ = _
    rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, armaMAMat_mulVec_armaWhiteningFilter,
      Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hσ.ne', one_smul, Matrix.mulVec_mulVec,
      (one_sub_armaARMat_isPosDiagLowerTriangular p ar k).inv_mul, Matrix.one_mulVec]
  rw [whitenVec_def, ← hLmul, Matrix.mulVec_mulVec, hL.inv_mul, Matrix.one_mulVec]

/-- **Theorem 2 (Scalar innovation corollary)**: `whitenStep` equals `armaWhiteningFilter`. -/
theorem theorem2_armaWhiteningFilter_step {σ : ℝ} (hσ : 0 < σ) (p q : ℕ)
    (ar ma z : ℕ → ℝ) (k : ℕ) :
    whitenStep (armaCholeskyMat σ p ar q ma k) z = armaWhiteningFilter σ p q ar ma z k := by
  rw [whitenStep_def, ← whitenVec_def, theorem2_armaWhiteningFilter hσ p q ar ma z k]; simp

/-- Inverse filter property (L674): whitening `armaNoiseSeq` recovers $\epsilon_i(k)$ exactly. -/
theorem armaWhiteningFilter_armaNoiseSeq {N : ℕ} {Ω : Type*} (M : DistributedARMA N)
    (eps : Fin N → ℕ → Ω → ℝ) (i : Fin N) (k : ℕ) (ω : Ω) :
    armaWhiteningFilter M.sigma (M.p i) (M.q i) (M.a i) (M.b i)
        (fun t ↦ armaNoiseSeq M eps i t ω) k = eps i k ω := by
  let L := armaCholeskyMat M.sigma (M.p i) (M.a i) (M.q i) (M.b i) k
  have hL := armaCholeskyMat_isPosDiagLowerTriangular M.sigma_pos (M.p i) (M.a i) (M.q i) (M.b i) k
  rw [← theorem2_armaWhiteningFilter_step M.sigma_pos, whitenStep_def,
    armaNoiseSeq_eq_armaCholeskyMat_mulVec M eps i k ω, Matrix.mulVec_mulVec, hL.inv_mul,
    Matrix.one_mulVec]; simp

private lemma coeff_lag_mul_powerSeries (m k : ℕ) (c f : ℕ → ℝ) (sgn : ℝ)
    (P : Polynomial ℝ) (h0 : P.coeff 0 = 1)
    (hpos : ∀ j : ℕ, 1 ≤ j → P.coeff j = if j ≤ m then sgn * c j else 0) :
    PowerSeries.coeff k ((P : PowerSeries ℝ) * PowerSeries.mk f) =
      f k + sgn * ∑ j ∈ Finset.Icc 1 m, if j ≤ k then c j * f (k - j) else 0 := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b ↦ PowerSeries.coeff a (P : PowerSeries ℝ) * PowerSeries.coeff b (PowerSeries.mk f)),
    Finset.sum_range_succ']
  simp only [Polynomial.coeff_coe, PowerSeries.coeff_mk, Nat.sub_zero, h0, one_mul]
  rw [add_comm]; congr 1
  have h1 : (∑ j ∈ Finset.range k, P.coeff (j + 1) * f (k - (j + 1))) =
      ∑ j ∈ (Finset.Icc 1 k).filter (fun j ↦ j ≤ m), sgn * (c j * f (k - j)) := by
    rw [Finset.sum_filter]
    exact Finset.sum_bij (fun j _ ↦ j + 1)
      (fun j hj ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun j hj ↦ ⟨j - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega),
        by have := Finset.mem_Icc.mp hj; omega⟩)
      (fun j _ ↦ by rw [hpos (j + 1) (by omega)]; split_ifs <;> ring)
  have h2 : sgn * (∑ j ∈ Finset.Icc 1 m, if j ≤ k then c j * f (k - j) else 0) =
      ∑ j ∈ (Finset.Icc 1 m).filter (fun j ↦ j ≤ k), sgn * (c j * f (k - j)) := by
    rw [Finset.sum_filter, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  rw [h1, h2]; congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega

/-- Formal power-series identity for `armaRec`:
$A(X) \cdot \sum y_k X^k = B(X) \cdot \sum x_k X^k$. -/
theorem arLagPoly_mul_powerSeries_armaRec (p q : ℕ) (ar ma x : ℕ → ℝ) :
    (arLagPoly p ar : PowerSeries ℝ) * PowerSeries.mk (armaRec p q ar ma x) =
      (maLagPoly q ma : PowerSeries ℝ) * PowerSeries.mk x := by
  ext k
  have hL := coeff_lag_mul_powerSeries p k ar (armaRec p q ar ma x) (-1) (arLagPoly p ar)
    (arLagPoly_coeff_zero p ar) (fun j hj ↦ by rw [arLagPoly_coeff_pos p ar hj]; split_ifs <;> ring)
  have hR := coeff_lag_mul_powerSeries q k ma x 1 (maLagPoly q ma)
    (maLagPoly_coeff_zero q ma) (fun j hj ↦ by rw [maLagPoly_coeff_pos q ma hj]; split_ifs <;> ring)
  rw [hL, hR, armaRec_apply]; ring

/-- Formal power-series identity for `armaWhiteningFilter`:
$B(X) \cdot \sum \widehat{z}_k X^k = \sigma^{-1} A(X) \cdot \sum z_k X^k$. -/
theorem maLagPoly_mul_powerSeries_armaWhiteningFilter (σ : ℝ) (p q : ℕ) (ar ma z : ℕ → ℝ) :
    (maLagPoly q ma : PowerSeries ℝ) * PowerSeries.mk (armaWhiteningFilter σ p q ar ma z) =
      (Polynomial.C σ⁻¹ : PowerSeries ℝ) * (arLagPoly p ar : PowerSeries ℝ) *
        PowerSeries.mk z := by
  ext k
  have hL := coeff_lag_mul_powerSeries q k ma (armaWhiteningFilter σ p q ar ma z) 1
    (maLagPoly q ma) (maLagPoly_coeff_zero q ma)
    (fun j hj ↦ by rw [maLagPoly_coeff_pos q ma hj]; split_ifs <;> ring)
  have hR := coeff_lag_mul_powerSeries p k ar z (-1) (arLagPoly p ar)
    (arLagPoly_coeff_zero p ar) (fun j hj ↦ by rw [arLagPoly_coeff_pos p ar hj]; split_ifs <;> ring)
  rw [mul_assoc, Polynomial.coe_C, PowerSeries.coeff_C_mul, hR, hL, armaWhiteningFilter_apply]
  have hsum : (∑ j ∈ Finset.Icc 1 p, if j ≤ k then (ar j / σ) * z (k - j) else 0) =
      σ⁻¹ * (∑ j ∈ Finset.Icc 1 p, if j ≤ k then ar j * z (k - j) else 0) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  rw [hsum, div_eq_mul_inv]; ring

/-- Transfer identity `rawWhitenedDenom M i * ∑ θ̂_i(k) X^k = rawWhitenedNum M i`. -/
theorem rawWhitenedDenom_mul_powerSeries_whitenedSignal {N : ℕ} (M : DistributedARMA N)
    (i : Fin N) :
    (rawWhitenedDenom M i : PowerSeries ℝ) *
        PowerSeries.mk (armaWhiteningFilter M.sigma (M.p i) (M.q i) (M.a i) (M.b i)
          (armaSignalSeq M i)) =
      (rawWhitenedNum M i : PowerSeries ℝ) := by
  have himp : PowerSeries.mk (fun k ↦ M.amp * unitImpulseReal k) =
      (Polynomial.C M.amp : PowerSeries ℝ) := by ext k; cases k <;> simp
  have hsig : (arLagPoly (M.pBar i) (M.aBar i) : PowerSeries ℝ) *
      PowerSeries.mk (armaSignalSeq M i) =
      (maLagPoly (M.qBar i) (M.bBar i) : PowerSeries ℝ) * (Polynomial.C M.amp : PowerSeries ℝ) := by
    rw [armaSignalSeq_def, arLagPoly_mul_powerSeries_armaRec, himp]
  have hwh := maLagPoly_mul_powerSeries_armaWhiteningFilter M.sigma (M.p i) (M.q i)
    (M.a i) (M.b i) (armaSignalSeq M i)
  rw [rawWhitenedDenom_def, rawWhitenedNum_def, Polynomial.coe_mul, Polynomial.coe_mul,
    Polynomial.coe_mul, mul_comm (maLagPoly (M.q i) (M.b i) : PowerSeries ℝ), mul_assoc, hwh,
    mul_left_comm (arLagPoly (M.pBar i) (M.aBar i) : PowerSeries ℝ), hsig,
    div_eq_mul_inv, Polynomial.coe_C, Polynomial.coe_C, Polynomial.coe_C, map_mul]
  ring

/-- Equality between the whitened signal $\widehat{\theta}_i(k)$ and `armaTransferCoeff`. -/
theorem armaWhiteningFilter_armaSignalSeq_eq_armaTransferCoeff {N : ℕ} (M : DistributedARMA N)
    (i : Fin N) (k : ℕ) :
    armaWhiteningFilter M.sigma (M.p i) (M.q i) (M.a i) (M.b i) (armaSignalSeq M i) k =
      armaTransferCoeff (rawWhitenedDenom M i) (rawWhitenedNum M i) k := by
  have h0 : (rawWhitenedDenom M i).coeff 0 = 1 := by
    rw [rawWhitenedDenom_def, Polynomial.mul_coeff_zero, maLagPoly_coeff_zero,
      arLagPoly_coeff_zero, mul_one]
  have hunit : IsUnit (rawWhitenedDenom M i : PowerSeries ℝ) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff,
      Polynomial.coeff_coe, h0]; exact isUnit_one
  have heq : PowerSeries.mk (armaWhiteningFilter M.sigma (M.p i) (M.q i) (M.a i) (M.b i)
        (armaSignalSeq M i)) =
      armaTransferSeries (rawWhitenedDenom M i) (rawWhitenedNum M i) :=
    hunit.mul_left_cancel (by
      rw [rawWhitenedDenom_mul_powerSeries_whitenedSignal M i,
        coe_mul_armaTransferSeries (h0 ▸ one_ne_zero)])
  simpa only [PowerSeries.coeff_mk, armaTransferCoeff_apply] using
    congrArg (PowerSeries.coeff k) heq

/-- `whitenStep` applied to `armaSignalSeq M i` equals `armaTransferCoeff`. -/
theorem whitenStep_armaSignalSeq_eq_armaTransferCoeff {N : ℕ} (M : DistributedARMA N)
    (i : Fin N) (k : ℕ) :
    whitenStep (armaCholeskyMat M.sigma (M.p i) (M.a i) (M.q i) (M.b i) k)
        (armaSignalSeq M i) =
      armaTransferCoeff (rawWhitenedDenom M i) (rawWhitenedNum M i) k := by
  rw [theorem2_armaWhiteningFilter_step M.sigma_pos,
    armaWhiteningFilter_armaSignalSeq_eq_armaTransferCoeff]

/-- Zero-pole common-factor cancellation in formal power series: if `rawWhitenedDenom M i = G * C`
and `rawWhitenedNum M i = G * D` with `G.coeff 0 ≠ 0` and `C.coeff 0 ≠ 0`, then the whitened
signal $\widehat{\theta}_i(k)$ equals `armaTransferCoeff C D k` for all $k \ge 0$. -/
theorem armaWhiteningFilter_armaSignalSeq_eq_armaTransferCoeff_of_mul {N : ℕ}
    (M : DistributedARMA N) (i : Fin N) {G C D : Polynomial ℝ}
    (hG0 : G.coeff 0 ≠ 0) (hC0 : C.coeff 0 ≠ 0)
    (hDen : rawWhitenedDenom M i = G * C) (hNum : rawWhitenedNum M i = G * D) (k : ℕ) :
    armaWhiteningFilter M.sigma (M.p i) (M.q i) (M.a i) (M.b i) (armaSignalSeq M i) k =
      armaTransferCoeff C D k := by
  have hGunit : IsUnit (G : PowerSeries ℝ) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff,
      Polynomial.coeff_coe]
    exact hG0.isUnit
  have hCunit : IsUnit (C : PowerSeries ℝ) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff,
      Polynomial.coeff_coe]
    exact hC0.isUnit
  have hGC : (G : PowerSeries ℝ) *
      ((C : PowerSeries ℝ) *
        PowerSeries.mk (armaWhiteningFilter M.sigma (M.p i) (M.q i) (M.a i) (M.b i)
          (armaSignalSeq M i))) =
      (G : PowerSeries ℝ) * ((C : PowerSeries ℝ) * armaTransferSeries C D) := by
    calc
      (G : PowerSeries ℝ) *
          ((C : PowerSeries ℝ) *
            PowerSeries.mk (armaWhiteningFilter M.sigma (M.p i) (M.q i) (M.a i) (M.b i)
              (armaSignalSeq M i)))
          = (rawWhitenedDenom M i : PowerSeries ℝ) *
              PowerSeries.mk (armaWhiteningFilter M.sigma (M.p i) (M.q i) (M.a i) (M.b i)
                (armaSignalSeq M i)) := by
            rw [hDen, Polynomial.coe_mul, mul_assoc]
      _ = (rawWhitenedNum M i : PowerSeries ℝ) :=
            rawWhitenedDenom_mul_powerSeries_whitenedSignal M i
      _ = (G : PowerSeries ℝ) * (D : PowerSeries ℝ) := by rw [hNum, Polynomial.coe_mul]
      _ = (G : PowerSeries ℝ) * ((C : PowerSeries ℝ) * armaTransferSeries C D) := by
            rw [coe_mul_armaTransferSeries hC0]
  have heq : PowerSeries.mk (armaWhiteningFilter M.sigma (M.p i) (M.q i) (M.a i) (M.b i)
        (armaSignalSeq M i)) = armaTransferSeries C D :=
    hCunit.mul_left_cancel (hGunit.mul_left_cancel hGC)
  simpa only [PowerSeries.coeff_mk, armaTransferCoeff_apply] using
    congrArg (PowerSeries.coeff k) heq

/-- `whitenStep` applied to `armaSignalSeq M i` equals `armaTransferCoeff C D k` after cancelling
any common polynomial factor $G$ with $G(0) \ne 0$. -/
theorem whitenStep_armaSignalSeq_eq_armaTransferCoeff_of_mul {N : ℕ}
    (M : DistributedARMA N) (i : Fin N) {G C D : Polynomial ℝ}
    (hG0 : G.coeff 0 ≠ 0) (hC0 : C.coeff 0 ≠ 0)
    (hDen : rawWhitenedDenom M i = G * C) (hNum : rawWhitenedNum M i = G * D) (k : ℕ) :
    whitenStep (armaCholeskyMat M.sigma (M.p i) (M.a i) (M.q i) (M.b i) k)
        (armaSignalSeq M i) =
      armaTransferCoeff C D k := by
  rw [theorem2_armaWhiteningFilter_step M.sigma_pos,
    armaWhiteningFilter_armaSignalSeq_eq_armaTransferCoeff_of_mul M i hG0 hC0 hDen hNum]

end Papers.arxiv_2304_07225
