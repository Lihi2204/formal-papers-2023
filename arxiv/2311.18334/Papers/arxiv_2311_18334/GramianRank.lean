module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Adrian Agustin and Xavier Mestre, "Near-Field Beamfocusing with Polarized Antennas",
arXiv:2311.18334 (v1), https://arxiv.org/abs/2311.18334. Original paper copyright (c) 2023
Adrian Agustin and Xavier Mestre, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2311_18334.ApproxEigenvalues
public import Papers.arxiv_2311_18334.SystemModel
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Matrix.Diagonal

/-!
# Exact Channel Gramian Diagonalization, Matrix Rank, Spectrum, and Discrete Monotonicity

This module formalizes the exact channel Gramian decompositions, matrix rank results, spectral
links, and discrete Section V-A monotonicity and interior-maximum properties for Agustin and
Mestre, *Near-Field Beamfocusing with Polarized Antennas* (`arXiv:2311.18334v1`, 2023), using
standard Lean axioms only.

## Main declarations

* `Papers.«arxiv-2311.18334».beta0_pos`–`Papers.«arxiv-2311.18334».beta4_pos`: strict positivity
  of the discrete distance-power sums $\beta_0, \dots, \beta_4$.
* `Papers.«arxiv-2311.18334».channelGramianReal_three_three_eq_diagonal`,
  `Papers.«arxiv-2311.18334».channelGramian_three_three_eq_diagonal`,
  `Papers.«arxiv-2311.18334».channelGramianReal_three_two_eq_diagonal`,
  `Papers.«arxiv-2311.18334».channelGramian_three_two_eq_diagonal`,
  `Papers.«arxiv-2311.18334».channelGramianReal_two_two_eq_diagonal`,
  `Papers.«arxiv-2311.18334».channelGramian_two_two_eq_diagonal`: exact diagonal forms,
  strict positivity of diagonal entries, and determinant positivity for the $(3, 3)$, $(3, 2)$,
  and $(2, 2)$ configurations.
* `Papers.«arxiv-2311.18334».printedGramian3x2Entry22`,
  `Papers.«arxiv-2311.18334».channelGramianReal_three_two_apply_two_two_eq_printed_iff`,
  `Papers.«arxiv-2311.18334».channelGramianReal_three_two_ne_printed`: analysis and concrete
  counterexample for the typographical erratum in `eq:HH_ULA_tripole_dipole`.
* `Papers.«arxiv-2311.18334».rank_channelGramian_eq_rank_equivChannelMatrix`,
  `Papers.«arxiv-2311.18334».rank_equivChannelMatrix_three_three_eq_three`,
  `Papers.«arxiv-2311.18334».rank_equivChannelMatrix_three_three_zero_eq_two`,
  `Papers.«arxiv-2311.18334».rank_equivChannelMatrix_three_two_eq_three`,
  `Papers.«arxiv-2311.18334».rank_equivChannelMatrix_three_two_zero_eq_two`,
  `Papers.«arxiv-2311.18334».rank_equivChannelMatrix_two_two_eq_two`,
  `Papers.«arxiv-2311.18334».rank_equivChannelMatrix_two_two_le_two`: exact `Matrix.rank`
  theorems for $\mathbf{H}_{\mathrm{eq}}$ and $\mathbf{W}$.
* `Papers.«arxiv-2311.18334».channelGramian_isHermitian`,
  `Papers.«arxiv-2311.18334».channelGramian_posSemidef`,
  `Papers.«arxiv-2311.18334».charpoly_channelGramianReal_three_three`–
  `Papers.«arxiv-2311.18334».charpoly_channelGramian_two_two`,
  `Papers.«arxiv-2311.18334».exists_equiv_eigenvalues_channelGramian_three_three`–
  `Papers.«arxiv-2311.18334».exists_equiv_eigenvalues_channelGramian_two_two`: Hermitian,
  positive semidefinite, characteristic polynomial, and `Matrix.IsHermitian.eigenvalues` links.
* `Papers.«arxiv-2311.18334».gramian3x3Diag_zero_eq_gramian3x2Diag_zero`,
  `Papers.«arxiv-2311.18334».gramian3x2Diag_zero_eq_gramian2x2Diag_zero`,
  `Papers.«arxiv-2311.18334».gramian3x2Diag_one_eq_gramian2x2Diag_one`,
  `Papers.«arxiv-2311.18334».gramian3x2Diag_one_le_gramian3x3Diag_one`,
  `Papers.«arxiv-2311.18334».gramian3x2Diag_one_lt_gramian3x3Diag_one`: discrete Section V-A
  properties (i) and (ii) eigenvalue comparisons across polarization configurations.
* `Papers.«arxiv-2311.18334».strictAntiOn_gramian3x3Diag_zero`–
  `Papers.«arxiv-2311.18334».exists_isMaxOn_gramian3x2Diag_two`: discrete Section V-A
  property (iii) monotonicity and interior maximum in the antenna spacing $\Delta_T$.

## Source correspondence

* `eq:HH_ULA_tripole_tripole`, `eq:beta_0`, `eq:beta_1` ->
  `channelGramianReal_three_three_eq_diagonal`, `channelGramian_three_three_eq_diagonal`,
  `rank_equivChannelMatrix_three_three_eq_three`,
  `rank_equivChannelMatrix_three_three_zero_eq_two`
* `eq:HH_ULA_tripole_dipole`, `eq:beta_2`, `eq:beta_3`, `eq:beta_4` ->
  `channelGramianReal_three_two_eq_diagonal`, `channelGramian_three_two_eq_diagonal`,
  `printedGramian3x2Entry22`, `channelGramianReal_three_two_ne_printed`,
  `rank_equivChannelMatrix_three_two_eq_three`, `rank_equivChannelMatrix_three_two_zero_eq_two`
* `lm:dipole_dipole` -> `channelGramianReal_two_two_eq_diagonal`,
  `channelGramian_two_two_eq_diagonal`, `rank_equivChannelMatrix_two_two_eq_two`,
  `rank_equivChannelMatrix_two_two_le_two`
* `sec:res_eigenvalues` (i)–(ii) -> `gramian3x3Diag_zero_eq_gramian3x2Diag_zero`,
  `gramian3x2Diag_zero_eq_gramian2x2Diag_zero`, `gramian3x2Diag_one_eq_gramian2x2Diag_one`,
  `gramian3x2Diag_one_le_gramian3x3Diag_one`, `gramian3x2Diag_one_lt_gramian3x3Diag_one`
* `sec:res_eigenvalues` (iii) -> `strictAntiOn_gramian3x3Diag_zero`–
  `exists_isMaxOn_gramian3x2Diag_two`
-/

public section

namespace Papers.arxiv_2311_18334

open scoped BigOperators Matrix ComplexOrder

/-! ### Positivity of the discrete distance-power sums $\beta_0, \dots, \beta_4$ -/

/-- For $D > 0$, the fourth-power inverse distance sum $\beta_0(M, \Delta_T, D)$ is strictly
positive for every $M \in \mathbb{N}$. -/
lemma beta0_pos (M : ℕ) (Δ_T : ℝ) {D : ℝ} (hD : 0 < D) : 0 < beta0 M Δ_T D := by
  rw [beta0_def]
  refine Finset.sum_pos' (fun m _ ↦ by positivity) ⟨0, zero_mem_ulaIndexSet M, ?_⟩
  simp only [Int.cast_zero, sq, zero_mul, add_zero]; positivity

/-- For $M \ge 1$ and $D > 0$, the weighted fourth-power inverse distance sum
$\beta_1(M, \Delta_T, D)$ is strictly positive. -/
lemma beta1_pos {M : ℕ} (hM : 1 ≤ M) (Δ_T : ℝ) {D : ℝ} (hD : 0 < D) : 0 < beta1 M Δ_T D := by
  rw [beta1_def]
  have h1 : (1 : ℤ) ∈ ulaIndexSet M := by rw [mem_ulaIndexSet]; omega
  refine Finset.sum_pos' (fun m _ ↦ by positivity) ⟨1, h1, ?_⟩
  simp only [Int.cast_one, one_pow, one_mul]; positivity

/-- For $D > 0$, the second-power inverse distance sum $\beta_2(M, \Delta_T, D)$ is strictly
positive for every $M \in \mathbb{N}$. -/
lemma beta2_pos (M : ℕ) (Δ_T : ℝ) {D : ℝ} (hD : 0 < D) : 0 < beta2 M Δ_T D := by
  rw [beta2_def]
  refine Finset.sum_pos' (fun m _ ↦ by positivity) ⟨0, zero_mem_ulaIndexSet M, ?_⟩
  simp only [Int.cast_zero, sq, zero_mul, add_zero]; positivity

/-- For $D > 0$, the sixth-power inverse distance sum $\beta_3(M, \Delta_T, D)$ is strictly
positive for every $M \in \mathbb{N}$. -/
lemma beta3_pos (M : ℕ) (Δ_T : ℝ) {D : ℝ} (hD : 0 < D) : 0 < beta3 M Δ_T D := by
  rw [beta3_def]
  refine Finset.sum_pos' (fun m _ ↦ by positivity) ⟨0, zero_mem_ulaIndexSet M, ?_⟩
  simp only [Int.cast_zero, sq, zero_mul, add_zero]; positivity

/-- For $M \ge 1$ and $D > 0$, the weighted sixth-power inverse distance sum
$\beta_4(M, \Delta_T, D)$ is strictly positive. -/
lemma beta4_pos {M : ℕ} (hM : 1 ≤ M) (Δ_T : ℝ) {D : ℝ} (hD : 0 < D) : 0 < beta4 M Δ_T D := by
  rw [beta4_def]
  have h1 : (1 : ℤ) ∈ ulaIndexSet M := by rw [mem_ulaIndexSet]; omega
  refine Finset.sum_pos' (fun m _ ↦ by positivity) ⟨1, h1, ?_⟩
  simp only [Int.cast_one, one_pow, one_mul]; positivity

/-! ### Entrywise simplification helpers for `projMatrixReal` -/

private lemma projMatrixReal_zero_zero (Δ_T D : ℝ) (m : ℤ) :
    projMatrixReal Δ_T D m 0 0 = 1 := by simp [projMatrixReal_apply]

private lemma projMatrixReal_zero_one (Δ_T D : ℝ) (m : ℤ) :
    projMatrixReal Δ_T D m 0 1 = 0 := by simp [projMatrixReal_apply]

private lemma projMatrixReal_zero_two (Δ_T D : ℝ) (m : ℤ) :
    projMatrixReal Δ_T D m 0 2 = 0 := by
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  simp [projMatrixReal_apply, Matrix.one_apply_ne h02]

private lemma projMatrixReal_one_zero (Δ_T D : ℝ) (m : ℤ) :
    projMatrixReal Δ_T D m 1 0 = 0 := by simp [projMatrixReal_apply]

private lemma projMatrixReal_one_one (Δ_T : ℝ) {D : ℝ} (hD : 0 < D) (m : ℤ) :
    projMatrixReal Δ_T D m 1 1 = D ^ 2 / elemDistSq Δ_T D m := by
  rw [projMatrixReal_apply, Matrix.one_apply_eq, unitPropVec_one, div_mul_div_comm,
    ← sq (elemDist Δ_T D m), sq_elemDist]
  have hm : elemDistSq Δ_T D m ≠ 0 := (elemDistSq_pos Δ_T hD m).ne'
  field_simp [hm]; rw [elemDistSq_def]; ring

private lemma projMatrixReal_one_two (Δ_T D : ℝ) (m : ℤ) :
    projMatrixReal Δ_T D m 1 2 = (m : ℝ) * Δ_T * D / elemDistSq Δ_T D m := by
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  rw [projMatrixReal_apply, Matrix.one_apply_ne h12, unitPropVec_one, unitPropVec_two,
    div_mul_div_comm, ← sq (elemDist Δ_T D m), sq_elemDist]; ring

private lemma projMatrixReal_two_zero (Δ_T D : ℝ) (m : ℤ) :
    projMatrixReal Δ_T D m 2 0 = 0 := by
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  simp [projMatrixReal_apply, Matrix.one_apply_ne h20]

private lemma projMatrixReal_two_one (Δ_T D : ℝ) (m : ℤ) :
    projMatrixReal Δ_T D m 2 1 = (m : ℝ) * Δ_T * D / elemDistSq Δ_T D m := by
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  rw [projMatrixReal_apply, Matrix.one_apply_ne h21, unitPropVec_two, unitPropVec_one,
    div_mul_div_comm, ← sq (elemDist Δ_T D m), sq_elemDist]; ring

private lemma projMatrixReal_two_two (Δ_T : ℝ) {D : ℝ} (hD : 0 < D) (m : ℤ) :
    projMatrixReal Δ_T D m 2 2 = (m : ℝ) ^ 2 * Δ_T ^ 2 / elemDistSq Δ_T D m := by
  rw [projMatrixReal_apply, Matrix.one_apply_eq, unitPropVec_two, div_mul_div_comm,
    ← sq (elemDist Δ_T D m), sq_elemDist]
  have hm : elemDistSq Δ_T D m ≠ 0 := (elemDistSq_pos Δ_T hD m).ne'
  field_simp [hm]; rw [elemDistSq_def]; ring

@[simp] private lemma castLE_zero_two_three (h : 2 ≤ 3) :
    Fin.castLE h (0 : Fin 2) = (0 : Fin 3) := rfl
@[simp] private lemma castLE_one_two_three (h : 2 ≤ 3) :
    Fin.castLE h (1 : Fin 2) = (1 : Fin 3) := rfl
@[simp] private lemma castLE_zero_three_three (h : 3 ≤ 3) :
    Fin.castLE h (0 : Fin 3) = (0 : Fin 3) := rfl
@[simp] private lemma castLE_one_three_three (h : 3 ≤ 3) :
    Fin.castLE h (1 : Fin 3) = (1 : Fin 3) := rfl
@[simp] private lemma castLE_two_three_three (h : 3 ≤ 3) :
    Fin.castLE h (2 : Fin 3) = (2 : Fin 3) := rfl

/-! ### Exact diagonal channel Gramian for $(3, 3)$ tripole-tripole antennas -/

private lemma subProjMatrixReal_three_three (Δ_T D : ℝ) (m : ℤ) :
    subProjMatrixReal 3 3 (le_refl 3) (le_refl 3) Δ_T D m = projMatrixReal Δ_T D m := by
  ext i j; rw [subProjMatrixReal_apply]; rfl

private lemma sum_ulaIndexSet_odd_three_three (M : ℕ) (Δ_T D : ℝ) :
    ∑ m ∈ ulaIndexSet M,
      1 / elemDistSq Δ_T D m * ((m : ℝ) * Δ_T * D / elemDistSq Δ_T D m) = 0 := by
  refine sum_ulaIndexSet_odd M _ (fun m ↦ ?_)
  simp only [elemDistSq_neg, Int.cast_neg]; ring

/-- Exact diagonal representation of the real $(3, 3)$ tripole-tripole channel Gramian
$\mathbf{W}_{\mathbb{R}}^{3 \times 3}$ (`eq:HH_ULA_tripole_tripole`). -/
theorem channelGramianReal_three_three_eq_diagonal (M : ℕ) (η lam Δ_T : ℝ) {D : ℝ} (hD : 0 < D) :
    channelGramianReal M 3 3 (le_refl 3) (le_refl 3) η lam Δ_T D =
      Matrix.diagonal (gramian3x3Diag M η lam Δ_T D) := by
  rw [channelGramianReal_def]
  have hsub : ∀ m ∈ ulaIndexSet M,
      (1 / elemDistSq Δ_T D m) •
        (subProjMatrixReal 3 3 (le_refl 3) (le_refl 3) Δ_T D m *
          (subProjMatrixReal 3 3 (le_refl 3) (le_refl 3) Δ_T D m).transpose) =
      (1 / elemDistSq Δ_T D m) • projMatrixReal Δ_T D m := fun m _ ↦ by
    rw [subProjMatrixReal_three_three, transpose_projMatrixReal,
      projMatrixReal_mul_projMatrixReal Δ_T hD m]
  rw [Finset.sum_congr rfl hsub]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, projMatrixReal_zero_zero, mul_one, Matrix.diagonal_apply_eq,
      gramian3x3Diag_zero, beta0_def, beta1_def]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hm : elemDistSq Δ_T D m ≠ 0 := (elemDistSq_pos Δ_T hD m).ne'
    rw [← elemDistSq_def]; field_simp [hm]; rw [elemDistSq_def]; ring
  · simp
  · simp
  · simp
  · simp only [Fin.mk_one, projMatrixReal_one_one Δ_T hD, Matrix.diagonal_apply_eq,
      gramian3x3Diag_one, beta0_def]
    congr 1; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← elemDistSq_def]; ring
  · change (η / (2 * lam)) ^ 2 *
        ∑ m ∈ ulaIndexSet M, 1 / elemDistSq Δ_T D m * projMatrixReal Δ_T D m 1 2 =
      Matrix.diagonal (gramian3x3Diag M η lam Δ_T D) 1 2
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    rw [Matrix.diagonal_apply_ne _ h12]
    simp only [projMatrixReal_one_two, sum_ulaIndexSet_odd_three_three, mul_zero]
  · simp
  · change (η / (2 * lam)) ^ 2 *
        ∑ m ∈ ulaIndexSet M, 1 / elemDistSq Δ_T D m * projMatrixReal Δ_T D m 2 1 =
      Matrix.diagonal (gramian3x3Diag M η lam Δ_T D) 2 1
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    rw [Matrix.diagonal_apply_ne _ h21]
    simp only [projMatrixReal_two_one, sum_ulaIndexSet_odd_three_three, mul_zero]
  · change (η / (2 * lam)) ^ 2 *
        ∑ m ∈ ulaIndexSet M, 1 / elemDistSq Δ_T D m * projMatrixReal Δ_T D m 2 2 =
      Matrix.diagonal (gramian3x3Diag M η lam Δ_T D) 2 2
    simp only [projMatrixReal_two_two Δ_T hD, Matrix.diagonal_apply_eq, gramian3x3Diag_two,
      beta1_def]
    congr 1; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← elemDistSq_def]; ring

/-- Exact diagonal representation of the complex $(3, 3)$ tripole-tripole channel Gramian
$\mathbf{W}^{3 \times 3}$ (`eq:HH_ULA_tripole_tripole`). -/
theorem channelGramian_three_three_eq_diagonal (M : ℕ) (η lam Δ_T : ℝ) {D : ℝ} (hD : 0 < D) :
    channelGramian M 3 3 (le_refl 3) (le_refl 3) η lam Δ_T D =
      (Matrix.diagonal (gramian3x3Diag M η lam Δ_T D)).map Complex.ofReal := by
  rw [channelGramian_eq_map_real M 3 3 (le_refl 3) (le_refl 3) η lam Δ_T hD,
    channelGramianReal_three_three_eq_diagonal M η lam Δ_T hD]

/-- All three diagonal eigenvalues of the $(3, 3)$ tripole-tripole channel Gramian are strictly
positive in the near field when $M \ge 1$, $\eta \ne 0$, $\lambda \ne 0$, $\Delta_T \ne 0$, and
$D > 0$. -/
theorem gramian3x3Diag_pos {M : ℕ} (hM : 1 ≤ M) {η lam Δ_T D : ℝ}
    (hη : η ≠ 0) (hlam : lam ≠ 0) (hΔ : Δ_T ≠ 0) (hD : 0 < D) (i : Fin 3) :
    0 < gramian3x3Diag M η lam Δ_T D i := by
  have hb0 : 0 < beta0 M Δ_T D := beta0_pos M Δ_T hD
  have hb1 : 0 < beta1 M Δ_T D := beta1_pos hM Δ_T hD
  fin_cases i
  · simp only [Fin.zero_eta, gramian3x3Diag_zero]; positivity
  · simp only [Fin.mk_one, gramian3x3Diag_one]; positivity
  · simp only [Fin.reduceFinMk, gramian3x3Diag_two]; positivity

/-- The real $(3, 3)$ tripole-tripole channel Gramian has strictly positive determinant in the
near field when $M \ge 1$, $\eta \ne 0$, $\lambda \ne 0$, $\Delta_T \ne 0$, and $D > 0$. -/
theorem det_channelGramianReal_three_three_pos {M : ℕ} (hM : 1 ≤ M) {η lam Δ_T D : ℝ}
    (hη : η ≠ 0) (hlam : lam ≠ 0) (hΔ : Δ_T ≠ 0) (hD : 0 < D) :
    0 < (channelGramianReal M 3 3 (le_refl 3) (le_refl 3) η lam Δ_T D).det := by
  rw [channelGramianReal_three_three_eq_diagonal M η lam Δ_T hD, Matrix.det_diagonal]
  exact Finset.prod_pos fun i _ ↦ gramian3x3Diag_pos hM hη hlam hΔ hD i

/-! ### Exact diagonal channel Gramian for $(3, 2)$ antennas and erratum analysis -/

private lemma sum_ulaIndexSet_odd_three_two_12 (M : ℕ) (Δ_T D : ℝ) :
    ∑ m ∈ ulaIndexSet M,
      1 / elemDistSq Δ_T D m *
        (D ^ 2 / elemDistSq Δ_T D m * ((m : ℝ) * Δ_T * D / elemDistSq Δ_T D m)) = 0 := by
  refine sum_ulaIndexSet_odd M _ (fun m ↦ ?_)
  simp only [elemDistSq_neg, Int.cast_neg]; ring

private lemma sum_ulaIndexSet_odd_three_two_21 (M : ℕ) (Δ_T D : ℝ) :
    ∑ m ∈ ulaIndexSet M,
      1 / elemDistSq Δ_T D m *
        (((m : ℝ) * Δ_T * D / elemDistSq Δ_T D m) * (D ^ 2 / elemDistSq Δ_T D m)) = 0 := by
  refine sum_ulaIndexSet_odd M _ (fun m ↦ ?_)
  simp only [elemDistSq_neg, Int.cast_neg]; ring

/-- Exact diagonal representation of the real $(3, 2)$ receive-tripole / transmit-dipole channel
Gramian $\mathbf{W}_{\mathbb{R}}^{3 \times 2}$ corresponding to `eq:HH_ULA_tripole_dipole` with
the exact $(2, 2)$ coefficient $\beta_4$. -/
theorem channelGramianReal_three_two_eq_diagonal (M : ℕ) (η lam Δ_T : ℝ) {D : ℝ} (hD : 0 < D) :
    channelGramianReal M 3 2 (le_refl 3) (by decide) η lam Δ_T D =
      Matrix.diagonal (gramian3x2Diag M η lam Δ_T D) := by
  rw [channelGramianReal_def]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.transpose_apply, subProjMatrixReal_apply]
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, castLE_zero_three_three, castLE_zero_two_three,
      projMatrixReal_zero_zero, mul_one, castLE_one_two_three, projMatrixReal_zero_one, mul_zero,
      add_zero, Matrix.diagonal_apply_eq, gramian3x2Diag_zero, beta2_def]
    congr 1; refine Finset.sum_congr rfl fun m _ ↦ by rw [elemDistSq_def]
  · simp
  · simp
  · simp
  · simp only [Fin.mk_one, castLE_one_three_three, castLE_zero_two_three, projMatrixReal_one_zero,
      mul_zero, castLE_one_two_three, projMatrixReal_one_one Δ_T hD, zero_add,
      Matrix.diagonal_apply_eq, gramian3x2Diag_one, beta3_def]
    congr 1; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ by rw [← elemDistSq_def]; ring
  · have h12 : (1 : Fin 3) ≠ 2 := by decide
    simp only [Fin.mk_one, Fin.reduceFinMk, castLE_one_three_three, castLE_zero_two_three,
      projMatrixReal_one_zero, castLE_two_three_three, projMatrixReal_two_zero, mul_zero,
      castLE_one_two_three, projMatrixReal_one_one Δ_T hD, projMatrixReal_two_one, zero_add,
      Matrix.diagonal_apply_ne _ h12]
    rw [sum_ulaIndexSet_odd_three_two_12, mul_zero]
  · simp
  · have h21 : (2 : Fin 3) ≠ 1 := by decide
    simp only [Fin.reduceFinMk, Fin.mk_one, castLE_two_three_three, castLE_zero_two_three,
      projMatrixReal_two_zero, castLE_one_three_three, projMatrixReal_one_zero, mul_zero,
      castLE_one_two_three, projMatrixReal_two_one, projMatrixReal_one_one Δ_T hD, zero_add,
      Matrix.diagonal_apply_ne _ h21]
    rw [sum_ulaIndexSet_odd_three_two_21, mul_zero]
  · simp only [Fin.reduceFinMk, castLE_two_three_three, castLE_zero_two_three,
      projMatrixReal_two_zero, mul_zero, castLE_one_two_three, projMatrixReal_two_one, zero_add,
      Matrix.diagonal_apply_eq, gramian3x2Diag_two, beta4_def]
    congr 1; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ by rw [← elemDistSq_def]; ring

/-- Exact diagonal representation of the complex $(3, 2)$ receive-tripole / transmit-dipole channel
Gramian $\mathbf{W}^{3 \times 2}$. -/
theorem channelGramian_three_two_eq_diagonal (M : ℕ) (η lam Δ_T : ℝ) {D : ℝ} (hD : 0 < D) :
    channelGramian M 3 2 (le_refl 3) (by decide) η lam Δ_T D =
      (Matrix.diagonal (gramian3x2Diag M η lam Δ_T D)).map Complex.ofReal := by
  rw [channelGramian_eq_map_real M 3 2 (le_refl 3) (by decide) η lam Δ_T hD,
    channelGramianReal_three_two_eq_diagonal M η lam Δ_T hD]

/-- All three diagonal eigenvalues of the $(3, 2)$ receive-tripole / transmit-dipole channel
Gramian are strictly positive in the near field when $M \ge 1$, $\eta \ne 0$, $\lambda \ne 0$,
$\Delta_T \ne 0$, and $D > 0$. -/
theorem gramian3x2Diag_pos {M : ℕ} (hM : 1 ≤ M) {η lam Δ_T D : ℝ}
    (hη : η ≠ 0) (hlam : lam ≠ 0) (hΔ : Δ_T ≠ 0) (hD : 0 < D) (i : Fin 3) :
    0 < gramian3x2Diag M η lam Δ_T D i := by
  have hb2 : 0 < beta2 M Δ_T D := beta2_pos M Δ_T hD
  have hb3 : 0 < beta3 M Δ_T D := beta3_pos M Δ_T hD
  have hb4 : 0 < beta4 M Δ_T D := beta4_pos hM Δ_T hD
  fin_cases i
  · simp only [Fin.zero_eta, gramian3x2Diag_zero]; positivity
  · simp only [Fin.mk_one, gramian3x2Diag_one]; positivity
  · simp only [Fin.reduceFinMk, gramian3x2Diag_two]; positivity

/-- The real $(3, 2)$ receive-tripole / transmit-dipole channel Gramian has strictly positive
determinant in the near field when $M \ge 1$, $\eta \ne 0$, $\lambda \ne 0$, $\Delta_T \ne 0$,
and $D > 0$. -/
theorem det_channelGramianReal_three_two_pos {M : ℕ} (hM : 1 ≤ M) {η lam Δ_T D : ℝ}
    (hη : η ≠ 0) (hlam : lam ≠ 0) (hΔ : Δ_T ≠ 0) (hD : 0 < D) :
    0 < (channelGramianReal M 3 2 (le_refl 3) (by decide) η lam Δ_T D).det := by
  rw [channelGramianReal_three_two_eq_diagonal M η lam Δ_T hD, Matrix.det_diagonal]
  exact Finset.prod_pos fun i _ ↦ gramian3x2Diag_pos hM hη hlam hΔ hD i

/-- The printed bottom-right $(2, 2)$ entry $(\eta / (2\lambda))^2 D^2 \Delta_T^2 \beta_3$ in
`eq:HH_ULA_tripole_dipole`, which prints $\beta_3$ instead of $\beta_4$. -/
noncomputable def printedGramian3x2Entry22 (M : ℕ) (η lam Δ_T D : ℝ) : ℝ :=
  (η / (2 * lam)) ^ 2 * (D ^ 2 * Δ_T ^ 2 * beta3 M Δ_T D)

lemma printedGramian3x2Entry22_def (M : ℕ) (η lam Δ_T D : ℝ) :
    printedGramian3x2Entry22 M η lam Δ_T D =
      (η / (2 * lam)) ^ 2 * (D ^ 2 * Δ_T ^ 2 * beta3 M Δ_T D) := by rfl

/-- For non-degenerate physical parameters ($\eta \ne 0$, $\lambda \ne 0$, $\Delta_T \ne 0$,
$D > 0$), the $(2, 2)$ entry of the $(3, 2)$ channel Gramian equals the printed expression in
`eq:HH_ULA_tripole_dipole` if and only if $\beta_4(M, \Delta_T, D) = \beta_3(M, \Delta_T, D)$. -/
theorem channelGramianReal_three_two_apply_two_two_eq_printed_iff (M : ℕ) {η lam Δ_T D : ℝ}
    (hη : η ≠ 0) (hlam : lam ≠ 0) (hΔ : Δ_T ≠ 0) (hD : 0 < D) :
    channelGramianReal M 3 2 (le_refl 3) (by decide) η lam Δ_T D 2 2 =
      printedGramian3x2Entry22 M η lam Δ_T D ↔
      beta4 M Δ_T D = beta3 M Δ_T D := by
  rw [channelGramianReal_three_two_eq_diagonal M η lam Δ_T hD, Matrix.diagonal_apply_eq,
    gramian3x2Diag_two, printedGramian3x2Entry22_def]
  have hfac : (η / (2 * lam)) ^ 2 * (D ^ 2 * Δ_T ^ 2) ≠ 0 := by
    have hD0 : D ≠ 0 := hD.ne'; positivity
  refine ⟨fun h ↦ mul_left_cancel₀ hfac (by linarith), fun h ↦ by rw [h]⟩

/-- Concrete physical counterexample refuting the printed $(3, 3)$ entry (0-indexed `(2, 2)`) of
`eq:HH_ULA_tripole_dipole`: for $M = 1$, $\eta = 1$, $\lambda = 1/10$, $\Delta_T = 2$, and
$D = 5$, the true $(2, 2)$ entry of $\mathbf{W}_{\mathbb{R}}^{3 \times 2}$ strictly differs from
`printedGramian3x2Entry22`. -/
theorem channelGramianReal_three_two_ne_printed :
    channelGramianReal 1 3 2 (le_refl 3) (by decide) 1 (1 / 10) 2 5 2 2 ≠
      printedGramian3x2Entry22 1 1 (1 / 10) 2 5 := by
  rw [ne_eq, channelGramianReal_three_two_apply_two_two_eq_printed_iff 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  have hset : ulaIndexSet 1 = {-1, 0, 1} := by rw [ulaIndexSet_def]; decide
  rw [beta4_def, beta3_def, hset]; norm_num

/-- Non-vacuity witness showing the physical standing hypotheses are jointly satisfied on a
parameter tuple where the printed $(3, 3)$ entry of `eq:HH_ULA_tripole_dipole` fails. -/
theorem exists_params_channelGramianReal_three_two_ne_printed :
    ∃ (M : ℕ) (η lam Δ_T D : ℝ),
      1 ≤ M ∧ η ≠ 0 ∧ lam ≠ 0 ∧ Δ_T ≠ 0 ∧ 0 < D ∧
        channelGramianReal M 3 2 (le_refl 3) (by decide) η lam Δ_T D 2 2 ≠
          printedGramian3x2Entry22 M η lam Δ_T D :=
  ⟨1, 1, 1 / 10, 2, 5, le_refl 1, by norm_num, by norm_num, by norm_num, by norm_num,
    channelGramianReal_three_two_ne_printed⟩

/-! ### Exact diagonal channel Gramian for $(2, 2)$ dipole-dipole antennas -/

/-- Exact diagonal representation of the real $(2, 2)$ dipole-dipole channel Gramian
$\mathbf{W}_{\mathbb{R}}^{2 \times 2}$ (`lm:dipole_dipole`). -/
theorem channelGramianReal_two_two_eq_diagonal (M : ℕ) (η lam Δ_T : ℝ) {D : ℝ} (hD : 0 < D) :
    channelGramianReal M 2 2 (by decide) (by decide) η lam Δ_T D =
      Matrix.diagonal (gramian2x2Diag M η lam Δ_T D) := by
  rw [channelGramianReal_def]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.transpose_apply, subProjMatrixReal_apply]
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, castLE_zero_two_three, projMatrixReal_zero_zero, mul_one,
      castLE_one_two_three, projMatrixReal_zero_one, mul_zero, add_zero, Matrix.diagonal_apply_eq,
      gramian2x2Diag_zero, beta2_def]
    congr 1; refine Finset.sum_congr rfl fun m _ ↦ by rw [elemDistSq_def]
  · simp
  · simp
  · simp only [Fin.mk_one, castLE_one_two_three, castLE_zero_two_three, projMatrixReal_one_zero,
      mul_zero, projMatrixReal_one_one Δ_T hD, zero_add, Matrix.diagonal_apply_eq,
      gramian2x2Diag_one, beta3_def]
    congr 1; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ by rw [← elemDistSq_def]; ring

/-- Exact diagonal representation of the complex $(2, 2)$ dipole-dipole channel Gramian
$\mathbf{W}^{2 \times 2}$. -/
theorem channelGramian_two_two_eq_diagonal (M : ℕ) (η lam Δ_T : ℝ) {D : ℝ} (hD : 0 < D) :
    channelGramian M 2 2 (by decide) (by decide) η lam Δ_T D =
      (Matrix.diagonal (gramian2x2Diag M η lam Δ_T D)).map Complex.ofReal := by
  rw [channelGramian_eq_map_real M 2 2 (by decide) (by decide) η lam Δ_T hD,
    channelGramianReal_two_two_eq_diagonal M η lam Δ_T hD]

/-- Both diagonal eigenvalues of the $(2, 2)$ dipole-dipole channel Gramian are strictly positive
when $\eta \ne 0$, $\lambda \ne 0$, and $D > 0$. -/
theorem gramian2x2Diag_pos (M : ℕ) {η lam : ℝ} (hη : η ≠ 0) (hlam : lam ≠ 0)
    (Δ_T : ℝ) {D : ℝ} (hD : 0 < D) (i : Fin 2) :
    0 < gramian2x2Diag M η lam Δ_T D i := by
  have hb2 : 0 < beta2 M Δ_T D := beta2_pos M Δ_T hD
  have hb3 : 0 < beta3 M Δ_T D := beta3_pos M Δ_T hD
  fin_cases i
  · simp only [Fin.zero_eta, gramian2x2Diag_zero]; positivity
  · simp only [Fin.mk_one, gramian2x2Diag_one]; positivity

/-- The real $(2, 2)$ dipole-dipole channel Gramian has strictly positive determinant when
$\eta \ne 0$, $\lambda \ne 0$, and $D > 0$. -/
theorem det_channelGramianReal_two_two_pos (M : ℕ) {η lam : ℝ} (hη : η ≠ 0) (hlam : lam ≠ 0)
    (Δ_T : ℝ) {D : ℝ} (hD : 0 < D) :
    0 < (channelGramianReal M 2 2 (by decide) (by decide) η lam Δ_T D).det := by
  rw [channelGramianReal_two_two_eq_diagonal M η lam Δ_T hD, Matrix.det_diagonal]
  exact Finset.prod_pos fun i _ ↦ gramian2x2Diag_pos M hη hlam Δ_T hD i

/-! ### Exact `Matrix.rank` of `equivChannelMatrix` and `channelGramian` -/

/-- The rank of the complex channel Gramian $\mathbf{W} = \mathbf{H}_{\mathrm{eq}}
\mathbf{H}_{\mathrm{eq}}^H$ equals the rank of the equivalent channel matrix
$\mathbf{H}_{\mathrm{eq}}$ for every polarization configuration. -/
theorem rank_channelGramian_eq_rank_equivChannelMatrix
    (M r_pol t_pol : ℕ) (hr : r_pol ≤ 3) (ht : t_pol ≤ 3) (η lam Δ_T D : ℝ) :
    (channelGramian M r_pol t_pol hr ht η lam Δ_T D).rank =
      (equivChannelMatrix M r_pol t_pol hr ht η lam Δ_T D).rank := by
  rw [channelGramian_def]
  set H := equivChannelMatrix M r_pol t_pol hr ht η lam Δ_T D
  have hrew : H * Hᴴ = Hᴴᴴ * Hᴴ := by rw [Matrix.conjTranspose_conjTranspose]
  rw [hrew, Matrix.rank_conjTranspose_mul_self, Matrix.rank_conjTranspose]

private lemma rank_diagonal_ofReal_eq_card {n : ℕ} (d : Fin n → ℝ) (hd : ∀ i, d i ≠ 0) :
    ((Matrix.diagonal d).map Complex.ofReal).rank = n := by
  classical
  rw [Matrix.diagonal_map Complex.ofReal_zero, Matrix.rank_diagonal]
  have hne : ∀ i : Fin n, (d i : ℂ) ≠ 0 := fun i ↦ Complex.ofReal_ne_zero.mpr (hd i)
  have hcard : Fintype.card {i : Fin n // (d i : ℂ) ≠ 0} = Fintype.card (Fin n) :=
    Fintype.card_of_subtype Finset.univ (fun i ↦ by simp [hne i])
  rw [hcard, Fintype.card_fin]

private lemma rank_diagonal_ofReal_three_two {d : Fin 3 → ℝ}
    (h0 : d 0 ≠ 0) (h1 : d 1 ≠ 0) (h2 : d 2 = 0) :
    ((Matrix.diagonal d).map Complex.ofReal).rank = 2 := by
  classical
  rw [Matrix.diagonal_map Complex.ofReal_zero, Matrix.rank_diagonal]
  have hsub :
      Fintype.card {i : Fin 3 // (d i : ℂ) ≠ 0} =
        ({(0 : Fin 3), (1 : Fin 3)} : Finset (Fin 3)).card := by
    refine Fintype.card_of_subtype ({(0 : Fin 3), (1 : Fin 3)} : Finset (Fin 3)) fun i ↦ ?_
    fin_cases i
    · simp [h0]
    · simp [h1]
    · simp [h2]
  rw [hsub]
  decide

private lemma beta1_zero_eq_zero (Δ_T D : ℝ) : beta1 0 Δ_T D = 0 := by
  have hset : ulaIndexSet 0 = {0} := by rw [ulaIndexSet_def]; decide
  rw [beta1_def, hset]
  simp

private lemma beta4_zero_eq_zero (Δ_T D : ℝ) : beta4 0 Δ_T D = 0 := by
  have hset : ulaIndexSet 0 = {0} := by rw [ulaIndexSet_def]; decide
  rw [beta4_def, hset]
  simp

/-- The $(3, 3)$ tripole-tripole channel Gramian has full rank $3$ in the near field whenever
$M \ge 1$, $\eta \ne 0$, $\lambda \ne 0$, $\Delta_T \ne 0$, and $D > 0$. -/
theorem rank_channelGramian_three_three_eq_three {M : ℕ} (hM : 1 ≤ M) {η lam Δ_T D : ℝ}
    (hη : η ≠ 0) (hlam : lam ≠ 0) (hΔ : Δ_T ≠ 0) (hD : 0 < D) :
    (channelGramian M 3 3 (le_refl 3) (le_refl 3) η lam Δ_T D).rank = 3 := by
  rw [channelGramian_three_three_eq_diagonal M η lam Δ_T hD]
  exact rank_diagonal_ofReal_eq_card _ fun i ↦ (gramian3x3Diag_pos hM hη hlam hΔ hD i).ne'

/-- The $(3, 3)$ tripole-tripole equivalent channel matrix $\mathbf{H}_{\mathrm{eq}}$ has full
rank $3$ whenever $M \ge 1$, $\eta \ne 0$, $\lambda \ne 0$, $\Delta_T \ne 0$, and $D > 0$. -/
theorem rank_equivChannelMatrix_three_three_eq_three {M : ℕ} (hM : 1 ≤ M) {η lam Δ_T D : ℝ}
    (hη : η ≠ 0) (hlam : lam ≠ 0) (hΔ : Δ_T ≠ 0) (hD : 0 < D) :
    (equivChannelMatrix M 3 3 (le_refl 3) (le_refl 3) η lam Δ_T D).rank = 3 := by
  rw [← rank_channelGramian_eq_rank_equivChannelMatrix]
  exact rank_channelGramian_three_three_eq_three hM hη hlam hΔ hD

/-- A single point-to-point tripole-tripole link ($M = 0$) has channel Gramian rank $2$ whenever
$\eta \ne 0$, $\lambda \ne 0$, and $D > 0$. -/
theorem rank_channelGramian_three_three_zero_eq_two {η lam : ℝ} (hη : η ≠ 0) (hlam : lam ≠ 0)
    (Δ_T : ℝ) {D : ℝ} (hD : 0 < D) :
    (channelGramian 0 3 3 (le_refl 3) (le_refl 3) η lam Δ_T D).rank = 2 := by
  rw [channelGramian_three_three_eq_diagonal 0 η lam Δ_T hD]
  have hb0 : 0 < beta0 0 Δ_T D := beta0_pos 0 Δ_T hD
  have hb1 : beta1 0 Δ_T D = 0 := beta1_zero_eq_zero Δ_T D
  refine rank_diagonal_ofReal_three_two ?_ ?_ ?_
  · rw [gramian3x3Diag_zero, hb1, mul_zero, add_zero]; positivity
  · rw [gramian3x3Diag_one]; positivity
  · rw [gramian3x3Diag_two, hb1, mul_zero, mul_zero]

/-- A single point-to-point tripole-tripole link ($M = 0$) has equivalent channel matrix rank $2$
whenever $\eta \ne 0$, $\lambda \ne 0$, and $D > 0$. -/
theorem rank_equivChannelMatrix_three_three_zero_eq_two {η lam : ℝ} (hη : η ≠ 0) (hlam : lam ≠ 0)
    (Δ_T : ℝ) {D : ℝ} (hD : 0 < D) :
    (equivChannelMatrix 0 3 3 (le_refl 3) (le_refl 3) η lam Δ_T D).rank = 2 := by
  rw [← rank_channelGramian_eq_rank_equivChannelMatrix]
  exact rank_channelGramian_three_three_zero_eq_two hη hlam Δ_T hD

/-- The $(3, 2)$ receive-tripole / transmit-dipole channel Gramian has full rank $3$ whenever
$M \ge 1$, $\eta \ne 0$, $\lambda \ne 0$, $\Delta_T \ne 0$, and $D > 0$. -/
theorem rank_channelGramian_three_two_eq_three {M : ℕ} (hM : 1 ≤ M) {η lam Δ_T D : ℝ}
    (hη : η ≠ 0) (hlam : lam ≠ 0) (hΔ : Δ_T ≠ 0) (hD : 0 < D) :
    (channelGramian M 3 2 (le_refl 3) (by decide) η lam Δ_T D).rank = 3 := by
  rw [channelGramian_three_two_eq_diagonal M η lam Δ_T hD]
  exact rank_diagonal_ofReal_eq_card _ fun i ↦ (gramian3x2Diag_pos hM hη hlam hΔ hD i).ne'

/-- The $(3, 2)$ receive-tripole / transmit-dipole equivalent channel matrix has full rank $3$
whenever $M \ge 1$, $\eta \ne 0$, $\lambda \ne 0$, $\Delta_T \ne 0$, and $D > 0$. -/
theorem rank_equivChannelMatrix_three_two_eq_three {M : ℕ} (hM : 1 ≤ M) {η lam Δ_T D : ℝ}
    (hη : η ≠ 0) (hlam : lam ≠ 0) (hΔ : Δ_T ≠ 0) (hD : 0 < D) :
    (equivChannelMatrix M 3 2 (le_refl 3) (by decide) η lam Δ_T D).rank = 3 := by
  rw [← rank_channelGramian_eq_rank_equivChannelMatrix]
  exact rank_channelGramian_three_two_eq_three hM hη hlam hΔ hD

/-- A single point-to-point $(3, 2)$ link ($M = 0$) has channel Gramian rank $2$ whenever
$\eta \ne 0$, $\lambda \ne 0$, and $D > 0$. -/
theorem rank_channelGramian_three_two_zero_eq_two {η lam : ℝ} (hη : η ≠ 0) (hlam : lam ≠ 0)
    (Δ_T : ℝ) {D : ℝ} (hD : 0 < D) :
    (channelGramian 0 3 2 (le_refl 3) (by decide) η lam Δ_T D).rank = 2 := by
  rw [channelGramian_three_two_eq_diagonal 0 η lam Δ_T hD]
  have hb2 : 0 < beta2 0 Δ_T D := beta2_pos 0 Δ_T hD
  have hb3 : 0 < beta3 0 Δ_T D := beta3_pos 0 Δ_T hD
  have hb4 : beta4 0 Δ_T D = 0 := beta4_zero_eq_zero Δ_T D
  refine rank_diagonal_ofReal_three_two ?_ ?_ ?_
  · rw [gramian3x2Diag_zero]; positivity
  · rw [gramian3x2Diag_one]; positivity
  · rw [gramian3x2Diag_two, hb4, mul_zero, mul_zero]

/-- A single point-to-point $(3, 2)$ link ($M = 0$) has equivalent channel matrix rank $2$ whenever
$\eta \ne 0$, $\lambda \ne 0$, and $D > 0$. -/
theorem rank_equivChannelMatrix_three_two_zero_eq_two {η lam : ℝ} (hη : η ≠ 0) (hlam : lam ≠ 0)
    (Δ_T : ℝ) {D : ℝ} (hD : 0 < D) :
    (equivChannelMatrix 0 3 2 (le_refl 3) (by decide) η lam Δ_T D).rank = 2 := by
  rw [← rank_channelGramian_eq_rank_equivChannelMatrix]
  exact rank_channelGramian_three_two_zero_eq_two hη hlam Δ_T hD

/-- The $(2, 2)$ dipole-dipole channel Gramian unconditionally has rank at most $2$. -/
theorem rank_channelGramian_two_two_le_two (M : ℕ) (η lam Δ_T D : ℝ) :
    (channelGramian M 2 2 (by decide) (by decide) η lam Δ_T D).rank ≤ 2 := by
  simpa using (channelGramian M 2 2 (by decide) (by decide) η lam Δ_T D).rank_le_card_height

/-- The $(2, 2)$ dipole-dipole equivalent channel matrix unconditionally has rank at most $2$. -/
theorem rank_equivChannelMatrix_two_two_le_two (M : ℕ) (η lam Δ_T D : ℝ) :
    (equivChannelMatrix M 2 2 (by decide) (by decide) η lam Δ_T D).rank ≤ 2 := by
  simpa using (equivChannelMatrix M 2 2 (by decide) (by decide) η lam Δ_T D).rank_le_card_height

/-- The $(2, 2)$ dipole-dipole channel Gramian has rank $2$ for all $M \in \mathbb{N}$ whenever
$\eta \ne 0$, $\lambda \ne 0$, and $D > 0$. -/
theorem rank_channelGramian_two_two_eq_two (M : ℕ) {η lam : ℝ} (hη : η ≠ 0) (hlam : lam ≠ 0)
    (Δ_T : ℝ) {D : ℝ} (hD : 0 < D) :
    (channelGramian M 2 2 (by decide) (by decide) η lam Δ_T D).rank = 2 := by
  rw [channelGramian_two_two_eq_diagonal M η lam Δ_T hD]
  exact rank_diagonal_ofReal_eq_card _ fun i ↦ (gramian2x2Diag_pos M hη hlam Δ_T hD i).ne'

/-- The $(2, 2)$ dipole-dipole equivalent channel matrix has rank $2$ for all $M \in \mathbb{N}$
whenever $\eta \ne 0$, $\lambda \ne 0$, and $D > 0$. -/
theorem rank_equivChannelMatrix_two_two_eq_two (M : ℕ) {η lam : ℝ} (hη : η ≠ 0) (hlam : lam ≠ 0)
    (Δ_T : ℝ) {D : ℝ} (hD : 0 < D) :
    (equivChannelMatrix M 2 2 (by decide) (by decide) η lam Δ_T D).rank = 2 := by
  rw [← rank_channelGramian_eq_rank_equivChannelMatrix]
  exact rank_channelGramian_two_two_eq_two M hη hlam Δ_T hD

/-! ### Hermitian, positive semidefinite, characteristic polynomial, and spectral links -/

/-- The complex channel Gramian $\mathbf{W} = \mathbf{H}_{\mathrm{eq}} \mathbf{H}_{\mathrm{eq}}^H$
is Hermitian for every polarization configuration and parameter tuple. -/
theorem channelGramian_isHermitian
    (M r_pol t_pol : ℕ) (hr : r_pol ≤ 3) (ht : t_pol ≤ 3) (η lam Δ_T D : ℝ) :
    (channelGramian M r_pol t_pol hr ht η lam Δ_T D).IsHermitian := by
  rw [channelGramian_def]
  exact Matrix.isHermitian_mul_conjTranspose_self _

/-- The complex channel Gramian $\mathbf{W} = \mathbf{H}_{\mathrm{eq}} \mathbf{H}_{\mathrm{eq}}^H$
is positive semidefinite for every polarization configuration and parameter tuple. -/
theorem channelGramian_posSemidef
    (M r_pol t_pol : ℕ) (hr : r_pol ≤ 3) (ht : t_pol ≤ 3) (η lam Δ_T D : ℝ) :
    (channelGramian M r_pol t_pol hr ht η lam Δ_T D).PosSemidef := by
  rw [channelGramian_def]
  set H := equivChannelMatrix M r_pol t_pol hr ht η lam Δ_T D
  have hrew : H * Hᴴ = Hᴴᴴ * Hᴴ := by rw [Matrix.conjTranspose_conjTranspose]
  rw [hrew]
  exact Matrix.posSemidef_conjTranspose_mul_self Hᴴ

/-- Characteristic polynomial of the real $(3, 3)$ tripole-tripole channel Gramian. -/
theorem charpoly_channelGramianReal_three_three (M : ℕ) (η lam Δ_T : ℝ) {D : ℝ} (hD : 0 < D) :
    (channelGramianReal M 3 3 (le_refl 3) (le_refl 3) η lam Δ_T D).charpoly =
      ∏ i : Fin 3, (Polynomial.X - Polynomial.C (gramian3x3Diag M η lam Δ_T D i)) := by
  rw [channelGramianReal_three_three_eq_diagonal M η lam Δ_T hD, Matrix.charpoly_diagonal]

/-- Characteristic polynomial of the complex $(3, 3)$ tripole-tripole channel Gramian. -/
theorem charpoly_channelGramian_three_three (M : ℕ) (η lam Δ_T : ℝ) {D : ℝ} (hD : 0 < D) :
    (channelGramian M 3 3 (le_refl 3) (le_refl 3) η lam Δ_T D).charpoly =
      ∏ i : Fin 3, (Polynomial.X - Polynomial.C (gramian3x3Diag M η lam Δ_T D i : ℂ)) := by
  rw [channelGramian_three_three_eq_diagonal M η lam Δ_T hD,
    Matrix.diagonal_map Complex.ofReal_zero, Matrix.charpoly_diagonal]

/-- Characteristic polynomial of the real $(3, 2)$ receive-tripole / transmit-dipole channel
Gramian. -/
theorem charpoly_channelGramianReal_three_two (M : ℕ) (η lam Δ_T : ℝ) {D : ℝ} (hD : 0 < D) :
    (channelGramianReal M 3 2 (le_refl 3) (by decide) η lam Δ_T D).charpoly =
      ∏ i : Fin 3, (Polynomial.X - Polynomial.C (gramian3x2Diag M η lam Δ_T D i)) := by
  rw [channelGramianReal_three_two_eq_diagonal M η lam Δ_T hD, Matrix.charpoly_diagonal]

/-- Characteristic polynomial of the complex $(3, 2)$ receive-tripole / transmit-dipole channel
Gramian. -/
theorem charpoly_channelGramian_three_two (M : ℕ) (η lam Δ_T : ℝ) {D : ℝ} (hD : 0 < D) :
    (channelGramian M 3 2 (le_refl 3) (by decide) η lam Δ_T D).charpoly =
      ∏ i : Fin 3, (Polynomial.X - Polynomial.C (gramian3x2Diag M η lam Δ_T D i : ℂ)) := by
  rw [channelGramian_three_two_eq_diagonal M η lam Δ_T hD,
    Matrix.diagonal_map Complex.ofReal_zero, Matrix.charpoly_diagonal]

/-- Characteristic polynomial of the real $(2, 2)$ dipole-dipole channel Gramian. -/
theorem charpoly_channelGramianReal_two_two (M : ℕ) (η lam Δ_T : ℝ) {D : ℝ} (hD : 0 < D) :
    (channelGramianReal M 2 2 (by decide) (by decide) η lam Δ_T D).charpoly =
      ∏ i : Fin 2, (Polynomial.X - Polynomial.C (gramian2x2Diag M η lam Δ_T D i)) := by
  rw [channelGramianReal_two_two_eq_diagonal M η lam Δ_T hD, Matrix.charpoly_diagonal]

/-- Characteristic polynomial of the complex $(2, 2)$ dipole-dipole channel Gramian. -/
theorem charpoly_channelGramian_two_two (M : ℕ) (η lam Δ_T : ℝ) {D : ℝ} (hD : 0 < D) :
    (channelGramian M 2 2 (by decide) (by decide) η lam Δ_T D).charpoly =
      ∏ i : Fin 2, (Polynomial.X - Polynomial.C (gramian2x2Diag M η lam Δ_T D i : ℂ)) := by
  rw [channelGramian_two_two_eq_diagonal M η lam Δ_T hD,
    Matrix.diagonal_map Complex.ofReal_zero, Matrix.charpoly_diagonal]

private lemma coe_list_ofFn_eq_map_univ {n : ℕ} (f : Fin n → ℝ) :
    (List.ofFn f : Multiset ℝ) = Finset.univ.val.map f := by
  rw [List.ofFn_eq_map]
  rfl

private lemma pairwise_le_ofFn_of_monotone {n : ℕ} {f : Fin n → ℝ} (hf : Monotone f) :
    (List.ofFn f).Pairwise (· ≤ ·) := by
  rw [List.pairwise_iff_get]
  intro i j hij
  simp only [List.get_eq_getElem, List.getElem_ofFn]
  exact hf (Fin.le_def.mpr (le_of_lt hij))

private lemma exists_equiv_of_multiset_map_eq {n : ℕ} (f g : Fin n → ℝ)
    (h : Finset.univ.val.map f = Finset.univ.val.map g) :
    ∃ e : Fin n ≃ Fin n, f ∘ e = g := by
  set σf : Equiv.Perm (Fin n) := Tuple.sort f
  set σg : Equiv.Perm (Fin n) := Tuple.sort g
  have hperm_map : ∀ (u : Fin n → ℝ) (σ : Equiv.Perm (Fin n)),
      Finset.univ.val.map (u ∘ σ) = Finset.univ.val.map u := by
    intro u σ
    rw [← Multiset.map_map]
    congr 1
    have hmap : Finset.univ.map σ.toEmbedding = Finset.univ := by
      ext x
      simp
    exact congr_arg Finset.val hmap
  have hcoe : (List.ofFn (f ∘ σf) : Multiset ℝ) = (List.ofFn (g ∘ σg) : Multiset ℝ) := by
    rw [coe_list_ofFn_eq_map_univ, coe_list_ofFn_eq_map_univ, hperm_map, hperm_map, h]
  have hperm : List.Perm (List.ofFn (f ∘ σf)) (List.ofFn (g ∘ σg)) :=
    Multiset.coe_eq_coe.mp hcoe
  have hlist : List.ofFn (f ∘ σf) = List.ofFn (g ∘ σg) :=
    hperm.eq_of_pairwise' (pairwise_le_ofFn_of_monotone (Tuple.monotone_sort f))
      (pairwise_le_ofFn_of_monotone (Tuple.monotone_sort g))
  have hfun : f ∘ σf = g ∘ σg := List.ofFn_inj.mp hlist
  refine ⟨σg.symm.trans σf, ?_⟩
  ext i
  change (f ∘ σf) (σg.symm i) = g i
  rw [hfun]
  simp

/-- For any Hermitian complex matrix equal to a real diagonal matrix, its Mathlib spectral
eigenvalues `hA.eigenvalues` agree with the diagonal entries up to a permutation of indices. -/
theorem exists_equiv_eigenvalues_diagonal_real {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (d : Fin n → ℝ) (hdiag : A = (Matrix.diagonal d).map Complex.ofReal) :
    ∃ e : Fin n ≃ Fin n, hA.eigenvalues ∘ e = d := by
  have hcp1 : A.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (hA.eigenvalues i : ℂ)) := by
    simpa using hA.charpoly_eq
  have hcp2 : A.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (d i : ℂ)) := by
    rw [hdiag, Matrix.diagonal_map Complex.ofReal_zero, Matrix.charpoly_diagonal]
  have hcp :
      (∏ i : Fin n, (Polynomial.X - Polynomial.C (hA.eigenvalues i : ℂ))) =
        ∏ i : Fin n, (Polynomial.X - Polynomial.C (d i : ℂ)) :=
    hcp1.symm.trans hcp2
  have hroots := congr_arg Polynomial.roots hcp
  have hprod_roots : ∀ (u : Fin n → ℝ),
      (∏ i : Fin n, (Polynomial.X - Polynomial.C (u i : ℂ))).roots =
        (Finset.univ.val.map u).map Complex.ofReal := by
    intro u
    have hmap :
        Finset.univ.val.map (fun i : Fin n ↦ Polynomial.X - Polynomial.C (u i : ℂ)) =
          ((Finset.univ.val.map u).map Complex.ofReal).map
            (fun a : ℂ ↦ Polynomial.X - Polynomial.C a) := by
      simp [Function.comp_def]
    rw [Finset.prod_eq_multiset_prod, hmap, Polynomial.roots_multiset_prod_X_sub_C]
  rw [hprod_roots, hprod_roots] at hroots
  have hms : Finset.univ.val.map hA.eigenvalues = Finset.univ.val.map d :=
    (Multiset.map_eq_map Complex.ofReal_injective).mp hroots
  exact exists_equiv_of_multiset_map_eq hA.eigenvalues d hms

/-- Spectral link for $(3, 3)$: the Mathlib Hermitian eigenvalues of $\mathbf{W}^{3 \times 3}$ are
a permutation of `gramian3x3Diag`. -/
theorem exists_equiv_eigenvalues_channelGramian_three_three
    (M : ℕ) (η lam Δ_T : ℝ) {D : ℝ} (hD : 0 < D) :
    ∃ e : Fin 3 ≃ Fin 3,
      (channelGramian_isHermitian M 3 3 (le_refl 3) (le_refl 3) η lam Δ_T D).eigenvalues ∘ e =
        gramian3x3Diag M η lam Δ_T D :=
  exists_equiv_eigenvalues_diagonal_real _ _
    (channelGramian_three_three_eq_diagonal M η lam Δ_T hD)

/-- Spectral link for $(3, 2)$: the Mathlib Hermitian eigenvalues of $\mathbf{W}^{3 \times 2}$ are
a permutation of `gramian3x2Diag`. -/
theorem exists_equiv_eigenvalues_channelGramian_three_two
    (M : ℕ) (η lam Δ_T : ℝ) {D : ℝ} (hD : 0 < D) :
    ∃ e : Fin 3 ≃ Fin 3,
      (channelGramian_isHermitian M 3 2 (le_refl 3) (by decide) η lam Δ_T D).eigenvalues ∘ e =
        gramian3x2Diag M η lam Δ_T D :=
  exists_equiv_eigenvalues_diagonal_real _ _
    (channelGramian_three_two_eq_diagonal M η lam Δ_T hD)

/-- Spectral link for $(2, 2)$: the Mathlib Hermitian eigenvalues of $\mathbf{W}^{2 \times 2}$ are
a permutation of `gramian2x2Diag`. -/
theorem exists_equiv_eigenvalues_channelGramian_two_two
    (M : ℕ) (η lam Δ_T : ℝ) {D : ℝ} (hD : 0 < D) :
    ∃ e : Fin 2 ≃ Fin 2,
      (channelGramian_isHermitian M 2 2 (by decide) (by decide) η lam Δ_T D).eigenvalues ∘ e =
        gramian2x2Diag M η lam Δ_T D :=
  exists_equiv_eigenvalues_diagonal_real _ _
    (channelGramian_two_two_eq_diagonal M η lam Δ_T hD)

/-! ### Discrete Section V-A Properties (i) and (ii): eigenvalue comparisons -/

private lemma gramian3x3Diag_zero_eq_beta2 (M : ℕ) (η lam Δ_T : ℝ) {D : ℝ} (hD : 0 < D) :
    gramian3x3Diag M η lam Δ_T D 0 = (η / (2 * lam)) ^ 2 * beta2 M Δ_T D := by
  rw [gramian3x3Diag_zero, beta0_def, beta1_def, beta2_def]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hm : D ^ 2 + (m : ℝ) ^ 2 * Δ_T ^ 2 ≠ 0 := by positivity
  field_simp [hm]

/-- Discrete Section V-A property (i): for $D > 0$, the first exact eigenvalue of
$\mathbf{W}^{3 \times 3}$ equals the first exact eigenvalue of $\mathbf{W}^{3 \times 2}$. -/
theorem gramian3x3Diag_zero_eq_gramian3x2Diag_zero
    (M : ℕ) (η lam Δ_T : ℝ) {D : ℝ} (hD : 0 < D) :
    gramian3x3Diag M η lam Δ_T D 0 = gramian3x2Diag M η lam Δ_T D 0 := by
  rw [gramian3x3Diag_zero_eq_beta2 M η lam Δ_T hD, gramian3x2Diag_zero]

/-- Discrete Section V-A property (i): the first exact eigenvalue of $\mathbf{W}^{3 \times 2}$
equals the first exact eigenvalue of $\mathbf{W}^{2 \times 2}$. -/
theorem gramian3x2Diag_zero_eq_gramian2x2Diag_zero (M : ℕ) (η lam Δ_T D : ℝ) :
    gramian3x2Diag M η lam Δ_T D 0 = gramian2x2Diag M η lam Δ_T D 0 := by
  rw [gramian3x2Diag_zero, gramian2x2Diag_zero]

/-- Discrete Section V-A property (i): the second exact eigenvalue of $\mathbf{W}^{3 \times 2}$
equals the second exact eigenvalue of $\mathbf{W}^{2 \times 2}$. -/
theorem gramian3x2Diag_one_eq_gramian2x2Diag_one (M : ℕ) (η lam Δ_T D : ℝ) :
    gramian3x2Diag M η lam Δ_T D 1 = gramian2x2Diag M η lam Δ_T D 1 := by
  rw [gramian3x2Diag_one, gramian2x2Diag_one]

/-- Discrete Section V-A property (ii): the second exact eigenvalue of $\mathbf{W}^{3 \times 2}$
is bounded above by the second exact eigenvalue of $\mathbf{W}^{3 \times 3}$. -/
theorem gramian3x2Diag_one_le_gramian3x3Diag_one (M : ℕ) (η lam Δ_T D : ℝ) :
    gramian3x2Diag M η lam Δ_T D 1 ≤ gramian3x3Diag M η lam Δ_T D 1 := by
  rw [gramian3x2Diag_one, gramian3x3Diag_one]
  by_cases hD : D = 0
  · subst hD
    simp
  · refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [beta3_def, beta0_def, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    have hD2 : 0 < D ^ 2 := sq_pos_of_ne_zero hD
    have hden_pos : 0 < D ^ 2 + (m : ℝ) ^ 2 * Δ_T ^ 2 := by positivity
    have hle : D ^ 2 ≤ D ^ 2 + (m : ℝ) ^ 2 * Δ_T ^ 2 := by
      have hm2 : 0 ≤ (m : ℝ) ^ 2 * Δ_T ^ 2 := by positivity
      linarith
    calc D ^ 4 * (1 / (D ^ 2 + (m : ℝ) ^ 2 * Δ_T ^ 2) ^ 3)
        = (D ^ 2 * (1 / (D ^ 2 + (m : ℝ) ^ 2 * Δ_T ^ 2) ^ 2)) *
            (D ^ 2 / (D ^ 2 + (m : ℝ) ^ 2 * Δ_T ^ 2)) := by field_simp [hden_pos.ne']
      _ ≤ (D ^ 2 * (1 / (D ^ 2 + (m : ℝ) ^ 2 * Δ_T ^ 2) ^ 2)) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (div_le_one hden_pos).mpr hle
      _ = D ^ 2 * (1 / (D ^ 2 + (m : ℝ) ^ 2 * Δ_T ^ 2) ^ 2) := mul_one _

/-- Discrete Section V-A property (ii): for $M \ge 1$, $\eta \ne 0$, $\lambda \ne 0$,
$\Delta_T \ne 0$, and $D > 0$, the second exact eigenvalue of $\mathbf{W}^{3 \times 2}$ is
strictly smaller than the second exact eigenvalue of $\mathbf{W}^{3 \times 3}$. -/
theorem gramian3x2Diag_one_lt_gramian3x3Diag_one {M : ℕ} (hM : 1 ≤ M) {η lam Δ_T D : ℝ}
    (hη : η ≠ 0) (hlam : lam ≠ 0) (hΔ : Δ_T ≠ 0) (hD : 0 < D) :
    gramian3x2Diag M η lam Δ_T D 1 < gramian3x3Diag M η lam Δ_T D 1 := by
  rw [gramian3x2Diag_one, gramian3x3Diag_one]
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  rw [beta3_def, beta0_def, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_lt_sum ?_ ⟨1, by rw [mem_ulaIndexSet]; omega, ?_⟩
  · intro m _
    have hden_pos : 0 < D ^ 2 + (m : ℝ) ^ 2 * Δ_T ^ 2 := by positivity
    have hle : D ^ 2 ≤ D ^ 2 + (m : ℝ) ^ 2 * Δ_T ^ 2 := by
      have hm2 : 0 ≤ (m : ℝ) ^ 2 * Δ_T ^ 2 := by positivity
      linarith
    calc D ^ 4 * (1 / (D ^ 2 + (m : ℝ) ^ 2 * Δ_T ^ 2) ^ 3)
        = (D ^ 2 * (1 / (D ^ 2 + (m : ℝ) ^ 2 * Δ_T ^ 2) ^ 2)) *
            (D ^ 2 / (D ^ 2 + (m : ℝ) ^ 2 * Δ_T ^ 2)) := by field_simp [hden_pos.ne']
      _ ≤ (D ^ 2 * (1 / (D ^ 2 + (m : ℝ) ^ 2 * Δ_T ^ 2) ^ 2)) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (div_le_one hden_pos).mpr hle
      _ = D ^ 2 * (1 / (D ^ 2 + (m : ℝ) ^ 2 * Δ_T ^ 2) ^ 2) := mul_one _
  · simp only [Int.cast_one, one_pow, one_mul]
    have hden_pos : 0 < D ^ 2 + Δ_T ^ 2 := by positivity
    have hlt : D ^ 2 < D ^ 2 + Δ_T ^ 2 := by
      have hΔ2 : 0 < Δ_T ^ 2 := sq_pos_of_ne_zero hΔ
      linarith
    calc D ^ 4 * (1 / (D ^ 2 + Δ_T ^ 2) ^ 3)
        = (D ^ 2 * (1 / (D ^ 2 + Δ_T ^ 2) ^ 2)) * (D ^ 2 / (D ^ 2 + Δ_T ^ 2)) := by
          field_simp [hden_pos.ne']
      _ < (D ^ 2 * (1 / (D ^ 2 + Δ_T ^ 2) ^ 2)) * 1 := by
          refine mul_lt_mul_of_pos_left ?_ (by positivity)
          exact (div_lt_one hden_pos).mpr hlt
      _ = D ^ 2 * (1 / (D ^ 2 + Δ_T ^ 2) ^ 2) := mul_one _

/-! ### Discrete Section V-A Property (iii): monotonicity and interior maximum in $\Delta_T$ -/

private lemma strictAntiOn_sum_inv_pow {M k : ℕ} (hM : 1 ≤ M) (hk : 1 ≤ k) {D : ℝ} (hD : 0 < D) :
    StrictAntiOn (fun Δ_T : ℝ ↦ ∑ m ∈ ulaIndexSet M, 1 / (D ^ 2 + (m : ℝ) ^ 2 * Δ_T ^ 2) ^ k)
      (Set.Ici 0) := by
  intro a ha b _ hab
  have ha0 : 0 ≤ a := Set.mem_Ici.mp ha
  have hsq : a ^ 2 < b ^ 2 :=
    sq_lt_sq.mpr (by rw [abs_of_nonneg ha0, abs_of_pos (ha0.trans_lt hab)]; exact hab)
  have hk0 : k ≠ 0 := Nat.one_le_iff_ne_zero.mp hk
  refine Finset.sum_lt_sum ?_ ⟨1, by rw [mem_ulaIndexSet]; omega, ?_⟩
  · intro m _
    refine one_div_le_one_div_of_le (by positivity) ?_
    exact pow_le_pow_left₀ (by positivity) (by nlinarith [sq_nonneg (m : ℝ)]) k
  · refine one_div_lt_one_div_of_lt (by positivity) ?_
    refine pow_lt_pow_left₀ ?_ (by positivity) hk0
    simp only [Int.cast_one, one_pow, one_mul]
    linarith

private lemma strictAntiOn_beta0 {M : ℕ} (hM : 1 ≤ M) {D : ℝ} (hD : 0 < D) :
    StrictAntiOn (fun Δ_T ↦ beta0 M Δ_T D) (Set.Ici 0) := by
  simpa [beta0_def] using strictAntiOn_sum_inv_pow hM (by decide : 1 ≤ 2) hD

private lemma strictAntiOn_beta2 {M : ℕ} (hM : 1 ≤ M) {D : ℝ} (hD : 0 < D) :
    StrictAntiOn (fun Δ_T ↦ beta2 M Δ_T D) (Set.Ici 0) := by
  simpa [beta2_def, pow_one] using strictAntiOn_sum_inv_pow hM (le_refl 1) hD

private lemma strictAntiOn_beta3 {M : ℕ} (hM : 1 ≤ M) {D : ℝ} (hD : 0 < D) :
    StrictAntiOn (fun Δ_T ↦ beta3 M Δ_T D) (Set.Ici 0) := by
  simpa [beta3_def] using strictAntiOn_sum_inv_pow hM (by decide : 1 ≤ 3) hD

/-- Discrete Section V-A property (iii): the first eigenvalue of $\mathbf{W}^{3 \times 3}$ is
strictly decreasing in $\Delta_T$ on $[0, \infty)$. -/
theorem strictAntiOn_gramian3x3Diag_zero {M : ℕ} (hM : 1 ≤ M) {η lam D : ℝ}
    (hη : η ≠ 0) (hlam : lam ≠ 0) (hD : 0 < D) :
    StrictAntiOn (fun Δ_T ↦ gramian3x3Diag M η lam Δ_T D 0) (Set.Ici 0) := by
  intro a ha b hb hab
  dsimp only
  rw [gramian3x3Diag_zero_eq_beta2 M η lam a hD, gramian3x3Diag_zero_eq_beta2 M η lam b hD]
  exact mul_lt_mul_of_pos_left (strictAntiOn_beta2 hM hD ha hb hab) (by positivity)

/-- Discrete Section V-A property (iii): the second eigenvalue of $\mathbf{W}^{3 \times 3}$ is
strictly decreasing in $\Delta_T$ on $[0, \infty)$. -/
theorem strictAntiOn_gramian3x3Diag_one {M : ℕ} (hM : 1 ≤ M) {η lam D : ℝ}
    (hη : η ≠ 0) (hlam : lam ≠ 0) (hD : 0 < D) :
    StrictAntiOn (fun Δ_T ↦ gramian3x3Diag M η lam Δ_T D 1) (Set.Ici 0) := by
  intro a ha b hb hab
  simp only [gramian3x3Diag_one]
  exact mul_lt_mul_of_pos_left
    (mul_lt_mul_of_pos_left (strictAntiOn_beta0 hM hD ha hb hab) (by positivity)) (by positivity)

/-- Discrete Section V-A property (iii): the first eigenvalue of $\mathbf{W}^{3 \times 2}$ is
strictly decreasing in $\Delta_T$ on $[0, \infty)$. -/
theorem strictAntiOn_gramian3x2Diag_zero {M : ℕ} (hM : 1 ≤ M) {η lam D : ℝ}
    (hη : η ≠ 0) (hlam : lam ≠ 0) (hD : 0 < D) :
    StrictAntiOn (fun Δ_T ↦ gramian3x2Diag M η lam Δ_T D 0) (Set.Ici 0) := by
  intro a ha b hb hab
  simp only [gramian3x2Diag_zero]
  exact mul_lt_mul_of_pos_left (strictAntiOn_beta2 hM hD ha hb hab) (by positivity)

/-- Discrete Section V-A property (iii): the second eigenvalue of $\mathbf{W}^{3 \times 2}$ is
strictly decreasing in $\Delta_T$ on $[0, \infty)$. -/
theorem strictAntiOn_gramian3x2Diag_one {M : ℕ} (hM : 1 ≤ M) {η lam D : ℝ}
    (hη : η ≠ 0) (hlam : lam ≠ 0) (hD : 0 < D) :
    StrictAntiOn (fun Δ_T ↦ gramian3x2Diag M η lam Δ_T D 1) (Set.Ici 0) := by
  intro a ha b hb hab
  simp only [gramian3x2Diag_one]
  exact mul_lt_mul_of_pos_left
    (mul_lt_mul_of_pos_left (strictAntiOn_beta3 hM hD ha hb hab) (by positivity)) (by positivity)

/-- Discrete Section V-A property (iii): the first eigenvalue of $\mathbf{W}^{2 \times 2}$ is
strictly decreasing in $\Delta_T$ on $[0, \infty)$. -/
theorem strictAntiOn_gramian2x2Diag_zero {M : ℕ} (hM : 1 ≤ M) {η lam D : ℝ}
    (hη : η ≠ 0) (hlam : lam ≠ 0) (hD : 0 < D) :
    StrictAntiOn (fun Δ_T ↦ gramian2x2Diag M η lam Δ_T D 0) (Set.Ici 0) := by
  intro a ha b hb hab
  simp only [gramian2x2Diag_zero]
  exact mul_lt_mul_of_pos_left (strictAntiOn_beta2 hM hD ha hb hab) (by positivity)

/-- Discrete Section V-A property (iii): the second eigenvalue of $\mathbf{W}^{2 \times 2}$ is
strictly decreasing in $\Delta_T$ on $[0, \infty)$. -/
theorem strictAntiOn_gramian2x2Diag_one {M : ℕ} (hM : 1 ≤ M) {η lam D : ℝ}
    (hη : η ≠ 0) (hlam : lam ≠ 0) (hD : 0 < D) :
    StrictAntiOn (fun Δ_T ↦ gramian2x2Diag M η lam Δ_T D 1) (Set.Ici 0) := by
  intro a ha b hb hab
  simp only [gramian2x2Diag_one]
  exact mul_lt_mul_of_pos_left
    (mul_lt_mul_of_pos_left (strictAntiOn_beta3 hM hD ha hb hab) (by positivity)) (by positivity)

private lemma tendsto_term_sq_div_pow (m : ℤ) {k : ℕ} (hk : 2 ≤ k) {D : ℝ} (hD : 0 < D) :
    Filter.Tendsto
      (fun Δ_T : ℝ ↦ Δ_T ^ 2 * ((m : ℝ) ^ 2 / (D ^ 2 + (m : ℝ) ^ 2 * Δ_T ^ 2) ^ k))
      Filter.atTop (nhds 0) := by
  by_cases hm : m = 0
  · subst hm
    simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      mul_zero]
    exact tendsto_const_nhds
  · have hm_pos : (0 : ℝ) < (m : ℝ) ^ 2 := by
      have hm_ne : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
      positivity
    have hk1 : k - 1 ≠ 0 := by omega
    have hpow :
        Filter.Tendsto (fun Δ_T : ℝ ↦ ((m : ℝ) ^ 2 * Δ_T ^ 2) ^ (k - 1))
          Filter.atTop Filter.atTop := by
      refine (Filter.tendsto_pow_atTop hk1).comp ?_
      exact Filter.Tendsto.const_mul_atTop hm_pos (Filter.tendsto_pow_atTop (by decide))
    have hup :
        Filter.Tendsto (fun Δ_T : ℝ ↦ (((m : ℝ) ^ 2 * Δ_T ^ 2) ^ (k - 1))⁻¹)
          Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp hpow
    refine squeeze_zero' (Filter.Eventually.of_forall fun Δ_T ↦ by positivity) ?_ hup
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with Δ_T hΔ
    set u : ℝ := (m : ℝ) ^ 2 * Δ_T ^ 2
    have hu_pos : 0 < u := by positivity
    have hle_den : u ^ k ≤ (D ^ 2 + u) ^ k :=
      pow_le_pow_left₀ hu_pos.le (by linarith [sq_nonneg D]) k
    have hrew : Δ_T ^ 2 * ((m : ℝ) ^ 2 / (D ^ 2 + u) ^ k) = u / (D ^ 2 + u) ^ k := by
      dsimp [u]; ring
    have hinv : u / u ^ k = (u ^ (k - 1))⁻¹ := by
      have hk_eq : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk_eq, pow_succ]
      have hu0 : u ≠ 0 := hu_pos.ne'
      have huk : u ^ (k - 1) ≠ 0 := pow_ne_zero _ hu0
      field_simp [hu0, huk]
    rw [hrew, ← hinv]
    exact div_le_div_of_nonneg_left hu_pos.le (by positivity) hle_den

private lemma continuous_sum_sq_div_pow (s : Finset ℤ) (k : ℕ) {D : ℝ} (hD : 0 < D) :
    Continuous (fun Δ_T : ℝ ↦ ∑ m ∈ s,
      (m : ℝ) ^ 2 / (D ^ 2 + (m : ℝ) ^ 2 * Δ_T ^ 2) ^ k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (continuous_const.div (by fun_prop) (fun Δ_T ↦ by positivity)).add ih

private lemma tendsto_sum_term_sq_div_pow (s : Finset ℤ) {k : ℕ} (hk : 2 ≤ k) {D : ℝ}
    (hD : 0 < D) :
    Filter.Tendsto
      (fun Δ_T : ℝ ↦ ∑ m ∈ s,
        Δ_T ^ 2 * ((m : ℝ) ^ 2 / (D ^ 2 + (m : ℝ) ^ 2 * Δ_T ^ 2) ^ k))
      Filter.atTop (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      simpa using (tendsto_term_sq_div_pow a hk hD).add ih

/-- Discrete Section V-A property (iii): the third eigenvalue of the exact $(3, 3)$ channel Gramian
attains a positive interior global maximum with respect to the antenna spacing $\Delta_T > 0$. -/
theorem exists_isMaxOn_gramian3x3Diag_two {M : ℕ} (hM : 1 ≤ M) {η lam D : ℝ}
    (hη : η ≠ 0) (hlam : lam ≠ 0) (hD : 0 < D) :
    ∃ Δ_star > 0, IsMaxOn (fun Δ_T ↦ gramian3x3Diag M η lam Δ_T D 2) (Set.Ioi 0) Δ_star := by
  refine exists_isMaxOn_of_continuous_zero_pos_tendsto ?_ ?_ ?_ ?_
  · simp only [gramian3x3Diag_two, beta1_def]
    exact continuous_const.mul ((by fun_prop : Continuous fun Δ_T : ℝ ↦ Δ_T ^ 2).mul
      (continuous_sum_sq_div_pow (ulaIndexSet M) 2 hD))
  · simp [gramian3x3Diag_two]
  · intro Δ_T hΔ
    exact gramian3x3Diag_pos hM hη hlam hΔ.ne' hD 2
  · have hmul := (tendsto_sum_term_sq_div_pow (ulaIndexSet M) (le_refl 2) hD).const_mul
      ((η / (2 * lam)) ^ 2)
    simp only [mul_zero] at hmul
    refine hmul.congr fun Δ_T ↦ ?_
    simp only [gramian3x3Diag_two, beta1_def, Finset.mul_sum]

/-- Discrete Section V-A property (iii): the third eigenvalue of the exact $(3, 2)$ channel Gramian
attains a positive interior global maximum with respect to the antenna spacing $\Delta_T > 0$. -/
theorem exists_isMaxOn_gramian3x2Diag_two {M : ℕ} (hM : 1 ≤ M) {η lam D : ℝ}
    (hη : η ≠ 0) (hlam : lam ≠ 0) (hD : 0 < D) :
    ∃ Δ_star > 0, IsMaxOn (fun Δ_T ↦ gramian3x2Diag M η lam Δ_T D 2) (Set.Ioi 0) Δ_star := by
  refine exists_isMaxOn_of_continuous_zero_pos_tendsto ?_ ?_ ?_ ?_
  · simp only [gramian3x2Diag_two, beta4_def]
    exact continuous_const.mul
      (((continuous_const.mul (by fun_prop : Continuous fun Δ_T : ℝ ↦ Δ_T ^ 2))).mul
        (continuous_sum_sq_div_pow (ulaIndexSet M) 3 hD))
  · simp [gramian3x2Diag_two]
  · intro Δ_T hΔ
    exact gramian3x2Diag_pos hM hη hlam hΔ.ne' hD 2
  · have hmul := (tendsto_sum_term_sq_div_pow (ulaIndexSet M) (by decide : 2 ≤ 3) hD).const_mul
      ((η / (2 * lam)) ^ 2 * D ^ 2)
    simp only [mul_zero] at hmul
    refine hmul.congr fun Δ_T ↦ ?_
    simp only [gramian3x2Diag_two, beta4_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ by ring

end Papers.arxiv_2311_18334

end
