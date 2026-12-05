module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadreza Doostmohammadian, Wei Jiang,
   Muwahida Liaquat, Alireza Aghasi, Houman Zarrabi, "Discretized Distributed Optimization over
   Dynamic Digraphs", arXiv:2311.07939, https://arxiv.org/abs/2311.07939. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2311_07939.Defs
public import PaperLib.LinearAlgebra.Matrix.ConsensusProjection
public import PaperLib.LinearAlgebra.Matrix.PerronPrimitive
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import PaperLib.Analysis.Matrix.Perturbation
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Digraph Laplacian Spectrum, Gershgorin Localization, and Euler Discretization

Proves the spectral localization, Perron–Frobenius, and Euler-discretization properties of
strongly connected digraph Laplacians from Doostmohammadian, Jiang, Liaquat, Aghasi, and Zarrabi,
*Discretized Distributed Optimization over Dynamic Digraphs* (`arXiv:2311.07939`).

## Main declarations

* `Papers.«arxiv-2311.07939».mem_gershgorinDisk_of_negOutLaplacian_eigenvalue`,
  `Papers.«arxiv-2311.07939».mem_gershgorinDisk_of_negOutLaplacian_isRoot_charpoly`: Gershgorin disk
  localization `{z : ℂ | ‖z + w̄_max‖ ≤ w̄_max}` for eigenvalues of `W̄`.
* `Papers.«arxiv-2311.07939».eulerStep_eigenvalue_norm_lt_one_iff`: exact Euler Forward Method
  stability criterion `‖1 + η * z‖ < 1 ↔ η < 2 * |z.re| / ‖z‖ ^ 2` for `z.re < 0` and `η > 0`.
* `Papers.«arxiv-2311.07939».eulerConsensusMatrix_mem_rowStochastic`,
  `Papers.«arxiv-2311.07939».eulerConsensusMatrix_isPrimitive`,
  `Papers.«arxiv-2311.07939».eulerConsensusMatrix_one_rootMultiplicity_eq_one`,
  `Papers.«arxiv-2311.07939».eulerConsensusMatrix_eigenvalue_norm_le_one`: row-stochasticity,
  primitivity, simple isolated eigenvalue `1`, and open-unit-disk spectral localization for
  `P_w = 1 + η • W̄` when `0 < η` and `η * w̄_max < 1`.
* `Papers.«arxiv-2311.07939».negOutLaplacian_eigenvalue_re_nonpos`,
  `Papers.«arxiv-2311.07939».negOutLaplacian_zero_isRoot_charpoly`,
  `Papers.«arxiv-2311.07939».negOutLaplacian_zero_rootMultiplicity_eq_one`,
  `Papers.«arxiv-2311.07939».exists_pos_left_zero_eigenvector_negOutLaplacian`,
  `Papers.«arxiv-2311.07939».negOutLaplacian_right_left_zero_eigenvector`: non-positive real parts,
  simple zero eigenvalue, strictly negative real part of nonzero eigenvalues, and positive
  normalized zero eigenvectors of `W̄`.

## Source correspondence

* `main_dsvm2.tex` (`arXiv:2311.07939`):
  * Lemma 1 (`\label{lem_laplacian}`): `negOutLaplacian_eigenvalue_re_nonpos`,
    `negOutLaplacian_zero_rootMultiplicity_eq_one`, `negOutLaplacian_right_left_zero_eigenvector`.
  * Lemma 2 (`\label{lem_Wg2}`): `exists_pos_left_zero_eigenvector_negOutLaplacian`,
    `negOutLaplacian_right_left_zero_eigenvector`.
  * Lemma 6 (`\label{lem_gresgorin}`): `mem_gershgorinDisk_of_negOutLaplacian_eigenvalue`,
    `mem_gershgorinDisk_of_negOutLaplacian_isRoot_charpoly`.
  * Section IV.A Eq. (28) (`\label{eq_Tbound}`): `eulerStep_eigenvalue_norm_lt_one_iff`.
  * Lemma 7 (`\label{lem_olfati}`): `eulerConsensusMatrix_mem_rowStochastic`,
    `eulerConsensusMatrix_isPrimitive`, `eulerConsensusMatrix_one_rootMultiplicity_eq_one`,
    `eulerConsensusMatrix_eigenvalue_norm_le_one`.
-/

@[expose] public section

open Matrix Polynomial
open scoped Matrix

namespace Papers.arxiv_2311_07939

/-! ### Gershgorin Disk Localization for Digraph Laplacians -/

section Gershgorin

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every complex eigenvalue `z` of the negative out-Laplacian `W̄` of a nonnegative weight
matrix `W` lies in the closed Gershgorin disk `{z : ℂ | ‖z + w̄_max‖ ≤ w̄_max}` where
`w̄_max = max_i |W̄_{ii}|`. -/
theorem mem_gershgorinDisk_of_negOutLaplacian_eigenvalue {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) {z : ℂ} {v : V → ℂ} (hv : v ≠ 0)
    (heig : ((negOutLaplacian W).map Complex.ofReal) *ᵥ v = z • v) :
    ‖z + (maxNegOutLaplacianDiag W : ℂ)‖ ≤ maxNegOutLaplacianDiag W := by
  obtain ⟨i, hi⟩ := exists_mem_gershgorinRowDisk_of_mulVec_eq_smul heig hv
  rw [mem_gershgorinRowDisk_iff, offDiagRowSum_def, map_apply] at hi
  have hdiag_nonpos : negOutLaplacian W i i ≤ 0 := by
    rw [negOutLaplacian_diag]
    exact neg_nonpos.mpr (Finset.sum_nonneg fun j _ ↦ hW i j)
  have hdiag_abs : |negOutLaplacian W i i| = -negOutLaplacian W i i := abs_of_nonpos hdiag_nonpos
  have hoff : ∑ j ∈ Finset.univ.erase i, ‖((negOutLaplacian W).map Complex.ofReal) i j‖ =
      -negOutLaplacian W i i := by
    calc ∑ j ∈ Finset.univ.erase i, ‖((negOutLaplacian W).map Complex.ofReal) i j‖
        = ∑ j ∈ Finset.univ.erase i, ‖negOutLaplacian W i j‖ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_apply, Complex.norm_real]
      _ = (negOutLaplacian W).offDiagRowSum i := rfl
      _ = |negOutLaplacian W i i| := offDiagRowSum_negOutLaplacian_eq_abs_diag hW i
      _ = -negOutLaplacian W i i := hdiag_abs
  rw [hoff] at hi
  have hle : -negOutLaplacian W i i ≤ maxNegOutLaplacianDiag W := by
    rw [← hdiag_abs]; exact abs_negOutLaplacian_diag_le_max W i
  have hsplit : z + (maxNegOutLaplacianDiag W : ℂ) =
      (z - (negOutLaplacian W i i : ℂ)) +
        ((maxNegOutLaplacianDiag W + negOutLaplacian W i i : ℝ) : ℂ) := by
    push_cast; ring
  calc ‖z + (maxNegOutLaplacianDiag W : ℂ)‖
      ≤ ‖z - (negOutLaplacian W i i : ℂ)‖ +
          ‖((maxNegOutLaplacianDiag W + negOutLaplacian W i i : ℝ) : ℂ)‖ := by
        rw [hsplit]; exact norm_add_le _ _
    _ = ‖z - (negOutLaplacian W i i : ℂ)‖ +
          |maxNegOutLaplacianDiag W + negOutLaplacian W i i| := by
        rw [Complex.norm_real, Real.norm_eq_abs]
    _ = ‖z - (negOutLaplacian W i i : ℂ)‖ +
          (maxNegOutLaplacianDiag W + negOutLaplacian W i i) := by
        rw [abs_of_nonneg (by linarith)]
    _ ≤ -negOutLaplacian W i i + (maxNegOutLaplacianDiag W + negOutLaplacian W i i) := by
        linarith
    _ = maxNegOutLaplacianDiag W := by ring

/-- Every complex root of `((negOutLaplacian W).map Complex.ofReal).charpoly` lies in the
Gershgorin disk `{z : ℂ | ‖z + w̄_max‖ ≤ w̄_max}`. -/
theorem mem_gershgorinDisk_of_negOutLaplacian_isRoot_charpoly {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) {z : ℂ}
    (hz : ((negOutLaplacian W).map Complex.ofReal).charpoly.IsRoot z) :
    ‖z + (maxNegOutLaplacianDiag W : ℂ)‖ ≤ maxNegOutLaplacianDiag W := by
  have hdet : (z • (1 : Matrix V V ℂ) - (negOutLaplacian W).map Complex.ofReal).det = 0 := by
    have h0 := (Matrix.eval_charpoly ((negOutLaplacian W).map Complex.ofReal) z).symm.trans hz
    have hsc : Matrix.scalar V z = z • (1 : Matrix V V ℂ) := by
      ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
    rwa [hsc] at h0
  obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have heig : ((negOutLaplacian W).map Complex.ofReal) *ᵥ v = z • v := by
    simpa [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero, eq_comm] using hv_eq
  exact mem_gershgorinDisk_of_negOutLaplacian_eigenvalue hW hv_ne heig

/-- Any complex number in `{z : ℂ | ‖z + r‖ ≤ r}` with `r ≥ 0` has non-positive real part;
moreover `z.re = 0` forces `z = 0`. -/
theorem re_nonpos_and_eq_zero_of_norm_add_le {z : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (h : ‖z + (r : ℂ)‖ ≤ r) : z.re ≤ 0 ∧ (z.re = 0 → z = 0) := by
  have hsq : ‖z + (r : ℂ)‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg (z + (r : ℂ))]
  have hexp : ‖z + (r : ℂ)‖ ^ 2 = (z.re + r) ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [sq]
  have hineq : z.re ^ 2 + 2 * r * z.re + z.im ^ 2 ≤ 0 := by nlinarith
  have hre_nonpos : z.re ≤ 0 := by
    by_contra hpos
    push Not at hpos
    nlinarith [sq_nonneg z.im]
  refine ⟨hre_nonpos, fun hre0 ↦ ?_⟩
  have him0 : z.im = 0 := by nlinarith [sq_nonneg z.im]
  exact Complex.ext hre0 him0

end Gershgorin

/-! ### Euler Discretization `P_w = I + η W̄` -/

section EulerDiscretization

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Exact first-order Euler Forward Method stability criterion: for `z ∈ ℂ` with `z.re < 0`
and `η > 0`, `‖1 + η * z‖ < 1` holds if and only if `η < 2 * |z.re| / ‖z‖ ^ 2`. -/
theorem eulerStep_eigenvalue_norm_lt_one_iff {z : ℂ} {η : ℝ} (hz : z.re < 0) (hη : 0 < η) :
    ‖(1 : ℂ) + (η : ℂ) * z‖ < 1 ↔ η < 2 * |z.re| / ‖z‖ ^ 2 := by
  have hz_ne : z ≠ 0 := fun h0 ↦ by simp [h0] at hz
  have hznorm_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz_ne)
  have habs : |z.re| = -z.re := abs_of_neg hz
  have hexp : ‖(1 : ℂ) + (η : ℂ) * z‖ ^ 2 = 1 + 2 * η * z.re + η ^ 2 * ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.add_im, Complex.one_im,
      Complex.mul_im, zero_add]
    ring
  rw [lt_div_iff₀ hznorm_pos, habs]
  constructor
  · intro hlt
    have hsq : ‖(1 : ℂ) + (η : ℂ) * z‖ ^ 2 < 1 := by
      nlinarith [norm_nonneg ((1 : ℂ) + (η : ℂ) * z)]
    rw [hexp] at hsq
    nlinarith
  · intro hlt
    have hsq : ‖(1 : ℂ) + (η : ℂ) * z‖ ^ 2 < 1 := by
      rw [hexp]; nlinarith
    nlinarith [norm_nonneg ((1 : ℂ) + (η : ℂ) * z)]

theorem eulerConsensusMatrix_mulVec_one (W : Matrix V V ℝ) (η : ℝ) :
    eulerConsensusMatrix W η *ᵥ (1 : V → ℝ) = 1 := by
  rw [eulerConsensusMatrix_def, add_mulVec, one_mulVec, smul_mulVec,
    negOutLaplacian_mulVec_one, smul_zero, add_zero]

theorem one_vecMul_eulerConsensusMatrix_of_isWeightBalanced {W : Matrix V V ℝ}
    (hbal : W.IsWeightBalanced) (η : ℝ) :
    (1 : V → ℝ) ᵥ* eulerConsensusMatrix W η = 1 := by
  rw [eulerConsensusMatrix_def, vecMul_add, vecMul_one, vecMul_smul,
    (one_vecMul_negOutLaplacian_eq_zero_iff W).mpr hbal, smul_zero, add_zero]

/-- For a nonnegative weight matrix `W` and `0 < η` with `η * w̄_max < 1`, `P_w = 1 + η • W̄`
has strictly positive diagonal entries. -/
theorem eulerConsensusMatrix_diag_pos {W : Matrix V V ℝ}
    {η : ℝ} (hη_pos : 0 < η) (hη_lt : η * maxNegOutLaplacianDiag W < 1) (i : V) :
    0 < eulerConsensusMatrix W η i i := by
  rw [eulerConsensusMatrix_apply]
  simp only [↓reduceIte]
  have hdiag_le : -negOutLaplacian W i i ≤ maxNegOutLaplacianDiag W :=
    (neg_le_abs _).trans (abs_negOutLaplacian_diag_le_max W i)
  nlinarith

/-- Entrywise nonnegativity of `P_w = 1 + η • W̄` for `0 < η` with `η * w̄_max < 1`. -/
theorem eulerConsensusMatrix_nonneg {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix)
    {η : ℝ} (hη_pos : 0 < η) (hη_lt : η * maxNegOutLaplacianDiag W < 1) (i j : V) :
    0 ≤ eulerConsensusMatrix W η i j := by
  by_cases hij : i = j
  · subst hij; exact (eulerConsensusMatrix_diag_pos hη_pos hη_lt i).le
  · rw [eulerConsensusMatrix_apply]
    simp only [hij, ↓reduceIte, zero_add]
    rw [negOutLaplacian_apply_of_ne W hij]
    exact mul_nonneg hη_pos.le (hW i j)

/-- `P_w = 1 + η • W̄` is row-stochastic and entrywise nonnegative when `0 < η` and
`η * w̄_max < 1`. -/
theorem eulerConsensusMatrix_mem_rowStochastic {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix)
    {η : ℝ} (hη_pos : 0 < η) (hη_lt : η * maxNegOutLaplacianDiag W < 1) :
    eulerConsensusMatrix W η ∈ rowStochastic ℝ V :=
  ⟨eulerConsensusMatrix_nonneg hW hη_pos hη_lt, eulerConsensusMatrix_mulVec_one W η⟩

/-- For a strongly connected nonnegative weight matrix `W` on a nonempty finite vertex set
and `0 < η` with `η * w̄_max < 1`, `P_w = 1 + η • W̄` is irreducible. -/
theorem eulerConsensusMatrix_isIrreducible {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (hconn : W.IsStronglyConnected)
    {η : ℝ} (hη_pos : 0 < η) (hη_lt : η * maxNegOutLaplacianDiag W < 1) :
    (eulerConsensusMatrix W η).IsIrreducible := by
  rw [isIrreducible_iff_isStronglyConnected_and_exists_pos
    (eulerConsensusMatrix_nonneg hW hη_pos hη_lt)]
  refine ⟨fun i j ↦ ?_, fun i ↦ ⟨i, eulerConsensusMatrix_diag_pos hη_pos hη_lt i⟩⟩
  have hreach := (isStronglyConnected_iff_forall_ne_reflTransGen W).mp hconn i j
  induction hreach with
  | refl => exact Relation.ReflTransGen.refl
  | @tail u v _ huv ih =>
    refine ih.tail ?_
    rw [supportDigraph_adj, eulerConsensusMatrix_apply]
    simp only [huv.1, ↓reduceIte, zero_add]
    rw [negOutLaplacian_apply_of_ne W huv.1]
    exact mul_pos hη_pos huv.2

/-- `P_w = 1 + η • W̄` is primitive when `W` is nonnegative and strongly connected on a
nonempty finite vertex set and `0 < η`, `η * w̄_max < 1`. -/
theorem eulerConsensusMatrix_isPrimitive [Nonempty V] {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (hconn : W.IsStronglyConnected)
    {η : ℝ} (hη_pos : 0 < η) (hη_lt : η * maxNegOutLaplacianDiag W < 1) :
    (eulerConsensusMatrix W η).IsPrimitive := by
  obtain ⟨i₀⟩ := (inferInstance : Nonempty V)
  exact isPrimitive_of_isIrreducible_of_pos_diag
    (eulerConsensusMatrix_isIrreducible hW hconn hη_pos hη_lt)
    ⟨i₀, eulerConsensusMatrix_diag_pos hη_pos hη_lt i₀⟩

/-- Characteristic-polynomial affine scaling relation between `P_w = 1 + η • W̄` and `W̄`:
`charpoly(P_w)(z) = η^n * charpoly(W̄)((z - 1) / η)` evaluated at any `z : ℂ`. -/
theorem eval_charpoly_eulerConsensusMatrix (W : Matrix V V ℝ) (η : ℝ) (hη : η ≠ 0) (z : ℂ) :
    ((eulerConsensusMatrix W η).map Complex.ofReal).charpoly.eval z =
      (η : ℂ) ^ Fintype.card V *
        ((negOutLaplacian W).map Complex.ofReal).charpoly.eval ((z - 1) / (η : ℂ)) := by
  have hηC : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη
  rw [Matrix.eval_charpoly, Matrix.eval_charpoly]
  have hmat : Matrix.scalar V z - (eulerConsensusMatrix W η).map Complex.ofReal =
      (η : ℂ) • (Matrix.scalar V ((z - 1) / (η : ℂ)) - (negOutLaplacian W).map Complex.ofReal) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.scalar_apply,
      eulerConsensusMatrix_apply, Matrix.diagonal_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul]
      field_simp [hηC]
      ring
    · simp only [hij, ↓reduceIte, zero_add, zero_sub, Complex.ofReal_mul, mul_neg]
  rw [hmat, det_smul]

/-- Every complex eigenvalue `μ` of `P_w = 1 + η • W̄` equals `1 + η * z` for an eigenvalue
`z` of `W̄`. -/
theorem negOutLaplacian_isRoot_charpoly_of_euler {W : Matrix V V ℝ} {η : ℝ} (hη : η ≠ 0)
    {μ : ℂ} (hμ : ((eulerConsensusMatrix W η).map Complex.ofReal).charpoly.IsRoot μ) :
    ((negOutLaplacian W).map Complex.ofReal).charpoly.IsRoot ((μ - 1) / (η : ℂ)) := by
  have hηC : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη
  have h := eval_charpoly_eulerConsensusMatrix W η hη μ
  rw [hμ.eq_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hηC)

/-- Every eigenvalue `μ ≠ 1` of `P_w = 1 + η • W̄` satisfies `‖μ‖ < 1` strictly inside the open
unit disk, and every eigenvalue `μ` satisfies `‖μ‖ ≤ 1`. -/
theorem eulerConsensusMatrix_eigenvalue_norm_le_one {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) {η : ℝ} (hη_pos : 0 < η)
    (hη_lt : η * maxNegOutLaplacianDiag W < 1) {μ : ℂ}
    (hμ : ((eulerConsensusMatrix W η).map Complex.ofReal).charpoly.IsRoot μ) :
    ‖μ‖ ≤ 1 ∧ (μ ≠ 1 → ‖μ‖ < 1) := by
  have hz_root := negOutLaplacian_isRoot_charpoly_of_euler hη_pos.ne' hμ
  set z : ℂ := (μ - 1) / (η : ℂ)
  have hμ_eq : μ = 1 + (η : ℂ) * z := by
    have hηC : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη_pos.ne'
    dsimp [z]; field_simp [hηC]; ring
  have hdisk := mem_gershgorinDisk_of_negOutLaplacian_isRoot_charpoly hW hz_root
  have ⟨hre_le, hre0⟩ :=
    re_nonpos_and_eq_zero_of_norm_add_le (maxNegOutLaplacianDiag_nonneg W) hdisk
  by_cases hz0 : z = 0
  · have hμ1 : μ = 1 := by rw [hμ_eq, hz0, mul_zero, add_zero]
    exact ⟨by simp [hμ1], fun hne ↦ absurd hμ1 hne⟩
  · have hre_lt : z.re < 0 := lt_of_le_of_ne hre_le (fun h0 ↦ hz0 (hre0 h0))
    have hnorm_sq : ‖z‖ ^ 2 ≤ 2 * maxNegOutLaplacianDiag W * (-z.re) := by
      have hsq : ‖z + (maxNegOutLaplacianDiag W : ℂ)‖ ^ 2 ≤ maxNegOutLaplacianDiag W ^ 2 := by
        nlinarith [norm_nonneg (z + (maxNegOutLaplacianDiag W : ℂ))]
      have hexp : ‖z + (maxNegOutLaplacianDiag W : ℂ)‖ ^ 2 =
          ‖z‖ ^ 2 + 2 * maxNegOutLaplacianDiag W * z.re + maxNegOutLaplacianDiag W ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
          Complex.normSq_apply, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero]
        ring
      linarith
    have hlt1 : ‖μ‖ < 1 := by
      rw [hμ_eq, eulerStep_eigenvalue_norm_lt_one_iff hre_lt hη_pos, abs_of_neg hre_lt,
        lt_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hz0))]
      have hmul : η * ‖z‖ ^ 2 ≤ η * (2 * maxNegOutLaplacianDiag W * (-z.re)) :=
        mul_le_mul_of_nonneg_left hnorm_sq hη_pos.le
      have hneg_pos : 0 < -z.re := neg_pos.mpr hre_lt
      nlinarith
    exact ⟨hlt1.le, fun _ ↦ hlt1⟩

/-- The Perron root of `P_w = 1 + η • W̄` equals `1` when `W` is nonnegative on a nonempty finite
vertex set and `0 < η`, `η * w̄_max < 1`. -/
theorem eulerConsensusMatrix_perronRoot_eq_one [Nonempty V] {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) {η : ℝ} (hη_pos : 0 < η)
    (hη_lt : η * maxNegOutLaplacianDiag W < 1) :
    perronRoot (eulerConsensusMatrix W η) = 1 :=
  perronRoot_eq_one_of_mem_rowStochastic (eulerConsensusMatrix_mem_rowStochastic hW hη_pos hη_lt)

/-- For a strongly connected nonnegative weight matrix `W` on a nonempty finite vertex set and
`0 < η`, `η * w̄_max < 1`, the eigenvalue `1` of `P_w = 1 + η • W̄` has algebraic multiplicity `1`
in its characteristic polynomial. -/
theorem eulerConsensusMatrix_one_rootMultiplicity_eq_one [Nonempty V] {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (hconn : W.IsStronglyConnected)
    {η : ℝ} (hη_pos : 0 < η) (hη_lt : η * maxNegOutLaplacianDiag W < 1) :
    ((eulerConsensusMatrix W η).map Complex.ofReal).charpoly.rootMultiplicity 1 = 1 := by
  have hirr := eulerConsensusMatrix_isIrreducible hW hconn hη_pos hη_lt
  have hrm : (eulerConsensusMatrix W η).charpoly.rootMultiplicity 1 = 1 :=
    hirr.rootMultiplicity_charpoly_eq_one (v := (1 : V → ℝ)) (fun _ ↦ zero_lt_one)
      (by simpa using eulerConsensusMatrix_mulVec_one W η)
  set f : ℝ[X] := (eulerConsensusMatrix W η).charpoly
  have hmap : ((eulerConsensusMatrix W η).map Complex.ofReal).charpoly =
      f.map Complex.ofRealHom :=
    Matrix.charpoly_map (eulerConsensusMatrix W η) Complex.ofRealHom
  rw [hmap]
  have hf_ne : f ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  have hfmap_ne : f.map Complex.ofRealHom ≠ 0 :=
    hmap ▸ (Matrix.charpoly_monic ((eulerConsensusMatrix W η).map Complex.ofReal)).ne_zero
  have hdvd1 : (X - C (1 : ℝ)) ∣ f :=
    Polynomial.dvd_iff_isRoot.mpr ((Polynomial.rootMultiplicity_pos hf_ne).mp (by omega))
  have hdvd1C : (X - C (1 : ℂ)) ^ 1 ∣ f.map Complex.ofRealHom := by
    rw [pow_one]
    obtain ⟨r, hr⟩ := hdvd1
    refine ⟨r.map Complex.ofRealHom, ?_⟩
    rw [hr, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    simp
  have hge : 1 ≤ (f.map Complex.ofRealHom).rootMultiplicity 1 :=
    (Polynomial.le_rootMultiplicity_iff hfmap_ne).mpr hdvd1C
  have hle : (f.map Complex.ofRealHom).rootMultiplicity 1 ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have hdvd2C : (X - C (1 : ℂ)) ^ 2 ∣ f.map Complex.ofRealHom :=
      (Polynomial.le_rootMultiplicity_iff hfmap_ne).mp hgt
    obtain ⟨q, hq⟩ := hdvd2C
    have hderiv_eval : (f.map Complex.ofRealHom).derivative.eval 1 = 0 := by
      rw [hq, Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
        Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one]
      simp
    rw [Polynomial.derivative_map,
      show (1 : ℂ) = Complex.ofRealHom (1 : ℝ) from (map_one Complex.ofRealHom).symm,
      Polynomial.eval_map_apply] at hderiv_eval
    have hderiv0 : f.derivative.eval 1 = 0 := Complex.ofReal_eq_zero.mp hderiv_eval
    obtain ⟨r, hr⟩ := hdvd1
    have hr1 : r.eval 1 = 0 := by
      have hd := congrArg (fun p ↦ p.derivative.eval 1) hr
      simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul,
        add_zero] at hd
      rw [hderiv0] at hd
      exact hd.symm
    obtain ⟨s, hs⟩ := Polynomial.dvd_iff_isRoot.mpr hr1
    have hdvd2 : (X - C (1 : ℝ)) ^ 2 ∣ f := ⟨s, by rw [hr, hs]; ring⟩
    have h2le : 2 ≤ f.rootMultiplicity 1 := (Polynomial.le_rootMultiplicity_iff hf_ne).mpr hdvd2
    omega
  omega

end EulerDiscretization

/-! ### Spectrum and Zero Eigenvectors of `W̄` -/

section LaplacianSpectrum

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every complex eigenvalue `z` of `W̄` has non-positive real part `z.re ≤ 0`, and every
nonzero eigenvalue has strictly negative real part `z.re < 0`. -/
theorem negOutLaplacian_eigenvalue_re_nonpos {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) {z : ℂ}
    (hz : ((negOutLaplacian W).map Complex.ofReal).charpoly.IsRoot z) :
    z.re ≤ 0 ∧ (z ≠ 0 → z.re < 0) := by
  have ⟨hre_le, hre0⟩ := re_nonpos_and_eq_zero_of_norm_add_le (maxNegOutLaplacianDiag_nonneg W)
    (mem_gershgorinDisk_of_negOutLaplacian_isRoot_charpoly hW hz)
  exact ⟨hre_le, fun hne ↦ lt_of_le_of_ne hre_le (fun h0 ↦ hne (hre0 h0))⟩

/-- `0` is a root of the characteristic polynomial of `W̄` on any nonempty finite vertex set. -/
theorem negOutLaplacian_zero_isRoot_charpoly [Nonempty V] (W : Matrix V V ℝ) :
    ((negOutLaplacian W).map Complex.ofReal).charpoly.IsRoot 0 := by
  rw [Polynomial.IsRoot, Matrix.eval_charpoly, map_zero, zero_sub, det_neg]
  have hdet0 : ((negOutLaplacian W).map Complex.ofReal).det = 0 := by
    have hmap : (negOutLaplacian W).map Complex.ofReal =
        RingHom.mapMatrix Complex.ofRealHom (negOutLaplacian W) := rfl
    rw [hmap, ← RingHom.map_det]
    have hmul : negOutLaplacian W *ᵥ (1 : V → ℝ) = 0 := negOutLaplacian_mulVec_one W
    have h1_ne : (1 : V → ℝ) ≠ 0 := by
      intro h0
      obtain ⟨i₀⟩ := (inferInstance : Nonempty V)
      have := congrFun h0 i₀
      simp at this
    rw [Matrix.exists_mulVec_eq_zero_iff.mp ⟨1, h1_ne, hmul⟩, map_zero]
  rw [hdet0, mul_zero]

/-- For a strongly connected nonnegative weight matrix `W` on a nonempty finite vertex set, `0`
has algebraic multiplicity `1` as an eigenvalue of `W̄`. -/
theorem negOutLaplacian_zero_rootMultiplicity_eq_one [Nonempty V] {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (hconn : W.IsStronglyConnected) :
    ((negOutLaplacian W).map Complex.ofReal).charpoly.rootMultiplicity 0 = 1 := by
  set η : ℝ := (2 * (maxNegOutLaplacianDiag W + 1))⁻¹
  have hden_pos : 0 < 2 * (maxNegOutLaplacianDiag W + 1) := by
    linarith [maxNegOutLaplacianDiag_nonneg W]
  have hη_pos : 0 < η := inv_pos.mpr hden_pos
  have hη_lt : η * maxNegOutLaplacianDiag W < 1 := by
    rw [inv_mul_lt_iff₀ hden_pos]; linarith [maxNegOutLaplacianDiag_nonneg W]
  have hrm1 := eulerConsensusMatrix_one_rootMultiplicity_eq_one hW hconn hη_pos hη_lt
  set p : ℂ[X] := ((negOutLaplacian W).map Complex.ofReal).charpoly
  set q : ℂ[X] := ((eulerConsensusMatrix W η).map Complex.ofReal).charpoly
  have hηC : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη_pos.ne'
  have hq_eq : q = C ((η : ℂ) ^ Fintype.card V) * p.comp (C (η : ℂ)⁻¹ * (X - C 1)) := by
    apply Polynomial.funext
    intro z
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      show (η : ℂ)⁻¹ * (z - 1) = (z - 1) / (η : ℂ) by ring]
    exact eval_charpoly_eulerConsensusMatrix W η hη_pos.ne' z
  have hroot0 : p.IsRoot 0 := negOutLaplacian_zero_isRoot_charpoly W
  have hp_ne : p ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  have hrm_ge : 1 ≤ p.rootMultiplicity 0 :=
    (Polynomial.le_rootMultiplicity_iff hp_ne).mpr
      (by simpa using Polynomial.dvd_iff_isRoot.mpr hroot0)
  have hrm_le : p.rootMultiplicity 0 ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have hdvd2 : (X - C (0 : ℂ)) ^ 2 ∣ p :=
      (Polynomial.le_rootMultiplicity_iff hp_ne).mp hgt
    obtain ⟨r, hr⟩ := hdvd2
    have hcomp_dvd : (X - C (1 : ℂ)) ^ 2 ∣ q := by
      rw [hq_eq, hr, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp,
        Polynomial.X_comp, Polynomial.C_comp, map_zero, sub_zero]
      refine ⟨C ((η : ℂ) ^ Fintype.card V) * (C (η : ℂ)⁻¹) ^ 2 *
        r.comp (C (η : ℂ)⁻¹ * (X - C 1)), ?_⟩
      ring
    have hq_ne : q ≠ 0 := (Matrix.charpoly_monic _).ne_zero
    have h2le : 2 ≤ q.rootMultiplicity 1 :=
      (Polynomial.le_rootMultiplicity_iff hq_ne).mpr hcomp_dvd
    omega
  omega

/-- For any strongly connected nonnegative weight matrix `W` on a nonempty finite vertex set,
there exists a strictly positive left `0`-eigenvector `u` of `W̄` with `∑ i, u i > 0` and
`u ⬝ᵥ consensusUnitVec V = 1`. -/
theorem exists_pos_left_zero_eigenvector_negOutLaplacian [Nonempty V] {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (hconn : W.IsStronglyConnected) :
    ∃ u : V → ℝ, (∀ i, 0 < u i) ∧ 0 < ∑ i, u i ∧ u ᵥ* negOutLaplacian W = 0 ∧
      u ⬝ᵥ consensusUnitVec V = 1 := by
  set η : ℝ := (2 * (maxNegOutLaplacianDiag W + 1))⁻¹
  have hden_pos : 0 < 2 * (maxNegOutLaplacianDiag W + 1) := by
    linarith [maxNegOutLaplacianDiag_nonneg W]
  have hη_pos : 0 < η := inv_pos.mpr hden_pos
  have hη_lt : η * maxNegOutLaplacianDiag W < 1 := by
    rw [inv_mul_lt_iff₀ hden_pos]; linarith [maxNegOutLaplacianDiag_nonneg W]
  have hprim := eulerConsensusMatrix_isPrimitive hW hconn hη_pos hη_lt
  obtain ⟨r, l, _, _, hl_pos, _, _, hlP, _⟩ := exists_perronProjection_of_isPrimitive hprim
  rw [eulerConsensusMatrix_perronRoot_eq_one hW hη_pos hη_lt, one_smul] at hlP
  have hlsum_pos : 0 < ∑ i, l i := Finset.sum_pos (fun i _ ↦ hl_pos i) Finset.univ_nonempty
  have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hsqrt_pos : 0 < Real.sqrt (Fintype.card V) := Real.sqrt_pos.mpr hcard_pos
  set c : ℝ := Real.sqrt (Fintype.card V) / ∑ i, l i
  have hc_pos : 0 < c := div_pos hsqrt_pos hlsum_pos
  refine ⟨c • l, fun i ↦ mul_pos hc_pos (hl_pos i), ?_, ?_, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact mul_pos hc_pos hlsum_pos
  · have hlW : l ᵥ* negOutLaplacian W = 0 := by
      have h1 : l ᵥ* (1 + η • negOutLaplacian W) = l := hlP
      rw [vecMul_add, vecMul_one, vecMul_smul, add_eq_left] at h1
      exact (smul_eq_zero.mp h1).resolve_left hη_pos.ne'
    rw [smul_vecMul, hlW, smul_zero]
  · rw [smul_dotProduct, dotProduct_comm, dotProduct_consensusUnitVec_eq_div, smul_eq_mul]
    dsimp [c]
    field_simp [hlsum_pos.ne', hsqrt_pos.ne']

/-- For a weight-balanced matrix `W` on a nonempty finite vertex set, the unit right and left
`0`-eigenvectors of `W̄` are both `v₁ = u₁ = consensusUnitVec V = (√n)⁻¹ • 1`, satisfying
`u₁ ⬝ᵥ v₁ = 1`, `∑ i, u₁ i > 0`, and having real-valued rank-one outer product
`vecMulVec v₁ u₁ = completeConsensus V`. -/
theorem negOutLaplacian_right_left_zero_eigenvector [Nonempty V] {W : Matrix V V ℝ}
    (hbal : W.IsWeightBalanced) :
    let v : V → ℝ := consensusUnitVec V
    negOutLaplacian W *ᵥ v = 0 ∧
      v ᵥ* negOutLaplacian W = 0 ∧
      v ⬝ᵥ v = 1 ∧
      (∀ i, 0 < v i) ∧
      0 < ∑ i, v i ∧
      vecMulVec v v = completeConsensus V := by
  dsimp only
  have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hsqrt_pos : 0 < Real.sqrt (Fintype.card V) := Real.sqrt_pos.mpr hcard_pos
  refine ⟨?_, ?_, consensusUnitVec_dotProduct_self, ?_, ?_, ?_⟩
  · rw [consensusUnitVec_def, mulVec_smul, negOutLaplacian_mulVec_const, smul_zero]
  · rw [consensusUnitVec_def, smul_vecMul,
      show (fun _ : V ↦ (1 : ℝ)) = (1 : V → ℝ) from rfl,
      (one_vecMul_negOutLaplacian_eq_zero_iff W).mpr hbal, smul_zero]
  · intro i; rw [consensusUnitVec_apply]; exact inv_pos.mpr hsqrt_pos
  · exact Finset.sum_pos (fun i _ ↦ by rw [consensusUnitVec_apply]; exact inv_pos.mpr hsqrt_pos)
      Finset.univ_nonempty
  · ext i j
    rw [vecMulVec_apply, consensusUnitVec_apply, consensusUnitVec_apply, completeConsensus_apply,
      ← mul_inv, Real.mul_self_sqrt hcard_pos.le]

end LaplacianSpectrum

end Papers.arxiv_2311_07939
