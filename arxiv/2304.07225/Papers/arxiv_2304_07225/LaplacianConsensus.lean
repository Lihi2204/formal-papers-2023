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

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2304_07225.Defs

import Mathlib.Probability.Independence.InfinitePi

/-!
# Xiao–Boyd Laplacian Consensus Matrix, Non-Complete Path Graph, and Canonical WGN Space

This module formalizes the distributed averaging weight matrix of Section 7 (eq. (1085)),
$$W = I_N - \frac{1}{\lambda_2 + \lambda_N} \mathcal{L},$$
of João Domingos and João Xavier, *"Distributed detection of ARMA signals"* (`arXiv:2304.07225v1`),
proving that it satisfies `Assumption2` for every connected simple graph on $N \ge 2$ vertices.
It also instantiates the canonical non-complete 3-node path graph `SimpleGraph.pathGraph 3` to
witness strict off-diagonal network sparsity, together with the canonical infinite-product standard
Gaussian white-noise space (`canonicalWGNMeasure`, `canonicalWGNEps`).

## Main declarations

* `Papers.arxiv_2304_07225.laplacianStepWeight`,
  `Papers.arxiv_2304_07225.laplacianConsensusMatrix`: the Xiao–Boyd step weight
  $(\lambda_2(\mathcal{L}) + \lambda_N(\mathcal{L}))^{-1}$ and Laplacian consensus matrix
  $W = I_N - (\lambda_2 + \lambda_N)^{-1} \mathcal{L}$ (Section 7, eq. (1085)).
* `Papers.arxiv_2304_07225.secondSmallestEigenvalue_lapMatrix_pos`,
  `Papers.arxiv_2304_07225.laplacianStepWeight_pos`,
  `Papers.arxiv_2304_07225.laplacianConsensusMatrix_isNetworkSparse`,
  `Papers.arxiv_2304_07225.laplacianConsensusMatrix_hasConsensusEigenDecomp`,
  `Papers.arxiv_2304_07225.laplacianConsensusMatrix_assumption2`: algebraic connectivity,
  network sparsity, consensus eigendecomposition with spectral radius strictly below $1$ on the
  disagreement subspace, and full `Assumption2` verification for connected graphs with $N \ge 2$.
* `Papers.arxiv_2304_07225.laplacianConsensusMatrix_pathGraph_three_zero_two`,
  `Papers.arxiv_2304_07225.pathGraph_three_assumption2`: genuine off-diagonal zero entry
  $W_{0,2} = 0$ and `Assumption2` verification on `SimpleGraph.pathGraph 3`.
* `Papers.arxiv_2304_07225.canonicalWGNMeasure`,
  `Papers.arxiv_2304_07225.canonicalWGNEps`,
  `Papers.arxiv_2304_07225.isStandardGaussianWGN_canonical`: canonical infinite-product
  standard Gaussian white-noise probability space on $\mathrm{Fin}\,N \times \mathbb{N} \to
  \mathbb{R}$.

## Source correspondence

* Section 3.1, eq. (366) (WGN foundation): `canonicalWGNMeasure`, `canonicalWGNEps`,
  `isStandardGaussianWGN_canonical`.
* Section 3.2, Assumption 2, eqs. (396)–(407), and Section 7, eq. (1085):
  `laplacianStepWeight`, `laplacianConsensusMatrix`, `secondSmallestEigenvalue_lapMatrix_pos`,
  `laplacianStepWeight_pos`, `laplacianConsensusMatrix_isNetworkSparse`,
  `laplacianConsensusMatrix_hasConsensusEigenDecomp`, `laplacianConsensusMatrix_assumption2`,
  `laplacianConsensusMatrix_pathGraph_three_zero_two`, `pathGraph_three_assumption2`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_07225

open MeasureTheory Matrix ProbabilityTheory SimpleGraph
open scoped Topology NNReal

/-! ### 1. Xiao–Boyd Laplacian Distributed Averaging Matrix (Section 7, eq. (1085)) -/

/-- Optimal symmetric Laplacian step weight $(\lambda_2(\mathcal{L}) + \lambda_N(\mathcal{L}))^{-1}$
for a simple graph $G$ on at least $2$ vertices (Section 7, eq. (1085)). -/
def laplacianStepWeight {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : 2 ≤ Fintype.card V) : ℝ :=
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  (Matrix.secondSmallestEigenvalue (G.isHermitian_lapMatrix (R := ℝ)) hcard +
    Matrix.largestEigenvalue (G.isHermitian_lapMatrix (R := ℝ)))⁻¹

/-- Definitional unfolding of `laplacianStepWeight` on a nonempty vertex type. -/
theorem laplacianStepWeight_def {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : 2 ≤ Fintype.card V) :
    laplacianStepWeight G hcard =
      (Matrix.secondSmallestEigenvalue (G.isHermitian_lapMatrix (R := ℝ)) hcard +
        Matrix.largestEigenvalue (G.isHermitian_lapMatrix (R := ℝ)))⁻¹ := by
  rfl

/-- Xiao–Boyd Laplacian consensus matrix $W = I_N - (\lambda_2 + \lambda_N)^{-1} \mathcal{L}$
of Section 7, eq. (1085). -/
def laplacianConsensusMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : 2 ≤ Fintype.card V) : Matrix V V ℝ :=
  1 - laplacianStepWeight G hcard • G.lapMatrix ℝ

/-- Definitional unfolding of `laplacianConsensusMatrix`. -/
theorem laplacianConsensusMatrix_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : 2 ≤ Fintype.card V) :
    laplacianConsensusMatrix G hcard = 1 - laplacianStepWeight G hcard • G.lapMatrix ℝ := by
  rfl

@[simp]
theorem laplacianConsensusMatrix_apply {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : 2 ≤ Fintype.card V) (i j : V) :
    laplacianConsensusMatrix G hcard i j =
      (1 : Matrix V V ℝ) i j - laplacianStepWeight G hcard * G.lapMatrix ℝ i j := by
  simp [laplacianConsensusMatrix]

private lemma lapMatrix_kernel_const_of_connected {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) :
    ∀ x : V → ℝ, G.lapMatrix ℝ *ᵥ x = 0 → ∀ i j : V, x i = x j := by
  intro x hx i j
  exact G.lapMatrix_mulVec_eq_zero_iff_forall_reachable.mp hx i j (hconn.preconnected i j)

/-- Algebraic connectivity (Fiedler eigenvalue): for a connected simple graph on $N \ge 2$
vertices, the second smallest eigenvalue $\lambda_2(\mathcal{L})$ of the real Laplacian matrix is
strictly positive. -/
theorem secondSmallestEigenvalue_lapMatrix_pos {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : 2 ≤ Fintype.card V)
    (hconn : G.Connected) :
    0 < Matrix.secondSmallestEigenvalue (G.isHermitian_lapMatrix (R := ℝ)) hcard := by
  have : Nonempty V := hconn.nonempty
  exact Matrix.secondSmallestEigenvalue_pos (G.posSemidef_lapMatrix ℝ)
    (G.lapMatrix_mulVec_one_eq_zero ℝ) (lapMatrix_kernel_const_of_connected hconn) hcard

/-- Strict positivity of `laplacianStepWeight` on any connected graph with $N \ge 2$ vertices. -/
theorem laplacianStepWeight_pos {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : 2 ≤ Fintype.card V)
    (hconn : G.Connected) :
    0 < laplacianStepWeight G hcard := by
  have : Nonempty V := hconn.nonempty
  rw [laplacianStepWeight_def]
  have hlam2 : 0 < Matrix.secondSmallestEigenvalue (G.isHermitian_lapMatrix (R := ℝ)) hcard :=
    secondSmallestEigenvalue_lapMatrix_pos G hcard hconn
  have hle : Matrix.secondSmallestEigenvalue (G.isHermitian_lapMatrix (R := ℝ)) hcard ≤
      Matrix.largestEigenvalue (G.isHermitian_lapMatrix (R := ℝ)) :=
    Matrix.secondSmallestEigenvalue_le_largestEigenvalue (G.isHermitian_lapMatrix (R := ℝ)) hcard
  exact inv_pos.mpr (by linarith)

/-- Symmetry of `laplacianConsensusMatrix`. -/
theorem laplacianConsensusMatrix_isSymm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : 2 ≤ Fintype.card V) :
    (laplacianConsensusMatrix G hcard).IsSymm := by
  rw [laplacianConsensusMatrix_def, Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_one,
    Matrix.transpose_smul, (G.isSymm_lapMatrix (R := ℝ)).eq]

/-- Off-diagonal network sparsity of `laplacianConsensusMatrix`: if $i \ne j$ and $i, j$ are not
adjacent in $G$, then $(W)_{i,j} = 0$. -/
theorem laplacianConsensusMatrix_isNetworkSparse {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : 2 ≤ Fintype.card V) :
    IsNetworkSparse G (laplacianConsensusMatrix G hcard) := by
  rw [isNetworkSparse_def]
  intro i j hij hadj
  simp [laplacianConsensusMatrix_apply, hij, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, hadj]

private lemma isDisagreementBasis_mul_unitary {V κ : Type*} [Fintype V] [DecidableEq V]
    [Fintype κ] [DecidableEq κ] {R : Matrix V κ ℝ} (hR : Matrix.IsDisagreementBasis R)
    (U : Matrix.unitaryGroup κ ℝ) :
    Matrix.IsDisagreementBasis (R * (U : Matrix κ κ ℝ)) := by
  have hUt : (U : Matrix κ κ ℝ)ᵀ = star (U : Matrix κ κ ℝ) := by
    simp [Matrix.star_eq_conjTranspose]
  have hUtU : (U : Matrix κ κ ℝ)ᵀ * (U : Matrix κ κ ℝ) = 1 := by
    rw [hUt]
    exact Unitary.coe_star_mul_self U
  have hUUt : (U : Matrix κ κ ℝ) * (U : Matrix κ κ ℝ)ᵀ = 1 := by
    rw [hUt]
    exact Unitary.coe_mul_star_self U
  refine ⟨fun j ↦ ?_, ?_, ?_⟩
  · simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [← Finset.sum_mul, hR.col_sum_eq_zero k, zero_mul]
  · calc
      (R * (U : Matrix κ κ ℝ))ᵀ * (R * (U : Matrix κ κ ℝ))
          = (U : Matrix κ κ ℝ)ᵀ * (Rᵀ * R) * (U : Matrix κ κ ℝ) := by
              rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hR.transpose_mul_self, Matrix.mul_one, hUtU]
  · calc
      (R * (U : Matrix κ κ ℝ)) * (R * (U : Matrix κ κ ℝ))ᵀ
          = R * ((U : Matrix κ κ ℝ) * (U : Matrix κ κ ℝ)ᵀ) * Rᵀ := by
              rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = Matrix.consensusProjMatrix V := by rw [hUUt, Matrix.mul_one, hR.mul_transpose]

private lemma proj_mul_symm_mul_proj_eq_sub_vecMulVec {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {W : Matrix V V ℝ} (hW_symm : W.IsSymm)
    (hWu : W *ᵥ Matrix.consensusUnitVec V = Matrix.consensusUnitVec V) :
    Matrix.consensusProjMatrix V * W * Matrix.consensusProjMatrix V =
      W - Matrix.vecMulVec (Matrix.consensusUnitVec V) (Matrix.consensusUnitVec V) := by
  have hW_u_right :
      W * Matrix.vecMulVec (Matrix.consensusUnitVec V) (Matrix.consensusUnitVec V) =
        Matrix.vecMulVec (Matrix.consensusUnitVec V) (Matrix.consensusUnitVec V) := by
    ext i j
    have hi := congrFun hWu i
    simp only [Matrix.mulVec, dotProduct] at hi
    calc
      (W * Matrix.vecMulVec (Matrix.consensusUnitVec V) (Matrix.consensusUnitVec V)) i j
          = ∑ k, W i k * (Matrix.consensusUnitVec V k * Matrix.consensusUnitVec V j) := by
            simp [Matrix.mul_apply, Matrix.vecMulVec_apply]
      _ = (∑ k, W i k * Matrix.consensusUnitVec V k) * Matrix.consensusUnitVec V j := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = Matrix.vecMulVec (Matrix.consensusUnitVec V) (Matrix.consensusUnitVec V) i j := by
            rw [hi, Matrix.vecMulVec_apply]
  have hW_u_left :
      Matrix.vecMulVec (Matrix.consensusUnitVec V) (Matrix.consensusUnitVec V) * W =
        Matrix.vecMulVec (Matrix.consensusUnitVec V) (Matrix.consensusUnitVec V) := by
    have ht := congrArg Matrix.transpose hW_u_right
    rwa [Matrix.transpose_mul, Matrix.transpose_vecMulVec, hW_symm.eq] at ht
  have huu :
      Matrix.vecMulVec (Matrix.consensusUnitVec V) (Matrix.consensusUnitVec V) *
        Matrix.vecMulVec (Matrix.consensusUnitVec V) (Matrix.consensusUnitVec V) =
          Matrix.vecMulVec (Matrix.consensusUnitVec V) (Matrix.consensusUnitVec V) := by
    rw [Matrix.vecMulVec_mul_vecMulVec, Matrix.consensusUnitVec_dotProduct_self, one_smul]
  rw [Matrix.consensusProjMatrix_eq_one_sub_vecMulVec]
  calc
    (1 - Matrix.vecMulVec (Matrix.consensusUnitVec V) (Matrix.consensusUnitVec V)) * W *
        (1 - Matrix.vecMulVec (Matrix.consensusUnitVec V) (Matrix.consensusUnitVec V))
        = (W - Matrix.vecMulVec (Matrix.consensusUnitVec V) (Matrix.consensusUnitVec V) * W) *
            (1 - Matrix.vecMulVec (Matrix.consensusUnitVec V) (Matrix.consensusUnitVec V)) := by
            rw [sub_mul, one_mul]
    _ = (W - Matrix.vecMulVec (Matrix.consensusUnitVec V) (Matrix.consensusUnitVec V)) *
          (1 - Matrix.vecMulVec (Matrix.consensusUnitVec V) (Matrix.consensusUnitVec V)) := by
          rw [hW_u_left]
    _ = W - Matrix.vecMulVec (Matrix.consensusUnitVec V) (Matrix.consensusUnitVec V) := by
          rw [mul_sub, mul_one, sub_mul, hW_u_right, huu, sub_self, sub_zero]

private lemma eigenvectorBasis_dotProduct_self {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℝ} (hM : M.IsHermitian) (j : α) :
    (hM.eigenvectorBasis j : α → ℝ) ⬝ᵥ ⇑(hM.eigenvectorBasis j) = 1 := by
  have h : ‖hM.eigenvectorBasis j‖ ^ 2 = 1 := by
    rw [hM.eigenvectorBasis.orthonormal.1 j, one_pow]
  rw [PiLp.norm_sq_eq_of_L2] at h
  simpa [dotProduct, sq] using h

/-- Spectral consensus decomposition (396)–(407) of the Xiao–Boyd Laplacian matrix
`laplacianConsensusMatrix` for any connected simple graph on $N \ge 2$ vertices. -/
theorem laplacianConsensusMatrix_hasConsensusEigenDecomp {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : 2 ≤ Fintype.card V)
    (hconn : G.Connected) :
    HasConsensusEigenDecomp (laplacianConsensusMatrix G hcard) := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨R, hR⟩ := Matrix.exists_isDisagreementBasis (ι := V)
  let W := laplacianConsensusMatrix G hcard
  let L := G.lapMatrix ℝ
  let c := laplacianStepWeight G hcard
  have hW_symm : W.IsSymm := laplacianConsensusMatrix_isSymm G hcard
  have hW_herm : W.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hW_symm
  let M : Matrix (Fin (Fintype.card V - 1)) (Fin (Fintype.card V - 1)) ℝ := Rᵀ * W * R
  have hM : M.IsHermitian := Matrix.isHermitian_reducedMatrix hW_herm R
  let U : Matrix (Fin (Fintype.card V - 1)) (Fin (Fintype.card V - 1)) ℝ :=
    ↑hM.eigenvectorUnitary
  let d : Fin (Fintype.card V - 1) → ℝ := hM.eigenvalues
  let S : Matrix V (Fin (Fintype.card V - 1)) ℝ := R * U
  have hS : Matrix.IsDisagreementBasis S :=
    isDisagreementBasis_mul_unitary hR hM.eigenvectorUnitary
  have hspecM : M = U * Matrix.diagonal d * Uᵀ := by
    have hst : star U = Uᵀ := by simp [Matrix.star_eq_conjTranspose]
    simpa [U, d, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, hst] using hM.spectral_theorem
  have hLu : L *ᵥ Matrix.consensusUnitVec V = 0 := by
    rw [Matrix.consensusUnitVec_def, Matrix.mulVec_smul]
    exact smul_eq_zero_of_right _ (G.lapMatrix_mulVec_one_eq_zero ℝ)
  have hWu : W *ᵥ Matrix.consensusUnitVec V = Matrix.consensusUnitVec V := by
    rw [show W = 1 - c • L from rfl, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      hLu, smul_zero, sub_zero]
  have hW_eq : W = Matrix.vecMulVec (Matrix.consensusUnitVec V) (Matrix.consensusUnitVec V) +
      S * Matrix.diagonal d * Sᵀ := by
    have hSDS : S * Matrix.diagonal d * Sᵀ =
        Matrix.consensusProjMatrix V * W * Matrix.consensusProjMatrix V := by
      calc
        S * Matrix.diagonal d * Sᵀ = R * (U * Matrix.diagonal d * Uᵀ) * Rᵀ := by
          simp only [S, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = (R * Rᵀ) * W * (R * Rᵀ) := by
          rw [← hspecM]; simp only [M, Matrix.mul_assoc]
        _ = Matrix.consensusProjMatrix V * W * Matrix.consensusProjMatrix V := by
          rw [hR.mul_transpose]
    rw [hSDS, proj_mul_symm_mul_proj_eq_sub_vecMulVec hW_symm hWu, add_sub_cancel]
  rw [hasConsensusEigenDecomp_def]
  refine ⟨S, d, hS, fun j ↦ ?_, hW_eq⟩
  let v : Fin (Fintype.card V - 1) → ℝ := ⇑(hM.eigenvectorBasis j)
  have hvv : v ⬝ᵥ v = 1 := eigenvectorBasis_dotProduct_self hM j
  have hMv : M *ᵥ v = d j • v := hM.mulVec_eigenvectorBasis j
  have hd_rayleigh : d j = v ⬝ᵥ (M *ᵥ v) := by
    rw [hMv, dotProduct_smul, smul_eq_mul, hvv, mul_one]
  have hM_expand : M = 1 - c • (Rᵀ * L * R) := by
    calc
      M = Rᵀ * (1 - c • L) * R := rfl
      _ = Rᵀ * R - c • (Rᵀ * L * R) := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul]
      _ = 1 - c • (Rᵀ * L * R) := by rw [hR.transpose_mul_self]
  let q : ℝ := v ⬝ᵥ ((Rᵀ * L * R) *ᵥ v)
  have hd_eq : d j = 1 - c * q := by
    rw [hd_rayleigh, hM_expand, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, hvv]
  let lam2 := Matrix.secondSmallestEigenvalue (G.isHermitian_lapMatrix (R := ℝ)) hcard
  let lamN := Matrix.largestEigenvalue (G.isHermitian_lapMatrix (R := ℝ))
  have hlam2_pos : 0 < lam2 := secondSmallestEigenvalue_lapMatrix_pos G hcard hconn
  have hlam_le : lam2 ≤ lamN :=
    Matrix.secondSmallestEigenvalue_le_largestEigenvalue (G.isHermitian_lapMatrix (R := ℝ)) hcard
  have hsand := Matrix.reducedMatrix_rayleigh_sandwich (G.posSemidef_lapMatrix ℝ)
    (G.lapMatrix_mulVec_one_eq_zero ℝ) (lapMatrix_kernel_const_of_connected hconn) hcard hR v
  have hq_low : lam2 ≤ q := by simpa [lam2, q, L, hvv, mul_one] using hsand.1
  have hq_high : q ≤ lamN := by simpa [lamN, q, L, hvv, mul_one] using hsand.2
  have hsum_pos : 0 < lam2 + lamN := by linarith
  have hc_pos : 0 < c := inv_pos.mpr hsum_pos
  have hc_eq : c * (lam2 + lamN) = 1 := inv_mul_cancel₀ hsum_pos.ne'
  rw [abs_lt, hd_eq]
  constructor
  · have hcq : c * q ≤ c * lamN := mul_le_mul_of_nonneg_left hq_high hc_pos.le
    have hc2 : 0 < c * lam2 := mul_pos hc_pos hlam2_pos
    nlinarith
  · have hcq : c * lam2 ≤ c * q := mul_le_mul_of_nonneg_left hq_low hc_pos.le
    have hc2 : 0 < c * lam2 := mul_pos hc_pos hlam2_pos
    linarith

/-- **Main network synthesis result**: for any connected simple graph $G$ on $N \ge 2$ vertices,
the Xiao–Boyd Laplacian averaging matrix $W = I_N - (\lambda_2 + \lambda_N)^{-1} \mathcal{L}$
satisfies `Assumption2 G W`. -/
theorem laplacianConsensusMatrix_assumption2 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : 2 ≤ Fintype.card V)
    (hconn : G.Connected) :
    Assumption2 G (laplacianConsensusMatrix G hcard) := by
  rw [assumption2_def]
  exact ⟨hconn.nonempty, hconn, laplacianConsensusMatrix_isNetworkSparse G hcard,
    laplacianConsensusMatrix_hasConsensusEigenDecomp G hcard hconn⟩

/-! ### 2. Concrete Non-Complete Connected Path Graph (`N = 3`) -/

/-- Genuine off-diagonal sparsity: the $(0, 2)$ entry of the Xiao–Boyd consensus matrix on the
3-vertex path graph `SimpleGraph.pathGraph 3` is identically $0$. -/
theorem laplacianConsensusMatrix_pathGraph_three_zero_two :
    laplacianConsensusMatrix (SimpleGraph.pathGraph 3) (by decide) 0 2 = 0 := by
  have hsp := laplacianConsensusMatrix_isNetworkSparse (SimpleGraph.pathGraph 3) (by decide)
  rw [isNetworkSparse_def] at hsp
  exact hsp 0 2 (by decide) (by rw [SimpleGraph.pathGraph_adj]; decide)

/-- `SimpleGraph.pathGraph 3` together with its Xiao–Boyd Laplacian consensus matrix satisfies
`Assumption2`. -/
theorem pathGraph_three_assumption2 :
    Assumption2 (SimpleGraph.pathGraph 3)
      (laplacianConsensusMatrix (SimpleGraph.pathGraph 3) (by decide)) :=
  laplacianConsensusMatrix_assumption2 (SimpleGraph.pathGraph 3) (by decide)
    (SimpleGraph.connected_pathGraph_add_one 2)

/-! ### 3. Canonical Infinite-Product Standard Gaussian White-Noise Space -/

/-- Canonical probability measure $\bigotimes_{(i, k) \in \mathrm{Fin}\,N \times \mathbb{N}}
\mathcal{N}(0, 1)$ on trajectory space $\mathrm{Fin}\,N \times \mathbb{N} \to \mathbb{R}$. -/
def canonicalWGNMeasure (N : ℕ) : Measure (Fin N × ℕ → ℝ) :=
  Measure.infinitePi (fun _ ↦ gaussianReal 0 1)

theorem canonicalWGNMeasure_def (N : ℕ) :
    canonicalWGNMeasure N = Measure.infinitePi (fun _ ↦ gaussianReal 0 1) := by
  rfl

/-- Canonical coordinate projections $\epsilon_i(k)(\omega) = \omega(i, k)$ on
`Fin N × ℕ → ℝ`. -/
def canonicalWGNEps (N : ℕ) : Fin N → ℕ → (Fin N × ℕ → ℝ) → ℝ :=
  fun i k ω ↦ ω (i, k)

theorem canonicalWGNEps_def (N : ℕ) :
    canonicalWGNEps N = fun i k ω ↦ ω (i, k) := by
  rfl

@[simp]
theorem canonicalWGNEps_apply (N : ℕ) (i : Fin N) (k : ℕ) (ω : Fin N × ℕ → ℝ) :
    canonicalWGNEps N i k ω = ω (i, k) := by
  rfl

/-- Probability-measure instance on `canonicalWGNMeasure N`. -/
instance instIsProbabilityMeasureCanonicalWGNMeasure (N : ℕ) :
    IsProbabilityMeasure (canonicalWGNMeasure N) := by
  rw [canonicalWGNMeasure_def]
  infer_instance

/-- The coordinate process `canonicalWGNEps N` under `canonicalWGNMeasure N` satisfies
`IsStandardGaussianWGN`. -/
theorem isStandardGaussianWGN_canonical (N : ℕ) :
    IsStandardGaussianWGN (canonicalWGNMeasure N) (canonicalWGNEps N) := by
  rw [isStandardGaussianWGN_def, canonicalWGNMeasure_def]
  refine ⟨?_, fun i k ↦ ⟨(measurable_pi_apply (i, k)).aemeasurable,
      Measure.infinitePi_map_eval _ (i, k)⟩⟩
  simpa [canonicalWGNEps] using
    (iIndepFun_infinitePi (P := fun _ : Fin N × ℕ ↦ gaussianReal 0 1)
      (X := fun _ x ↦ x) (fun _ ↦ measurable_id))

end Papers.arxiv_2304_07225
