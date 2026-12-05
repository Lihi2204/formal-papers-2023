module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shravan Mohan,
"A note on the Bures-Wasserstein metric", arXiv:2303.03883 (v1),
https://arxiv.org/abs/2303.03883v1. Original paper copyright (c) 2023 Shravan Mohan,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2303_03883/README.md.
-/

public import PaperLib.Analysis.Matrix.OrthogonalProcrustes

import PaperLib.MeasureTheory.OptimalTransport.GaussianBures
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Semidefinite Relaxation of Orthogonal Trace Maximization and the Bures–Wasserstein Metric

Formalization of Section II (`bare_jrnl.tex`, lines 58–101) of
Shravan Mohan, *"A note on the Bures-Wasserstein metric"* (`arXiv:2303.03883v1`), establishing
tightness of the linear semidefinite relaxation of orthogonal trace maximization via singular value
decomposition and diagonal sign flips, equivalence of the positive-definite/semidefinite scaled
block linear matrix inequality, and the resulting convex semidefinite program for the squared
Bures–Wasserstein distance.

## Main declarations

- **Unit-contraction block LMI**:
  `Papers.arxiv_2303_03883.contractionBlockSet`,
  `Papers.arxiv_2303_03883.contractionBlockSet_def`,
  `Papers.arxiv_2303_03883.mem_contractionBlockSet_iff`,
  `Papers.arxiv_2303_03883.mem_contractionBlockSet_transpose_iff`,
  `Papers.arxiv_2303_03883.mem_contractionBlockSet_iff_posSemidef_one_sub`,
  `Papers.arxiv_2303_03883.mem_contractionBlockSet_iff_l2_opNorm_le_one`,
  `Papers.arxiv_2303_03883.mem_contractionBlockSet_of_transpose_mul_self`,
  `Papers.arxiv_2303_03883.convex_contractionBlockSet`.
- **SVD and diagonal sign-flip proof steps**:
  `Papers.arxiv_2303_03883.diagSignMatrix`,
  `Papers.arxiv_2303_03883.diagSignMatrix_def`,
  `Papers.arxiv_2303_03883.diagSignMatrix_transpose`,
  `Papers.arxiv_2303_03883.diagSignMatrix_mul_self`,
  `Papers.arxiv_2303_03883.orthogonal_diagSignMatrix`,
  `Papers.arxiv_2303_03883.trace_mul_diagSignMatrix_eq_sum_abs`,
  `Papers.arxiv_2303_03883.trace_le_trace_mul_diagSignMatrix`,
  `Papers.arxiv_2303_03883.trace_lt_trace_mul_diagSignMatrix_of_neg_diag`,
  `Papers.arxiv_2303_03883.mul_diagSignMatrix_mem_contractionBlockSet`,
  `Papers.arxiv_2303_03883.diagSignMatrix_mul_mem_contractionBlockSet`,
  `Papers.arxiv_2303_03883.diag_mul_nonneg_of_isMaxOn_contractionBlockSet`,
  `Papers.arxiv_2303_03883.svd_sign_flip_dominates_contraction`.
- **Main Lemma (tightness of the unit-contraction SDP)**:
  `Papers.arxiv_2303_03883.isGreatest_trace_mul_contractionBlockSet`,
  `Papers.arxiv_2303_03883.isMaxOn_contractionBlockSet_iff_mem_traceMaximizerSet`,
  `Papers.arxiv_2303_03883.exists_orthogonal_isMaxOn_contractionBlockSet`,
  `Papers.arxiv_2303_03883.orthogonal_of_isMaxOn_contractionBlockSet_of_det_ne_zero`.
- **Scaled block LMI equivalence and tightness**:
  `Papers.arxiv_2303_03883.scaledContractionBlockSet`,
  `Papers.arxiv_2303_03883.scaledContractionBlockSet_def`,
  `Papers.arxiv_2303_03883.mem_scaledContractionBlockSet_iff`,
  `Papers.arxiv_2303_03883.scaledContractionBlockSet_one`,
  `Papers.arxiv_2303_03883.posSemidef_of_mem_scaledContractionBlockSet`,
  `Papers.arxiv_2303_03883.convex_fromBlocks_posSemidef_pair`,
  `Papers.arxiv_2303_03883.convex_scaledContractionBlockSet`,
  `Papers.arxiv_2303_03883.mem_scaledContractionBlockSet_iff_posSemidef_sub`,
  `Papers.arxiv_2303_03883.posSemidef_fromBlocks_iff_sqrt_inv`,
  `Papers.arxiv_2303_03883.mem_scaledContractionBlockSet_iff_exists_contraction_mul_sqrt`,
  `Papers.arxiv_2303_03883.nuclearNorm_sqrt_mul_eq_trace_sqrt`,
  `Papers.arxiv_2303_03883.nuclearNorm_mul_sqrt_eq_trace_sqrt`,
  `Papers.arxiv_2303_03883.exists_orthogonal_mul_sqrt_isMaxOn_scaledContractionBlockSet`,
  `Papers.arxiv_2303_03883.isGreatest_trace_mul_scaledContractionBlockSet`,
  `Papers.arxiv_2303_03883.isGreatest_trace_mul_scaledContractionBlockSet_of_isSymm`,
  `Papers.arxiv_2303_03883.transpose_mul_self_eq_of_isMaxOn_scaledContractionBlockSet`.
- **Semidefinite program for the Bures–Wasserstein metric**:
  `Papers.arxiv_2303_03883.isLeast_bures_sdp`,
  `Papers.arxiv_2303_03883.isLeast_bures_sdp_gaussianWassersteinSq`,
  `Papers.arxiv_2303_03883.bures_sdp_lower_bound`,
  `Papers.arxiv_2303_03883.existsUnique_bures_sdp_minimizer_of_posDef`,
  `Papers.arxiv_2303_03883.bures_sdp_fin_two_witness`.

## Source correspondence

- `bare_jrnl.tex`, lines 58–66, eqs. (60)–(65) (`arXiv:2303.03883v1`
  Main Lemma):
  `Papers.arxiv_2303_03883.contractionBlockSet`,
  `Papers.arxiv_2303_03883.exists_orthogonal_isMaxOn_contractionBlockSet`,
  `Papers.arxiv_2303_03883.isGreatest_trace_mul_contractionBlockSet`,
  `Papers.arxiv_2303_03883.orthogonal_of_isMaxOn_contractionBlockSet_of_det_ne_zero`.
- `bare_jrnl.tex`, lines 67–80, eqs. (69)–(79) (diagonal sign-flip
  and SVD proof of tightness):
  `Papers.arxiv_2303_03883.diagSignMatrix`,
  `Papers.arxiv_2303_03883.trace_mul_diagSignMatrix_eq_sum_abs`,
  `Papers.arxiv_2303_03883.trace_le_trace_mul_diagSignMatrix`,
  `Papers.arxiv_2303_03883.trace_lt_trace_mul_diagSignMatrix_of_neg_diag`,
  `Papers.arxiv_2303_03883.mul_diagSignMatrix_mem_contractionBlockSet`,
  `Papers.arxiv_2303_03883.diagSignMatrix_mul_mem_contractionBlockSet`,
  `Papers.arxiv_2303_03883.diag_mul_nonneg_of_isMaxOn_contractionBlockSet`,
  `Papers.arxiv_2303_03883.svd_sign_flip_dominates_contraction`.
- `bare_jrnl.tex`, lines 80–93, eqs. (82)–(92) (scaled block LMI
  congruence equivalence and tightness):
  `Papers.arxiv_2303_03883.scaledContractionBlockSet`,
  `Papers.arxiv_2303_03883.mem_scaledContractionBlockSet_iff_posSemidef_sub`,
  `Papers.arxiv_2303_03883.posSemidef_fromBlocks_iff_sqrt_inv`,
  `Papers.arxiv_2303_03883.mem_scaledContractionBlockSet_iff_exists_contraction_mul_sqrt`,
  `Papers.arxiv_2303_03883.exists_orthogonal_mul_sqrt_isMaxOn_scaledContractionBlockSet`,
  `Papers.arxiv_2303_03883.isGreatest_trace_mul_scaledContractionBlockSet`,
  `Papers.arxiv_2303_03883.transpose_mul_self_eq_of_isMaxOn_scaledContractionBlockSet`.
- `bare_jrnl.tex`, lines 94–101, eqs. (96)–(100) (semidefinite
  program for the squared Bures–Wasserstein distance):
  `Papers.arxiv_2303_03883.isLeast_bures_sdp`,
  `Papers.arxiv_2303_03883.isLeast_bures_sdp_gaussianWassersteinSq`,
  `Papers.arxiv_2303_03883.bures_sdp_lower_bound`,
  `Papers.arxiv_2303_03883.existsUnique_bures_sdp_minimizer_of_posDef`,
  `Papers.arxiv_2303_03883.bures_sdp_fin_two_witness`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2303_03883

open Matrix
open scoped MatrixOrder

/-! ### Private Helpers -/

section Helpers

attribute [local instance] Classical.decEq

private lemma sqrt_transpose_self {n : Type*} [Fintype n] (S : Matrix n n ℝ) :
    (CFC.sqrt S)ᵀ = CFC.sqrt S := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian.eq

private lemma sqrt_conjTranspose_self {n : Type*} [Fintype n]
    (S : Matrix n n ℝ) : (CFC.sqrt S)ᴴ = CFC.sqrt S := by
  rw [conjTranspose_eq_transpose_of_trivial]
  exact sqrt_transpose_self S

private lemma det_sqrt_ne_zero_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : S.PosDef) : (CFC.sqrt S).det ≠ 0 := by
  intro h0
  have hsq : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hpos : 0 < S.det := hS.det_pos
  rw [← hsq, det_mul, h0, mul_zero] at hpos
  exact lt_irrefl 0 hpos

end Helpers

/-! ### 1. Block LMI Sets and Convexity -/

section BlockSets

/-- The unit-contraction block LMI feasible set consisting of matrices `U : Matrix n n ℝ` whose
`2 × 2` block matrix `fromBlocks 1 Uᵀ U 1` is positive semidefinite. -/
def contractionBlockSet (n : Type*) [DecidableEq n] : Set (Matrix n n ℝ) :=
  {U | (fromBlocks (1 : Matrix n n ℝ) Uᵀ U (1 : Matrix n n ℝ)).PosSemidef}

/-- Definitional expansion of `contractionBlockSet`. -/
theorem contractionBlockSet_def (n : Type*) [DecidableEq n] :
    contractionBlockSet n =
      {U | (fromBlocks (1 : Matrix n n ℝ) Uᵀ U (1 : Matrix n n ℝ)).PosSemidef} := rfl

variable {n : Type*} [DecidableEq n]

/-- Membership characterization of `contractionBlockSet`. -/
@[simp, grind =]
theorem mem_contractionBlockSet_iff {U : Matrix n n ℝ} :
    U ∈ contractionBlockSet n ↔
      (fromBlocks (1 : Matrix n n ℝ) Uᵀ U (1 : Matrix n n ℝ)).PosSemidef := Iff.rfl

/-- The `G`-scaled block LMI feasible set consisting of matrices `U : Matrix n n ℝ` whose `2 × 2`
block matrix `fromBlocks G Uᵀ U 1` is positive semidefinite. -/
def scaledContractionBlockSet (G : Matrix n n ℝ) : Set (Matrix n n ℝ) :=
  {U | (fromBlocks G Uᵀ U (1 : Matrix n n ℝ)).PosSemidef}

/-- Definitional expansion of `scaledContractionBlockSet`. -/
theorem scaledContractionBlockSet_def (G : Matrix n n ℝ) :
    scaledContractionBlockSet G =
      {U | (fromBlocks G Uᵀ U (1 : Matrix n n ℝ)).PosSemidef} := rfl

/-- Membership characterization of `scaledContractionBlockSet`. -/
@[simp, grind =]
theorem mem_scaledContractionBlockSet_iff {G U : Matrix n n ℝ} :
    U ∈ scaledContractionBlockSet G ↔
      (fromBlocks G Uᵀ U (1 : Matrix n n ℝ)).PosSemidef := Iff.rfl

/-- Specializing `scaledContractionBlockSet` at `G = 1` recovers
`contractionBlockSet n`. -/
@[simp]
theorem scaledContractionBlockSet_one :
    scaledContractionBlockSet (1 : Matrix n n ℝ) = contractionBlockSet n := rfl

/-- If `U ∈ scaledContractionBlockSet G`, then the top-left block `G` is positive semidefinite. -/
theorem posSemidef_of_mem_scaledContractionBlockSet {G U : Matrix n n ℝ}
    (hU : U ∈ scaledContractionBlockSet G) : G.PosSemidef := by
  convert hU.submatrix Sum.inl using 1
  ext i j
  simp

/-- Joint convexity of the block LMI feasible set
`{(G, U) | (fromBlocks G Uᵀ U 1).PosSemidef}` in `(G, U)`. -/
theorem convex_fromBlocks_posSemidef_pair :
    Convex ℝ {p : Matrix n n ℝ × Matrix n n ℝ |
      (fromBlocks p.1 p.2ᵀ p.2 (1 : Matrix n n ℝ)).PosSemidef} := by
  intro p hp q hq a b ha hb hab
  have hcomb :
      fromBlocks (a • p.1 + b • q.1) (a • p.2 + b • q.2)ᵀ (a • p.2 + b • q.2)
          (1 : Matrix n n ℝ) =
        a • fromBlocks p.1 p.2ᵀ p.2 (1 : Matrix n n ℝ) +
          b • fromBlocks q.1 q.2ᵀ q.2 (1 : Matrix n n ℝ) := by
    rw [fromBlocks_smul, fromBlocks_smul, fromBlocks_add, transpose_add, transpose_smul,
      transpose_smul, ← add_smul, hab, one_smul]
  change (fromBlocks (a • p.1 + b • q.1) (a • p.2 + b • q.2)ᵀ (a • p.2 + b • q.2)
    (1 : Matrix n n ℝ)).PosSemidef
  rw [hcomb]
  exact (hp.smul ha).add (hq.smul hb)

/-- For every matrix `G`, the scaled block LMI set `scaledContractionBlockSet G` is
convex. -/
theorem convex_scaledContractionBlockSet (G : Matrix n n ℝ) :
    Convex ℝ (scaledContractionBlockSet G) := by
  intro U₁ hU₁ U₂ hU₂ a b ha hb hab
  have hpair := convex_fromBlocks_posSemidef_pair (x := (G, U₁)) hU₁ (y := (G, U₂)) hU₂ ha hb hab
  change (fromBlocks (a • G + b • G) (a • U₁ + b • U₂)ᵀ (a • U₁ + b • U₂)
    (1 : Matrix n n ℝ)).PosSemidef at hpair
  rwa [← add_smul, hab, one_smul] at hpair

/-- The unit-contraction block LMI set `contractionBlockSet n` is convex. -/
theorem convex_contractionBlockSet : Convex ℝ (contractionBlockSet n) :=
  convex_scaledContractionBlockSet (1 : Matrix n n ℝ)

/-- `contractionBlockSet n` is closed under matrix transposition. -/
theorem mem_contractionBlockSet_transpose_iff {U : Matrix n n ℝ} :
    Uᵀ ∈ contractionBlockSet n ↔ U ∈ contractionBlockSet n := by
  rw [mem_contractionBlockSet_iff, mem_contractionBlockSet_iff]
  have hswap : (fromBlocks (1 : Matrix n n ℝ) Uᵀ U (1 : Matrix n n ℝ)).submatrix
      (Equiv.sumComm n n) (Equiv.sumComm n n) =
      fromBlocks (1 : Matrix n n ℝ) (Uᵀ)ᵀ Uᵀ (1 : Matrix n n ℝ) := by
    rw [Equiv.sumComm_apply, fromBlocks_submatrix_sum_swap_sum_swap, transpose_transpose]
  rw [← hswap, posSemidef_submatrix_equiv]

/-- Diagonal sign matrix associated with `M : Matrix n n ℝ`, with `(i, i)` entry equal to `1` if
`0 ≤ M i i` and `-1` if `M i i < 0`. -/
def diagSignMatrix (M : Matrix n n ℝ) : Matrix n n ℝ :=
  diagonal fun i ↦ if 0 ≤ M i i then 1 else -1

/-- Definitional expansion of `diagSignMatrix`. -/
theorem diagSignMatrix_def (M : Matrix n n ℝ) :
    diagSignMatrix M = diagonal fun i ↦ if 0 ≤ M i i then 1 else -1 := rfl

/-- Every diagonal sign matrix is symmetric. -/
@[simp]
theorem diagSignMatrix_transpose (M : Matrix n n ℝ) :
    (diagSignMatrix M)ᵀ = diagSignMatrix M := by
  rw [diagSignMatrix_def, diagonal_transpose]

end BlockSets

/-! ### 2. Schur-Complement Characterizations, Diagonal Sign Flips, and Main Lemma -/

section UnitContractionAndMainLemma

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Schur-complement characterization of `scaledContractionBlockSet`: `U` belongs to
`scaledContractionBlockSet G` if and only if `G - Uᵀ * U` is positive semidefinite. -/
theorem mem_scaledContractionBlockSet_iff_posSemidef_sub {G U : Matrix n n ℝ} :
    U ∈ scaledContractionBlockSet G ↔ (G - Uᵀ * U).PosSemidef := by
  have : Invertible (1 : Matrix n n ℝ) := invertibleOne
  rw [mem_scaledContractionBlockSet_iff]
  simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose, inv_one,
    Matrix.mul_one] using PosDef.fromBlocks₂₂ G Uᵀ (PosDef.one : (1 : Matrix n n ℝ).PosDef)

/-- Schur-complement characterization of `contractionBlockSet`: `U` belongs to
`contractionBlockSet n` if and only if `1 - Uᵀ * U` is positive semidefinite. -/
theorem mem_contractionBlockSet_iff_posSemidef_one_sub {U : Matrix n n ℝ} :
    U ∈ contractionBlockSet n ↔ (1 - Uᵀ * U).PosSemidef :=
  mem_scaledContractionBlockSet_iff_posSemidef_sub

open scoped Matrix.Norms.L2Operator in
/-- Operator-norm characterization of `contractionBlockSet`: `U ∈ contractionBlockSet n`
if and only if `‖U‖ ≤ 1` with respect to the Euclidean `ℓ²` operator norm. -/
theorem mem_contractionBlockSet_iff_l2_opNorm_le_one {U : Matrix n n ℝ} :
    U ∈ contractionBlockSet n ↔ ‖U‖ ≤ 1 := by
  rw [mem_contractionBlockSet_iff_posSemidef_one_sub, ← conjTranspose_eq_transpose_of_trivial]
  exact posSemidef_one_sub_conjTranspose_mul_self_iff_l2_opNorm_le_one U

/-- Every real orthogonal matrix `U` (`Uᵀ * U = 1`) belongs to `contractionBlockSet n`. -/
theorem mem_contractionBlockSet_of_transpose_mul_self {U : Matrix n n ℝ} (hU : Uᵀ * U = 1) :
    U ∈ contractionBlockSet n := by
  rw [mem_contractionBlockSet_iff_posSemidef_one_sub, hU, sub_self]
  exact PosSemidef.zero

/-- Every diagonal sign matrix squares to the identity (`diagSignMatrix M * diagSignMatrix M = 1`).
-/
@[simp]
theorem diagSignMatrix_mul_self (M : Matrix n n ℝ) :
    diagSignMatrix M * diagSignMatrix M = 1 := by
  rw [diagSignMatrix_def, diagonal_mul_diagonal]
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · by_cases h : 0 ≤ M i i <;> simp [h]
  · simp [hij]

/-- Every diagonal sign matrix `diagSignMatrix M` is orthogonal (`Dᵀ * D = 1`). -/
theorem orthogonal_diagSignMatrix (M : Matrix n n ℝ) :
    (diagSignMatrix M)ᵀ * diagSignMatrix M = 1 := by
  rw [diagSignMatrix_transpose, diagSignMatrix_mul_self]

/-- Multiplying `M` on the right by `diagSignMatrix M` replaces each diagonal entry with its
absolute value, so `(M * diagSignMatrix M).trace = ∑ i, |M i i|`. -/
theorem trace_mul_diagSignMatrix_eq_sum_abs (M : Matrix n n ℝ) :
    (M * diagSignMatrix M).trace = ∑ i, |M i i| := by
  rw [diagSignMatrix_def, trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [diag_apply, mul_diagonal]
  by_cases h : 0 ≤ M i i
  · simp [h, abs_of_nonneg h]
  · simp [h, abs_of_neg (lt_of_not_ge h)]

/-- Replacing `U` by `U * diagSignMatrix (K * U)` never decreases the linear SDP objective
`U ↦ (K * U).trace`. -/
theorem trace_le_trace_mul_diagSignMatrix (K U : Matrix n n ℝ) :
    (K * U).trace ≤ (K * (U * diagSignMatrix (K * U))).trace := by
  rw [← Matrix.mul_assoc, trace_mul_diagSignMatrix_eq_sum_abs, trace]
  exact Finset.sum_le_sum fun i _ ↦ le_abs_self ((K * U) i i)

/-- If `K * U` has at least one negative diagonal entry, replacing `U` by
`U * diagSignMatrix (K * U)` strictly increases `U ↦ (K * U).trace`. -/
theorem trace_lt_trace_mul_diagSignMatrix_of_neg_diag {K U : Matrix n n ℝ}
    (hneg : ∃ i, (K * U) i i < 0) :
    (K * U).trace < (K * (U * diagSignMatrix (K * U))).trace := by
  obtain ⟨i₀, hi₀⟩ := hneg
  rw [← Matrix.mul_assoc, trace_mul_diagSignMatrix_eq_sum_abs, trace]
  refine Finset.sum_lt_sum (fun i _ ↦ le_abs_self ((K * U) i i)) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  rw [diag_apply, abs_of_neg hi₀]
  linarith

/-- Right-multiplying a contraction `U ∈ contractionBlockSet n` by `diagSignMatrix M` preserves
membership in `contractionBlockSet n`. -/
theorem mul_diagSignMatrix_mem_contractionBlockSet {U : Matrix n n ℝ}
    (hU : U ∈ contractionBlockSet n) (M : Matrix n n ℝ) :
    U * diagSignMatrix M ∈ contractionBlockSet n := by
  rw [mem_contractionBlockSet_iff_posSemidef_one_sub] at hU ⊢
  let D := diagSignMatrix M
  have hD_conj : Dᴴ * (1 - Uᵀ * U) * D = 1 - (U * D)ᵀ * (U * D) := by
    rw [conjTranspose_eq_transpose_of_trivial, diagSignMatrix_transpose, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.mul_one, diagSignMatrix_mul_self, transpose_mul,
      diagSignMatrix_transpose]
    simp only [D, Matrix.mul_assoc]
  rw [← hD_conj]
  exact hU.conjTranspose_mul_mul_same D

/-- Left-multiplying a contraction `U ∈ contractionBlockSet n` by `diagSignMatrix M` preserves
membership in `contractionBlockSet n`. -/
theorem diagSignMatrix_mul_mem_contractionBlockSet {U : Matrix n n ℝ}
    (hU : U ∈ contractionBlockSet n) (M : Matrix n n ℝ) :
    diagSignMatrix M * U ∈ contractionBlockSet n := by
  rw [mem_contractionBlockSet_iff_posSemidef_one_sub] at hU ⊢
  rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (diagSignMatrix M)ᵀ,
    orthogonal_diagSignMatrix, Matrix.one_mul]
  exact hU

/-- At any optimal solution `U ∈ contractionBlockSet n` maximizing `V ↦ (K * V).trace`, every
diagonal entry of `K * U` is nonnegative. -/
theorem diag_mul_nonneg_of_isMaxOn_contractionBlockSet {K U : Matrix n n ℝ}
    (hU : U ∈ contractionBlockSet n)
    (hmax : IsMaxOn (fun V ↦ (K * V).trace) (contractionBlockSet n) U) (i : n) :
    0 ≤ (K * U) i i := by
  by_contra hlt
  have hfeas := mul_diagSignMatrix_mem_contractionBlockSet hU (K * U)
  have hle : (K * (U * diagSignMatrix (K * U))).trace ≤ (K * U).trace := hmax hfeas
  exact (trace_lt_trace_mul_diagSignMatrix_of_neg_diag ⟨i, lt_of_not_ge hlt⟩).not_ge hle

/-- **SVD and diagonal sign-flip dominance step**: if `U ∈ contractionBlockSet n` has singular
value decomposition `U = P * diagonal S * Qᵀ` (`Pᵀ * P = 1`, `Qᵀ * Q = 1`, `S ≥ 0`), then
`∀ i, S i ≤ 1`, and for `D = diagSignMatrix (Qᵀ * K * P)` and `U_orth = P * D * Qᵀ`, `U_orth` is
orthogonal (`U_orthᵀ * U_orth = 1`), belongs to `contractionBlockSet n`, and satisfies the trace
chain `(K * U).trace = (Qᵀ * K * P * diagonal S).trace ≤ (Qᵀ * K * P * D).trace =
(K * U_orth).trace`. -/
theorem svd_sign_flip_dominates_contraction (K : Matrix n n ℝ) {U P Q : Matrix n n ℝ} {S : n → ℝ}
    (hU : U ∈ contractionBlockSet n) (hP : Pᵀ * P = 1) (hQ : Qᵀ * Q = 1)
    (hS_nonneg : ∀ i, 0 ≤ S i) (hSVD : U = P * diagonal S * Qᵀ) :
    let D := diagSignMatrix (Qᵀ * K * P)
    let U_orth := P * D * Qᵀ
    (∀ i, S i ≤ 1) ∧
      U_orthᵀ * U_orth = 1 ∧
      U_orth ∈ contractionBlockSet n ∧
      (K * U).trace = (Qᵀ * K * P * diagonal S).trace ∧
      (Qᵀ * K * P * diagonal S).trace ≤ (Qᵀ * K * P * D).trace ∧
      (Qᵀ * K * P * D).trace = (K * U_orth).trace := by
  dsimp only
  set D := diagSignMatrix (Qᵀ * K * P)
  set U_orth := P * D * Qᵀ
  have hQQt : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  have hS_le_one : ∀ i, S i ≤ 1 := by
    have hpsd : (Qᴴ * (1 - Uᵀ * U) * Q).PosSemidef :=
      (mem_contractionBlockSet_iff_posSemidef_one_sub.mp hU).conjTranspose_mul_mul_same Q
    have hUtU : Uᵀ * U = Q * diagonal (fun i ↦ S i ^ 2) * Qᵀ := by
      rw [hSVD, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose]
      calc Q * (diagonal S * Pᵀ) * (P * diagonal S * Qᵀ)
          = Q * diagonal S * (Pᵀ * P) * diagonal S * Qᵀ := by simp only [Matrix.mul_assoc]
        _ = Q * (diagonal S * diagonal S) * Qᵀ := by
            rw [hP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Q * diagonal (fun i ↦ S i ^ 2) * Qᵀ := by
            rw [diagonal_mul_diagonal]; simp only [sq]
    have hdiag_eq : Qᴴ * (1 - Uᵀ * U) * Q = diagonal fun i ↦ 1 - S i ^ 2 := by
      rw [conjTranspose_eq_transpose_of_trivial, hUtU, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_one, hQ]
      have hmid : Qᵀ * (Q * diagonal (fun i ↦ S i ^ 2) * Qᵀ) * Q =
          diagonal fun i ↦ S i ^ 2 := by
        calc Qᵀ * (Q * diagonal (fun i ↦ S i ^ 2) * Qᵀ) * Q
            = (Qᵀ * Q) * diagonal (fun i ↦ S i ^ 2) * (Qᵀ * Q) := by simp only [Matrix.mul_assoc]
          _ = diagonal fun i ↦ S i ^ 2 := by rw [hQ, Matrix.one_mul, Matrix.mul_one]
      rw [hmid, ← diagonal_one, ← diagonal_sub]
    rw [hdiag_eq, posSemidef_diagonal_iff] at hpsd
    intro i
    have hi : S i ^ 2 ≤ 1 ^ 2 := by linarith [hpsd i]
    exact (sq_le_sq₀ (hS_nonneg i) zero_le_one).mp hi
  have hU_orth : U_orthᵀ * U_orth = 1 := by
    dsimp only [U_orth]
    rw [transpose_mul, transpose_mul, transpose_transpose]
    calc Q * (Dᵀ * Pᵀ) * (P * D * Qᵀ)
        = Q * Dᵀ * (Pᵀ * P) * D * Qᵀ := by simp only [Matrix.mul_assoc]
      _ = Q * (Dᵀ * D) * Qᵀ := by rw [hP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [orthogonal_diagSignMatrix, Matrix.mul_one, hQQt]
  have htr_U : (K * U).trace = (Qᵀ * K * P * diagonal S).trace := by
    rw [hSVD]
    calc (K * (P * diagonal S * Qᵀ)).trace
        = ((K * P * diagonal S) * Qᵀ).trace := by simp only [Matrix.mul_assoc]
      _ = (Qᵀ * (K * P * diagonal S)).trace := trace_mul_comm _ _
      _ = (Qᵀ * K * P * diagonal S).trace := by simp only [Matrix.mul_assoc]
  have htr_le : (Qᵀ * K * P * diagonal S).trace ≤ (Qᵀ * K * P * D).trace := by
    rw [trace_mul_diagSignMatrix_eq_sum_abs (Qᵀ * K * P), trace]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [diag_apply, mul_diagonal]
    calc (Qᵀ * K * P) i i * S i
        ≤ |(Qᵀ * K * P) i i| * S i :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (hS_nonneg i)
      _ ≤ |(Qᵀ * K * P) i i| * 1 :=
          mul_le_mul_of_nonneg_left (hS_le_one i) (abs_nonneg _)
      _ = |(Qᵀ * K * P) i i| := mul_one _
  have htr_orth : (Qᵀ * K * P * D).trace = (K * U_orth).trace := by
    dsimp only [U_orth]
    calc (Qᵀ * K * P * D).trace
        = (Qᵀ * (K * P * D)).trace := by simp only [Matrix.mul_assoc]
      _ = ((K * P * D) * Qᵀ).trace := trace_mul_comm _ _
      _ = (K * (P * D * Qᵀ)).trace := by simp only [Matrix.mul_assoc]
  exact ⟨hS_le_one, hU_orth, mem_contractionBlockSet_of_transpose_mul_self hU_orth,
    htr_U, htr_le, htr_orth⟩

/-- **Variational characterization over `contractionBlockSet`**: the maximum value of
`U ↦ (K * U).trace` over `contractionBlockSet n` is `nuclearNorm K`. -/
theorem isGreatest_trace_mul_contractionBlockSet (K : Matrix n n ℝ) :
    IsGreatest ((fun U ↦ (K * U).trace) '' contractionBlockSet n) (nuclearNorm K) := by
  open scoped Matrix.Norms.L2Operator in
  have hset : contractionBlockSet n = {U : Matrix n n ℝ | ‖U‖ ≤ 1} :=
    Set.ext fun _ ↦ mem_contractionBlockSet_iff_l2_opNorm_le_one
  rw [hset]
  exact isGreatest_trace_mul_contractions K

/-- A matrix `U` belongs to `contractionBlockSet n` and maximizes `V ↦ (K * V).trace` on
`contractionBlockSet n` if and only if `U ∈ traceMaximizerSet K`. -/
theorem isMaxOn_contractionBlockSet_iff_mem_traceMaximizerSet {K U : Matrix n n ℝ} :
    U ∈ contractionBlockSet n ∧
        IsMaxOn (fun V ↦ (K * V).trace) (contractionBlockSet n) U ↔
      U ∈ traceMaximizerSet K := by
  open scoped Matrix.Norms.L2Operator in
  rw [mem_traceMaximizerSet_iff, ← mem_contractionBlockSet_iff_l2_opNorm_le_one]
  have hgreat := isGreatest_trace_mul_contractionBlockSet K
  constructor
  · rintro ⟨hU, hmax⟩
    refine ⟨hU, le_antisymm (hgreat.2 ⟨U, hU, rfl⟩) ?_⟩
    obtain ⟨W, hW, hW_eq⟩ := hgreat.1
    rw [← hW_eq]
    exact hmax hW
  · rintro ⟨hU, htr⟩
    refine ⟨hU, fun V hV ↦ ?_⟩
    change (K * V).trace ≤ (K * U).trace
    rw [htr]
    exact hgreat.2 ⟨V, hV, rfl⟩

/-- **Main Lemma (tightness of the unit-contraction linear SDP)**: for every `K : Matrix n n ℝ`,
the linear SDP maximizing `U ↦ (K * U).trace` over `contractionBlockSet n` admits an optimal
solution `U_tilde` that is orthogonal (`U_tildeᵀ * U_tilde = 1`). -/
theorem exists_orthogonal_isMaxOn_contractionBlockSet (K : Matrix n n ℝ) :
    ∃ U_tilde : Matrix n n ℝ,
      U_tildeᵀ * U_tilde = 1 ∧
        U_tilde ∈ contractionBlockSet n ∧
        IsMaxOn (fun U ↦ (K * U).trace) (contractionBlockSet n) U_tilde := by
  have hgreat := isGreatest_trace_mul_contractionBlockSet K
  obtain ⟨U₀, hU₀, hU₀_eq⟩ := hgreat.1
  obtain ⟨P, Q, S, hP, hQ, hS, hSVD⟩ := exists_real_svd U₀
  obtain ⟨_, hU_orth, hU_mem, htr_U₀, htr_le, htr_orth⟩ :=
    svd_sign_flip_dominates_contraction K hU₀ hP hQ hS hSVD
  refine ⟨P * diagSignMatrix (Qᵀ * K * P) * Qᵀ, hU_orth, hU_mem, fun V hV ↦ ?_⟩
  change (K * V).trace ≤ (K * (P * diagSignMatrix (Qᵀ * K * P) * Qᵀ)).trace
  calc (K * V).trace
      ≤ nuclearNorm K := hgreat.2 ⟨V, hV, rfl⟩
    _ = (K * U₀).trace := hU₀_eq.symm
    _ ≤ (K * (P * diagSignMatrix (Qᵀ * K * P) * Qᵀ)).trace := by
        linarith [htr_U₀, htr_le, htr_orth]

/-- **Boundary characterization when `K` is nonsingular**: if `K.det ≠ 0`, then every optimal
solution `U ∈ contractionBlockSet n` maximizing `V ↦ (K * V).trace` is orthogonal
(`Uᵀ * U = 1`). -/
theorem orthogonal_of_isMaxOn_contractionBlockSet_of_det_ne_zero {K U : Matrix n n ℝ}
    (hdet : K.det ≠ 0) (hU : U ∈ contractionBlockSet n)
    (hmax : IsMaxOn (fun V ↦ (K * V).trace) (contractionBlockSet n) U) :
    Uᵀ * U = 1 := by
  have hmem : U ∈ traceMaximizerSet K :=
    isMaxOn_contractionBlockSet_iff_mem_traceMaximizerSet.mp ⟨hU, hmax⟩
  obtain ⟨Q, hQ_orth, hQ_eq⟩ := exists_orthogonal_traceMaximizerSet_eq_singleton_of_det_ne_zero hdet
  rw [hQ_eq, Set.mem_singleton_iff] at hmem
  rwa [hmem]

end UnitContractionAndMainLemma

/-! ### 3. Scaled Block LMI Equivalence and Tightness -/

section ScaledContractionSDP

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Congruence equivalence of the positive-definite scaled block LMI**: when `G.PosDef`,
`fromBlocks G Uᵀ U 1` is positive semidefinite if and only if
`fromBlocks 1 (CFC.sqrt G⁻¹ * Uᵀ) (U * CFC.sqrt G⁻¹) 1` is positive semidefinite. -/
theorem posSemidef_fromBlocks_iff_sqrt_inv {G : Matrix n n ℝ} (hG : G.PosDef)
    (U : Matrix n n ℝ) :
    (fromBlocks G Uᵀ U (1 : Matrix n n ℝ)).PosSemidef ↔
      (fromBlocks (1 : Matrix n n ℝ) (CFC.sqrt G⁻¹ * Uᵀ)
        (U * CFC.sqrt G⁻¹) (1 : Matrix n n ℝ)).PosSemidef := by
  set S₁ : Matrix n n ℝ := CFC.sqrt G
  set S₂ : Matrix n n ℝ := CFC.sqrt G⁻¹
  have hS₁_unit : IsUnit S₁.det := isUnit_iff_ne_zero.mpr (det_sqrt_ne_zero_of_posDef hG)
  have hS₂_eq : S₂ = S₁⁻¹ := (hG.posSemidef.inv_sqrt).symm
  have hS₁S₂ : S₁ * S₂ = 1 := by rw [hS₂_eq]; exact mul_nonsing_inv S₁ hS₁_unit
  have hS₂S₁ : S₂ * S₁ = 1 := by rw [hS₂_eq]; exact nonsing_inv_mul S₁ hS₁_unit
  have hS₁_sq : S₁ * S₁ = G := CFC.sqrt_mul_sqrt_self G hG.posSemidef.nonneg
  have hS₂GS₂ : S₂ * G * S₂ = 1 := by
    calc S₂ * G * S₂ = (S₂ * S₁) * (S₁ * S₂) := by rw [← hS₁_sq]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hS₂S₁, hS₁S₂, Matrix.mul_one]
  set C₁ : Matrix (n ⊕ n) (n ⊕ n) ℝ := fromBlocks S₂ 0 0 (1 : Matrix n n ℝ)
  set C₂ : Matrix (n ⊕ n) (n ⊕ n) ℝ := fromBlocks S₁ 0 0 (1 : Matrix n n ℝ)
  have hC₁_conj : C₁ᴴ = C₁ := by
    rw [conjTranspose_eq_transpose_of_trivial]
    dsimp only [C₁, S₂]
    rw [fromBlocks_transpose, sqrt_transpose_self, transpose_zero, transpose_one]
  have hC₂_conj : C₂ᴴ = C₂ := by
    rw [conjTranspose_eq_transpose_of_trivial]
    dsimp only [C₂, S₁]
    rw [fromBlocks_transpose, sqrt_transpose_self, transpose_zero, transpose_one]
  constructor
  · intro hpsd
    have hcong := hpsd.mul_mul_conjTranspose_same C₁
    rw [hC₁_conj] at hcong
    convert hcong using 1
    simp only [C₁, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.one_mul, Matrix.mul_one, hS₂GS₂]
  · intro hpsd
    have hcong := hpsd.mul_mul_conjTranspose_same C₂
    rw [hC₂_conj] at hcong
    convert hcong using 1
    have htop : S₁ * (S₂ * Uᵀ) = Uᵀ := by rw [← Matrix.mul_assoc, hS₁S₂, Matrix.one_mul]
    have hbot : (U * S₂) * S₁ = U := by rw [Matrix.mul_assoc, hS₂S₁, Matrix.mul_one]
    simp only [C₂, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.one_mul, Matrix.mul_one, hS₁_sq, htop, hbot]

/-- **General positive-semidefinite factorization of `scaledContractionBlockSet`**: for any
positive semidefinite `G`, `U ∈ scaledContractionBlockSet G` if and only if `U = V * CFC.sqrt G`
for some contraction `V ∈ contractionBlockSet n`. -/
theorem mem_scaledContractionBlockSet_iff_exists_contraction_mul_sqrt {G : Matrix n n ℝ}
    (hG : G.PosSemidef) {U : Matrix n n ℝ} :
    U ∈ scaledContractionBlockSet G ↔ ∃ V ∈ contractionBlockSet n, U = V * CFC.sqrt G := by
  constructor
  · intro hU
    open scoped Matrix.Norms.L2Operator in
    rw [mem_scaledContractionBlockSet_iff] at hU
    have hblk : (fromBlocks G Uᵀ (Uᵀ)ᵀ (1 : Matrix n n ℝ)).PosSemidef := by
      simpa only [transpose_transpose] using hU
    obtain ⟨P, hP_norm, hUt⟩ := MeasureTheory.exists_contraction_sqrt_of_posSemidef_fromBlocks hblk
    refine ⟨Pᵀ, mem_contractionBlockSet_transpose_iff.mpr
      (mem_contractionBlockSet_iff_l2_opNorm_le_one.mpr hP_norm), ?_⟩
    have h1 : CFC.sqrt (1 : Matrix n n ℝ) = 1 := CFC.sqrt_one
    rw [h1, Matrix.mul_one] at hUt
    calc U = (Uᵀ)ᵀ := (transpose_transpose U).symm
      _ = (CFC.sqrt G * P)ᵀ := by rw [hUt]
      _ = Pᵀ * CFC.sqrt G := by rw [transpose_mul, sqrt_transpose_self]
  · rintro ⟨V, hV, rfl⟩
    rw [mem_scaledContractionBlockSet_iff_posSemidef_sub]
    have hV_sub := mem_contractionBlockSet_iff_posSemidef_one_sub.mp hV
    have hcong : (CFC.sqrt G)ᴴ * (1 - Vᵀ * V) * CFC.sqrt G =
        G - (V * CFC.sqrt G)ᵀ * (V * CFC.sqrt G) := by
      rw [sqrt_conjTranspose_self, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
        CFC.sqrt_mul_sqrt_self G hG.nonneg, transpose_mul, sqrt_transpose_self]
      simp only [Matrix.mul_assoc]
    rw [← hcong]
    exact hV_sub.conjTranspose_mul_mul_same (CFC.sqrt G)

/-- Trace–square-root formula for `nuclearNorm (CFC.sqrt G * K)`. -/
theorem nuclearNorm_sqrt_mul_eq_trace_sqrt (G K : Matrix n n ℝ) :
    nuclearNorm (CFC.sqrt G * K) =
      (CFC.sqrt (CFC.sqrt G * (K * Kᵀ) * CFC.sqrt G)).trace := by
  rw [← nuclearNorm_transpose (CFC.sqrt G * K), transpose_mul, sqrt_transpose_self,
    nuclearNorm_eq_trace_sqrt_transpose_mul_self]
  congr 2
  rw [transpose_mul, transpose_transpose, sqrt_transpose_self]
  simp only [Matrix.mul_assoc]

/-- Trace–square-root formula for `nuclearNorm (K * CFC.sqrt G)`. -/
theorem nuclearNorm_mul_sqrt_eq_trace_sqrt (G K : Matrix n n ℝ) :
    nuclearNorm (K * CFC.sqrt G) =
      (CFC.sqrt (CFC.sqrt G * (Kᵀ * K) * CFC.sqrt G)).trace := by
  rw [nuclearNorm_eq_trace_sqrt_transpose_mul_self]
  congr 2
  rw [transpose_mul, sqrt_transpose_self]
  simp only [Matrix.mul_assoc]

/-- **Tightness of the `G`-scaled linear SDP**: for any positive semidefinite `G` and matrix `K`,
there exists an orthogonal matrix `V` (`Vᵀ * V = 1`) such that `U_tilde = V * CFC.sqrt G` belongs
to `scaledContractionBlockSet G`, satisfies `U_tildeᵀ * U_tilde = G`, and maximizes
`U ↦ (K * U).trace` over `scaledContractionBlockSet G`. -/
theorem exists_orthogonal_mul_sqrt_isMaxOn_scaledContractionBlockSet {G : Matrix n n ℝ}
    (hG : G.PosSemidef) (K : Matrix n n ℝ) :
    ∃ V : Matrix n n ℝ,
      Vᵀ * V = 1 ∧
        V * CFC.sqrt G ∈ scaledContractionBlockSet G ∧
        (V * CFC.sqrt G)ᵀ * (V * CFC.sqrt G) = G ∧
        IsMaxOn (fun U ↦ (K * U).trace) (scaledContractionBlockSet G) (V * CFC.sqrt G) := by
  obtain ⟨V, hV_orth, hV_mem, hV_max⟩ :=
    exists_orthogonal_isMaxOn_contractionBlockSet (CFC.sqrt G * K)
  refine ⟨V, hV_orth,
    (mem_scaledContractionBlockSet_iff_exists_contraction_mul_sqrt hG).mpr ⟨V, hV_mem, rfl⟩,
    ?_, fun U hU ↦ ?_⟩
  · calc (V * CFC.sqrt G)ᵀ * (V * CFC.sqrt G)
        = (CFC.sqrt G)ᵀ * (Vᵀ * V) * CFC.sqrt G := by
          rw [transpose_mul]; simp only [Matrix.mul_assoc]
      _ = G := by
          rw [hV_orth, Matrix.mul_one, sqrt_transpose_self, CFC.sqrt_mul_sqrt_self G hG.nonneg]
  · obtain ⟨W, hW_mem, rfl⟩ :=
      (mem_scaledContractionBlockSet_iff_exists_contraction_mul_sqrt hG).mp hU
    change (K * (W * CFC.sqrt G)).trace ≤ (K * (V * CFC.sqrt G)).trace
    have hcycle (M : Matrix n n ℝ) :
        (K * (M * CFC.sqrt G)).trace = (CFC.sqrt G * K * M).trace := by
      rw [← Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
    rw [hcycle W, hcycle V]
    exact hV_max hW_mem

/-- **Maximum value of the `G`-scaled linear SDP**: for any positive semidefinite `G` and matrix
`K`, the maximum of `U ↦ (K * U).trace` over `scaledContractionBlockSet G` is
`nuclearNorm (CFC.sqrt G * K)`. -/
theorem isGreatest_trace_mul_scaledContractionBlockSet {G : Matrix n n ℝ}
    (hG : G.PosSemidef) (K : Matrix n n ℝ) :
    IsGreatest ((fun U ↦ (K * U).trace) '' scaledContractionBlockSet G)
      (nuclearNorm (CFC.sqrt G * K)) := by
  have hgreat := isGreatest_trace_mul_contractionBlockSet (CFC.sqrt G * K)
  have hcycle (M : Matrix n n ℝ) :
      (K * (M * CFC.sqrt G)).trace = (CFC.sqrt G * K * M).trace := by
    rw [← Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
  refine ⟨?_, ?_⟩
  · obtain ⟨V, hV_mem, hV_eq⟩ := hgreat.1
    exact ⟨V * CFC.sqrt G,
      (mem_scaledContractionBlockSet_iff_exists_contraction_mul_sqrt hG).mpr ⟨V, hV_mem, rfl⟩,
      (hcycle V).trans hV_eq⟩
  · rintro _ ⟨U, hU, rfl⟩
    obtain ⟨W, hW_mem, rfl⟩ :=
      (mem_scaledContractionBlockSet_iff_exists_contraction_mul_sqrt hG).mp hU
    dsimp only
    rw [hcycle W]
    exact hgreat.2 ⟨W, hW_mem, rfl⟩

/-- When `K` is symmetric (`K.IsSymm`), the maximum of `U ↦ (K * U).trace` over
`scaledContractionBlockSet G` equals `nuclearNorm (K * CFC.sqrt G) =
(CFC.sqrt (CFC.sqrt G * (Kᵀ * K) * CFC.sqrt G)).trace`. -/
theorem isGreatest_trace_mul_scaledContractionBlockSet_of_isSymm {G K : Matrix n n ℝ}
    (hG : G.PosSemidef) (hK : K.IsSymm) :
    IsGreatest ((fun U ↦ (K * U).trace) '' scaledContractionBlockSet G)
      (nuclearNorm (K * CFC.sqrt G)) := by
  have hsymm : nuclearNorm (CFC.sqrt G * K) = nuclearNorm (K * CFC.sqrt G) := by
    rw [← nuclearNorm_transpose (CFC.sqrt G * K), transpose_mul, sqrt_transpose_self, hK.eq]
  rw [← hsymm]
  exact isGreatest_trace_mul_scaledContractionBlockSet hG K

/-- **Boundary characterization for the `G`-scaled SDP**: when `G` is positive definite and
`K.det ≠ 0`, every optimal solution `U ∈ scaledContractionBlockSet G` maximizing
`W ↦ (K * W).trace` satisfies `Uᵀ * U = G`. -/
theorem transpose_mul_self_eq_of_isMaxOn_scaledContractionBlockSet {G K U : Matrix n n ℝ}
    (hG : G.PosDef) (hdet : K.det ≠ 0) (hU : U ∈ scaledContractionBlockSet G)
    (hmax : IsMaxOn (fun W ↦ (K * W).trace) (scaledContractionBlockSet G) U) :
    Uᵀ * U = G := by
  obtain ⟨V, hV_mem, rfl⟩ :=
    (mem_scaledContractionBlockSet_iff_exists_contraction_mul_sqrt hG.posSemidef).mp hU
  have hcycle (M : Matrix n n ℝ) :
      (K * (M * CFC.sqrt G)).trace = (CFC.sqrt G * K * M).trace := by
    rw [← Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
  have hV_max : IsMaxOn (fun W ↦ (CFC.sqrt G * K * W).trace) (contractionBlockSet n) V := by
    intro W hW
    change (CFC.sqrt G * K * W).trace ≤ (CFC.sqrt G * K * V).trace
    rw [← hcycle W, ← hcycle V]
    exact hmax ((mem_scaledContractionBlockSet_iff_exists_contraction_mul_sqrt hG.posSemidef).mpr
      ⟨W, hW, rfl⟩)
  have hdet_prod : (CFC.sqrt G * K).det ≠ 0 := by
    rw [det_mul]
    exact mul_ne_zero (det_sqrt_ne_zero_of_posDef hG) hdet
  have hV_orth : Vᵀ * V = 1 :=
    orthogonal_of_isMaxOn_contractionBlockSet_of_det_ne_zero hdet_prod hV_mem hV_max
  calc (V * CFC.sqrt G)ᵀ * (V * CFC.sqrt G)
      = (CFC.sqrt G)ᵀ * (Vᵀ * V) * CFC.sqrt G := by
        rw [transpose_mul]; simp only [Matrix.mul_assoc]
    _ = G := by
        rw [hV_orth, Matrix.mul_one, sqrt_transpose_self,
          CFC.sqrt_mul_sqrt_self G hG.posSemidef.nonneg]

end ScaledContractionSDP

/-! ### 4. Semidefinite Program for the Bures–Wasserstein Metric -/

section BuresSDP

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma nuclearNorm_sqrt_mul_sqrt_eq_trace_bures {A B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    nuclearNorm (CFC.sqrt B * CFC.sqrt A) =
      (CFC.sqrt (CFC.sqrt A * B * CFC.sqrt A)).trace := by
  have hbr := trace_sqrt_sqrt_mul_transpose_mul_self_eq_nuclearNorm (CFC.sqrt A) (CFC.sqrt B)
  rw [hA.sqrt_mul_transpose_sqrt, hB.sqrt_mul_transpose_sqrt, sqrt_transpose_self] at hbr
  rw [← nuclearNorm_transpose (CFC.sqrt B * CFC.sqrt A), transpose_mul,
    sqrt_transpose_self, sqrt_transpose_self, hbr]

/-- **Semidefinite programming formulation of the squared Bures–Wasserstein distance**: for
positive semidefinite matrices `A` and `B`, the minimum of
`A.trace + B.trace - 2 * (CFC.sqrt A * U).trace` over `U ∈ scaledContractionBlockSet B` is
`A.trace + B.trace - 2 * (CFC.sqrt (CFC.sqrt A * B * CFC.sqrt A)).trace`. -/
theorem isLeast_bures_sdp {A B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    IsLeast
      ((fun U : Matrix n n ℝ ↦ A.trace + B.trace - 2 * (CFC.sqrt A * U).trace) ''
        scaledContractionBlockSet B)
      (A.trace + B.trace - 2 * (CFC.sqrt (CFC.sqrt A * B * CFC.sqrt A)).trace) := by
  have hgreat := isGreatest_trace_mul_scaledContractionBlockSet hB (CFC.sqrt A)
  rw [nuclearNorm_sqrt_mul_sqrt_eq_trace_bures hA hB] at hgreat
  refine ⟨?_, ?_⟩
  · obtain ⟨U, hU, hU_eq⟩ := hgreat.1
    dsimp only at hU_eq
    exact ⟨U, hU, by dsimp only; rw [hU_eq]⟩
  · rintro _ ⟨U, hU, rfl⟩
    have hle : (CFC.sqrt A * U).trace ≤ (CFC.sqrt (CFC.sqrt A * B * CFC.sqrt A)).trace :=
      hgreat.2 ⟨U, hU, rfl⟩
    linarith

/-- **Semidefinite programming formulation of `TauCeti.gaussianWassersteinSq` (centered)**: for
positive semidefinite covariance matrices `A` and `B`, `TauCeti.gaussianWassersteinSq 0 0 A B` is
the minimum of `A.trace + B.trace - 2 * (CFC.sqrt A * U).trace` over
`U ∈ scaledContractionBlockSet B`. -/
theorem isLeast_bures_sdp_gaussianWassersteinSq {A B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    IsLeast
      ((fun U : Matrix n n ℝ ↦ A.trace + B.trace - 2 * (CFC.sqrt A * U).trace) ''
        scaledContractionBlockSet B)
      (TauCeti.gaussianWassersteinSq 0 0 A B) := by
  have heq : TauCeti.gaussianWassersteinSq 0 0 A B =
      A.trace + B.trace - 2 * (CFC.sqrt (CFC.sqrt A * B * CFC.sqrt A)).trace := by
    rw [TauCeti.gaussianWassersteinSq_def]
    simp
  rw [heq]
  exact isLeast_bures_sdp hA hB

/-- **SDP lower-bound property**: for positive semidefinite `A` and any `(B, U)` satisfying the
block LMI `U ∈ scaledContractionBlockSet B` (which automatically forces `B.PosSemidef`),
`TauCeti.gaussianWassersteinSq 0 0 A B ≤ A.trace + B.trace - 2 * (CFC.sqrt A * U).trace`. -/
theorem bures_sdp_lower_bound {A B U : Matrix n n ℝ} (hA : A.PosSemidef)
    (hU : U ∈ scaledContractionBlockSet B) :
    TauCeti.gaussianWassersteinSq 0 0 A B ≤
      A.trace + B.trace - 2 * (CFC.sqrt A * U).trace :=
  (isLeast_bures_sdp_gaussianWassersteinSq hA
    (posSemidef_of_mem_scaledContractionBlockSet hU)).2 ⟨U, hU, rfl⟩

/-- **Unique boundary minimizer for positive-definite `A` and `B`**: when `A.PosDef` and
`B.PosDef`, there exists a unique `U ∈ scaledContractionBlockSet B` attaining
`TauCeti.gaussianWassersteinSq 0 0 A B`, and every such minimizer satisfies `Uᵀ * U = B`. -/
theorem existsUnique_bures_sdp_minimizer_of_posDef {A B : Matrix n n ℝ}
    (hA : A.PosDef) (hB : B.PosDef) :
    (∃! U : Matrix n n ℝ,
      U ∈ scaledContractionBlockSet B ∧
        A.trace + B.trace - 2 * (CFC.sqrt A * U).trace =
          TauCeti.gaussianWassersteinSq 0 0 A B) ∧
      ∀ U ∈ scaledContractionBlockSet B,
        A.trace + B.trace - 2 * (CFC.sqrt A * U).trace =
          TauCeti.gaussianWassersteinSq 0 0 A B → Uᵀ * U = B := by
  have hgw : TauCeti.gaussianWassersteinSq 0 0 A B =
      A.trace + B.trace - 2 * nuclearNorm (CFC.sqrt B * CFC.sqrt A) := by
    rw [TauCeti.gaussianWassersteinSq_def, nuclearNorm_sqrt_mul_sqrt_eq_trace_bures
      hA.posSemidef hB.posSemidef]
    simp
  have hdet_A : (CFC.sqrt A).det ≠ 0 := det_sqrt_ne_zero_of_posDef hA
  have hdet_BA : (CFC.sqrt B * CFC.sqrt A).det ≠ 0 := by
    rw [det_mul]
    exact mul_ne_zero (det_sqrt_ne_zero_of_posDef hB) hdet_A
  have hmax_of_eq {U : Matrix n n ℝ} (hEq : A.trace + B.trace - 2 * (CFC.sqrt A * U).trace =
      TauCeti.gaussianWassersteinSq 0 0 A B) :
      IsMaxOn (fun W ↦ (CFC.sqrt A * W).trace) (scaledContractionBlockSet B) U := by
    have htr : (CFC.sqrt A * U).trace = nuclearNorm (CFC.sqrt B * CFC.sqrt A) := by
      linarith [hgw]
    intro W hW
    change (CFC.sqrt A * W).trace ≤ (CFC.sqrt A * U).trace
    rw [htr]
    exact (isGreatest_trace_mul_scaledContractionBlockSet hB.posSemidef (CFC.sqrt A)).2
      ⟨W, hW, rfl⟩
  refine ⟨?_, fun U hU hEq ↦ transpose_mul_self_eq_of_isMaxOn_scaledContractionBlockSet hB
    hdet_A hU (hmax_of_eq hEq)⟩
  obtain ⟨U₀, hU₀, hU₀_eq⟩ :=
    (isLeast_bures_sdp_gaussianWassersteinSq hA.posSemidef hB.posSemidef).1
  refine ⟨U₀, ⟨hU₀, hU₀_eq⟩, fun U ⟨hU, hU_eq⟩ ↦ ?_⟩
  obtain ⟨V, hV_mem, rfl⟩ :=
    (mem_scaledContractionBlockSet_iff_exists_contraction_mul_sqrt hB.posSemidef).mp hU
  obtain ⟨V₀, hV₀_mem, rfl⟩ :=
    (mem_scaledContractionBlockSet_iff_exists_contraction_mul_sqrt hB.posSemidef).mp hU₀
  have hmem_max {W : Matrix n n ℝ} (hW : W ∈ contractionBlockSet n)
      (hEq : A.trace + B.trace - 2 * (CFC.sqrt A * (W * CFC.sqrt B)).trace =
        TauCeti.gaussianWassersteinSq 0 0 A B) :
      W ∈ traceMaximizerSet (CFC.sqrt B * CFC.sqrt A) := by
    open scoped Matrix.Norms.L2Operator in
    rw [mem_traceMaximizerSet_iff]
    refine ⟨mem_contractionBlockSet_iff_l2_opNorm_le_one.mp hW, ?_⟩
    have htr : (CFC.sqrt A * (W * CFC.sqrt B)).trace =
        nuclearNorm (CFC.sqrt B * CFC.sqrt A) := by linarith [hgw]
    calc (CFC.sqrt B * CFC.sqrt A * W).trace
        = (CFC.sqrt B * (CFC.sqrt A * W)).trace := by simp only [Matrix.mul_assoc]
      _ = (CFC.sqrt A * W * CFC.sqrt B).trace := trace_mul_comm _ _
      _ = (CFC.sqrt A * (W * CFC.sqrt B)).trace := by simp only [Matrix.mul_assoc]
      _ = nuclearNorm (CFC.sqrt B * CFC.sqrt A) := htr
  have hsub := (subsingleton_traceMaximizerSet_iff_det_ne_zero
    (CFC.sqrt B * CFC.sqrt A)).mpr hdet_BA
  rw [hsub (hmem_max hV_mem hU_eq) (hmem_max hV₀_mem hU₀_eq)]

end BuresSDP

/-! ### 5. Non-Vacuity Witness on `Fin 2` -/

section FinTwoWitness

private lemma sqrt_diagonal_fin_two {a b r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hra : r * r = a) (hsb : s * s = b) :
    CFC.sqrt (diagonal (![a, b] : Fin 2 → ℝ)) = diagonal (![r, s] : Fin 2 → ℝ) := by
  have ha : 0 ≤ a := hra ▸ mul_self_nonneg r
  have hb : 0 ≤ b := hsb ▸ mul_self_nonneg s
  have hpsd_ab : (diagonal (![a, b] : Fin 2 → ℝ)).PosSemidef :=
    PosSemidef.diagonal fun i ↦ by fin_cases i <;> simp [ha, hb]
  have hpsd_rs : (diagonal (![r, s] : Fin 2 → ℝ)).PosSemidef :=
    PosSemidef.diagonal fun i ↦ by fin_cases i <;> simp [hr, hs]
  rw [CFC.sqrt_eq_iff _ _ hpsd_ab.nonneg hpsd_rs.nonneg, diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hra, hsb]

/-- **Concrete `2 × 2` positive-definite witness**: for `A = diagonal ![1, 4]` and
`B = diagonal ![9, 16]` on `Fin 2`, both `A` and `B` are positive definite, the squared
Bures–Wasserstein distance is `8`, and the Bures SDP over `scaledContractionBlockSet B` attains
its unique minimum `8` at `U = diagonal ![3, 4]` with `Uᵀ * U = B`. -/
theorem bures_sdp_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 4]
    let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![9, 16]
    let U_opt : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![3, 4]
    A.PosDef ∧
      B.PosDef ∧
      TauCeti.gaussianWassersteinSq 0 0 A B = 8 ∧
      IsLeast
        ((fun U : Matrix (Fin 2) (Fin 2) ℝ ↦ A.trace + B.trace - 2 * (CFC.sqrt A * U).trace) ''
          scaledContractionBlockSet B) 8 ∧
      U_opt ∈ scaledContractionBlockSet B ∧
      U_optᵀ * U_opt = B ∧
      (∀ U ∈ scaledContractionBlockSet B,
        A.trace + B.trace - 2 * (CFC.sqrt A * U).trace = 8 ↔ U = U_opt) := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 4]
  set B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![9, 16]
  set U_opt : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![3, 4]
  have hA : A.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hB : B.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hsqrtA : CFC.sqrt A = diagonal ![1, 2] :=
    sqrt_diagonal_fin_two (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hAB : CFC.sqrt A * B * CFC.sqrt A = diagonal ![9, 64] := by
    rw [hsqrtA, diagonal_mul_diagonal, diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [B]
  have hsqrtAB : CFC.sqrt (CFC.sqrt A * B * CFC.sqrt A) = diagonal ![3, 8] := by
    rw [hAB]
    exact sqrt_diagonal_fin_two (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hgw : TauCeti.gaussianWassersteinSq 0 0 A B = 8 := by
    rw [TauCeti.gaussianWassersteinSq_def, hsqrtAB]
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_add, A, B, trace_diagonal, Fin.sum_univ_two]
    norm_num
  have hU_sq : U_optᵀ * U_opt = B := by
    rw [diagonal_transpose, diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [U_opt, B]
  have hU_mem : U_opt ∈ scaledContractionBlockSet B := by
    rw [mem_scaledContractionBlockSet_iff_posSemidef_sub, hU_sq, sub_self]
    exact PosSemidef.zero
  have hU_val : A.trace + B.trace - 2 * (CFC.sqrt A * U_opt).trace = 8 := by
    rw [hsqrtA, show diagonal (![1, 2] : Fin 2 → ℝ) * U_opt = diagonal ![3, 8] by
      dsimp only [U_opt]; rw [diagonal_mul_diagonal]
      ext i j; fin_cases i <;> fin_cases j <;> norm_num]
    simp only [A, B, trace_diagonal, Fin.sum_univ_two]
    norm_num
  have hleast : IsLeast
      ((fun U : Matrix (Fin 2) (Fin 2) ℝ ↦ A.trace + B.trace - 2 * (CFC.sqrt A * U).trace) ''
        scaledContractionBlockSet B) 8 := by
    rw [← hgw]
    exact isLeast_bures_sdp_gaussianWassersteinSq hA.posSemidef hB.posSemidef
  obtain ⟨⟨U₁, ⟨hU₁_mem, hU₁_eq⟩, hU₁_uniq⟩, _⟩ := existsUnique_bures_sdp_minimizer_of_posDef hA hB
  refine ⟨hA, hB, hgw, hleast, hU_mem, hU_sq, fun U hU ↦ ?_⟩
  constructor
  · intro hEq
    have h1 := hU₁_uniq U ⟨hU, hEq.trans hgw.symm⟩
    have h2 := hU₁_uniq U_opt ⟨hU_mem, hU_val.trans hgw.symm⟩
    exact h1.trans h2.symm
  · rintro rfl
    exact hU_val

end FinTwoWitness

end Papers.arxiv_2303_03883

end
