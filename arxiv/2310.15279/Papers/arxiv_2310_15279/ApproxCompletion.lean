module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter J. Dukes, Kate Nimegeers,
   "The linear system for Sudoku and a fractional completion threshold",
   arXiv:2310.15279 (arXiv:2310.15279v3), https://arxiv.org/abs/2310.15279,
   DOI: https://doi.org/10.5802/alco.375. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_15279.ApproximateBoxes
public import Papers.arxiv_2310_15279.SpectralEigenvalues

import Papers.arxiv_2310_15279.PerturbationLemma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalized Polyomino Normal Systems and Repaired Section 7 Completion

Formalizes the generalized polyomino normal-system kernel projector, shifted system invertibility,
perturbation reduction, and sharp repaired Section 7 spectral-stability fractional completion
theorem for Dukes and Nimegeers (`arXiv:2310.15279v3`), under standard Lean axioms (the joint
non-vacuity witness on genuine 4-connected cages `box' ≠ sudokuBox` lives in
`ApproxCompletionWitness`):

- `kernelProjPolyomino` (`K_{box'}`): orthogonal projector onto `ker(M')` for any cage partition
  `box'`, with symmetry, idempotence, orthogonality to `M'` and `W'`, and `K_{box'} *ᵥ 1 = 0`.
- `shiftedPolyominoNormalMatrix` (`M' + η K_{box'}`): invertibility for all `η ≠ 0` and
  `(M' + η K_{box'}) *ᵥ 1 = 4 n • 1` for every valid cage partition `box'`.
- `polyominoKernelProjSub`, `hasFractionalPolyominoSudokuCompletion_of_residualNormal_sol`,
  `polyominoKPrime`, and `hasFractionalPolyominoSudokuCompletion_of_shifted_perturb`.
- `hasFractionalPolyominoSudokuCompletion_of_spectralStable`: sharp repaired Section 7 theorem
  giving `HasFractionalPolyominoSudokuCompletion box' S` under `(1 - δ)`-availability,
  `‖(M' + η K_{box'})⁻¹‖ ≤ C / n`, and `4 C δ + ‖K'_{box'}‖ ≤ 1 / 2`.

## Source correspondence

- Proposition 2.4 (`\label{prop:Kres-MG}`,
  `linear-sudoku-arxiv3.tex`, lines 574--600) and Lemma 2.5
  (`\label{lem:shift}`, lines 604--608), generalized to arbitrary cage partitions `box'`.
- Perturbation setup (`\label{lem:perturb}`, `linear-sudoku-arxiv3.tex`,
  lines 1488--1513) and Section 7 (`\label{sec:vars}`, Proposition 7.1, lines 1733--1739),
  repaired via spectral stability (`hasFractionalPolyominoSudokuCompletion_of_spectralStable`;
  joint non-vacuity witness in `ApproxCompletionWitness`).
-/

public section

namespace Papers.arxiv_2310_15279

open scoped Matrix Matrix.Norms.Operator

/-! ### Part 1: Kernel orthogonal projector `kernelProjPolyomino` for arbitrary `box'` -/

/-- Orthogonal projection matrix `K_{box'}` onto `ker(polyominoNormalMatrix box')` with respect
to the standard Euclidean inner product on `SudokuEdge h w → ℝ`. -/
noncomputable def kernelProjPolyomino {h w : ℕ}
    (box' : Fin (h * w) → Fin (h * w) → Fin (h * w)) :
    Matrix (SudokuEdge h w) (SudokuEdge h w) ℝ :=
  Matrix.toEuclideanLin.symm
    (LinearMap.ker (polyominoNormalMatrix box').toEuclideanLin).starProjection.toLinearMap

/-- Definitional expansion of `kernelProjPolyomino`. -/
lemma kernelProjPolyomino_def {h w : ℕ}
    (box' : Fin (h * w) → Fin (h * w) → Fin (h * w)) :
    kernelProjPolyomino box' =
      Matrix.toEuclideanLin.symm
        (LinearMap.ker (polyominoNormalMatrix box').toEuclideanLin).starProjection.toLinearMap :=
  by rfl

private lemma toEuclideanLin_kernelProjPolyomino {h w : ℕ}
    (box' : Fin (h * w) → Fin (h * w) → Fin (h * w)) :
    (kernelProjPolyomino box').toEuclideanLin =
      (LinearMap.ker (polyominoNormalMatrix box').toEuclideanLin).starProjection.toLinearMap :=
  Matrix.toEuclideanLin.apply_symm_apply _

private lemma kernelProjPolyomino_mulVec_toLp {h w : ℕ}
    (box' : Fin (h * w) → Fin (h * w) → Fin (h * w)) (v : SudokuEdge h w → ℝ) :
    WithLp.toLp 2 (kernelProjPolyomino box' *ᵥ v) =
      (LinearMap.ker (polyominoNormalMatrix box').toEuclideanLin).starProjection
        (WithLp.toLp 2 v) := by
  simpa [Matrix.toLpLin_apply] using congrArg
    (fun f : EuclideanSpace ℝ (SudokuEdge h w) →ₗ[ℝ] _ ↦ f (WithLp.toLp 2 v))
    (toEuclideanLin_kernelProjPolyomino box')

/-- `kernelProjPolyomino box'` is symmetric. -/
@[simp] theorem transpose_kernelProjPolyomino {h w : ℕ}
    (box' : Fin (h * w) → Fin (h * w) → Fin (h * w)) :
    (kernelProjPolyomino box')ᵀ = kernelProjPolyomino box' := by
  apply Matrix.toEuclideanLin.injective
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, toEuclideanLin_kernelProjPolyomino]
  refine LinearMap.ext fun x ↦ ?_
  have hsa :=
    isSelfAdjoint_starProjection (LinearMap.ker (polyominoNormalMatrix box').toEuclideanLin)
  have hadj : LinearMap.adjoint
      (LinearMap.ker (polyominoNormalMatrix box').toEuclideanLin).starProjection.toLinearMap =
      ((star (LinearMap.ker (polyominoNormalMatrix box').toEuclideanLin).starProjection :
        EuclideanSpace ℝ (SudokuEdge h w) →L[ℝ] _).toLinearMap) := rfl
  rw [hadj, hsa.star_eq]

/-- `kernelProjPolyomino box'` is idempotent. -/
@[simp] theorem kernelProjPolyomino_mul_self {h w : ℕ}
    (box' : Fin (h * w) → Fin (h * w) → Fin (h * w)) :
    kernelProjPolyomino box' * kernelProjPolyomino box' = kernelProjPolyomino box' := by
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toLpLin_mul_same, toEuclideanLin_kernelProjPolyomino]
  exact LinearMap.ext fun x ↦
    Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ x)

/-- `kernelProjPolyomino box'` fixes a vector `v` if and only if `v ∈ ker(M')`. -/
theorem kernelProjPolyomino_mulVec_eq_self_iff {h w : ℕ}
    {box' : Fin (h * w) → Fin (h * w) → Fin (h * w)} {v : SudokuEdge h w → ℝ} :
    kernelProjPolyomino box' *ᵥ v = v ↔ polyominoNormalMatrix box' *ᵥ v = 0 := by
  have h1 : kernelProjPolyomino box' *ᵥ v = v ↔
      (LinearMap.ker (polyominoNormalMatrix box').toEuclideanLin).starProjection
        (WithLp.toLp 2 v) = WithLp.toLp 2 v := by
    rw [← kernelProjPolyomino_mulVec_toLp]
    exact ⟨congrArg (WithLp.toLp 2), congrArg WithLp.ofLp⟩
  rw [h1, Submodule.starProjection_eq_self_iff, LinearMap.mem_ker]
  exact ⟨fun h0 ↦ by simpa [Matrix.toLpLin_apply] using congrArg WithLp.ofLp h0,
    fun h0 ↦ by rw [Matrix.toLpLin_apply]; simp [h0]⟩

/-- Orthogonality `M' * K_{box'} = 0`. -/
@[simp] theorem polyominoNormalMatrix_mul_kernelProjPolyomino {h w : ℕ}
    (box' : Fin (h * w) → Fin (h * w) → Fin (h * w)) :
    polyominoNormalMatrix box' * kernelProjPolyomino box' = 0 := by
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toLpLin_mul_same, toEuclideanLin_kernelProjPolyomino, map_zero]
  exact LinearMap.ext fun x ↦ LinearMap.mem_ker.mp
    (Submodule.starProjection_apply_mem
      (LinearMap.ker (polyominoNormalMatrix box').toEuclideanLin) x)

/-- Orthogonality `K_{box'} * M' = 0`. -/
@[simp] theorem kernelProjPolyomino_mul_polyominoNormalMatrix {h w : ℕ}
    (box' : Fin (h * w) → Fin (h * w) → Fin (h * w)) :
    kernelProjPolyomino box' * polyominoNormalMatrix box' = 0 := by
  rw [← Matrix.transpose_inj, Matrix.transpose_mul, transpose_polyominoNormalMatrix,
    transpose_kernelProjPolyomino, polyominoNormalMatrix_mul_kernelProjPolyomino,
    Matrix.transpose_zero]

/-- Orthogonality `K_{box'} * W' = 0`. -/
@[simp] theorem kernelProjPolyomino_mul_polyominoTileIncidenceMatrix {h w : ℕ}
    (box' : Fin (h * w) → Fin (h * w) → Fin (h * w)) :
    kernelProjPolyomino box' * polyominoTileIncidenceMatrix box' = 0 := by
  let A := kernelProjPolyomino box' * polyominoTileIncidenceMatrix box'
  have hAA : A * Aᵀ = 0 := by
    calc A * Aᵀ
        = kernelProjPolyomino box' *
            (polyominoTileIncidenceMatrix box' * (polyominoTileIncidenceMatrix box')ᵀ) *
            (kernelProjPolyomino box')ᵀ := by
          simp only [A, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (kernelProjPolyomino box' * polyominoNormalMatrix box') *
            kernelProjPolyomino box' := by
          rw [← polyominoNormalMatrix_def, transpose_kernelProjPolyomino]
      _ = 0 := by rw [kernelProjPolyomino_mul_polyominoNormalMatrix, Matrix.zero_mul]
  ext e t
  have hdiag : (A * Aᵀ) e e = 0 := by rw [hAA, Matrix.zero_apply]
  rw [Matrix.mul_apply] at hdiag
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦ by
    rw [Matrix.transpose_apply]; exact mul_self_nonneg (A e s)).mp hdiag t (Finset.mem_univ t)
  rwa [Matrix.transpose_apply, mul_self_eq_zero] at hzero

/-- On `sudokuBox`, `kernelProjPolyomino` coincides with `kernelProj`. -/
@[simp] theorem kernelProjPolyomino_sudokuBox (h w : ℕ) :
    kernelProjPolyomino (sudokuBox (h := h) (w := w)) = kernelProj h w := by
  have hW : polyominoTileIncidenceMatrix (sudokuBox (h := h) (w := w)) =
      tileIncidenceMatrix h w := by
    ext e t; simp [polyominoTileIncidenceMatrix_apply, tileIncidenceMatrix_apply]
  refine eq_kernelProj_of_mul_tileIncidence_zero_and_fixes_ker _ ?_ fun v hv ↦ ?_
  · rw [← hW]; exact kernelProjPolyomino_mul_polyominoTileIncidenceMatrix _
  · exact kernelProjPolyomino_mulVec_eq_self_iff.mpr (by
      rw [polyominoNormalMatrix_sudokuBox]; exact hv)

/-- Every edge belongs to `h * w` tiles under any valid cage partition `box'`, so
`W' *ᵥ 1 = (h * w) • 1`. -/
theorem polyominoTileIncidenceMatrix_mulVec_ones {h w : ℕ}
    {box' : Fin (h * w) → Fin (h * w) → Fin (h * w)} (hvalid : IsValidBoxPartition box') :
    polyominoTileIncidenceMatrix box' *ᵥ 1 = (h * w : ℝ) • 1 := by
  ext e
  have hdiag := polyominoNormalMatrix_diag hvalid e
  rw [polyominoNormalMatrix_def, Matrix.mul_apply] at hdiag
  rw [Matrix.mulVec, dotProduct, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, ← hdiag]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases ht : e ∈ polyominoTileEdges box' t <;>
    simp [Matrix.transpose_apply, polyominoTileIncidenceMatrix_apply, ht]

/-- Under any valid cage partition `box'`, `M' *ᵥ 1 = (4 * (h * w)) • 1`. -/
theorem polyominoNormalMatrix_mulVec_ones {h w : ℕ}
    {box' : Fin (h * w) → Fin (h * w) → Fin (h * w)} (hvalid : IsValidBoxPartition box') :
    polyominoNormalMatrix box' *ᵥ 1 = (4 * (h * w : ℝ)) • 1 := by
  have hW't : (polyominoTileIncidenceMatrix box')ᵀ *ᵥ 1 = (4 : ℝ) • 1 := by
    ext t
    rw [transpose_polyominoTileIncidenceMatrix_mulVec_apply]
    simp only [Pi.one_apply, Pi.smul_apply, smul_eq_mul, mul_one]; norm_num
  rw [polyominoNormalMatrix_def, ← Matrix.mulVec_mulVec, hW't, Matrix.mulVec_smul,
    polyominoTileIncidenceMatrix_mulVec_ones hvalid, smul_smul]

/-- For any valid cage partition `box'`, the all-ones vector is orthogonal to `ker(M')`, so
`K_{box'} *ᵥ 1 = 0`. -/
theorem kernelProjPolyomino_mulVec_ones {h w : ℕ}
    {box' : Fin (h * w) → Fin (h * w) → Fin (h * w)} (hvalid : IsValidBoxPartition box') :
    kernelProjPolyomino box' *ᵥ 1 = 0 := by
  by_cases hn : h * w = 0
  · ext e; cases e <;> exact Fin.elim0 (hn ▸ ‹_›)
  · have hn' : (h * w : ℝ) ≠ 0 := by exact_mod_cast hn
    have hsmul : (h * w : ℝ) • (kernelProjPolyomino box' *ᵥ 1) = 0 := by
      rw [← Matrix.mulVec_smul, ← polyominoTileIncidenceMatrix_mulVec_ones hvalid,
        Matrix.mulVec_mulVec, kernelProjPolyomino_mul_polyominoTileIncidenceMatrix,
        Matrix.zero_mulVec]
    exact (smul_eq_zero.mp hsmul).resolve_left hn'

/-! ### Part 2: Shifted polyomino normal matrix `shiftedPolyominoNormalMatrix` -/

/-- Shifted polyomino normal matrix `A' = M' + η K_{box'}` for cage partition `box'` and shift
`η`. -/
noncomputable def shiftedPolyominoNormalMatrix {h w : ℕ}
    (box' : Fin (h * w) → Fin (h * w) → Fin (h * w)) (η : ℝ) :
    Matrix (SudokuEdge h w) (SudokuEdge h w) ℝ :=
  polyominoNormalMatrix box' + η • kernelProjPolyomino box'

/-- Definitional expansion of `shiftedPolyominoNormalMatrix`. -/
lemma shiftedPolyominoNormalMatrix_def {h w : ℕ}
    (box' : Fin (h * w) → Fin (h * w) → Fin (h * w)) (η : ℝ) :
    shiftedPolyominoNormalMatrix box' η =
      polyominoNormalMatrix box' + η • kernelProjPolyomino box' := by rfl

/-- On `sudokuBox`, `shiftedPolyominoNormalMatrix` coincides with `shiftedNormalMatrix`. -/
@[simp] theorem shiftedPolyominoNormalMatrix_sudokuBox (h w : ℕ) (η : ℝ) :
    shiftedPolyominoNormalMatrix (sudokuBox (h := h) (w := w)) η = shiftedNormalMatrix h w η := by
  rw [shiftedPolyominoNormalMatrix_def, shiftedNormalMatrix_def,
    polyominoNormalMatrix_sudokuBox, kernelProjPolyomino_sudokuBox]

/-- `shiftedPolyominoNormalMatrix box' η` is symmetric. -/
@[simp] theorem transpose_shiftedPolyominoNormalMatrix {h w : ℕ}
    (box' : Fin (h * w) → Fin (h * w) → Fin (h * w)) (η : ℝ) :
    (shiftedPolyominoNormalMatrix box' η)ᵀ = shiftedPolyominoNormalMatrix box' η := by
  rw [shiftedPolyominoNormalMatrix_def, Matrix.transpose_add, Matrix.transpose_smul,
    transpose_polyominoNormalMatrix, transpose_kernelProjPolyomino]

/-- For every cage partition `box'` and every `η ≠ 0`, `M' + η K_{box'}` is invertible. -/
theorem isUnit_shiftedPolyominoNormalMatrix {h w : ℕ}
    (box' : Fin (h * w) → Fin (h * w) → Fin (h * w)) {η : ℝ} (hη : η ≠ 0) :
    IsUnit (shiftedPolyominoNormalMatrix box' η) := by
  let A := shiftedPolyominoNormalMatrix box' η
  have hinj : Function.Injective (Matrix.toLin' A) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have hv0 : A *ᵥ v = 0 := hv
    have hKv : kernelProjPolyomino box' *ᵥ v = 0 := by
      have h1 := congrArg (kernelProjPolyomino box' *ᵥ ·) hv0
      rw [show A = polyominoNormalMatrix box' + η • kernelProjPolyomino box' from
          shiftedPolyominoNormalMatrix_def box' η, Matrix.add_mulVec, Matrix.mulVec_add,
        Matrix.mulVec_mulVec, kernelProjPolyomino_mul_polyominoNormalMatrix, Matrix.zero_mulVec,
        zero_add, Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        kernelProjPolyomino_mul_self, Matrix.mulVec_zero] at h1
      exact (smul_eq_zero.mp h1).resolve_left hη
    have hMv : polyominoNormalMatrix box' *ᵥ v = 0 := by
      rw [show A = polyominoNormalMatrix box' + η • kernelProjPolyomino box' from
          shiftedPolyominoNormalMatrix_def box' η, Matrix.add_mulVec, Matrix.smul_mulVec, hKv,
        smul_zero, add_zero] at hv0
      exact hv0
    exact (kernelProjPolyomino_mulVec_eq_self_iff.mpr hMv).symm.trans hKv
  let e : (SudokuEdge h w → ℝ) ≃ₗ[ℝ] (SudokuEdge h w → ℝ) :=
    LinearEquiv.ofInjectiveEndo (Matrix.toLin' A) hinj
  let B : Matrix (SudokuEdge h w) (SudokuEdge h w) ℝ := Matrix.toLin'.symm e.symm.toLinearMap
  have hAB : A * B = 1 := Matrix.toLin'.injective <| by
    rw [Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'.apply_symm_apply]
    exact LinearMap.ext fun x ↦ e.apply_symm_apply x
  have hBA : B * A = 1 := Matrix.toLin'.injective <| by
    rw [Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'.apply_symm_apply]
    exact LinearMap.ext fun x ↦ e.symm_apply_apply x
  exact ⟨⟨A, B, hAB, hBA⟩, rfl⟩

/-- Under any valid cage partition `box'`, `(M' + η K_{box'}) *ᵥ 1 = (4 * (h * w)) • 1`. -/
theorem shiftedPolyominoNormalMatrix_mulVec_ones {h w : ℕ}
    {box' : Fin (h * w) → Fin (h * w) → Fin (h * w)} (hvalid : IsValidBoxPartition box')
    (η : ℝ) :
    shiftedPolyominoNormalMatrix box' η *ᵥ 1 = (4 * (h * w : ℝ)) • 1 := by
  rw [shiftedPolyominoNormalMatrix_def, Matrix.add_mulVec, polyominoNormalMatrix_mulVec_ones hvalid,
    Matrix.smul_mulVec, kernelProjPolyomino_mulVec_ones hvalid, smul_zero, add_zero]

/-! ### Part 3: Restricted projector, Prop 2.4, `polyominoKPrime`, and perturbation reduction -/

/-- Principal submatrix `K_{box'}[S]` restricted to `polyominoResidualEdgeFinset box' S`. -/
noncomputable def polyominoKernelProjSub {h w : ℕ}
    (box' : Fin (h * w) → Fin (h * w) → Fin (h * w))
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) :
    Matrix (polyominoResidualEdgeFinset box' S) (polyominoResidualEdgeFinset box' S) ℝ :=
  (kernelProjPolyomino box').submatrix Subtype.val Subtype.val

/-- Definitional expansion of `polyominoKernelProjSub`. -/
lemma polyominoKernelProjSub_def {h w : ℕ}
    (box' : Fin (h * w) → Fin (h * w) → Fin (h * w))
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) :
    polyominoKernelProjSub box' S =
      (kernelProjPolyomino box').submatrix Subtype.val Subtype.val := by rfl

/-- Entrywise evaluation of `polyominoKernelProjSub`. -/
@[grind =] lemma polyominoKernelProjSub_apply {h w : ℕ}
    (box' : Fin (h * w) → Fin (h * w) → Fin (h * w))
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w)))
    (e f : polyominoResidualEdgeFinset box' S) :
    polyominoKernelProjSub box' S e f = kernelProjPolyomino box' e.1 f.1 := by rfl

/-- `polyominoKernelProjSub box' S` is symmetric. -/
@[simp] theorem transpose_polyominoKernelProjSub {h w : ℕ}
    (box' : Fin (h * w) → Fin (h * w) → Fin (h * w))
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) :
    (polyominoKernelProjSub box' S)ᵀ = polyominoKernelProjSub box' S := by
  ext e f
  rw [Matrix.transpose_apply, polyominoKernelProjSub_apply, polyominoKernelProjSub_apply,
    ← Matrix.transpose_apply (kernelProjPolyomino box'), transpose_kernelProjPolyomino]

/-- `polyominoResidualNormalMatrix box' S` is symmetric. -/
@[simp] theorem transpose_polyominoResidualNormalMatrix {h w : ℕ}
    (box' : Fin (h * w) → Fin (h * w) → Fin (h * w))
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) :
    (polyominoResidualNormalMatrix box' S)ᵀ = polyominoResidualNormalMatrix box' S := by
  rw [polyominoResidualNormalMatrix_def, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- For any valid cage partition `box'` and partial polyomino Sudoku `S`,
`K_{box'}[S] *ᵥ 1 = 0`. -/
theorem polyominoKernelProjSub_mulVec_ones {h w : ℕ}
    {box' : Fin (h * w) → Fin (h * w) → Fin (h * w)} (hvalid : IsValidBoxPartition box')
    {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))}
    (hS : IsPartialPolyominoSudoku box' S) :
    polyominoKernelProjSub box' S *ᵥ 1 = 0 := by
  rcases isPartialPolyominoSudoku_iff.mp hS with ⟨hPLS, hBoxInj⟩
  rcases isPartialLatinSquare_iff.mp hPLS with ⟨hRowInj, hColInj⟩
  let indS : SudokuEdge h w → ℝ := fun f ↦ if f ∈ polyominoResidualEdgeFinset box' S then 1 else 0
  let xFilled : SudokuTile h w → ℝ := fun t ↦ if S t.1 t.2.1 = some t.2.2 then 1 else 0
  have hfilled : polyominoTileIncidenceMatrix box' *ᵥ xFilled = 1 - indS := by
    ext f; rw [Matrix.mulVec, dotProduct, Pi.sub_apply, Pi.one_apply]
    simp only [polyominoTileIncidenceMatrix_apply, xFilled, indS,
      mem_polyominoResidualEdgeFinset_iff]
    let F := Finset.univ.filter fun t : SudokuTile h w ↦
      f ∈ polyominoTileEdges box' t ∧ S t.1 t.2.1 = some t.2.2
    have hcard : (∑ t : SudokuTile h w, (if f ∈ polyominoTileEdges box' t then (1 : ℝ) else 0) *
          (if S t.1 t.2.1 = some t.2.2 then 1 else 0)) = (F.card : ℝ) := by
      rw [Finset.card_filter]; push_cast; refine Finset.sum_congr rfl fun t _ ↦ ?_
      by_cases h1 : f ∈ polyominoTileEdges box' t <;>
        by_cases h2 : S t.1 t.2.1 = some t.2.2 <;> simp [h1, h2]
    rw [hcard]
    have hnot : ∀ t ∈ F, ¬ polyominoIsResidualEdge box' S f := by
      rintro ⟨r, c, s⟩ hm hres
      rcases mem_polyominoTileEdges_iff.mp (Finset.mem_filter.mp hm).2.1 with
        rfl | rfl | rfl | rfl
      · exact Option.some_ne_none s ((Finset.mem_filter.mp hm).2.2.symm.trans hres)
      · exact hres c (Finset.mem_filter.mp hm).2.2
      · exact hres r (Finset.mem_filter.mp hm).2.2
      · exact hres (r, c) (mem_boxCells'_iff.mpr rfl) (Finset.mem_filter.mp hm).2.2
    by_cases hres : polyominoIsResidualEdge box' S f
    · rw [Finset.eq_empty_of_forall_notMem fun t ht ↦ hnot t ht hres]; simp [hres]
    · have hne : F.Nonempty := by
        rcases f with ⟨i, j⟩ | ⟨i, k⟩ | ⟨j, k⟩ | ⟨ℓ, k⟩
        · obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp hres
          exact ⟨(i, j, s), by simp [F, hs]⟩
        · simp only [polyominoIsResidualEdge_rs, not_forall, Decidable.not_not] at hres
          rcases hres with ⟨j, hj⟩; exact ⟨(i, j, k), by simp [F, hj]⟩
        · simp only [polyominoIsResidualEdge_cs, not_forall, Decidable.not_not] at hres
          rcases hres with ⟨i, hi⟩; exact ⟨(i, j, k), by simp [F, hi]⟩
        · simp only [polyominoIsResidualEdge_bs, not_forall, Decidable.not_not] at hres
          rcases hres with ⟨⟨i, j⟩, hp, hij⟩
          exact ⟨(i, j, k), by simp [F, mem_boxCells'_iff.mp hp, hij]⟩
      have hle1 : F.card ≤ 1 := Finset.card_le_one.mpr fun ⟨r₁, c₁, s₁⟩ hm₁ ⟨r₂, c₂, s₂⟩ hm₂ ↦ by
        rcases (Finset.mem_filter.mp hm₁).2, (Finset.mem_filter.mp hm₂).2 with
          ⟨⟨he₁, hs₁⟩, he₂, hs₂⟩
        rcases f with ⟨i, j⟩ | ⟨i, k⟩ | ⟨j, k⟩ | ⟨ℓ, k⟩
        · simp only [mem_polyominoTileEdges_iff, SudokuEdge.rc.injEq, reduceCtorEq,
            or_false] at he₁ he₂
          rcases he₁, he₂ with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
          exact Prod.ext rfl (Prod.ext rfl (Option.some.inj (hs₁.symm.trans hs₂)))
        · simp only [mem_polyominoTileEdges_iff, SudokuEdge.rs.injEq, reduceCtorEq, false_or,
            or_false] at he₁ he₂
          rcases he₁, he₂ with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
          exact Prod.ext rfl (Prod.ext (hRowInj i c₁ c₂ k hs₁ hs₂) rfl)
        · simp only [mem_polyominoTileEdges_iff, SudokuEdge.cs.injEq, reduceCtorEq, false_or,
            or_false] at he₁ he₂
          rcases he₁, he₂ with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
          exact Prod.ext (hColInj j r₁ r₂ k hs₁ hs₂) rfl
        · simp only [mem_polyominoTileEdges_iff, SudokuEdge.bs.injEq, reduceCtorEq,
            false_or] at he₁ he₂
          rcases he₁, he₂ with ⟨⟨hb₁, rfl⟩, hb₂, rfl⟩
          have heq := hBoxInj r₁ c₁ r₂ c₂ k (hb₁.symm.trans hb₂) hs₁ hs₂
          exact Prod.ext heq.1 (Prod.ext heq.2 rfl)
      rw [Nat.le_antisymm hle1 hne.card_pos]; simp [hres]
  have hKindS : kernelProjPolyomino box' *ᵥ indS = 0 := by
    have h1 : indS = 1 - polyominoTileIncidenceMatrix box' *ᵥ xFilled := by
      rw [hfilled, sub_sub_cancel]
    rw [h1, Matrix.mulVec_sub, kernelProjPolyomino_mulVec_ones hvalid, Matrix.mulVec_mulVec,
      kernelProjPolyomino_mul_polyominoTileIncidenceMatrix, Matrix.zero_mulVec, sub_zero]
  ext e
  have he : (polyominoKernelProjSub box' S *ᵥ 1) e = (kernelProjPolyomino box' *ᵥ indS) e.1 := by
    rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
    simp only [polyominoKernelProjSub_apply, Pi.one_apply, mul_one, indS, mul_ite, mul_zero]
    rw [Finset.sum_coe_sort (polyominoResidualEdgeFinset box' S)
      (fun f ↦ kernelProjPolyomino box' e.1 f), ← Finset.sum_filter]
    congr 1; ext f; simp
  rw [he, hKindS, Pi.zero_apply, Pi.zero_apply]

/-- Orthogonality `K_{box'}[S] * M_S = 0` on residual edges. -/
@[simp] theorem polyominoKernelProjSub_mul_polyominoResidualNormalMatrix {h w : ℕ}
    (box' : Fin (h * w) → Fin (h * w) → Fin (h * w))
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) :
    polyominoKernelProjSub box' S * polyominoResidualNormalMatrix box' S = 0 := by
  have hKW : polyominoKernelProjSub box' S * polyominoResidualIncidenceMatrix box' S = 0 := by
    ext e s; rw [Matrix.zero_apply, Matrix.mul_apply]
    have hs : (∑ f : polyominoResidualEdgeFinset box' S,
          polyominoKernelProjSub box' S e f * polyominoResidualIncidenceMatrix box' S f s) =
        ∑ f : SudokuEdge h w,
          kernelProjPolyomino box' e.1 f * polyominoTileIncidenceMatrix box' f s.1 := by
      simp only [polyominoKernelProjSub_apply, polyominoResidualIncidenceMatrix_apply,
        polyominoTileIncidenceMatrix_apply]
      rw [Finset.sum_coe_sort (polyominoResidualEdgeFinset box' S)
        (fun f ↦ kernelProjPolyomino box' e.1 f *
          if f ∈ polyominoTileEdges box' s.1 then (1 : ℝ) else 0)]
      refine Finset.sum_subset (Finset.subset_univ _) fun f _ hf ↦ ?_
      simp [show f ∉ polyominoTileEdges box' s.1 from
        fun hm ↦ hf ((mem_polyominoAvailTiles_iff.mp s.2) hm)]
    rw [hs, ← Matrix.mul_apply, kernelProjPolyomino_mul_polyominoTileIncidenceMatrix,
      Matrix.zero_apply]
  rw [polyominoResidualNormalMatrix_def, ← Matrix.mul_assoc, hKW, Matrix.zero_mul]

/-- Orthogonality `M_S * K_{box'}[S] = 0` on residual edges. -/
@[simp] theorem polyominoResidualNormalMatrix_mul_polyominoKernelProjSub {h w : ℕ}
    (box' : Fin (h * w) → Fin (h * w) → Fin (h * w))
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) :
    polyominoResidualNormalMatrix box' S * polyominoKernelProjSub box' S = 0 := by
  rw [← Matrix.transpose_inj, Matrix.transpose_mul, transpose_polyominoKernelProjSub,
    transpose_polyominoResidualNormalMatrix,
    polyominoKernelProjSub_mul_polyominoResidualNormalMatrix, Matrix.transpose_zero]

private lemma sum_polyominoTileEdges_eq {h w : ℕ}
    (box' : Fin (h * w) → Fin (h * w) → Fin (h * w)) (g : SudokuTile h w → ℝ) :
    (∀ i j, ∑ t : SudokuTile h w, (if .rc i j ∈ polyominoTileEdges box' t then g t else 0) =
      ∑ k, g (i, j, k)) ∧
    (∀ i k, ∑ t : SudokuTile h w, (if .rs i k ∈ polyominoTileEdges box' t then g t else 0) =
      ∑ j, g (i, j, k)) ∧
    (∀ j k, ∑ t : SudokuTile h w, (if .cs j k ∈ polyominoTileEdges box' t then g t else 0) =
      ∑ i, g (i, j, k)) ∧
    (∀ ℓ k, ∑ t : SudokuTile h w, (if .bs ℓ k ∈ polyominoTileEdges box' t then g t else 0) =
      ∑ p ∈ boxCells' box' ℓ, g (p.1, p.2, k)) := by
  refine ⟨fun i j ↦ ?_, fun i k ↦ ?_, fun j k ↦ ?_, fun ℓ k ↦ ?_⟩
  · rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type, show ∀ i' j' k',
      (.rc i j ∈ polyominoTileEdges box' (i', j', k') ↔ i' = i ∧ j' = j) by simp [eq_comm],
      ite_and]; simp
  · rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type, show ∀ i' j' k',
      (.rs i k ∈ polyominoTileEdges box' (i', j', k') ↔ i' = i ∧ k' = k) by simp [eq_comm],
      ite_and]; simp
  · rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type, show ∀ i' j' k',
      (.cs j k ∈ polyominoTileEdges box' (i', j', k') ↔ j' = j ∧ k' = k) by simp [eq_comm],
      ite_and]; simp
  · calc ∑ t : SudokuTile h w, (if .bs ℓ k ∈ polyominoTileEdges box' t then g t else 0)
        = ∑ i, ∑ j, ∑ k', (if box' i j = ℓ ∧ k' = k then g (i, j, k') else 0) := by
          rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type, show ∀ i' j' k',
            (.bs ℓ k ∈ polyominoTileEdges box' (i', j', k') ↔ box' i' j' = ℓ ∧ k' = k) by
              simp [eq_comm]]
      _ = ∑ i, ∑ j, (if box' i j = ℓ then g (i, j, k) else 0) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            by_cases hb : box' i j = ℓ <;> simp [hb]
      _ = ∑ p ∈ boxCells' box' ℓ, g (p.1, p.2, k) := by
          rw [← Fintype.sum_prod_type', boxCells'_def, Finset.sum_filter]

private lemma ne_some_of_mem_polyominoTileEdges_of_residual {h w : ℕ}
    {box' : Fin (h * w) → Fin (h * w) → Fin (h * w)}
    {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))} {e : SudokuEdge h w}
    (he : e ∈ polyominoResidualEdgeFinset box' S) {t : SudokuTile h w}
    (ht : e ∈ polyominoTileEdges box' t) : S t.1 t.2.1 ≠ some t.2.2 := fun hs ↦ by
  rw [mem_polyominoResidualEdgeFinset_iff] at he
  rcases mem_polyominoTileEdges_iff.mp ht with rfl | rfl | rfl | rfl
  · rw [polyominoIsResidualEdge_rc] at he; simp [he] at hs
  · exact (polyominoIsResidualEdge_rs _ _ |>.mp he) t.2.1 hs
  · exact (polyominoIsResidualEdge_cs _ _ |>.mp he) t.1 hs
  · exact (polyominoIsResidualEdge_bs _ _ |>.mp he) (t.1, t.2.1) (mem_boxCells'_iff.mpr rfl) hs

/-- Any entrywise nonnegative solution `x` to the polyomino residual incidence system
`W_S *ᵥ x = 1` yields a fractional polyomino Sudoku completion of `S`. -/
theorem hasFractionalPolyominoSudokuCompletion_of_residualIncidence_sol {h w : ℕ}
    {box' : Fin (h * w) → Fin (h * w) → Fin (h * w)}
    {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))}
    (hS : IsPartialPolyominoSudoku box' S)
    {x : polyominoAvailTiles box' S → ℝ} (hx_nonneg : ∀ t, 0 ≤ x t)
    (hx_eq : polyominoResidualIncidenceMatrix box' S *ᵥ x = 1) :
    HasFractionalPolyominoSudokuCompletion box' S := by
  classical
  rw [hasFractionalPolyominoSudokuCompletion_iff]
  have hPL := isPartialLatinSquare_iff.mp (isPartialPolyominoSudoku_iff.mp hS).1
  have hbox_inj := (isPartialPolyominoSudoku_iff.mp hS).2
  let xExt : SudokuTile h w → ℝ :=
    fun t ↦ if ht : t ∈ polyominoAvailTiles box' S then x ⟨t, ht⟩ else 0
  have hxExt_neg : ∀ {t}, t ∉ polyominoAvailTiles box' S → xExt t = 0 := fun hnot ↦
    dite_eq_right_iff.mpr fun ht ↦ (hnot ht).elim
  let f : Fin (h * w) → Fin (h * w) → Fin (h * w) → ℝ := fun i j k ↦
    if S i j = some k then 1 else xExt (i, j, k)
  have hf_nonneg : ∀ i j k, 0 ≤ f i j k := fun i j k ↦ by
    dsimp only [f, xExt]; split_ifs with _ ht <;> [norm_num; exact hx_nonneg ⟨_, ht⟩; norm_num]
  have hres_sum : ∀ e ∈ polyominoResidualEdgeFinset box' S,
      ∑ t : SudokuTile h w, (if e ∈ polyominoTileEdges box' t then xExt t else 0) = 1 :=
    fun e he ↦ by
      have hrow_e : ∑ t : polyominoAvailTiles box' S,
          (if e ∈ polyominoTileEdges box' t.1 then x t else 0) = 1 := by
        simpa [Matrix.mulVec, dotProduct, polyominoResidualIncidenceMatrix_apply] using
          congrFun hx_eq ⟨e, he⟩
      rw [← Finset.sum_subset (Finset.subset_univ (polyominoAvailTiles box' S))
        fun _ _ hnot ↦ by rw [hxExt_neg hnot, ite_self],
        ← Finset.sum_coe_sort (polyominoAvailTiles box' S)]
      exact (Finset.sum_congr rfl fun ⟨t, ht⟩ _ ↦ by
        rw [show xExt t = x ⟨t, ht⟩ by dsimp only [xExt]; split_ifs; rfl]).trans hrow_e
  have hline : ∀ {α : Type} [DecidableEq α] (emb : α → SudokuTile h w) (U : Finset α)
      (e : SudokuEdge h w),
      (∑ a ∈ U, xExt (emb a) =
        ∑ t : SudokuTile h w, if e ∈ polyominoTileEdges box' t then xExt t else 0) →
      (∀ a ∈ U, e ∈ polyominoTileEdges box' (emb a)) →
      (e ∉ polyominoResidualEdgeFinset box' S →
        ∃! a, a ∈ U ∧ S (emb a).1 (emb a).2.1 = some (emb a).2.2) →
      ∑ a ∈ U, f (emb a).1 (emb a).2.1 (emb a).2.2 = 1 := by
    intro α _ emb U e hsum hemb huniq
    by_cases he : e ∈ polyominoResidualEdgeFinset box' S
    · rw [Finset.sum_congr rfl fun a ha ↦ (by
        simp [f, ne_some_of_mem_polyominoTileEdges_of_residual he (hemb a ha)] :
        f (emb a).1 (emb a).2.1 (emb a).2.2 = xExt (emb a))]
      exact hsum.trans (hres_sum e he)
    · obtain ⟨a₀, ⟨ha₀U, ha₀S⟩, hun⟩ := huniq he
      have hc : ∀ a ∈ U, f (emb a).1 (emb a).2.1 (emb a).2.2 = if a = a₀ then 1 else 0 :=
        fun a ha ↦ by
          have hnot_av : emb a ∉ polyominoAvailTiles box' S := fun ht ↦
            he (mem_polyominoAvailTiles_iff.mp ht (hemb a ha))
          by_cases haeq : a = a₀
          · subst haeq; simp [f, ha₀S]
          · have hne : S (emb a).1 (emb a).2.1 ≠ some (emb a).2.2 :=
              fun hs ↦ haeq (hun a ⟨ha, hs⟩)
            simp [f, hne, hxExt_neg hnot_av, haeq]
      rw [Finset.sum_congr rfl hc, Finset.sum_ite_eq' U a₀, ite_eq_left_iff.mpr (absurd ha₀U)]
  rcases sum_polyominoTileEdges_eq box' xExt with ⟨hrc_sum, hrs_sum, hcs_sum, hbs_sum⟩
  have hcell : ∀ i j, ∑ k, f i j k = 1 := fun i j ↦
    hline (fun k ↦ (i, j, k)) Finset.univ (.rc i j) (hrc_sum i j).symm (by simp) fun he ↦ by
      obtain ⟨k₀, hk₀⟩ := Option.ne_none_iff_exists'.mp (by simpa using he)
      exact ⟨k₀, ⟨Finset.mem_univ _, hk₀⟩, fun _ ⟨_, hs⟩ ↦ Option.some.inj (hs.symm.trans hk₀)⟩
  have hrow : ∀ i k, ∑ j, f i j k = 1 := fun i k ↦
    hline (fun j ↦ (i, j, k)) Finset.univ (.rs i k) (hrs_sum i k).symm (by simp) fun he ↦ by
      rw [mem_polyominoResidualEdgeFinset_iff, polyominoIsResidualEdge_rs] at he; push Not at he
      obtain ⟨j₀, hj₀⟩ := he
      exact ⟨j₀, ⟨Finset.mem_univ _, hj₀⟩, fun j ⟨_, hs⟩ ↦ hPL.1 i j j₀ k hs hj₀⟩
  have hcol : ∀ j k, ∑ i, f i j k = 1 := fun j k ↦
    hline (fun i ↦ (i, j, k)) Finset.univ (.cs j k) (hcs_sum j k).symm (by simp) fun he ↦ by
      rw [mem_polyominoResidualEdgeFinset_iff, polyominoIsResidualEdge_cs] at he; push Not at he
      obtain ⟨i₀, hi₀⟩ := he
      exact ⟨i₀, ⟨Finset.mem_univ _, hi₀⟩, fun i ⟨_, hs⟩ ↦ hPL.2 j i i₀ k hs hi₀⟩
  have hbox : ∀ ℓ k, ∑ p ∈ boxCells' box' ℓ, f p.1 p.2 k = 1 := fun ℓ k ↦
    hline (fun p ↦ (p.1, p.2, k)) (boxCells' box' ℓ) (.bs ℓ k) (hbs_sum ℓ k).symm
      (fun p hp ↦ by simp [mem_boxCells'_iff.mp hp]) fun he ↦ by
        rw [mem_polyominoResidualEdgeFinset_iff, polyominoIsResidualEdge_bs] at he; push Not at he
        obtain ⟨p₀, hp₀, hp₀S⟩ := he
        refine ⟨p₀, ⟨hp₀, hp₀S⟩, fun p ⟨hp, hs⟩ ↦ ?_⟩
        obtain ⟨h1, h2⟩ := hbox_inj p.1 p.2 p₀.1 p₀.2 k
          ((mem_boxCells'_iff.mp hp).trans (mem_boxCells'_iff.mp hp₀).symm) hs hp₀S
        exact Prod.ext h1 h2
  exact ⟨f, isFractionalPolyominoSudokuCompletion_iff.mpr
    ⟨fun i j k ↦ ⟨hf_nonneg i j k, hcell i j ▸
      Finset.single_le_sum (fun k' _ ↦ hf_nonneg i j k') (Finset.mem_univ k)⟩,
     fun i j k hs ↦ by simp [f, hs], hcol, hrow, hcell, hbox⟩⟩

/-- Any entrywise nonnegative solution `y` to `M_S *ᵥ y = 1` of a partial polyomino Sudoku `S`
produces a fractional polyomino Sudoku completion via `x := W_Sᵀ *ᵥ y`. -/
theorem hasFractionalPolyominoSudokuCompletion_of_residualNormal_sol {h w : ℕ}
    {box' : Fin (h * w) → Fin (h * w) → Fin (h * w)}
    {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))}
    (hS : IsPartialPolyominoSudoku box' S)
    {y : polyominoResidualEdgeFinset box' S → ℝ} (hy_nonneg : ∀ e, 0 ≤ y e)
    (hy_eq : polyominoResidualNormalMatrix box' S *ᵥ y = 1) :
    HasFractionalPolyominoSudokuCompletion box' S := by
  refine hasFractionalPolyominoSudokuCompletion_of_residualIncidence_sol hS
    (x := (polyominoResidualIncidenceMatrix box' S)ᵀ *ᵥ y) (fun t ↦ ?_) ?_
  · simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      polyominoResidualIncidenceMatrix_apply]
    exact Finset.sum_nonneg fun e _ ↦ mul_nonneg (by split_ifs <;> norm_num) (hy_nonneg e)
  · rw [Matrix.mulVec_mulVec, ← polyominoResidualNormalMatrix_def, hy_eq]

/-- Zeroed-residual-column kernel perturbation `K'_{box'}` for partial polyomino Sudoku `S`,
agreeing with `kernelProjPolyomino box'` on non-residual columns and zero on residual columns. -/
noncomputable def polyominoKPrime {h w : ℕ}
    (box' : Fin (h * w) → Fin (h * w) → Fin (h * w))
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) :
    Matrix (SudokuEdge h w) (SudokuEdge h w) ℝ :=
  Matrix.of fun e f ↦
    if f ∈ polyominoResidualEdgeFinset box' S then 0 else kernelProjPolyomino box' e f

/-- Definitional expansion of `polyominoKPrime`. -/
lemma polyominoKPrime_def {h w : ℕ}
    (box' : Fin (h * w) → Fin (h * w) → Fin (h * w))
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) :
    polyominoKPrime box' S = Matrix.of fun e f ↦
      if f ∈ polyominoResidualEdgeFinset box' S then 0 else kernelProjPolyomino box' e f := by rfl

/-- Entrywise evaluation of `polyominoKPrime`. -/
@[grind =] lemma polyominoKPrime_apply {h w : ℕ}
    (box' : Fin (h * w) → Fin (h * w) → Fin (h * w))
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) (e f : SudokuEdge h w) :
    polyominoKPrime box' S e f =
      if f ∈ polyominoResidualEdgeFinset box' S then 0 else kernelProjPolyomino box' e f := by rfl

/-- Orthogonality `M' * K'_{box'} = 0`. -/
theorem polyominoNormalMatrix_mul_polyominoKPrime {h w : ℕ}
    (box' : Fin (h * w) → Fin (h * w) → Fin (h * w))
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) :
    polyominoNormalMatrix box' * polyominoKPrime box' S = 0 := by
  ext e f; rw [Matrix.zero_apply, Matrix.mul_apply]
  by_cases hf : f ∈ polyominoResidualEdgeFinset box' S
  · simp [polyominoKPrime_apply, hf]
  · calc ∑ g : SudokuEdge h w, polyominoNormalMatrix box' e g * polyominoKPrime box' S g f
        = ∑ g : SudokuEdge h w, polyominoNormalMatrix box' e g * kernelProjPolyomino box' g f :=
          Finset.sum_congr rfl fun g _ ↦ by simp [polyominoKPrime_apply, hf]
      _ = (polyominoNormalMatrix box' * kernelProjPolyomino box') e f := by rw [Matrix.mul_apply]
      _ = 0 := by rw [polyominoNormalMatrix_mul_kernelProjPolyomino, Matrix.zero_apply]

/-- Idempotent action `K_{box'} * K'_{box'} = K'_{box'}`. -/
theorem kernelProjPolyomino_mul_polyominoKPrime {h w : ℕ}
    (box' : Fin (h * w) → Fin (h * w) → Fin (h * w))
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) :
    kernelProjPolyomino box' * polyominoKPrime box' S = polyominoKPrime box' S := by
  ext e f; rw [Matrix.mul_apply]
  by_cases hf : f ∈ polyominoResidualEdgeFinset box' S
  · simp [polyominoKPrime_apply, hf]
  · calc ∑ g : SudokuEdge h w, kernelProjPolyomino box' e g * polyominoKPrime box' S g f
        = ∑ g : SudokuEdge h w, kernelProjPolyomino box' e g * kernelProjPolyomino box' g f :=
          Finset.sum_congr rfl fun g _ ↦ by simp [polyominoKPrime_apply, hf]
      _ = (kernelProjPolyomino box' * kernelProjPolyomino box') e f := by rw [Matrix.mul_apply]
      _ = kernelProjPolyomino box' e f := by rw [kernelProjPolyomino_mul_self]
      _ = polyominoKPrime box' S e f := by simp [polyominoKPrime_apply, hf]

/-- Generalized kernel perturbation identity `(M' + η K_{box'})⁻¹ * (η K'_{box'}) = K'_{box'}`
for every cage partition `box'` and every `η ≠ 0`. -/
theorem shiftedPolyominoNormalMatrix_inv_mul_smul_polyominoKPrime {h w : ℕ}
    (box' : Fin (h * w) → Fin (h * w) → Fin (h * w)) {η : ℝ} (hη : η ≠ 0)
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) :
    (shiftedPolyominoNormalMatrix box' η)⁻¹ * (η • polyominoKPrime box' S) =
      polyominoKPrime box' S := by
  have hA : shiftedPolyominoNormalMatrix box' η * polyominoKPrime box' S =
      η • polyominoKPrime box' S := by
    rw [shiftedPolyominoNormalMatrix_def, Matrix.add_mul,
      polyominoNormalMatrix_mul_polyominoKPrime, zero_add, Matrix.smul_mul,
      kernelProjPolyomino_mul_polyominoKPrime]
  have hdet : IsUnit (shiftedPolyominoNormalMatrix box' η).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_shiftedPolyominoNormalMatrix box' hη)
  rw [← hA, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]

/-- Perturbation-to-completion bridge for arbitrary valid cage partitions `box'`: if
`‖(M' + η K_{box'})⁻¹ * ΔA‖ ≤ 1 / 2` and `A' - ΔA` agrees on residual rows with
`M_S + η K_{box'}[S]` padded by `0` on non-residual columns, then `S` admits a fractional
polyomino Sudoku completion. -/
theorem hasFractionalPolyominoSudokuCompletion_of_shifted_perturb {h w : ℕ} (hn : 0 < h * w)
    {box' : Fin (h * w) → Fin (h * w) → Fin (h * w)} (hvalid : IsValidBoxPartition box')
    {η : ℝ} (hη : η ≠ 0)
    {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))}
    (hS : IsPartialPolyominoSudoku box' S)
    (ΔA : Matrix (SudokuEdge h w) (SudokuEdge h w) ℝ)
    (hnorm : ‖(shiftedPolyominoNormalMatrix box' η)⁻¹ * ΔA‖ ≤ 1 / 2)
    (hres_res : ∀ (e f : polyominoResidualEdgeFinset box' S),
      (shiftedPolyominoNormalMatrix box' η - ΔA) e.1 f.1 =
        polyominoResidualNormalMatrix box' S e f + η * polyominoKernelProjSub box' S e f)
    (hres_non : ∀ (e : polyominoResidualEdgeFinset box' S) (f : SudokuEdge h w),
      f ∉ polyominoResidualEdgeFinset box' S →
        (shiftedPolyominoNormalMatrix box' η - ΔA) e.1 f = 0) :
    HasFractionalPolyominoSudokuCompletion box' S := by
  let A := shiftedPolyominoNormalMatrix box' η
  have hA_unit : IsUnit A := isUnit_shiftedPolyominoNormalMatrix box' hη
  have hsub_unit : IsUnit (A - ΔA) :=
    isUnit_sub_of_linfty_opNorm_inv_mul_lt_one hA_unit (lt_of_le_of_lt hnorm (by norm_num))
  let x : SudokuEdge h w → ℝ := (A - ΔA)⁻¹ *ᵥ (A *ᵥ 1)
  have hx_nonneg : ∀ e, 0 ≤ x e := sub_inv_mulVec_mulVec_ones_nonneg hA_unit hnorm
  have hx_eq : (A - ΔA) *ᵥ x = (4 * (h * w : ℝ)) • 1 := by
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv (A - ΔA) ((Matrix.isUnit_iff_isUnit_det _).mp hsub_unit),
      Matrix.one_mulVec, shiftedPolyominoNormalMatrix_mulVec_ones hvalid]
  have hn_pos : (0 : ℝ) < 4 * (h * w : ℝ) := by
    have hhw : (0 : ℝ) < (h * w : ℕ) := by exact_mod_cast hn
    rw [Nat.cast_mul] at hhw; positivity
  have hn_ne : (4 * (h * w : ℝ)) ≠ 0 := hn_pos.ne'
  let y : polyominoResidualEdgeFinset box' S → ℝ := fun e ↦ (4 * (h * w : ℝ))⁻¹ * x e.1
  have hy_nonneg : ∀ e, 0 ≤ y e := fun e ↦ mul_nonneg (inv_nonneg.mpr hn_pos.le) (hx_nonneg e.1)
  have hy_add : (polyominoResidualNormalMatrix box' S + η • polyominoKernelProjSub box' S) *ᵥ y =
      1 := by
    ext e; have hrow := congrFun hx_eq e.1
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
      Matrix.add_apply, Matrix.smul_apply] at hrow ⊢
    have hsplit : (∑ f : SudokuEdge h w, (A - ΔA) e.1 f * x f) =
        ∑ f : polyominoResidualEdgeFinset box' S, (A - ΔA) e.1 f.1 * x f.1 := by
      rw [Finset.sum_coe_sort (polyominoResidualEdgeFinset box' S)
        (fun f ↦ (A - ΔA) e.1 f * x f)]
      refine (Finset.sum_subset (Finset.subset_univ _) fun f _ hf ↦ ?_).symm
      rw [hres_non e f hf, zero_mul]
    rw [hsplit] at hrow
    calc ∑ f : polyominoResidualEdgeFinset box' S,
          (polyominoResidualNormalMatrix box' S e f + η * polyominoKernelProjSub box' S e f) *
            ((4 * (h * w : ℝ))⁻¹ * x f.1)
        = (4 * (h * w : ℝ))⁻¹ *
            ∑ f : polyominoResidualEdgeFinset box' S, (A - ΔA) e.1 f.1 * x f.1 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun f _ ↦ ?_
          rw [← hres_res e f]; ring
      _ = (4 * (h * w : ℝ))⁻¹ * (4 * (h * w : ℝ)) := by rw [hrow]
      _ = 1 := inv_mul_cancel₀ hn_ne
  have hy_eq : polyominoResidualNormalMatrix box' S *ᵥ y = 1 :=
    mulVec_eq_of_symm_mul_zero_of_add_mulVec_eq
      (transpose_polyominoResidualNormalMatrix box' S)
      (by rw [Matrix.transpose_smul, transpose_polyominoKernelProjSub])
      (by rw [Matrix.mul_smul, polyominoResidualNormalMatrix_mul_polyominoKernelProjSub,
        smul_zero])
      (by rw [Matrix.smul_mulVec, polyominoKernelProjSub_mulVec_ones hvalid hS, smul_zero])
      hy_add
  exact hasFractionalPolyominoSudokuCompletion_of_residualNormal_sol hS hy_nonneg hy_eq

/-! ### Part 4: Repaired Section 7 spectral-stability completion theorem -/

/-- Repaired Section 7 fractional completion theorem for arbitrary valid cage partitions `box'`:
if `S` is a partial polyomino Sudoku with `(1 - δ)`-availability, `A' = M' + η K_{box'}` satisfies
`‖(A')⁻¹‖ ≤ C / (h * w)`, and `4 C δ + ‖K'_{box'}‖ ≤ 1 / 2`, then `S` admits a fractional
polyomino Sudoku completion. -/
theorem hasFractionalPolyominoSudokuCompletion_of_spectralStable {h w : ℕ} (hn : 0 < h * w)
    {box' : Fin (h * w) → Fin (h * w) → Fin (h * w)} (hvalid : IsValidBoxPartition box')
    {η C δ : ℝ} (hη : η ≠ 0) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))}
    (hS : IsPartialPolyominoSudoku box' S)
    (havail : HasPolyominoAvailability box' (1 - δ) S)
    (hinv : ‖(shiftedPolyominoNormalMatrix box' η)⁻¹‖ ≤ C / (h * w : ℝ))
    (hbound : 4 * C * δ + ‖polyominoKPrime box' S‖ ≤ 1 / 2) :
    HasFractionalPolyominoSudokuCompletion box' S := by
  let ΔA := polyominoNormalMatrixDelta box' S + η • polyominoKPrime box' S
  have hn_pos : (0 : ℝ) < (h * w : ℝ) := by
    have hhw : (0 : ℝ) < (h * w : ℕ) := by exact_mod_cast hn
    rwa [Nat.cast_mul] at hhw
  have hnorm : ‖(shiftedPolyominoNormalMatrix box' η)⁻¹ * ΔA‖ ≤ 1 / 2 := by
    have hmul : (shiftedPolyominoNormalMatrix box' η)⁻¹ * ΔA =
        (shiftedPolyominoNormalMatrix box' η)⁻¹ * polyominoNormalMatrixDelta box' S +
          polyominoKPrime box' S := by
      dsimp only [ΔA]
      rw [Matrix.mul_add, shiftedPolyominoNormalMatrix_inv_mul_smul_polyominoKPrime box' hη S]
    have hΔM := linfty_opNorm_polyominoNormalMatrixDelta_le hδ hvalid havail
    rw [hmul]
    calc ‖(shiftedPolyominoNormalMatrix box' η)⁻¹ * polyominoNormalMatrixDelta box' S +
            polyominoKPrime box' S‖
        ≤ ‖(shiftedPolyominoNormalMatrix box' η)⁻¹ * polyominoNormalMatrixDelta box' S‖ +
            ‖polyominoKPrime box' S‖ := norm_add_le _ _
      _ ≤ ‖(shiftedPolyominoNormalMatrix box' η)⁻¹‖ * ‖polyominoNormalMatrixDelta box' S‖ +
            ‖polyominoKPrime box' S‖ := by
          linarith [Matrix.linfty_opNorm_mul (shiftedPolyominoNormalMatrix box' η)⁻¹
            (polyominoNormalMatrixDelta box' S)]
      _ ≤ (C / (h * w : ℝ)) * (4 * δ * (h * w : ℝ)) + ‖polyominoKPrime box' S‖ := by
          have h1 := mul_le_mul hinv hΔM (norm_nonneg _) (div_nonneg hC hn_pos.le)
          linarith
      _ = 4 * C * δ + ‖polyominoKPrime box' S‖ := by
          have hn_ne : (h * w : ℝ) ≠ 0 := hn_pos.ne'
          rw [div_mul_eq_mul_div,
            show C * (4 * δ * (h * w : ℝ)) = 4 * C * δ * (h * w : ℝ) by ring,
            mul_div_cancel_right₀ _ hn_ne]
      _ ≤ 1 / 2 := hbound
  refine hasFractionalPolyominoSudokuCompletion_of_shifted_perturb hn hvalid hη hS ΔA hnorm
    (fun e f ↦ ?_) (fun e f hf ↦ ?_)
  · simp only [ΔA, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      shiftedPolyominoNormalMatrix_def, polyominoNormalMatrixDelta_apply,
      polyominoSelfBorderedNormalMatrix_apply, polyominoKPrime_apply,
      polyominoKernelProjSub_apply, e.2, f.2, ↓reduceDIte, ↓reduceIte]
    ring
  · simp only [ΔA, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      shiftedPolyominoNormalMatrix_def, polyominoNormalMatrixDelta_apply,
      polyominoSelfBorderedNormalMatrix_apply, polyominoKPrime_apply, e.2, hf, ↓reduceDIte,
      ↓reduceIte]
    ring

end Papers.arxiv_2310_15279
