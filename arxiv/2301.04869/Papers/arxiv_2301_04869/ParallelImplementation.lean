module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: François Pacaud, Michel Schanen, Sungho
   Shin, Daniel Adrian Maldonado, Mihai Anitescu, "Parallel Interior-Point Solver for
   Block-Structured Nonlinear Programs on SIMD/GPU Architectures", arXiv:2301.04869,
   https://arxiv.org/abs/2301.04869. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_04869.KKTArrowhead
public import PaperLib.NumericalAnalysis.NumericalDifferentiation.AutomaticDifferentiation.VecDual
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parallel Automatic Differentiation and Distributed Schur-Complement KKT Reduction

Formalization of Section 3 and Figures 2–3 of Pacaud, Schanen, Shin, Maldonado, and Anitescu,
*"Parallel Interior-Point Solver for Block-Structured Nonlinear Programs on SIMD/GPU
Architectures"* (`arXiv:2301.04869`, 2023-01-12) inside `namespace Papers.arxiv_2301_04869`.

## Main declarations

- **Shared-AST batched evaluation (`\S3.1.1`)**: `sharedASTBlockNLP`, `evalBatchPsi`,
  `evalBatchObj`, `evalBatchEq`, `evalBatchIneq`, `evalBatchEq_eq_mul_evalBatchPsi`,
  `evalBatchIneq_eq_mul_evalBatchPsi`, `evalBatchObj_eq_vecMul_evalBatchPsi`,
  `evalBatchEq_sharedASTBlockNLP`.
- **Parallel forward-mode AD & CPR coloring (`\S3.1.1`)**: `xuToFlatCLM`, `flatToXUCLM`,
  `flattenXUMap`, `coordJacobian_flattenXUMap_eqCon_eq_fromCols`,
  `coordJacobian_flattenXUMap_ineqCon_eq_fromCols`, `evalBatchPsiDual`, `evalBatchEqJacDual`,
  `evalBatchEqJacDual_fst`, `evalBatchEqJacDual_eq_forwardAD`,
  `vecDualExtract_col_evalBatchEqJacDual`, `evalBatchPsiPolyDual`,
  `evalBatchEqJacPolyDual_fst_and_extract`, `recoverColCompressed_evalBatchEqJacDual_eq`.
- **Forward-over-reverse second-order AD & Hessian coloring (`\S3.1.1`)**: `blockEqWeightedHess`,
  `isSymm_blockEqWeightedHess`, `isSymmPattern_supportPattern_blockEqWeightedHess`,
  `blockLagFullHess`, `isSymm_blockLagFullHess`, `blockLagFullHess_blocks`,
  `reverseAdjoint_eqCon_sharedAST`, `forwardOverReverseAD_eqCon_matrix`,
  `forwardOverReverseAD_blockLag_matrix`, `symm_forwardOverReverseAD_eqCon_seedMatrix`,
  `recoverColCompressed_forwardOverReverseAD_eqCon`,
  `symm_forwardOverReverseAD_blockLag_seedMatrix`.
- **Coarse `P`-GPU partition, LU backsolve, local 3-step reduction, erratum, and `MPI_Allreduce`
  (`\S3.1.2`, Figures 2–3, `\S3.2`)**: `scenarioIdx`, `batchRange`,
  `sum_scenarios_eq_sum_ranks`, `fig2_batchRange_zero`..`fig2_batchRange_three`,
  `sparseLU_inv_eq`, `sparseLU_perm_triangular_inv_eq`, `batchBlockDiag`, `batchColStack`,
  `batchRowStack`, `localStep1Tx`, `localStep2Lx`, `localStep2Lu`, `localReducedMul`,
  `batchReductionOp`, `batchCondensedK`, `localReducedMul_eq`, `paperLocalReductionStep3Wrong`,
  `exists_counterexample_paperLocalReductionStep3_wrong`, `condensedK`, `regCondensedK`,
  `condensedK_block`, `scenarioSchurTerm`, `batchReduced_eq_sum`, `globalReductionOp`,
  `globalReducedMatrix`, `rankReducedMatrix`, `sum_rankReduced_eq_globalReduced`,
  `fig3_allReduce_four_gpus`.

## Source correspondence

- `main.tex` (`arXiv:2301.04869`, Section 3, lines 695–1097):
  Eq. `\eqref{eq:AST}`–`\eqref{eq:eval:block}` (`sharedASTBlockNLP`,
  `evalBatchEq_eq_mul_evalBatchPsi`), Eq. `\eqref{eq:eval:blockjac}` & CPR (`evalBatchEqJacDual`,
  `recoverColCompressed_evalBatchEqJacDual_eq`), second-order forward-over-reverse AD & Hessian
  coloring (lines 867–896), Figure 2 (`batchRange`), sparse LU backsolve (lines 1040–1043), and
  local 3-step reduction / Figure 3 `MPI_Allreduce` (lines 943–996, 1045–1082).

## Formalization Notes

- In Section 3.2 (`main.tex` line 1063), Step 3 of the local reduction algorithm states
  `\widehat{K}_{uu}^{1:M} V = L_u - G_u^{1:M} (G_x^{1:M})^{-\top} L_x`, omitting the
  transpose on `G_u^{1:M}`. For `nu ≠ M * nx`, `G_u^{1:M} * (G_x^{1:M})^{-\top}` is not
  conformal; even when `M * nx = nu`, it fails for non-symmetric `G_u^{1:M}`, as witnessed on a
  genuine feasible `C^∞` `BlockNLP 1 2 2 1` in
  `exists_counterexample_paperLocalReductionStep3_wrong`. The repaired Step 3 is
  `L_u - (G_u^{1:M})^\top (G_x^{1:M})^{-\top} L_x` (`localReducedMul_eq`).
-/

@[expose] public section

namespace Papers.arxiv_2301_04869

open Matrix PaperLib.NumericalDifferentiation Optimization
open scoped BigOperators

/-! ### 1. Shared-AST Batched Evaluation and SpMM -/

section SharedASTBatch

private lemma contDiff_dotProduct_basis {nx nu nb : ℕ}
    {ψ : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nb → ℝ)} (hψ : ContDiff ℝ 2 ψ) (c : Fin nb → ℝ) :
    ContDiff ℝ 2 (fun xu ↦ dotProduct c (ψ xu)) := by
  change ContDiff ℝ 2 (fun xu ↦ ∑ b : Fin nb, c b * ψ xu b)
  exact ContDiff.sum fun b _ ↦ contDiff_const.mul
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin nb ↦ ℝ) b).contDiff.comp hψ)

private lemma contDiff_mulVec_basis {nx nu m nb : ℕ}
    {ψ : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nb → ℝ)} (hψ : ContDiff ℝ 2 ψ)
    (L : Matrix (Fin m) (Fin nb) ℝ) : ContDiff ℝ 2 (fun xu ↦ L *ᵥ ψ xu) :=
  contDiff_pi.mpr fun i ↦ contDiff_dotProduct_basis hψ (fun b ↦ L i b)

/-- Construct a `BlockNLP M nx nu m` factoring `obj`, `eqCon`, and `ineqCon` linearly through
a shared smooth basis `ψ : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nb → ℝ)` via `Lf`, `Lg`, `Lh`. -/
def sharedASTBlockNLP (M nx nu m nb : ℕ)
    (ψ : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nb → ℝ)) (hψ : ContDiff ℝ 2 ψ)
    (Lf : Fin nb → ℝ) (Lg : Matrix (Fin nx) (Fin nb) ℝ) (Lh : Matrix (Fin m) (Fin nb) ℝ) :
    BlockNLP M nx nu m where
  obj _ xu := dotProduct Lf (ψ xu)
  eqCon _ xu := Lg *ᵥ ψ xu
  ineqCon _ xu := Lh *ᵥ ψ xu
  contDiff_obj _ := by exact contDiff_dotProduct_basis hψ Lf
  contDiff_eqCon _ := by exact contDiff_mulVec_basis hψ Lg
  contDiff_ineqCon _ := by exact contDiff_mulVec_basis hψ Lh

/-- Batched basis matrix `Ψ(X_M, u) : Matrix (Fin nb) (Fin M) ℝ` with columns `ψ(x_i, u)`. -/
def evalBatchPsi {M nx nu nb : ℕ} (ψ : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nb → ℝ))
    (x : Fin M → Fin nx → ℝ) (u : Fin nu → ℝ) : Matrix (Fin nb) (Fin M) ℝ :=
  Matrix.of fun b i ↦ ψ (x i, u) b
theorem evalBatchPsi_def {M nx nu nb : ℕ} (ψ : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nb → ℝ))
    (x : Fin M → Fin nx → ℝ) (u : Fin nu → ℝ) :
    evalBatchPsi ψ x u = Matrix.of fun b i ↦ ψ (x i, u) b := rfl
@[simp, grind =] theorem evalBatchPsi_apply {M nx nu nb : ℕ}
    (ψ : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nb → ℝ)) (x : Fin M → Fin nx → ℝ) (u : Fin nu → ℝ)
    (b : Fin nb) (i : Fin M) : evalBatchPsi ψ x u b i = ψ (x i, u) b := rfl

/-- Batched scenario objectives `(f_1(x_1, u), …, f_M(x_M, u))`. -/
def evalBatchObj {M nx nu m : ℕ} (P : BlockNLP M nx nu m) (x : Fin M → Fin nx → ℝ)
    (u : Fin nu → ℝ) : Fin M → ℝ := fun i ↦ P.obj i (x i, u)
theorem evalBatchObj_def {M nx nu m : ℕ} (P : BlockNLP M nx nu m) (x : Fin M → Fin nx → ℝ)
    (u : Fin nu → ℝ) : evalBatchObj P x u = fun i ↦ P.obj i (x i, u) := rfl
@[simp, grind =] theorem evalBatchObj_apply {M nx nu m : ℕ} (P : BlockNLP M nx nu m)
    (x : Fin M → Fin nx → ℝ) (u : Fin nu → ℝ) (i : Fin M) :
    evalBatchObj P x u i = P.obj i (x i, u) := rfl

/-- Batched equality constraint matrix `(g_1(x_1, u), …, g_M(x_M, u))`. -/
def evalBatchEq {M nx nu m : ℕ} (P : BlockNLP M nx nu m) (x : Fin M → Fin nx → ℝ)
    (u : Fin nu → ℝ) : Matrix (Fin nx) (Fin M) ℝ := Matrix.of fun j i ↦ P.eqCon i (x i, u) j
theorem evalBatchEq_def {M nx nu m : ℕ} (P : BlockNLP M nx nu m) (x : Fin M → Fin nx → ℝ)
    (u : Fin nu → ℝ) : evalBatchEq P x u = Matrix.of fun j i ↦ P.eqCon i (x i, u) j := rfl
@[simp, grind =] theorem evalBatchEq_apply {M nx nu m : ℕ} (P : BlockNLP M nx nu m)
    (x : Fin M → Fin nx → ℝ) (u : Fin nu → ℝ) (j : Fin nx) (i : Fin M) :
    evalBatchEq P x u j i = P.eqCon i (x i, u) j := rfl

/-- Batched inequality constraint matrix `(h_1(x_1, u), …, h_M(x_M, u))`. -/
def evalBatchIneq {M nx nu m : ℕ} (P : BlockNLP M nx nu m) (x : Fin M → Fin nx → ℝ)
    (u : Fin nu → ℝ) : Matrix (Fin m) (Fin M) ℝ := Matrix.of fun r i ↦ P.ineqCon i (x i, u) r
theorem evalBatchIneq_def {M nx nu m : ℕ} (P : BlockNLP M nx nu m) (x : Fin M → Fin nx → ℝ)
    (u : Fin nu → ℝ) : evalBatchIneq P x u = Matrix.of fun r i ↦ P.ineqCon i (x i, u) r := rfl
@[simp, grind =] theorem evalBatchIneq_apply {M nx nu m : ℕ} (P : BlockNLP M nx nu m)
    (x : Fin M → Fin nx → ℝ) (u : Fin nu → ℝ) (r : Fin m) (i : Fin M) :
    evalBatchIneq P x u r i = P.ineqCon i (x i, u) r := rfl

/-- Batched equality evaluation reduces to a single `SpMM` product `L_g * Ψ(X_M, u)`. -/
theorem evalBatchEq_eq_mul_evalBatchPsi {M nx nu m nb : ℕ} (P : BlockNLP M nx nu m)
    (ψ : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nb → ℝ)) (Lg : Matrix (Fin nx) (Fin nb) ℝ)
    (hAST : ∀ i xu, P.eqCon i xu = Lg *ᵥ ψ xu) (x : Fin M → Fin nx → ℝ) (u : Fin nu → ℝ) :
    evalBatchEq P x u = Lg * evalBatchPsi ψ x u := by
  ext j i; simp [Matrix.mul_apply, hAST i (x i, u), Matrix.mulVec, dotProduct]

/-- Batched inequality evaluation reduces to a single `SpMM` product `L_h * Ψ(X_M, u)`. -/
theorem evalBatchIneq_eq_mul_evalBatchPsi {M nx nu m nb : ℕ} (P : BlockNLP M nx nu m)
    (ψ : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nb → ℝ)) (Lh : Matrix (Fin m) (Fin nb) ℝ)
    (hAST : ∀ i xu, P.ineqCon i xu = Lh *ᵥ ψ xu) (x : Fin M → Fin nx → ℝ) (u : Fin nu → ℝ) :
    evalBatchIneq P x u = Lh * evalBatchPsi ψ x u := by
  ext r i; simp [Matrix.mul_apply, hAST i (x i, u), Matrix.mulVec, dotProduct]

/-- Batched objective evaluation reduces to `L_f ᵥ* Ψ(X_M, u)`. -/
theorem evalBatchObj_eq_vecMul_evalBatchPsi {M nx nu m nb : ℕ} (P : BlockNLP M nx nu m)
    (ψ : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nb → ℝ)) (Lf : Fin nb → ℝ)
    (hAST : ∀ i xu, P.obj i xu = dotProduct Lf (ψ xu))
    (x : Fin M → Fin nx → ℝ) (u : Fin nu → ℝ) :
    evalBatchObj P x u = Lf ᵥ* evalBatchPsi ψ x u := by
  ext i; simp [Matrix.vecMul, dotProduct, hAST i (x i, u)]

theorem evalBatchEq_sharedASTBlockNLP {M nx nu m nb : ℕ}
    (ψ : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nb → ℝ)) (hψ : ContDiff ℝ 2 ψ)
    (Lf : Fin nb → ℝ) (Lg : Matrix (Fin nx) (Fin nb) ℝ) (Lh : Matrix (Fin m) (Fin nb) ℝ)
    (x : Fin M → Fin nx → ℝ) (u : Fin nu → ℝ) :
    evalBatchEq (sharedASTBlockNLP M nx nu m nb ψ hψ Lf Lg Lh) x u = Lg * evalBatchPsi ψ x u :=
  evalBatchEq_eq_mul_evalBatchPsi _ ψ Lg (fun _ _ ↦ rfl) x u

end SharedASTBatch

/-! ### 2. Parallel Forward-Mode AD, Polynomial AST, and CPR Coloring -/

section ForwardADAndColoring

private def xuToFlatLM (nx nu : ℕ) :
    ((Fin nx → ℝ) × (Fin nu → ℝ)) →ₗ[ℝ] (Fin (nx + nu) → ℝ) where
  toFun xu := Fin.append xu.1 xu.2
  map_add' _ _ := by ext i; refine Fin.addCases (fun j ↦ ?_) (fun k ↦ ?_) i <;> simp
  map_smul' _ _ := by ext i; refine Fin.addCases (fun j ↦ ?_) (fun k ↦ ?_) i <;> simp

/-- Continuous linear map packing `(x_i, u)` into `Fin (nx + nu) → ℝ`. -/
def xuToFlatCLM (nx nu : ℕ) : ((Fin nx → ℝ) × (Fin nu → ℝ)) →L[ℝ] (Fin (nx + nu) → ℝ) where
  toFun xu := Fin.append xu.1 xu.2
  map_add' _ _ := by ext i; refine Fin.addCases (fun j ↦ ?_) (fun k ↦ ?_) i <;> simp
  map_smul' _ _ := by ext i; refine Fin.addCases (fun j ↦ ?_) (fun k ↦ ?_) i <;> simp
  cont := by exact (xuToFlatLM nx nu).continuous_of_finiteDimensional

/-- Continuous linear map unpacking `Fin (nx + nu) → ℝ` into `(Fin nx → ℝ) × (Fin nu → ℝ)`. -/
def flatToXUCLM (nx nu : ℕ) : (Fin (nx + nu) → ℝ) →L[ℝ] ((Fin nx → ℝ) × (Fin nu → ℝ)) where
  toFun z := (fun j ↦ z (Fin.castAdd nu j), fun k ↦ z (Fin.natAdd nx k))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (continuous_pi fun j ↦ continuous_apply (Fin.castAdd nu j)).prodMk
    (continuous_pi fun k ↦ continuous_apply (Fin.natAdd nx k))

@[simp] lemma flatToXUCLM_xuToFlatCLM {nx nu : ℕ} (xu : (Fin nx → ℝ) × (Fin nu → ℝ)) :
    flatToXUCLM nx nu (xuToFlatCLM nx nu xu) = xu := by
  ext i <;> simp [flatToXUCLM, xuToFlatCLM]

@[simp] lemma xuToFlatCLM_flatToXUCLM {nx nu : ℕ} (z : Fin (nx + nu) → ℝ) :
    xuToFlatCLM nx nu (flatToXUCLM nx nu z) = z := by
  ext i; refine Fin.addCases (fun j ↦ ?_) (fun k ↦ ?_) i <;> simp [flatToXUCLM, xuToFlatCLM]

@[simp] lemma flatToXUCLM_single_castAdd {nx nu : ℕ} (j : Fin nx) :
    flatToXUCLM nx nu (Pi.single (Fin.castAdd nu j) (1 : ℝ)) = (Pi.single j (1 : ℝ), 0) := by
  ext a
  · simp [flatToXUCLM, Pi.single_apply, Fin.castAdd_inj]
  · simp [flatToXUCLM, Pi.single_apply, Fin.ext_iff]; omega

@[simp] lemma flatToXUCLM_single_natAdd {nx nu : ℕ} (k : Fin nu) :
    flatToXUCLM nx nu (Pi.single (Fin.natAdd nx k) (1 : ℝ)) = (0, Pi.single k (1 : ℝ)) := by
  ext a
  · simp [flatToXUCLM, Pi.single_apply, Fin.ext_iff]; omega
  · simp [flatToXUCLM, Pi.single_apply, Fin.natAdd_inj]

/-- Flatten a function on `(Fin nx → ℝ) × (Fin nu → ℝ)` to `Fin (nx + nu) → ℝ`. -/
def flattenXUMap {nx nu : ℕ} {α : Type*} (f : (Fin nx → ℝ) × (Fin nu → ℝ) → α) :
    (Fin (nx + nu) → ℝ) → α := fun z ↦ f (flatToXUCLM nx nu z)

theorem flattenXUMap_def {nx nu : ℕ} {α : Type*} (f : (Fin nx → ℝ) × (Fin nu → ℝ) → α) :
    flattenXUMap f = fun z ↦ f (flatToXUCLM nx nu z) := rfl

@[simp, grind =] theorem flattenXUMap_apply {nx nu : ℕ} {α : Type*}
    (f : (Fin nx → ℝ) × (Fin nu → ℝ) → α) (z : Fin (nx + nu) → ℝ) :
    flattenXUMap f z = f (flatToXUCLM nx nu z) := rfl

private lemma fderiv_flattenXUMap {nx nu : ℕ} {α : Type*}
    [NormedAddCommGroup α] [NormedSpace ℝ α]
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → α} {xu : (Fin nx → ℝ) × (Fin nu → ℝ)}
    (hf : DifferentiableAt ℝ f xu) (v : Fin (nx + nu) → ℝ) :
    fderiv ℝ (flattenXUMap f) (xuToFlatCLM nx nu xu) v = fderiv ℝ f xu (flatToXUCLM nx nu v) := by
  have hcomp : HasFDerivAt (flattenXUMap f)
      ((fderiv ℝ f xu).comp (flatToXUCLM nx nu)) (xuToFlatCLM nx nu xu) := by
    have hf' : DifferentiableAt ℝ f (flatToXUCLM nx nu (xuToFlatCLM nx nu xu)) := by simpa using hf
    simpa [flattenXUMap_def, Function.comp_def] using
      hf'.hasFDerivAt.comp (xuToFlatCLM nx nu xu) (flatToXUCLM nx nu).hasFDerivAt
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]

/-- State columns of `coordJacobian (flattenXUMap (P.eqCon i))` equal `P.blockEqJacX`. -/
theorem coordJacobian_flattenXUMap_eqCon_stateCol {N nx nu m : ℕ} (P : BlockNLP N nx nu m)
    (i : Fin N) (x_i : Fin nx → ℝ) (u : Fin nu → ℝ) (j₁ j₂ : Fin nx) :
    coordJacobian (flattenXUMap (P.eqCon i)) (xuToFlatCLM nx nu (x_i, u)) j₁
        (Fin.castAdd nu j₂) = P.blockEqJacX i x_i u j₁ j₂ := by
  have hd := (P.contDiff_eqCon i).differentiable (by norm_num) (x_i, u)
  rw [coordJacobian_apply, fderiv_flattenXUMap hd, flatToXUCLM_single_castAdd]; rfl

/-- Control columns of `coordJacobian (flattenXUMap (P.eqCon i))` equal `P.blockEqJacU`. -/
theorem coordJacobian_flattenXUMap_eqCon_ctrlCol {N nx nu m : ℕ} (P : BlockNLP N nx nu m)
    (i : Fin N) (x_i : Fin nx → ℝ) (u : Fin nu → ℝ) (j : Fin nx) (k : Fin nu) :
    coordJacobian (flattenXUMap (P.eqCon i)) (xuToFlatCLM nx nu (x_i, u)) j
        (Fin.natAdd nx k) = P.blockEqJacU i x_i u j k := by
  have hd := (P.contDiff_eqCon i).differentiable (by norm_num) (x_i, u)
  rw [coordJacobian_apply, fderiv_flattenXUMap hd, flatToXUCLM_single_natAdd]; rfl

/-- Full block Jacobian `G^i = [G_x^i  G_u^i]` reindexed across `finSumFinEquiv`. -/
theorem coordJacobian_flattenXUMap_eqCon_eq_fromCols {N nx nu m : ℕ} (P : BlockNLP N nx nu m)
    (i : Fin N) (x_i : Fin nx → ℝ) (u : Fin nu → ℝ) :
    coordJacobian (flattenXUMap (P.eqCon i)) (xuToFlatCLM nx nu (x_i, u)) =
      Matrix.reindex (Equiv.refl (Fin nx)) finSumFinEquiv
        (Matrix.fromCols (P.blockEqJacX i x_i u) (P.blockEqJacU i x_i u)) := by
  ext j a; refine Fin.addCases (fun j₂ ↦ ?_) (fun k ↦ ?_) a
  · rw [coordJacobian_flattenXUMap_eqCon_stateCol]; simp [Matrix.reindex_apply]
  · rw [coordJacobian_flattenXUMap_eqCon_ctrlCol]; simp [Matrix.reindex_apply]

/-- State and control columns of `coordJacobian (flattenXUMap (P.ineqCon i))` match
`P.blockIneqJacX` and `P.blockIneqJacU`. -/
theorem coordJacobian_flattenXUMap_ineqCon_eq_fromCols {N nx nu m : ℕ} (P : BlockNLP N nx nu m)
    (i : Fin N) (x_i : Fin nx → ℝ) (u : Fin nu → ℝ) :
    coordJacobian (flattenXUMap (P.ineqCon i)) (xuToFlatCLM nx nu (x_i, u)) =
      Matrix.reindex (Equiv.refl (Fin m)) finSumFinEquiv
        (Matrix.fromCols (P.blockIneqJacX i x_i u) (P.blockIneqJacU i x_i u)) := by
  have hd := (P.contDiff_ineqCon i).differentiable (by norm_num) (x_i, u)
  ext r a; refine Fin.addCases (fun j ↦ ?_) (fun k ↦ ?_) a
  · rw [coordJacobian_apply, fderiv_flattenXUMap hd, flatToXUCLM_single_castAdd]
    simp [Matrix.reindex_apply, BlockNLP.blockIneqJacX_apply]
  · rw [coordJacobian_apply, fderiv_flattenXUMap hd, flatToXUCLM_single_natAdd]
    simp [Matrix.reindex_apply, BlockNLP.blockIneqJacU_apply]

/-- Batched dual-number basis matrix `Ψ(D_M) : Matrix (Fin nb) (Fin M) (VecDual ℝ (Fin p))`. -/
noncomputable def evalBatchPsiDual {M nx nu nb p : ℕ}
    (ψ : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nb → ℝ)) (x : Fin M → Fin nx → ℝ)
    (u : Fin nu → ℝ) (D : Matrix (Fin (nx + nu)) (Fin p) ℝ) :
    Matrix (Fin nb) (Fin M) (VecDual ℝ (Fin p)) :=
  Matrix.of fun b i ↦ forwardAD (flattenXUMap ψ) (xuToFlatCLM nx nu (x i, u)) D b

theorem evalBatchPsiDual_def {M nx nu nb p : ℕ}
    (ψ : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nb → ℝ)) (x : Fin M → Fin nx → ℝ)
    (u : Fin nu → ℝ) (D : Matrix (Fin (nx + nu)) (Fin p) ℝ) : evalBatchPsiDual ψ x u D =
      Matrix.of fun b i ↦ forwardAD (flattenXUMap ψ) (xuToFlatCLM nx nu (x i, u)) D b := rfl

@[simp, grind =] theorem evalBatchPsiDual_apply {M nx nu nb p : ℕ}
    (ψ : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nb → ℝ)) (x : Fin M → Fin nx → ℝ)
    (u : Fin nu → ℝ) (D : Matrix (Fin (nx + nu)) (Fin p) ℝ) (b : Fin nb) (i : Fin M) :
    evalBatchPsiDual ψ x u D b i =
      forwardAD (flattenXUMap ψ) (xuToFlatCLM nx nu (x i, u)) D b := rfl

/-- Batched forward-mode `SpMM` `L_g.map TrivSqZeroExt.inl * Ψ(D_M)`. -/
noncomputable def evalBatchEqJacDual {M nx nu nb p : ℕ}
    (Lg : Matrix (Fin nx) (Fin nb) ℝ) (ψ : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nb → ℝ))
    (x : Fin M → Fin nx → ℝ) (u : Fin nu → ℝ) (D : Matrix (Fin (nx + nu)) (Fin p) ℝ) :
    Matrix (Fin nx) (Fin M) (VecDual ℝ (Fin p)) :=
  Lg.map (TrivSqZeroExt.inl : ℝ → VecDual ℝ (Fin p)) * evalBatchPsiDual ψ x u D

theorem evalBatchEqJacDual_def {M nx nu nb p : ℕ}
    (Lg : Matrix (Fin nx) (Fin nb) ℝ) (ψ : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nb → ℝ))
    (x : Fin M → Fin nx → ℝ) (u : Fin nu → ℝ) (D : Matrix (Fin (nx + nu)) (Fin p) ℝ) :
    evalBatchEqJacDual Lg ψ x u D =
      Lg.map (TrivSqZeroExt.inl : ℝ → VecDual ℝ (Fin p)) * evalBatchPsiDual ψ x u D := rfl

@[simp, grind =] theorem evalBatchEqJacDual_apply {M nx nu nb p : ℕ}
    (Lg : Matrix (Fin nx) (Fin nb) ℝ) (ψ : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nb → ℝ))
    (x : Fin M → Fin nx → ℝ) (u : Fin nu → ℝ) (D : Matrix (Fin (nx + nu)) (Fin p) ℝ)
    (j : Fin nx) (i : Fin M) : evalBatchEqJacDual Lg ψ x u D j i =
      (Lg.map (TrivSqZeroExt.inl : ℝ → VecDual ℝ (Fin p)) * evalBatchPsiDual ψ x u D) j i := rfl

private def mulVecCLM {m n : ℕ} (L : Matrix (Fin m) (Fin n) ℝ) :
    (Fin n → ℝ) →L[ℝ] (Fin m → ℝ) where
  toFun v := L *ᵥ v
  map_add' := Matrix.mulVec_add L
  map_smul' := Matrix.mulVec_smul L
  cont := (Matrix.mulVecLin L).continuous_of_finiteDimensional

/-- Primal entries of `evalBatchEqJacDual Lg ψ x u D` equal `L_g * evalBatchPsi ψ x u`. -/
theorem evalBatchEqJacDual_fst {M nx nu nb p : ℕ}
    (Lg : Matrix (Fin nx) (Fin nb) ℝ) (ψ : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nb → ℝ))
    (x : Fin M → Fin nx → ℝ) (u : Fin nu → ℝ) (D : Matrix (Fin (nx + nu)) (Fin p) ℝ)
    (j : Fin nx) (i : Fin M) :
    (evalBatchEqJacDual Lg ψ x u D j i).fst = (Lg * evalBatchPsi ψ x u) j i := by
  rw [evalBatchEqJacDual_apply, (map_inl_mul_vecDual Lg (evalBatchPsiDual ψ x u D) j i).1]
  have hmap : (evalBatchPsiDual ψ x u D).map TrivSqZeroExt.fst = evalBatchPsi ψ x u := by
    ext b i'; simp
  rw [hmap]

/-- Batched `SpMM` propagation equals per-scenario `forwardAD` on `g_i`. -/
theorem evalBatchEqJacDual_eq_forwardAD {M nx nu m nb p : ℕ} (P : BlockNLP M nx nu m)
    (Lg : Matrix (Fin nx) (Fin nb) ℝ) (ψ : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nb → ℝ))
    (x : Fin M → Fin nx → ℝ) (u : Fin nu → ℝ) (D : Matrix (Fin (nx + nu)) (Fin p) ℝ)
    (i : Fin M) (hψ : DifferentiableAt ℝ ψ (x i, u))
    (hAST : ∀ xu, P.eqCon i xu = Lg *ᵥ ψ xu) (j : Fin nx) :
    evalBatchEqJacDual Lg ψ x u D j i =
      forwardAD (flattenXUMap (P.eqCon i)) (xuToFlatCLM nx nu (x i, u)) D j := by
  have hL : DifferentiableAt ℝ (fun v : Fin nb → ℝ ↦ Lg *ᵥ v)
      (flattenXUMap ψ (xuToFlatCLM nx nu (x i, u))) := (mulVecCLM Lg).differentiableAt
  have hψf : DifferentiableAt ℝ (flattenXUMap ψ) (xuToFlatCLM nx nu (x i, u)) := by
    have h1 : DifferentiableAt ℝ ψ (flatToXUCLM nx nu (xuToFlatCLM nx nu (x i, u))) := by
      simpa using hψ
    exact h1.comp (xuToFlatCLM nx nu (x i, u)) (flatToXUCLM nx nu).differentiableAt
  have hcomp_fun :
      flattenXUMap (P.eqCon i) = (fun v : Fin nb → ℝ ↦ Lg *ᵥ v) ∘ flattenXUMap ψ :=
    funext fun z ↦ hAST (flatToXUCLM nx nu z)
  rw [hcomp_fun, forwardAD_comp hL hψf D]
  have hLfd : ∀ w, fderiv ℝ (fun v : Fin nb → ℝ ↦ Lg *ᵥ v) (ψ (x i, u)) w = Lg *ᵥ w := fun w ↦ by
    change fderiv ℝ (mulVecCLM Lg) (ψ (x i, u)) w = _; rw [(mulVecCLM Lg).hasFDerivAt.fderiv]; rfl
  rw [evalBatchEqJacDual_apply]
  apply TrivSqZeroExt.ext
  · rw [(map_inl_mul_vecDual Lg (evalBatchPsiDual ψ x u D) j i).1]
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  · ext k
    rw [(map_inl_mul_vecDual Lg (evalBatchPsiDual ψ x u D) j i).2 k]
    simp [forwardAD_apply, hLfd, Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- Extracting the `i`-th scenario column of `evalBatchEqJacDual Lg ψ x u D` yields
`coordJacobian (flattenXUMap (P.eqCon i)) * D` (`G^i * D`). -/
theorem vecDualExtract_col_evalBatchEqJacDual {M nx nu m nb p : ℕ} (P : BlockNLP M nx nu m)
    (Lg : Matrix (Fin nx) (Fin nb) ℝ) (ψ : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nb → ℝ))
    (x : Fin M → Fin nx → ℝ) (u : Fin nu → ℝ) (D : Matrix (Fin (nx + nu)) (Fin p) ℝ)
    (i : Fin M) (hψ : DifferentiableAt ℝ ψ (x i, u))
    (hAST : ∀ xu, P.eqCon i xu = Lg *ᵥ ψ xu) :
    vecDualExtract (fun j ↦ evalBatchEqJacDual Lg ψ x u D j i) =
      coordJacobian (flattenXUMap (P.eqCon i)) (xuToFlatCLM nx nu (x i, u)) * D := by
  have heq : (fun j ↦ evalBatchEqJacDual Lg ψ x u D j i) =
      forwardAD (flattenXUMap (P.eqCon i)) (xuToFlatCLM nx nu (x i, u)) D :=
    funext fun j ↦ evalBatchEqJacDual_eq_forwardAD P Lg ψ x u D i hψ hAST j
  rw [heq, vecDualExtract_forwardAD]

/-- Polynomial AST specialization across all `M` scenarios. -/
noncomputable def evalBatchPsiPolyDual {M nx nu nb p : ℕ}
    (ψPoly : Fin nb → MvPolynomial (Fin (nx + nu)) ℝ) (x : Fin M → Fin nx → ℝ)
    (u : Fin nu → ℝ) (D : Matrix (Fin (nx + nu)) (Fin p) ℝ) :
    Matrix (Fin nb) (Fin M) (VecDual ℝ (Fin p)) :=
  Matrix.of fun b i ↦ MvPolynomial.aeval (vecDualSeed (xuToFlatCLM nx nu (x i, u)) D) (ψPoly b)

theorem evalBatchPsiPolyDual_def {M nx nu nb p : ℕ}
    (ψPoly : Fin nb → MvPolynomial (Fin (nx + nu)) ℝ) (x : Fin M → Fin nx → ℝ) (u : Fin nu → ℝ)
    (D : Matrix (Fin (nx + nu)) (Fin p) ℝ) : evalBatchPsiPolyDual ψPoly x u D = Matrix.of fun b i ↦
      MvPolynomial.aeval (vecDualSeed (xuToFlatCLM nx nu (x i, u)) D) (ψPoly b) := rfl

@[simp, grind =] theorem evalBatchPsiPolyDual_apply {M nx nu nb p : ℕ}
    (ψPoly : Fin nb → MvPolynomial (Fin (nx + nu)) ℝ) (x : Fin M → Fin nx → ℝ)
    (u : Fin nu → ℝ) (D : Matrix (Fin (nx + nu)) (Fin p) ℝ) (b : Fin nb) (i : Fin M) :
    evalBatchPsiPolyDual ψPoly x u D b i =
      MvPolynomial.aeval (vecDualSeed (xuToFlatCLM nx nu (x i, u)) D) (ψPoly b) := rfl

/-- Polynomial AST batched `SpMM` propagation computes exact polynomial values and
`L_g * J_ψ(x_i, u) * D`. -/
theorem evalBatchEqJacPolyDual_fst_and_extract {M nx nu nb p : ℕ}
    (Lg : Matrix (Fin nx) (Fin nb) ℝ) (ψPoly : Fin nb → MvPolynomial (Fin (nx + nu)) ℝ)
    (x : Fin M → Fin nx → ℝ) (u : Fin nu → ℝ) (D : Matrix (Fin (nx + nu)) (Fin p) ℝ)
    (i : Fin M) :
    (∀ j, ((Lg.map (TrivSqZeroExt.inl : ℝ → VecDual ℝ (Fin p)) *
        evalBatchPsiPolyDual ψPoly x u D) j i).fst =
      (Lg *ᵥ fun b ↦ MvPolynomial.eval (xuToFlatCLM nx nu (x i, u)) (ψPoly b)) j) ∧
    vecDualExtract (fun j ↦ (Lg.map (TrivSqZeroExt.inl : ℝ → VecDual ℝ (Fin p)) *
        evalBatchPsiPolyDual ψPoly x u D) j i) =
      (Lg * TauCeti.jacobiMatrixAt ψPoly (xuToFlatCLM nx nu (x i, u))) * D := by
  refine ⟨fun j ↦ ?_, ?_⟩
  · rw [(map_inl_mul_vecDual Lg (evalBatchPsiPolyDual ψPoly x u D) j i).1]
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  · ext j k
    rw [vecDualExtract_apply,
      (map_inl_mul_vecDual Lg (evalBatchPsiPolyDual ψPoly x u D) j i).2 k, Matrix.mul_assoc]
    have hmul :
        (Lg * Matrix.of (fun b i' ↦ (evalBatchPsiPolyDual ψPoly x u D b i').snd k)) j i =
          ∑ b : Fin nb, Lg j b * vecDualExtract (fun b' ↦ MvPolynomial.aeval
            (vecDualSeed (xuToFlatCLM nx nu (x i, u)) D) (ψPoly b')) b k := by
      simp [Matrix.mul_apply]
    rw [hmul, aeval_vecDualSeed_extract]; simp [Matrix.mul_apply, Finset.mul_sum]

/-- Exact Curtis–Powell–Reid column recovery for batched equality Jacobians. -/
theorem recoverColCompressed_evalBatchEqJacDual_eq {M nx nu m nb p : ℕ} (P : BlockNLP M nx nu m)
    (Lg : Matrix (Fin nx) (Fin nb) ℝ) (ψ : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nb → ℝ))
    (S : Set (Fin nx × Fin (nx + nu))) [DecidablePred (· ∈ S)]
    (C : (Matrix.colConflictGraph S).Coloring (Fin p))
    (x : Fin M → Fin nx → ℝ) (u : Fin nu → ℝ) (i : Fin M)
    (hψ : DifferentiableAt ℝ ψ (x i, u)) (hAST : ∀ xu, P.eqCon i xu = Lg *ᵥ ψ xu)
    (hSub : (coordJacobian (flattenXUMap (P.eqCon i))
      (xuToFlatCLM nx nu (x i, u))).supportPattern ⊆ S) :
    Matrix.recoverColCompressed S C
        (vecDualExtract (fun j ↦ evalBatchEqJacDual Lg ψ x u (Matrix.seedMatrix C) j i)) =
      coordJacobian (flattenXUMap (P.eqCon i)) (xuToFlatCLM nx nu (x i, u)) := by
  rw [vecDualExtract_col_evalBatchEqJacDual P Lg ψ x u (Matrix.seedMatrix C) i hψ hAST]
  exact Matrix.recoverColCompressed_mul_seedMatrix_eq_self S C hSub

end ForwardADAndColoring

/-! ### 3. Forward-over-Reverse Second-Order AD and Symmetric Hessian Coloring -/

section SecondOrderADAndColoring

/-- Weighted equality-constraint Hessian `y_iᵀ ∇² g_i(x_i, u)` on `Fin (nx + nu)`. -/
noncomputable def blockEqWeightedHess {N nx nu m : ℕ} (P : BlockNLP N nx nu m)
    (i : Fin N) (x_i : Fin nx → ℝ) (u : Fin nu → ℝ) (y_i : Fin nx → ℝ) :
    Matrix (Fin (nx + nu)) (Fin (nx + nu)) ℝ :=
  ∑ r : Fin nx, y_i r • Matrix.of fun a b ↦
    fderiv ℝ (fderiv ℝ (fun w ↦ flattenXUMap (P.eqCon i) w r)) (xuToFlatCLM nx nu (x_i, u))
      (Pi.single a 1) (Pi.single b 1)

theorem blockEqWeightedHess_def {N nx nu m : ℕ} (P : BlockNLP N nx nu m) (i : Fin N)
    (x_i : Fin nx → ℝ) (u : Fin nu → ℝ) (y_i : Fin nx → ℝ) :
    blockEqWeightedHess P i x_i u y_i = ∑ r : Fin nx, y_i r • Matrix.of fun a b ↦
      fderiv ℝ (fderiv ℝ (fun w ↦ flattenXUMap (P.eqCon i) w r)) (xuToFlatCLM nx nu (x_i, u))
        (Pi.single a 1) (Pi.single b 1) := rfl

@[simp, grind =] theorem blockEqWeightedHess_apply {N nx nu m : ℕ} (P : BlockNLP N nx nu m)
    (i : Fin N) (x_i : Fin nx → ℝ) (u : Fin nu → ℝ) (y_i : Fin nx → ℝ) (a b : Fin (nx + nu)) :
    blockEqWeightedHess P i x_i u y_i a b = ∑ r : Fin nx, y_i r *
      fderiv ℝ (fderiv ℝ (fun w ↦ flattenXUMap (P.eqCon i) w r)) (xuToFlatCLM nx nu (x_i, u))
        (Pi.single a 1) (Pi.single b 1) := by
  simp [blockEqWeightedHess_def, Matrix.sum_apply]

/-- Symmetry of the weighted equality-constraint Hessian `y_iᵀ ∇² g_i(x_i, u)`. -/
theorem isSymm_blockEqWeightedHess {N nx nu m : ℕ} (P : BlockNLP N nx nu m)
    (i : Fin N) (x_i : Fin nx → ℝ) (u : Fin nu → ℝ) (y_i : Fin nx → ℝ) :
    (blockEqWeightedHess P i x_i u y_i).IsSymm := by
  ext a b; rw [Matrix.transpose_apply, blockEqWeightedHess_apply, blockEqWeightedHess_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hcr : ContDiffAt ℝ 2 (fun w ↦ flattenXUMap (P.eqCon i) w r)
      (xuToFlatCLM nx nu (x_i, u)) := by
    have hcomp : ContDiff ℝ 2 (flattenXUMap (P.eqCon i)) :=
      (P.contDiff_eqCon i).comp (flatToXUCLM nx nu).contDiff
    exact (contDiffAt_apply ℝ (fun _ : Fin nx ↦ ℝ) r _).comp _ hcomp.contDiffAt
  rw [(hcr.isSymmSndFDerivAt (minSmoothness_of_isRCLikeNormedField.le)).eq
    (Pi.single b 1) (Pi.single a 1)]

/-- Support pattern of `blockEqWeightedHess` is symmetric (`Matrix.IsSymmPattern`). -/
theorem isSymmPattern_supportPattern_blockEqWeightedHess {N nx nu m : ℕ}
    (P : BlockNLP N nx nu m) (i : Fin N) (x_i : Fin nx → ℝ) (u : Fin nu → ℝ) (y_i : Fin nx → ℝ) :
    Matrix.IsSymmPattern (blockEqWeightedHess P i x_i u y_i).supportPattern :=
  Matrix.isSymmPattern_supportPattern_of_isSymm (isSymm_blockEqWeightedHess P i x_i u y_i)

/-- Full per-scenario Lagrangian Hessian `∇²_{(x_i, u)} L_i` on `Fin (nx + nu)`. -/
noncomputable def blockLagFullHess {N nx nu m : ℕ} (P : BlockNLP N nx nu m)
    (i : Fin N) (x_i : Fin nx → ℝ) (u : Fin nu → ℝ) (y_i : Fin nx → ℝ) (z_i : Fin m → ℝ) :
    Matrix (Fin (nx + nu)) (Fin (nx + nu)) ℝ := Matrix.of fun a b ↦
  fderiv ℝ (fderiv ℝ (flattenXUMap (P.blockLag i y_i z_i))) (xuToFlatCLM nx nu (x_i, u))
    (Pi.single a 1) (Pi.single b 1)

theorem blockLagFullHess_def {N nx nu m : ℕ} (P : BlockNLP N nx nu m) (i : Fin N)
    (x_i : Fin nx → ℝ) (u : Fin nu → ℝ) (y_i : Fin nx → ℝ) (z_i : Fin m → ℝ) :
    blockLagFullHess P i x_i u y_i z_i = Matrix.of fun a b ↦
      fderiv ℝ (fderiv ℝ (flattenXUMap (P.blockLag i y_i z_i))) (xuToFlatCLM nx nu (x_i, u))
        (Pi.single a 1) (Pi.single b 1) := rfl

@[simp, grind =] theorem blockLagFullHess_apply {N nx nu m : ℕ} (P : BlockNLP N nx nu m)
    (i : Fin N) (x_i : Fin nx → ℝ) (u : Fin nu → ℝ) (y_i : Fin nx → ℝ) (z_i : Fin m → ℝ)
    (a b : Fin (nx + nu)) : blockLagFullHess P i x_i u y_i z_i a b =
      fderiv ℝ (fderiv ℝ (flattenXUMap (P.blockLag i y_i z_i))) (xuToFlatCLM nx nu (x_i, u))
        (Pi.single a 1) (Pi.single b 1) := rfl

private lemma contDiff_blockLag_xu {N nx nu m : ℕ} (P : BlockNLP N nx nu m)
    (i : Fin N) (y_i : Fin nx → ℝ) (z_i : Fin m → ℝ) : ContDiff ℝ 2 (P.blockLag i y_i z_i) :=
  ((P.contDiff_obj i).add (ContDiff.sum fun j _ ↦ contDiff_const.mul
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin nx ↦ ℝ) j).contDiff.comp
      (P.contDiff_eqCon i)))).add (ContDiff.sum fun r _ ↦ contDiff_const.mul
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) r).contDiff.comp
      (P.contDiff_ineqCon i)))

/-- Symmetry of the full per-scenario Lagrangian Hessian `blockLagFullHess`. -/
theorem isSymm_blockLagFullHess {N nx nu m : ℕ} (P : BlockNLP N nx nu m)
    (i : Fin N) (x_i : Fin nx → ℝ) (u : Fin nu → ℝ) (y_i : Fin nx → ℝ) (z_i : Fin m → ℝ) :
    (blockLagFullHess P i x_i u y_i z_i).IsSymm := by
  ext a b; rw [Matrix.transpose_apply, blockLagFullHess_apply, blockLagFullHess_apply]
  have hcr : ContDiffAt ℝ 2 (flattenXUMap (P.blockLag i y_i z_i))
      (xuToFlatCLM nx nu (x_i, u)) :=
    ((contDiff_blockLag_xu P i y_i z_i).comp (flatToXUCLM nx nu).contDiff).contDiffAt
  exact (hcr.isSymmSndFDerivAt (minSmoothness_of_isRCLikeNormedField.le)).eq
    (Pi.single b 1) (Pi.single a 1)

private lemma second_fderiv_flattenXUMap {nx nu : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (xu : (Fin nx → ℝ) × (Fin nu → ℝ)) (v₁ v₂ : Fin (nx + nu) → ℝ) :
    fderiv ℝ (fderiv ℝ (flattenXUMap f)) (xuToFlatCLM nx nu xu) v₁ v₂ =
      fderiv ℝ (fderiv ℝ f) xu (flatToXUCLM nx nu v₁) (flatToXUCLM nx nu v₂) := by
  have h1 : fderiv ℝ (flattenXUMap f) =
      fun z ↦ (fderiv ℝ f (flatToXUCLM nx nu z)).comp (flatToXUCLM nx nu) := funext fun z ↦
    ((hf.differentiable (by norm_num) (flatToXUCLM nx nu z)).hasFDerivAt.comp
      z (flatToXUCLM nx nu).hasFDerivAt).fderiv
  rw [h1]
  have hinner : DifferentiableAt ℝ (fderiv ℝ f) xu :=
    (hf.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hcomp : HasFDerivAt (fun z ↦ fderiv ℝ f (flatToXUCLM nx nu z))
      ((fderiv ℝ (fderiv ℝ f) xu).comp (flatToXUCLM nx nu)) (xuToFlatCLM nx nu xu) := by
    have hinner' : DifferentiableAt ℝ (fderiv ℝ f) (flatToXUCLM nx nu (xuToFlatCLM nx nu xu)) := by
      simpa using hinner
    simpa [Function.comp_def] using hinner'.hasFDerivAt.comp (xuToFlatCLM nx nu xu)
      (flatToXUCLM nx nu).hasFDerivAt
  let post := (ContinuousLinearMap.compL ℝ (Fin (nx + nu) → ℝ)
    ((Fin nx → ℝ) × (Fin nu → ℝ)) ℝ).flip (flatToXUCLM nx nu)
  have h2 := (post.hasFDerivAt.comp (xuToFlatCLM nx nu xu) hcomp).fderiv
  change (fderiv ℝ (⇑post ∘ fun z ↦ fderiv ℝ f (flatToXUCLM nx nu z))
    (xuToFlatCLM nx nu xu)) v₁ v₂ = _
  rw [h2]; simp [post]

/-- Block decomposition of `blockLagFullHess` matching `P.blockHessXX`, `P.blockHessXU`,
`P.blockHessUX`, and `P.blockHessUUi`. -/
theorem blockLagFullHess_blocks {N nx nu m : ℕ} (P : BlockNLP N nx nu m)
    (i : Fin N) (x_i : Fin nx → ℝ) (u : Fin nu → ℝ) (y_i : Fin nx → ℝ) (z_i : Fin m → ℝ) :
    (∀ j₁ j₂, blockLagFullHess P i x_i u y_i z_i (Fin.castAdd nu j₁) (Fin.castAdd nu j₂) =
      P.blockHessXX i x_i u y_i z_i j₁ j₂) ∧
    (∀ j k, blockLagFullHess P i x_i u y_i z_i (Fin.castAdd nu j) (Fin.natAdd nx k) =
      P.blockHessXU i x_i u y_i z_i j k) ∧
    (∀ k j, blockLagFullHess P i x_i u y_i z_i (Fin.natAdd nx k) (Fin.castAdd nu j) =
      P.blockHessUX i x_i u y_i z_i k j) ∧
    (∀ k₁ k₂, blockLagFullHess P i x_i u y_i z_i (Fin.natAdd nx k₁) (Fin.natAdd nx k₂) =
      P.blockHessUUi i x_i u y_i z_i k₁ k₂) := by
  have hcr := contDiff_blockLag_xu P i y_i z_i
  refine ⟨fun j₁ j₂ ↦ ?_, fun j k ↦ ?_, fun k j ↦ ?_, fun k₁ k₂ ↦ ?_⟩ <;>
    simp [blockLagFullHess_apply, second_fderiv_flattenXUMap hcr]

/-- Shared-AST reverse-adjoint factorization: `reverseAdjoint` of `g_i = L_g *ᵥ ψ` with adjoint
`y_i` equals `reverseAdjoint` of `ψ` with adjoint `L_gᵀ *ᵥ y_i`. -/
theorem reverseAdjoint_eqCon_sharedAST {N nx nu m nb : ℕ} (P : BlockNLP N nx nu m)
    (Lg : Matrix (Fin nx) (Fin nb) ℝ) (ψ : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nb → ℝ))
    (i : Fin N) (x_i : Fin nx → ℝ) (u : Fin nu → ℝ) (y_i : Fin nx → ℝ)
    (hψ : DifferentiableAt ℝ ψ (x_i, u)) (hAST : ∀ xu, P.eqCon i xu = Lg *ᵥ ψ xu) :
    reverseAdjoint (flattenXUMap (P.eqCon i)) (xuToFlatCLM nx nu (x_i, u), y_i) =
      reverseAdjoint (flattenXUMap ψ) (xuToFlatCLM nx nu (x_i, u), Lgᵀ *ᵥ y_i) := by
  rw [reverseAdjoint_eq_transpose_mulVec, reverseAdjoint_eq_transpose_mulVec]
  have hL : DifferentiableAt ℝ (fun v : Fin nb → ℝ ↦ Lg *ᵥ v)
      (flattenXUMap ψ (xuToFlatCLM nx nu (x_i, u))) := (mulVecCLM Lg).differentiableAt
  have hψf : DifferentiableAt ℝ (flattenXUMap ψ) (xuToFlatCLM nx nu (x_i, u)) := by
    have h1 : DifferentiableAt ℝ ψ (flatToXUCLM nx nu (xuToFlatCLM nx nu (x_i, u))) := by
      simpa using hψ
    exact h1.comp (xuToFlatCLM nx nu (x_i, u)) (flatToXUCLM nx nu).differentiableAt
  have hcomp : flattenXUMap (P.eqCon i) = (fun v : Fin nb → ℝ ↦ Lg *ᵥ v) ∘ flattenXUMap ψ :=
    funext fun z ↦ hAST (flatToXUCLM nx nu z)
  have hjacL : coordJacobian (fun v : Fin nb → ℝ ↦ Lg *ᵥ v)
      (flattenXUMap ψ (xuToFlatCLM nx nu (x_i, u))) = Lg := by
    ext j b; rw [coordJacobian_apply]
    change (fderiv ℝ (mulVecCLM Lg) _ (Pi.single b 1)) j = Lg j b
    rw [(mulVecCLM Lg).hasFDerivAt.fderiv]
    change (Lg *ᵥ Pi.single b (1 : ℝ)) j = Lg j b
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hcomp, coordJacobian_comp hL hψf, hjacL, Matrix.transpose_mul, Matrix.mulVec_mulVec]

/-- Forward-over-reverse second-order matrix evaluation recovers `y_iᵀ ∇² g_i(x_i, u) * V`. -/
theorem forwardOverReverseAD_eqCon_matrix {N nx nu m p : ℕ} (P : BlockNLP N nx nu m)
    (i : Fin N) (x_i : Fin nx → ℝ) (u : Fin nu → ℝ) (y_i : Fin nx → ℝ)
    (V : Matrix (Fin (nx + nu)) (Fin p) ℝ) :
    Matrix.of (fun a k ↦ forwardOverReverseAD (flattenXUMap (P.eqCon i))
        (xuToFlatCLM nx nu (x_i, u)) y_i (fun l ↦ V l k) 0 a) =
      blockEqWeightedHess P i x_i u y_i * V := by
  have hcr : ContDiffAt ℝ 2 (flattenXUMap (P.eqCon i)) (xuToFlatCLM nx nu (x_i, u)) :=
    ((P.contDiff_eqCon i).comp (flatToXUCLM nx nu).contDiff).contDiffAt
  ext a k; rw [Matrix.of_apply, forwardOverReverseAD_matrix hcr y_i V a k, blockEqWeightedHess_def]

/-- Forward-over-reverse evaluation on `P.blockLag i` with unit adjoint recovers
`blockLagFullHess P i x_i u y_i z_i * V`. -/
theorem forwardOverReverseAD_blockLag_matrix {N nx nu m p : ℕ} (P : BlockNLP N nx nu m)
    (i : Fin N) (x_i : Fin nx → ℝ) (u : Fin nu → ℝ) (y_i : Fin nx → ℝ) (z_i : Fin m → ℝ)
    (V : Matrix (Fin (nx + nu)) (Fin p) ℝ) :
    Matrix.of (fun a k ↦ forwardOverReverseAD
        (fun w (_ : Fin 1) ↦ flattenXUMap (P.blockLag i y_i z_i) w)
        (xuToFlatCLM nx nu (x_i, u)) (fun _ ↦ 1) (fun l ↦ V l k) 0 a) =
      blockLagFullHess P i x_i u y_i z_i * V := by
  have hcr : ContDiffAt ℝ 2 (fun w (_ : Fin 1) ↦ flattenXUMap (P.blockLag i y_i z_i) w)
      (xuToFlatCLM nx nu (x_i, u)) := contDiffAt_pi.mpr fun _ ↦
    ((contDiff_blockLag_xu P i y_i z_i).comp (flatToXUCLM nx nu).contDiff).contDiffAt
  ext a k; rw [Matrix.of_apply, forwardOverReverseAD_matrix hcr (fun _ ↦ 1) V a k]
  simp [blockLagFullHess_def, flattenXUMap_def]

/-- Symmetric compressed Hessian entry recovery for `blockEqWeightedHess`. -/
theorem symm_forwardOverReverseAD_eqCon_seedMatrix {N nx nu m p : ℕ} (P : BlockNLP N nx nu m)
    (i : Fin N) (x_i : Fin nx → ℝ) (u : Fin nu → ℝ) (y_i : Fin nx → ℝ)
    {S : Set (Fin (nx + nu) × Fin (nx + nu))}
    (hSub : (blockEqWeightedHess P i x_i u y_i).supportPattern ⊆ S)
    (C : (Matrix.colConflictGraph S).Coloring (Fin p)) {a b : Fin (nx + nu)} (hab : (a, b) ∈ S) :
    blockEqWeightedHess P i x_i u y_i b a =
      forwardOverReverseAD (flattenXUMap (P.eqCon i)) (xuToFlatCLM nx nu (x_i, u)) y_i
        (fun l ↦ (Matrix.seedMatrix (R := ℝ) C) l (C b)) 0 a := by
  have hmat := forwardOverReverseAD_eqCon_matrix P i x_i u y_i (Matrix.seedMatrix (R := ℝ) C)
  have hrec := Matrix.symm_mul_seedMatrix_apply_of_supportPattern_subset
    (isSymm_blockEqWeightedHess P i x_i u y_i) hSub C hab
  rw [← hmat] at hrec; exact hrec

/-- Full symmetric compressed recovery of `blockEqWeightedHess`. -/
theorem recoverColCompressed_forwardOverReverseAD_eqCon {N nx nu m p : ℕ}
    (P : BlockNLP N nx nu m) (i : Fin N) (x_i : Fin nx → ℝ) (u : Fin nu → ℝ) (y_i : Fin nx → ℝ)
    (S : Set (Fin (nx + nu) × Fin (nx + nu))) [DecidablePred (· ∈ S)]
    (C : (Matrix.colConflictGraph S).Coloring (Fin p))
    (hSub : (blockEqWeightedHess P i x_i u y_i).supportPattern ⊆ S) :
    Matrix.recoverColCompressed S C (Matrix.of fun a k ↦ forwardOverReverseAD
        (flattenXUMap (P.eqCon i)) (xuToFlatCLM nx nu (x_i, u)) y_i
        (fun l ↦ (Matrix.seedMatrix (R := ℝ) C) l k) 0 a) = blockEqWeightedHess P i x_i u y_i := by
  rw [forwardOverReverseAD_eqCon_matrix]
  exact Matrix.recoverColCompressed_mul_seedMatrix_eq_self S C hSub

/-- Symmetric compressed Hessian entry recovery for `blockLagFullHess`. -/
theorem symm_forwardOverReverseAD_blockLag_seedMatrix {N nx nu m p : ℕ} (P : BlockNLP N nx nu m)
    (i : Fin N) (x_i : Fin nx → ℝ) (u : Fin nu → ℝ) (y_i : Fin nx → ℝ) (z_i : Fin m → ℝ)
    {S : Set (Fin (nx + nu) × Fin (nx + nu))}
    (hSub : (blockLagFullHess P i x_i u y_i z_i).supportPattern ⊆ S)
    (C : (Matrix.colConflictGraph S).Coloring (Fin p)) {a b : Fin (nx + nu)} (hab : (a, b) ∈ S) :
    blockLagFullHess P i x_i u y_i z_i b a =
      forwardOverReverseAD (fun w (_ : Fin 1) ↦ flattenXUMap (P.blockLag i y_i z_i) w)
        (xuToFlatCLM nx nu (x_i, u)) (fun _ ↦ 1)
        (fun l ↦ (Matrix.seedMatrix (R := ℝ) C) l (C b)) 0 a := by
  have hmat := forwardOverReverseAD_blockLag_matrix P i x_i u y_i z_i
    (Matrix.seedMatrix (R := ℝ) C)
  have hrec := Matrix.symm_mul_seedMatrix_apply_of_supportPattern_subset
    (isSymm_blockLagFullHess P i x_i u y_i z_i) hSub C hab
  rw [← hmat] at hrec; exact hrec

end SecondOrderADAndColoring

/-! ### 4. Coarse `P`-GPU Partition, Sparse LU, Local 3-Step Reduction, Erratum, and AllReduce -/

section ParallelReductionAndAllReduce

/-- Global scenario index assigned to MPI rank `p : Fin P` and local scenario `l : Fin M`. -/
def scenarioIdx {P M : ℕ} (p : Fin P) (l : Fin M) : Fin (P * M) := finProdFinEquiv (p, l)

theorem scenarioIdx_def {P M : ℕ} (p : Fin P) (l : Fin M) :
    scenarioIdx p l = finProdFinEquiv (p, l) := rfl
@[simp, grind =] theorem scenarioIdx_val {P M : ℕ} (p : Fin P) (l : Fin M) :
    (scenarioIdx p l : ℕ) = l.1 + M * p.1 := rfl
theorem scenarioIdx_injective {P M : ℕ} :
    Function.Injective (fun pl : Fin P × Fin M ↦ scenarioIdx pl.1 pl.2) :=
  finProdFinEquiv.injective

/-- Finite set of global scenario indices evaluated locally on GPU rank `p : Fin P`. -/
def batchRange (P M : ℕ) (p : Fin P) : Finset (Fin (P * M)) := Finset.univ.image (scenarioIdx p)
theorem batchRange_def (P M : ℕ) (p : Fin P) :
    batchRange P M p = Finset.univ.image (scenarioIdx p) := rfl
@[simp, grind =] theorem mem_batchRange_iff {P M : ℕ} {p : Fin P} {i : Fin (P * M)} :
    i ∈ batchRange P M p ↔ ∃ l : Fin M, scenarioIdx p l = i := by simp [batchRange_def]

theorem card_batchRange (P M : ℕ) (p : Fin P) : (batchRange P M p).card = M := by
  rw [batchRange_def, Finset.card_image_of_injective _ fun l₁ l₂ h ↦
    (Prod.mk.inj (scenarioIdx_injective (P := P) (M := M) (a₁ := (p, l₁)) (a₂ := (p, l₂)) h)).2,
    Finset.card_fin]

theorem batchRange_pairwiseDisjoint (P M : ℕ) :
    Pairwise fun p₁ p₂ : Fin P ↦ Disjoint (batchRange P M p₁) (batchRange P M p₂) := by
  intro p₁ p₂ hne; rw [Finset.disjoint_left]; intro i hi₁ hi₂
  rcases mem_batchRange_iff.mp hi₁ with ⟨l₁, rfl⟩
  rcases mem_batchRange_iff.mp hi₂ with ⟨l₂, h₂⟩
  exact hne (Prod.mk.inj (scenarioIdx_injective
    (P := P) (M := M) (a₁ := (p₁, l₁)) (a₂ := (p₂, l₂)) h₂.symm)).1

theorem biUnion_batchRange_eq_univ (P M : ℕ) :
    Finset.univ.biUnion (batchRange P M) = (Finset.univ : Finset (Fin (P * M))) := by
  ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_batchRange_iff, iff_true]
  exact ⟨(finProdFinEquiv.symm i).1, (finProdFinEquiv.symm i).2,
    finProdFinEquiv.apply_symm_apply i⟩

/-- Summing over all `P * M` scenarios factors across ranks `p : Fin P` and local `l : Fin M`. -/
theorem sum_scenarios_eq_sum_ranks {P M : ℕ} {α : Type*} [AddCommMonoid α] (f : Fin (P * M) → α) :
    ∑ i : Fin (P * M), f i = ∑ p : Fin P, ∑ l : Fin M, f (scenarioIdx p l) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv finProdFinEquiv.symm f (fun pl ↦ f (scenarioIdx pl.1 pl.2)) fun i ↦
    congrArg f (finProdFinEquiv.apply_symm_apply i).symm

theorem fig2_batchRange_zero : batchRange 4 4 0 = {0, 1, 2, 3} := by decide
theorem fig2_batchRange_one : batchRange 4 4 1 = {4, 5, 6, 7} := by decide
theorem fig2_batchRange_two : batchRange 4 4 2 = {8, 9, 10, 11} := by decide
theorem fig2_batchRange_three : batchRange 4 4 3 = {12, 13, 14, 15} := by decide

/-- **Sparse LU backsolve identity**: if `P * Gx * Q = L * U` with two-sided inverses
`Pinv, Qinv, Linv, Uinv`, then `Q * Uinv * Linv * P` is the exact two-sided inverse of `Gx`, and
`(Q * Uinv * Linv * P) *ᵥ b` solves `Gx *ᵥ x = b`. -/
theorem sparseLU_inv_eq {α R : Type*} [Fintype α] [DecidableEq α] [Semiring R]
    {P Gx Q L U Pinv Qinv Linv Uinv : Matrix α α R} (hLU : P * Gx * Q = L * U)
    (hPR : P * Pinv = 1) (hPL : Pinv * P = 1) (hQR : Q * Qinv = 1) (hQL : Qinv * Q = 1)
    (hLR : L * Linv = 1) (hLL : Linv * L = 1) (hUR : U * Uinv = 1) (hUL : Uinv * U = 1) :
    Gx * (Q * Uinv * Linv * P) = 1 ∧ (Q * Uinv * Linv * P) * Gx = 1 ∧
      ∀ b : α → R, Gx *ᵥ ((Q * Uinv * Linv * P) *ᵥ b) = b := by
  have hGx : Gx = Pinv * L * U * Qinv := by
    calc Gx = (Pinv * P) * Gx * (Q * Qinv) := by rw [hPL, Matrix.one_mul, hQR, Matrix.mul_one]
      _ = Pinv * (P * Gx * Q) * Qinv := by simp only [Matrix.mul_assoc]
      _ = Pinv * L * U * Qinv := by rw [hLU]; simp only [Matrix.mul_assoc]
  have hR : Gx * (Q * Uinv * Linv * P) = 1 := by
    rw [hGx]
    calc (Pinv * L * U * Qinv) * (Q * Uinv * Linv * P)
          = Pinv * L * U * (Qinv * Q) * Uinv * Linv * P := by simp only [Matrix.mul_assoc]
      _ = Pinv * L * (U * Uinv) * Linv * P := by
        rw [hQL, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Pinv * (L * Linv) * P := by rw [hUR, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hLR, Matrix.mul_one, hPL]
  have hL : (Q * Uinv * Linv * P) * Gx = 1 := by
    rw [hGx]
    calc (Q * Uinv * Linv * P) * (Pinv * L * U * Qinv)
          = Q * Uinv * Linv * (P * Pinv) * L * U * Qinv := by simp only [Matrix.mul_assoc]
      _ = Q * Uinv * (Linv * L) * U * Qinv := by
        rw [hPR, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Q * (Uinv * U) * Qinv := by rw [hLL, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hUL, Matrix.mul_one, hQR]
  refine ⟨hR, hL, fun b ↦ ?_⟩; rw [Matrix.mulVec_mulVec, hR, Matrix.one_mulVec]

/-- Permutation and triangular LU specialization over `ℝ`. -/
theorem sparseLU_perm_triangular_inv_eq {α : Type*} [Fintype α] [LinearOrder α]
    {σ τ : Equiv.Perm α} {Gx L U : Matrix α α ℝ}
    (hLU : σ.permMatrix ℝ * Gx * τ.permMatrix ℝ = L * U)
    (hLtri : L ∈ sparsitySubmodule ℝ (lowerTriangularSparsity α)) (hLdiag : ∀ i, L i i ≠ 0)
    (hUtri : U ∈ sparsitySubmodule ℝ (upperTriangularSparsity α)) (hUdiag : ∀ i, U i i ≠ 0) :
    IsUnit Gx ∧ Gx⁻¹ = τ.permMatrix ℝ * U⁻¹ * L⁻¹ * σ.permMatrix ℝ := by
  have hperm : ∀ ρ : Equiv.Perm α, IsUnit (ρ.permMatrix ℝ) := fun ρ ↦ ⟨⟨ρ.permMatrix ℝ,
    ρ⁻¹.permMatrix ℝ, by rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one],
    by rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]⟩, rfl⟩
  have hLu : IsUnit L := (Matrix.isUnit_iff_forall_diag_ne_zero_of_mem_lowerTriangular hLtri).mpr
    hLdiag
  have hUu : IsUnit U := (Matrix.isUnit_iff_forall_diag_ne_zero_of_mem_upperTriangular hUtri).mpr
    hUdiag
  obtain ⟨hR, hL_inv, _⟩ := sparseLU_inv_eq hLU
    (Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hperm σ)))
    (Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (hperm σ)))
    (Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hperm τ)))
    (Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (hperm τ)))
    (Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hLu))
    (Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hLu))
    (Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hUu))
    (Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hUu))
  exact ⟨⟨⟨Gx, τ.permMatrix ℝ * U⁻¹ * L⁻¹ * σ.permMatrix ℝ, hR, hL_inv⟩, rfl⟩,
    Matrix.inv_eq_right_inv hR⟩

/-- Equivalence mapping `(Fin nx × Fin M)` to flat batch state index `Fin (M * nx)`. -/
def batchStateEquiv (M nx : ℕ) : Fin nx × Fin M ≃ Fin (M * nx) :=
  (Equiv.prodComm (Fin nx) (Fin M)).trans finProdFinEquiv

/-- Block-diagonal assembly of `M` square `Fin nx × Fin nx` blocks on `Fin (M * nx)`. -/
def batchBlockDiag {M nx : ℕ} (A : Fin M → Matrix (Fin nx) (Fin nx) ℝ) :
    Matrix (Fin (M * nx)) (Fin (M * nx)) ℝ :=
  Matrix.reindex (batchStateEquiv M nx) (batchStateEquiv M nx) (Matrix.blockDiagonal A)
theorem batchBlockDiag_def {M nx : ℕ} (A : Fin M → Matrix (Fin nx) (Fin nx) ℝ) :
    batchBlockDiag A =
      Matrix.reindex (batchStateEquiv M nx) (batchStateEquiv M nx) (Matrix.blockDiagonal A) := rfl
@[simp, grind =] theorem batchBlockDiag_apply {M nx : ℕ} (A : Fin M → Matrix (Fin nx) (Fin nx) ℝ)
    (a b : Fin (M * nx)) : batchBlockDiag A a b =
      Matrix.blockDiagonal A ((batchStateEquiv M nx).symm a) ((batchStateEquiv M nx).symm b) := rfl
theorem batchBlockDiag_mul {M nx : ℕ} (A B : Fin M → Matrix (Fin nx) (Fin nx) ℝ) :
    batchBlockDiag A * batchBlockDiag B = batchBlockDiag (fun l ↦ A l * B l) := by
  simp only [batchBlockDiag_def, ← Matrix.coe_reindexRingEquiv ℝ (batchStateEquiv M nx)]
  rw [← map_mul (Matrix.reindexRingEquiv ℝ (batchStateEquiv M nx)), ← Matrix.blockDiagonal_mul]
theorem batchBlockDiag_one {M nx : ℕ} :
    batchBlockDiag (fun _ : Fin M ↦ (1 : Matrix (Fin nx) (Fin nx) ℝ)) = 1 := by
  change Matrix.reindexRingEquiv ℝ (batchStateEquiv M nx)
    (Matrix.blockDiagonal (1 : Fin M → Matrix (Fin nx) (Fin nx) ℝ)) = 1
  rw [Matrix.blockDiagonal_one, map_one]

/-- Column-stacked assembly of `M` matrices `Fin nx × Fin nu` into `Fin (M * nx) × Fin nu`. -/
def batchColStack {M nx nu : ℕ} (B : Fin M → Matrix (Fin nx) (Fin nu) ℝ) :
    Matrix (Fin (M * nx)) (Fin nu) ℝ :=
  Matrix.of fun a k ↦ B ((batchStateEquiv M nx).symm a).2 ((batchStateEquiv M nx).symm a).1 k
@[simp, grind =] theorem batchColStack_apply {M nx nu : ℕ} (B : Fin M → Matrix (Fin nx) (Fin nu) ℝ)
    (a : Fin (M * nx)) (k : Fin nu) : batchColStack B a k =
      B ((batchStateEquiv M nx).symm a).2 ((batchStateEquiv M nx).symm a).1 k := rfl

/-- Row-stacked assembly of `M` matrices `Fin nu × Fin nx` into `Fin nu × Fin (M * nx)`. -/
def batchRowStack {M nx nu : ℕ} (C : Fin M → Matrix (Fin nu) (Fin nx) ℝ) :
    Matrix (Fin nu) (Fin (M * nx)) ℝ :=
  Matrix.of fun k a ↦ C ((batchStateEquiv M nx).symm a).2 k ((batchStateEquiv M nx).symm a).1
@[simp, grind =] theorem batchRowStack_apply {M nx nu : ℕ} (C : Fin M → Matrix (Fin nu) (Fin nx) ℝ)
    (k : Fin nu) (a : Fin (M * nx)) : batchRowStack C k a =
      C ((batchStateEquiv M nx).symm a).2 k ((batchStateEquiv M nx).symm a).1 := rfl
@[simp] lemma transpose_batchColStack {M nx nu : ℕ} (B : Fin M → Matrix (Fin nx) (Fin nu) ℝ) :
    (batchColStack B)ᵀ = batchRowStack (fun l ↦ (B l)ᵀ) := rfl
@[simp] lemma neg_batchColStack {M nx nu : ℕ} (B : Fin M → Matrix (Fin nx) (Fin nu) ℝ) :
    -batchColStack B = batchColStack (fun l ↦ -B l) := rfl

private lemma batchBlockDiag_mul_batchColStack {M nx nu : ℕ}
    (A : Fin M → Matrix (Fin nx) (Fin nx) ℝ) (B : Fin M → Matrix (Fin nx) (Fin nu) ℝ) :
    batchBlockDiag A * batchColStack B = batchColStack (fun l ↦ A l * B l) := by
  ext a k; rw [Matrix.mul_apply, batchColStack_apply]
  have he : ∑ b : Fin (M * nx), batchBlockDiag A a b * batchColStack B b k =
      ∑ p : Fin nx × Fin M, Matrix.blockDiagonal A ((batchStateEquiv M nx).symm a) p *
        B p.2 p.1 k := Fintype.sum_equiv (batchStateEquiv M nx).symm _ _ fun b ↦ by
    simp [batchBlockDiag_apply, batchColStack_apply]
  rw [he, Fintype.sum_prod_type, Finset.sum_comm]; simp_rw [Matrix.blockDiagonal_apply]
  rw [Finset.sum_eq_single ((batchStateEquiv M nx).symm a).2]
  · simp [Matrix.mul_apply]
  · intro l _ hl; simp [hl.symm]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

private lemma batchRowStack_mul_batchColStack {M nx nu : ℕ}
    (C : Fin M → Matrix (Fin nu) (Fin nx) ℝ) (B : Fin M → Matrix (Fin nx) (Fin nu) ℝ) :
    batchRowStack C * batchColStack B = ∑ l : Fin M, C l * B l := by
  ext k₁ k₂; rw [Matrix.mul_apply, Matrix.sum_apply]
  have he : ∑ a : Fin (M * nx), batchRowStack C k₁ a * batchColStack B a k₂ =
      ∑ p : Fin nx × Fin M, C p.2 k₁ p.1 * B p.2 p.1 k₂ :=
    Fintype.sum_equiv (batchStateEquiv M nx).symm _ _ fun a ↦ by
      simp [batchRowStack_apply, batchColStack_apply]
  rw [he, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_; simp [Matrix.mul_apply]

/-- Step 1 of the local 3-step reduction: `T_x = -(G_x^{1:M})⁻¹ (G_u^{1:M} V)`. -/
def localStep1Tx {M nx nu nBatch : ℕ} (GxInv : Matrix (Fin (M * nx)) (Fin (M * nx)) ℝ)
    (GuBatch : Matrix (Fin (M * nx)) (Fin nu) ℝ) (V : Matrix (Fin nu) (Fin nBatch) ℝ) :
    Matrix (Fin (M * nx)) (Fin nBatch) ℝ := -(GxInv * (GuBatch * V))
theorem localStep1Tx_def {M nx nu nBatch : ℕ} (GxInv : Matrix (Fin (M * nx)) (Fin (M * nx)) ℝ)
    (GuBatch : Matrix (Fin (M * nx)) (Fin nu) ℝ) (V : Matrix (Fin nu) (Fin nBatch) ℝ) :
    localStep1Tx GxInv GuBatch V = -(GxInv * (GuBatch * V)) := rfl
@[simp, grind =] theorem localStep1Tx_apply {M nx nu nBatch : ℕ}
    (GxInv : Matrix (Fin (M * nx)) (Fin (M * nx)) ℝ) (GuBatch : Matrix (Fin (M * nx)) (Fin nu) ℝ)
    (V : Matrix (Fin nu) (Fin nBatch) ℝ) (a : Fin (M * nx)) (c : Fin nBatch) :
    localStep1Tx GxInv GuBatch V a c = (-(GxInv * (GuBatch * V))) a c := rfl

/-- Step 2 (`L_x`) of the local 3-step reduction: `L_x = K_{xx}^{1:M} T_x + K_{xu}^{1:M} V`. -/
def localStep2Lx {M nx nu nBatch : ℕ} (Kxx : Matrix (Fin (M * nx)) (Fin (M * nx)) ℝ)
    (Kxu : Matrix (Fin (M * nx)) (Fin nu) ℝ) (Tx : Matrix (Fin (M * nx)) (Fin nBatch) ℝ)
    (V : Matrix (Fin nu) (Fin nBatch) ℝ) : Matrix (Fin (M * nx)) (Fin nBatch) ℝ :=
  Kxx * Tx + Kxu * V
theorem localStep2Lx_def {M nx nu nBatch : ℕ} (Kxx : Matrix (Fin (M * nx)) (Fin (M * nx)) ℝ)
    (Kxu : Matrix (Fin (M * nx)) (Fin nu) ℝ) (Tx : Matrix (Fin (M * nx)) (Fin nBatch) ℝ)
    (V : Matrix (Fin nu) (Fin nBatch) ℝ) : localStep2Lx Kxx Kxu Tx V = Kxx * Tx + Kxu * V := rfl
@[simp, grind =] theorem localStep2Lx_apply {M nx nu nBatch : ℕ}
    (Kxx : Matrix (Fin (M * nx)) (Fin (M * nx)) ℝ) (Kxu : Matrix (Fin (M * nx)) (Fin nu) ℝ)
    (Tx : Matrix (Fin (M * nx)) (Fin nBatch) ℝ) (V : Matrix (Fin nu) (Fin nBatch) ℝ)
    (a : Fin (M * nx)) (c : Fin nBatch) :
    localStep2Lx Kxx Kxu Tx V a c = (Kxx * Tx + Kxu * V) a c := rfl

/-- Step 2 (`L_u`) of the local 3-step reduction: `L_u = K_{ux}^{1:M} T_x + K_{uu}^{1:M} V`. -/
def localStep2Lu {M nx nu nBatch : ℕ} (Kux : Matrix (Fin nu) (Fin (M * nx)) ℝ)
    (Kuu : Matrix (Fin nu) (Fin nu) ℝ) (Tx : Matrix (Fin (M * nx)) (Fin nBatch) ℝ)
    (V : Matrix (Fin nu) (Fin nBatch) ℝ) : Matrix (Fin nu) (Fin nBatch) ℝ := Kux * Tx + Kuu * V
theorem localStep2Lu_def {M nx nu nBatch : ℕ} (Kux : Matrix (Fin nu) (Fin (M * nx)) ℝ)
    (Kuu : Matrix (Fin nu) (Fin nu) ℝ) (Tx : Matrix (Fin (M * nx)) (Fin nBatch) ℝ)
    (V : Matrix (Fin nu) (Fin nBatch) ℝ) : localStep2Lu Kux Kuu Tx V = Kux * Tx + Kuu * V := rfl
@[simp, grind =] theorem localStep2Lu_apply {M nx nu nBatch : ℕ}
    (Kux : Matrix (Fin nu) (Fin (M * nx)) ℝ) (Kuu : Matrix (Fin nu) (Fin nu) ℝ)
    (Tx : Matrix (Fin (M * nx)) (Fin nBatch) ℝ) (V : Matrix (Fin nu) (Fin nBatch) ℝ)
    (k : Fin nu) (c : Fin nBatch) : localStep2Lu Kux Kuu Tx V k c = (Kux * Tx + Kuu * V) k c := rfl

/-- Repaired Step 3 of the local 3-step batch reduction:
`localReducedMul ... V = L_u - (G_u^{1:M})^\top (G_x^{1:M})^{-\top} L_x`. -/
def localReducedMul {M nx nu nBatch : ℕ} (GxInv : Matrix (Fin (M * nx)) (Fin (M * nx)) ℝ)
    (GuBatch : Matrix (Fin (M * nx)) (Fin nu) ℝ) (Kxx : Matrix (Fin (M * nx)) (Fin (M * nx)) ℝ)
    (Kxu : Matrix (Fin (M * nx)) (Fin nu) ℝ) (Kux : Matrix (Fin nu) (Fin (M * nx)) ℝ)
    (Kuu : Matrix (Fin nu) (Fin nu) ℝ) (V : Matrix (Fin nu) (Fin nBatch) ℝ) :
    Matrix (Fin nu) (Fin nBatch) ℝ :=
  let Tx := localStep1Tx GxInv GuBatch V
  localStep2Lu Kux Kuu Tx V - GuBatchᵀ * (GxInvᵀ * localStep2Lx Kxx Kxu Tx V)
theorem localReducedMul_def {M nx nu nBatch : ℕ} (GxInv : Matrix (Fin (M * nx)) (Fin (M * nx)) ℝ)
    (GuBatch : Matrix (Fin (M * nx)) (Fin nu) ℝ) (Kxx : Matrix (Fin (M * nx)) (Fin (M * nx)) ℝ)
    (Kxu : Matrix (Fin (M * nx)) (Fin nu) ℝ) (Kux : Matrix (Fin nu) (Fin (M * nx)) ℝ)
    (Kuu : Matrix (Fin nu) (Fin nu) ℝ) (V : Matrix (Fin nu) (Fin nBatch) ℝ) :
    localReducedMul GxInv GuBatch Kxx Kxu Kux Kuu V =
      localStep2Lu Kux Kuu (localStep1Tx GxInv GuBatch V) V -
        GuBatchᵀ * (GxInvᵀ * localStep2Lx Kxx Kxu (localStep1Tx GxInv GuBatch V) V) := rfl
@[simp, grind =] theorem localReducedMul_apply {M nx nu nBatch : ℕ}
    (GxInv : Matrix (Fin (M * nx)) (Fin (M * nx)) ℝ) (GuBatch : Matrix (Fin (M * nx)) (Fin nu) ℝ)
    (Kxx : Matrix (Fin (M * nx)) (Fin (M * nx)) ℝ) (Kxu : Matrix (Fin (M * nx)) (Fin nu) ℝ)
    (Kux : Matrix (Fin nu) (Fin (M * nx)) ℝ) (Kuu : Matrix (Fin nu) (Fin nu) ℝ)
    (V : Matrix (Fin nu) (Fin nBatch) ℝ) (k : Fin nu) (c : Fin nBatch) :
    localReducedMul GxInv GuBatch Kxx Kxu Kux Kuu V k c =
      (localStep2Lu Kux Kuu (localStep1Tx GxInv GuBatch V) V -
        GuBatchᵀ * (GxInvᵀ * localStep2Lx Kxx Kxu (localStep1Tx GxInv GuBatch V) V)) k c := rfl

/-- Batch reduction operator `Z^{1:M} = [-(G_x^{1:M})⁻¹ G_u^{1:M}; I]`. -/
def batchReductionOp {M nx nu : ℕ} (GxInv : Matrix (Fin (M * nx)) (Fin (M * nx)) ℝ)
    (GuBatch : Matrix (Fin (M * nx)) (Fin nu) ℝ) : Matrix (Fin (M * nx) ⊕ Fin nu) (Fin nu) ℝ :=
  Matrix.fromRows (-(GxInv * GuBatch)) (1 : Matrix (Fin nu) (Fin nu) ℝ)
theorem batchReductionOp_def {M nx nu : ℕ} (GxInv : Matrix (Fin (M * nx)) (Fin (M * nx)) ℝ)
    (GuBatch : Matrix (Fin (M * nx)) (Fin nu) ℝ) : batchReductionOp GxInv GuBatch =
      Matrix.fromRows (-(GxInv * GuBatch)) (1 : Matrix (Fin nu) (Fin nu) ℝ) := rfl
@[simp, grind =] theorem batchReductionOp_apply_inl {M nx nu : ℕ}
    (GxInv : Matrix (Fin (M * nx)) (Fin (M * nx)) ℝ) (GuBatch : Matrix (Fin (M * nx)) (Fin nu) ℝ)
    (a : Fin (M * nx)) (k : Fin nu) :
    batchReductionOp GxInv GuBatch (Sum.inl a) k = (-(GxInv * GuBatch)) a k := rfl
@[simp, grind =] theorem batchReductionOp_apply_inr {M nx nu : ℕ}
    (GxInv : Matrix (Fin (M * nx)) (Fin (M * nx)) ℝ) (GuBatch : Matrix (Fin (M * nx)) (Fin nu) ℝ)
    (k₁ k₂ : Fin nu) :
    batchReductionOp GxInv GuBatch (Sum.inr k₁) k₂ = (1 : Matrix (Fin nu) (Fin nu) ℝ) k₁ k₂ := rfl

/-- Batch condensed matrix `K^{1:M} = [K_{xx}, K_{xu}; K_{ux}, K_{uu}]`. -/
def batchCondensedK {M nx nu : ℕ} (Kxx : Matrix (Fin (M * nx)) (Fin (M * nx)) ℝ)
    (Kxu : Matrix (Fin (M * nx)) (Fin nu) ℝ) (Kux : Matrix (Fin nu) (Fin (M * nx)) ℝ)
    (Kuu : Matrix (Fin nu) (Fin nu) ℝ) :
    Matrix (Fin (M * nx) ⊕ Fin nu) (Fin (M * nx) ⊕ Fin nu) ℝ := Matrix.fromBlocks Kxx Kxu Kux Kuu
theorem batchCondensedK_def {M nx nu : ℕ} (Kxx : Matrix (Fin (M * nx)) (Fin (M * nx)) ℝ)
    (Kxu : Matrix (Fin (M * nx)) (Fin nu) ℝ) (Kux : Matrix (Fin nu) (Fin (M * nx)) ℝ)
    (Kuu : Matrix (Fin nu) (Fin nu) ℝ) :
    batchCondensedK Kxx Kxu Kux Kuu = Matrix.fromBlocks Kxx Kxu Kux Kuu := rfl
@[simp, grind =] theorem batchCondensedK_apply_inl_inl {M nx nu : ℕ}
    (Kxx : Matrix (Fin (M * nx)) (Fin (M * nx)) ℝ) (Kxu : Matrix (Fin (M * nx)) (Fin nu) ℝ)
    (Kux : Matrix (Fin nu) (Fin (M * nx)) ℝ) (Kuu : Matrix (Fin nu) (Fin nu) ℝ)
    (a b : Fin (M * nx)) : batchCondensedK Kxx Kxu Kux Kuu (Sum.inl a) (Sum.inl b) = Kxx a b := rfl

/-- **Correctness of the repaired 3-step local batch reduction**:
`localReducedMul GxInv GuBatch Kxx Kxu Kux Kuu V = (Z^{1:M})ᵀ K^{1:M} Z^{1:M} V`. -/
theorem localReducedMul_eq {M nx nu nBatch : ℕ} (GxInv : Matrix (Fin (M * nx)) (Fin (M * nx)) ℝ)
    (GuBatch : Matrix (Fin (M * nx)) (Fin nu) ℝ) (Kxx : Matrix (Fin (M * nx)) (Fin (M * nx)) ℝ)
    (Kxu : Matrix (Fin (M * nx)) (Fin nu) ℝ) (Kux : Matrix (Fin nu) (Fin (M * nx)) ℝ)
    (Kuu : Matrix (Fin nu) (Fin nu) ℝ) (V : Matrix (Fin nu) (Fin nBatch) ℝ) :
    localReducedMul GxInv GuBatch Kxx Kxu Kux Kuu V = (batchReductionOp GxInv GuBatch)ᵀ *
      batchCondensedK Kxx Kxu Kux Kuu * batchReductionOp GxInv GuBatch * V := by
  have hZV : batchReductionOp GxInv GuBatch * V =
      Matrix.fromRows (localStep1Tx GxInv GuBatch V) V := by
    rw [batchReductionOp_def, Matrix.fromRows_mul, Matrix.neg_mul, Matrix.mul_assoc,
      Matrix.one_mul]; rfl
  have hKZV : batchCondensedK Kxx Kxu Kux Kuu * (batchReductionOp GxInv GuBatch * V) =
      Matrix.fromRows (localStep2Lx Kxx Kxu (localStep1Tx GxInv GuBatch V) V)
        (localStep2Lu Kux Kuu (localStep1Tx GxInv GuBatch V) V) := by
    rw [hZV, batchCondensedK_def, Matrix.fromBlocks_mul_fromRows]; rfl
  calc localReducedMul GxInv GuBatch Kxx Kxu Kux Kuu V
      = (batchReductionOp GxInv GuBatch)ᵀ *
          (batchCondensedK Kxx Kxu Kux Kuu * (batchReductionOp GxInv GuBatch * V)) := by
        rw [localReducedMul_def, hKZV, batchReductionOp_def, Matrix.transpose_fromRows,
          Matrix.fromCols_mul_fromRows, Matrix.transpose_one, Matrix.one_mul, Matrix.transpose_neg,
          Matrix.transpose_mul, Matrix.neg_mul, Matrix.mul_assoc GuBatchᵀ GxInvᵀ, add_comm,
          sub_eq_add_neg]
    _ = (batchReductionOp GxInv GuBatch)ᵀ * batchCondensedK Kxx Kxu Kux Kuu *
          batchReductionOp GxInv GuBatch * V := by simp only [Matrix.mul_assoc]

/-- Evaluating `localReducedMul` on `V = 1` gives `Z^{1:Mᵀ} K^{1:M} Z^{1:M}`. -/
theorem localReducedMul_eq_mul_V {M nx nu nBatch : ℕ}
    (GxInv : Matrix (Fin (M * nx)) (Fin (M * nx)) ℝ) (GuBatch : Matrix (Fin (M * nx)) (Fin nu) ℝ)
    (Kxx : Matrix (Fin (M * nx)) (Fin (M * nx)) ℝ) (Kxu : Matrix (Fin (M * nx)) (Fin nu) ℝ)
    (Kux : Matrix (Fin nu) (Fin (M * nx)) ℝ) (Kuu : Matrix (Fin nu) (Fin nu) ℝ)
    (V : Matrix (Fin nu) (Fin nBatch) ℝ) : localReducedMul GxInv GuBatch Kxx Kxu Kux Kuu V =
      localReducedMul GxInv GuBatch Kxx Kxu Kux Kuu 1 * V := by
  rw [localReducedMul_eq, localReducedMul_eq, Matrix.mul_one]

/-- Literal Step 3 formula from `main.tex` line 1063 (`L_u - G_u^{1:M} (G_x^{1:M})^{-\top} L_x`,
omitting the transpose on `G_u^{1:M}`), conformally typed only when `M * nx = nu`. -/
def paperLocalReductionStep3Wrong {M nx nBatch : ℕ}
    (GxInv : Matrix (Fin (M * nx)) (Fin (M * nx)) ℝ)
    (GuBatch : Matrix (Fin (M * nx)) (Fin (M * nx)) ℝ)
    (Kxx : Matrix (Fin (M * nx)) (Fin (M * nx)) ℝ) (Kxu : Matrix (Fin (M * nx)) (Fin (M * nx)) ℝ)
    (Kux : Matrix (Fin (M * nx)) (Fin (M * nx)) ℝ) (Kuu : Matrix (Fin (M * nx)) (Fin (M * nx)) ℝ)
    (V : Matrix (Fin (M * nx)) (Fin nBatch) ℝ) : Matrix (Fin (M * nx)) (Fin nBatch) ℝ :=
  let Tx := localStep1Tx GxInv GuBatch V
  localStep2Lu Kux Kuu Tx V - GuBatch * (GxInvᵀ * localStep2Lx Kxx Kxu Tx V)

/-- **Erratum counterexample to Step 3 of `\S3.2` (`main.tex` line 1063)**:
even when `M = 1`, `nx = 2`, `nu = 2` (so `M * nx = nu` makes `G_u G_x^{-\top} L_x` conformal),
on a genuine feasible `C^∞` `BlockNLP 1 2 2 1` with invertible `G_x = 1`, `Σ_s = 1 > 0`, `K = 1`,
non-symmetric `G_u`, and `V = 1`, `paperLocalReductionStep3Wrong` strictly differs from
`(Z^{1:1})ᵀ K^{1:1} Z^{1:1} V`. -/
theorem exists_counterexample_paperLocalReductionStep3_wrong :
    ∃ (P : BlockNLP 1 2 2 1)
      (x : Fin 1 → Fin 2 → ℝ) (u : Fin 2 → ℝ) (s : Fin 1 → Fin 1 → ℝ)
      (y : Fin 1 → Fin 2 → ℝ) (z : Fin 1 → Fin 1 → ℝ) (sigS : Fin 1 → Fin 1 → ℝ)
      (GxInv : Matrix (Fin (1 * 2)) (Fin (1 * 2)) ℝ)
      (Kxx : Matrix (Fin (1 * 2)) (Fin (1 * 2)) ℝ) (Kxu : Matrix (Fin (1 * 2)) (Fin 2) ℝ)
      (Kux : Matrix (Fin 2) (Fin (1 * 2)) ℝ) (Kuu : Matrix (Fin 2) (Fin 2) ℝ)
      (V : Matrix (Fin 2) (Fin 2) ℝ),
      P.slackedProgram.IsFeasible (WithLp.toLp 2 (packXUS x u s)) ∧ (∀ i r, 0 < sigS i r) ∧
      P.blockEqJacX 0 (x 0) u * GxInv = 1 ∧ GxInv * P.blockEqJacX 0 (x 0) u = 1 ∧
      Kxx = P.blockHessXX 0 (x 0) u (y 0) (z 0) +
        (P.blockIneqJacX 0 (x 0) u)ᵀ * Matrix.diagonal (sigS 0) * P.blockIneqJacX 0 (x 0) u ∧
      Kxu = P.blockHessXU 0 (x 0) u (y 0) (z 0) +
        (P.blockIneqJacX 0 (x 0) u)ᵀ * Matrix.diagonal (sigS 0) * P.blockIneqJacU 0 (x 0) u ∧
      Kux = P.blockHessUX 0 (x 0) u (y 0) (z 0) +
        (P.blockIneqJacU 0 (x 0) u)ᵀ * Matrix.diagonal (sigS 0) * P.blockIneqJacX 0 (x 0) u ∧
      Kuu = P.blockHessUUi 0 (x 0) u (y 0) (z 0) +
        (P.blockIneqJacU 0 (x 0) u)ᵀ * Matrix.diagonal (sigS 0) * P.blockIneqJacU 0 (x 0) u ∧
      paperLocalReductionStep3Wrong GxInv (P.blockEqJacU 0 (x 0) u) Kxx Kxu Kux Kuu V ≠
        (batchReductionOp GxInv (P.blockEqJacU 0 (x 0) u))ᵀ *
          batchCondensedK Kxx Kxu Kux Kuu * batchReductionOp GxInv (P.blockEqJacU 0 (x 0) u) *
          V := by
  let px0 : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin 2 ↦ ℝ) 0).comp (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))
  let px1 : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin 2 ↦ ℝ) 1).comp (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))
  let pu0 : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin 2 ↦ ℝ) 0).comp (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))
  let pu1 : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin 2 ↦ ℝ) 1).comp (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))
  let P : BlockNLP 1 2 2 1 :=
    { obj := fun _ xu ↦ (px0 xu ^ 2 + px1 xu ^ 2 + (pu0 xu ^ 2 + pu1 xu ^ 2)) / 2
      eqCon := fun _ xu j ↦ if j = 0 then px0 xu + pu1 xu - 2 else px1 xu - 1
      ineqCon := fun _ _ _ ↦ -1
      contDiff_obj := fun _ ↦ (((px0.contDiff (n := 2)).pow 2).add
        ((px1.contDiff (n := 2)).pow 2)).add (((pu0.contDiff (n := 2)).pow 2).add
          ((pu1.contDiff (n := 2)).pow 2)) |>.div_const 2
      contDiff_eqCon := fun _ ↦ contDiff_pi.mpr fun j ↦ by
        fin_cases j
        · exact (px0.contDiff.add pu1.contDiff).sub contDiff_const
        · exact px1.contDiff.sub contDiff_const
      contDiff_ineqCon := fun _ ↦ contDiff_const }
  let x : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 1; let u : Fin 2 → ℝ := fun _ ↦ 1
  let s : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1; let y : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 0
  let z : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0; let sigS : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
  have hfeas : P.slackedProgram.IsFeasible (WithLp.toLp 2 (packXUS x u s)) := by
    rw [NonlinearProgram.isFeasible_iff]; refine ⟨?_, ?_⟩
    · rintro (⟨i, j⟩ | ⟨i, r⟩)
      · obtain rfl : i = 0 := Fin.eq_zero i
        have heq0 : P.slackedProgram.eqCon (Sum.inl (0, j)) (WithLp.toLp 2 (packXUS x u s)) =
            P.eqCon 0 (x 0, u) j := rfl
        rw [heq0]; fin_cases j <;> simp [P, px0, px1, pu1, x, u]; norm_num
      · obtain rfl : i = 0 := Fin.eq_zero i; obtain rfl : r = 0 := Fin.eq_zero r
        have heq1 : P.slackedProgram.eqCon (Sum.inr (0, 0)) (WithLp.toLp 2 (packXUS x u s)) =
            P.ineqCon 0 (x 0, u) 0 + s 0 0 := rfl
        rw [heq1]; simp [P, s]
    · rintro (⟨i, j⟩ | (k | ⟨i, r⟩))
      · change 0 ≤ x i j; simp [x]
      · change 0 ≤ u k; simp [u]
      · change 0 ≤ s i r; simp [s]
  have heq_fd : ∀ xu, HasFDerivAt (P.eqCon 0) (ContinuousLinearMap.pi fun j : Fin 2 ↦
      match j with | 0 => px0 + pu1 | 1 => px1) xu := fun xu ↦ hasFDerivAt_pi.mpr fun j ↦ by
    fin_cases j
    · change HasFDerivAt (fun q ↦ (px0 + pu1) q - 2) (px0 + pu1) xu
      exact (px0 + pu1).hasFDerivAt.sub_const 2
    · change HasFDerivAt (fun q ↦ px1 q - 1) px1 xu; exact px1.hasFDerivAt.sub_const 1
  have hGx : P.blockEqJacX 0 (x 0) u = 1 := by
    ext j₁ j₂; rw [BlockNLP.blockEqJacX_apply, (heq_fd (x 0, u)).fderiv]
    fin_cases j₁ <;> fin_cases j₂ <;> simp [px0, px1, pu1]
  have hGu : P.blockEqJacU 0 (x 0) u =
      Matrix.of fun j k : Fin 2 ↦ match j, k with | 0, 1 => (1 : ℝ) | _, _ => 0 := by
    ext j k; rw [BlockNLP.blockEqJacU_apply, (heq_fd (x 0, u)).fderiv]
    fin_cases j <;> fin_cases k <;> simp [px0, px1, pu1]
  have hIneqFd : fderiv ℝ (P.ineqCon 0) (x 0, u) = 0 := (hasFDerivAt_const _ (x 0, u)).fderiv
  have hHx : P.blockIneqJacX 0 (x 0) u = 0 := by
    ext r j; simp [BlockNLP.blockIneqJacX_apply, hIneqFd]
  have hHu : P.blockIneqJacU 0 (x 0) u = 0 := by
    ext r k; simp [BlockNLP.blockIneqJacU_apply, hIneqFd]
  have hLfd : ∀ xu : (Fin 2 → ℝ) × (Fin 2 → ℝ), HasFDerivAt (P.blockLag 0 (y 0) (z 0))
      (px0 xu • px0 + px1 xu • px1 + pu0 xu • pu0 + pu1 xu • pu1) xu := fun xu ↦ by
    have hsq : ∀ L : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] ℝ,
        HasFDerivAt (fun q ↦ L q ^ 2) ((2 * L xu) • L) xu := fun L ↦ by
      simpa only [sq] using (L.hasFDerivAt.fun_mul L.hasFDerivAt).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp; ring)
    have hLeq : P.blockLag 0 (y 0) (z 0) = fun q ↦
        (px0 q ^ 2 + px1 q ^ 2 + (pu0 q ^ 2 + pu1 q ^ 2)) * (2 : ℝ)⁻¹ := by
      ext q; simp [BlockNLP.blockLag_def, P, y, z, div_eq_mul_inv]
    rw [hLeq]
    refine ((((hsq px0).add (hsq px1)).add ((hsq pu0).add (hsq pu1))).mul_const
      ((2 : ℝ)⁻¹)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp; ring)
  have hL2 : fderiv ℝ (fderiv ℝ (P.blockLag 0 (y 0) (z 0))) (x 0, u) =
      px0.smulRight px0 + px1.smulRight px1 + pu0.smulRight pu0 + pu1.smulRight pu1 := by
    have hfd : fderiv ℝ (P.blockLag 0 (y 0) (z 0)) =
        fun xu ↦ px0 xu • px0 + px1 xu • px1 + pu0 xu • pu0 + pu1 xu • pu1 :=
      funext fun xu ↦ (hLfd xu).fderiv
    rw [hfd]
    exact (((px0.hasFDerivAt.smul_const px0).add (px1.hasFDerivAt.smul_const px1)).add
      (pu0.hasFDerivAt.smul_const pu0)).add (pu1.hasFDerivAt.smul_const pu1) |>.fderiv
  have hWxx : P.blockHessXX 0 (x 0) u (y 0) (z 0) = 1 := by
    ext j₁ j₂; rw [BlockNLP.blockHessXX_apply, hL2]
    fin_cases j₁ <;> fin_cases j₂ <;> simp [px0, px1, pu0, pu1]
  have hWxu : P.blockHessXU 0 (x 0) u (y 0) (z 0) = 0 := by
    ext j k; rw [BlockNLP.blockHessXU_apply, hL2]
    fin_cases j <;> fin_cases k <;> simp [px0, px1, pu0, pu1]
  have hWux : P.blockHessUX 0 (x 0) u (y 0) (z 0) = 0 := by
    ext k j; rw [BlockNLP.blockHessUX_apply, hL2]
    fin_cases k <;> fin_cases j <;> simp [px0, px1, pu0, pu1]
  have hWuu : P.blockHessUUi 0 (x 0) u (y 0) (z 0) = 1 := by
    ext k₁ k₂; rw [BlockNLP.blockHessUUi_apply, hL2]
    fin_cases k₁ <;> fin_cases k₂ <;> simp [px0, px1, pu0, pu1]
  refine ⟨P, x, u, s, y, z, sigS, 1, 1, 0, 0, 1, 1, hfeas, fun _ _ ↦ zero_lt_one,
    by simp [hGx], by simp [hGx], by simp [hWxx, hHx], by simp [hWxu, hHx],
    by simp [hWux, hHu], by simp [hWuu, hHu], ?_⟩
  rw [← localReducedMul_eq]; intro heq
  have h11 := congrFun (congrFun heq 1) 1
  simp only [paperLocalReductionStep3Wrong, localReducedMul_def, localStep1Tx_def,
    localStep2Lx_def, localStep2Lu_def, hGu, Matrix.mul_one, Matrix.one_mul, Matrix.zero_mul,
    Matrix.mul_neg] at h11
  simp [Matrix.mul_apply, Function.swap, Fin.sum_univ_two] at h11

/-- Condensed matrix `K = W + Hᵀ Σ_s H` associated to `P : BlockNLP N nx nu m`. -/
noncomputable def condensedK {N nx nu m : ℕ} (P : BlockNLP N nx nu m) (x : Fin N → Fin nx → ℝ)
    (u : Fin nu → ℝ) (y : Fin N → Fin nx → ℝ) (z : Fin N → Fin m → ℝ) (sigS : Fin N → Fin m → ℝ) :
    Matrix (BlockFullVar N nx nu) (BlockFullVar N nx nu) ℝ := P.lagrangianHessian x u y z +
  (P.ineqJacobian x u)ᵀ * Matrix.diagonal (Function.uncurry sigS) * P.ineqJacobian x u

theorem condensedK_def {N nx nu m : ℕ} (P : BlockNLP N nx nu m) (x : Fin N → Fin nx → ℝ)
    (u : Fin nu → ℝ) (y : Fin N → Fin nx → ℝ) (z : Fin N → Fin m → ℝ) (sigS : Fin N → Fin m → ℝ) :
    condensedK P x u y z sigS = P.lagrangianHessian x u y z +
      (P.ineqJacobian x u)ᵀ * Matrix.diagonal (Function.uncurry sigS) * P.ineqJacobian x u := rfl

@[simp, grind =] theorem condensedK_apply {N nx nu m : ℕ} (P : BlockNLP N nx nu m)
    (x : Fin N → Fin nx → ℝ) (u : Fin nu → ℝ) (y : Fin N → Fin nx → ℝ) (z : Fin N → Fin m → ℝ)
    (sigS : Fin N → Fin m → ℝ) (a b : BlockFullVar N nx nu) : condensedK P x u y z sigS a b =
      (P.lagrangianHessian x u y z +
        (P.ineqJacobian x u)ᵀ * Matrix.diagonal (Function.uncurry sigS) * P.ineqJacobian x u)
        a b := rfl

/-- Primal-regularized condensed matrix `K + Σ_p = K + diag(Σ_x, Σ_u)`. -/
noncomputable def regCondensedK {N nx nu m : ℕ} (P : BlockNLP N nx nu m) (x : Fin N → Fin nx → ℝ)
    (u : Fin nu → ℝ) (y : Fin N → Fin nx → ℝ) (z : Fin N → Fin m → ℝ) (sigX : Fin N → Fin nx → ℝ)
    (sigU : Fin nu → ℝ) (sigS : Fin N → Fin m → ℝ) :
    Matrix (BlockFullVar N nx nu) (BlockFullVar N nx nu) ℝ :=
  condensedK P x u y z sigS + Matrix.diagonal (Sum.elim (Function.uncurry sigX) sigU)

theorem regCondensedK_def {N nx nu m : ℕ} (P : BlockNLP N nx nu m) (x : Fin N → Fin nx → ℝ)
    (u : Fin nu → ℝ) (y : Fin N → Fin nx → ℝ) (z : Fin N → Fin m → ℝ) (sigX : Fin N → Fin nx → ℝ)
    (sigU : Fin nu → ℝ) (sigS : Fin N → Fin m → ℝ) : regCondensedK P x u y z sigX sigU sigS =
      condensedK P x u y z sigS + Matrix.diagonal (Sum.elim (Function.uncurry sigX) sigU) := rfl

@[simp, grind =] theorem regCondensedK_apply {N nx nu m : ℕ} (P : BlockNLP N nx nu m)
    (x : Fin N → Fin nx → ℝ) (u : Fin nu → ℝ) (y : Fin N → Fin nx → ℝ) (z : Fin N → Fin m → ℝ)
    (sigX : Fin N → Fin nx → ℝ) (sigU : Fin nu → ℝ) (sigS : Fin N → Fin m → ℝ)
    (a b : BlockFullVar N nx nu) : regCondensedK P x u y z sigX sigU sigS a b =
      (condensedK P x u y z sigS + Matrix.diagonal (Sum.elim (Function.uncurry sigX) sigU)) a b :=
  rfl

/-- Block-angular decomposition of `condensedK P x u y z sigS`. -/
theorem condensedK_block {N nx nu m : ℕ} (P : BlockNLP N nx nu m) (x : Fin N → Fin nx → ℝ)
    (u : Fin nu → ℝ) (y : Fin N → Fin nx → ℝ) (z : Fin N → Fin m → ℝ) (sigS : Fin N → Fin m → ℝ) :
    (∀ i₁ i₂ j₁ j₂, condensedK P x u y z sigS (Sum.inl (i₁, j₁)) (Sum.inl (i₂, j₂)) =
      if i₁ = i₂ then (P.blockHessXX i₁ (x i₁) u (y i₁) (z i₁) +
        (P.blockIneqJacX i₁ (x i₁) u)ᵀ * Matrix.diagonal (sigS i₁) *
          P.blockIneqJacX i₁ (x i₁) u) j₁ j₂ else 0) ∧
    (∀ i j k, condensedK P x u y z sigS (Sum.inl (i, j)) (Sum.inr k) =
      (P.blockHessXU i (x i) u (y i) (z i) + (P.blockIneqJacX i (x i) u)ᵀ *
        Matrix.diagonal (sigS i) * P.blockIneqJacU i (x i) u) j k) ∧
    (∀ k i j, condensedK P x u y z sigS (Sum.inr k) (Sum.inl (i, j)) =
      (P.blockHessUX i (x i) u (y i) (z i) + (P.blockIneqJacU i (x i) u)ᵀ *
        Matrix.diagonal (sigS i) * P.blockIneqJacX i (x i) u) k j) ∧
    (∀ k₁ k₂, condensedK P x u y z sigS (Sum.inr k₁) (Sum.inr k₂) = ∑ i : Fin N,
      (P.blockHessUUi i (x i) u (y i) (z i) + (P.blockIneqJacU i (x i) u)ᵀ *
        Matrix.diagonal (sigS i) * P.blockIneqJacU i (x i) u) k₁ k₂) := by
  have hW := P.lagrangianHessian_block x u y z; have hH := P.ineqJacobian_block x u
  have hterm : ∀ a b : BlockFullVar N nx nu,
      ((P.ineqJacobian x u)ᵀ * Matrix.diagonal (Function.uncurry sigS) * P.ineqJacobian x u) a b =
        ∑ i : Fin N, ∑ r : Fin m, P.ineqJacobian x u (i, r) a * sigS i r *
          P.ineqJacobian x u (i, r) b := fun a b ↦ by
    rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    simp [Matrix.transpose_apply, Matrix.diagonal_mul, mul_assoc]
  refine ⟨fun i₁ i₂ j₁ j₂ ↦ ?_, fun i j k ↦ ?_, fun k i j ↦ ?_, fun k₁ k₂ ↦ ?_⟩
  · rw [condensedK_apply, Matrix.add_apply, hW.1, hterm]; simp_rw [fun i r ↦ (hH i r).1]
    by_cases hi : i₁ = i₂
    · subst hi; rw [ite_eq_left rfl, ite_eq_left rfl, Finset.sum_eq_single i₁]
      · simp [Matrix.mul_assoc, Matrix.mul_apply, Matrix.diagonal_apply, mul_assoc]
      · intro i' _ hi'; simp [hi'.symm]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · rw [ite_eq_right hi, ite_eq_right hi, zero_add]; refine Finset.sum_eq_zero fun i' _ ↦ ?_
      by_cases h1 : i₁ = i'
      · subst h1; simp [Ne.symm hi]
      · simp [h1]
  · rw [condensedK_apply, Matrix.add_apply, hW.2.1, hterm]
    simp_rw [fun i' r ↦ (hH i' r).1, fun i' r ↦ (hH i' r).2]; rw [Finset.sum_eq_single i]
    · simp [Matrix.mul_assoc, Matrix.mul_apply, Matrix.diagonal_apply, mul_assoc]
    · intro i' _ hi'; simp [Ne.symm hi']
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · rw [condensedK_apply, Matrix.add_apply, hW.2.2.1, hterm]
    simp_rw [fun i' r ↦ (hH i' r).1, fun i' r ↦ (hH i' r).2]; rw [Finset.sum_eq_single i]
    · simp [Matrix.mul_assoc, Matrix.mul_apply, Matrix.diagonal_apply, mul_assoc]
    · intro i' _ hi'; simp [Ne.symm hi']
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · rw [condensedK_apply, Matrix.add_apply, hW.2.2.2, hterm]; simp_rw [fun i r ↦ (hH i r).2]
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.mul_assoc, Matrix.mul_apply, Matrix.diagonal_apply, mul_assoc]

/-- Single-scenario Schur-complement reduction contribution. -/
def scenarioSchurTerm {nx nu : ℕ} (GxInv : Matrix (Fin nx) (Fin nx) ℝ)
    (Gu : Matrix (Fin nx) (Fin nu) ℝ) (Kxx : Matrix (Fin nx) (Fin nx) ℝ)
    (Kxu : Matrix (Fin nx) (Fin nu) ℝ) (Kux : Matrix (Fin nu) (Fin nx) ℝ) :
    Matrix (Fin nu) (Fin nu) ℝ :=
  (-(GxInv * Gu))ᵀ * Kxx * (-(GxInv * Gu)) + (-(GxInv * Gu))ᵀ * Kxu + Kux * (-(GxInv * Gu))

theorem scenarioSchurTerm_def {nx nu : ℕ} (GxInv : Matrix (Fin nx) (Fin nx) ℝ)
    (Gu : Matrix (Fin nx) (Fin nu) ℝ) (Kxx : Matrix (Fin nx) (Fin nx) ℝ)
    (Kxu : Matrix (Fin nx) (Fin nu) ℝ) (Kux : Matrix (Fin nu) (Fin nx) ℝ) :
    scenarioSchurTerm GxInv Gu Kxx Kxu Kux = (-(GxInv * Gu))ᵀ * Kxx * (-(GxInv * Gu)) +
      (-(GxInv * Gu))ᵀ * Kxu + Kux * (-(GxInv * Gu)) := rfl

/-- Local batch reduced matrix decomposes additively across the `M` scenarios in the batch. -/
theorem batchReduced_eq_sum {M nx nu : ℕ} (GxInv : Fin M → Matrix (Fin nx) (Fin nx) ℝ)
    (Gu : Fin M → Matrix (Fin nx) (Fin nu) ℝ) (Kxx : Fin M → Matrix (Fin nx) (Fin nx) ℝ)
    (Kxu : Fin M → Matrix (Fin nx) (Fin nu) ℝ) (Kux : Fin M → Matrix (Fin nu) (Fin nx) ℝ)
    (Kuu : Matrix (Fin nu) (Fin nu) ℝ) :
    localReducedMul (batchBlockDiag GxInv) (batchColStack Gu) (batchBlockDiag Kxx)
      (batchColStack Kxu) (batchRowStack Kux) Kuu 1 =
      Kuu + ∑ l : Fin M, scenarioSchurTerm (GxInv l) (Gu l) (Kxx l) (Kxu l) (Kux l) := by
  rw [localReducedMul_eq, Matrix.mul_one]; set A := -(batchBlockDiag GxInv * batchColStack Gu)
  have hA : A = batchColStack (fun l ↦ -(GxInv l * Gu l)) := by
    dsimp [A]; rw [batchBlockDiag_mul_batchColStack, neg_batchColStack]
  have hZ : (batchReductionOp (batchBlockDiag GxInv) (batchColStack Gu))ᵀ *
      batchCondensedK (batchBlockDiag Kxx) (batchColStack Kxu) (batchRowStack Kux) Kuu *
      batchReductionOp (batchBlockDiag GxInv) (batchColStack Gu) =
      Aᵀ * batchBlockDiag Kxx * A + Aᵀ * batchColStack Kxu + batchRowStack Kux * A + Kuu := by
    rw [batchReductionOp_def, batchCondensedK_def, Matrix.mul_assoc, Matrix.fromBlocks_mul_fromRows,
      Matrix.transpose_fromRows, Matrix.fromCols_mul_fromRows, Matrix.transpose_one,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
    change Aᵀ * (batchBlockDiag Kxx * A + batchColStack Kxu) + (batchRowStack Kux * A + Kuu) = _
    rw [Matrix.mul_add, Matrix.mul_assoc]; abel
  rw [hZ, hA]; simp_rw [Matrix.mul_assoc, transpose_batchColStack, batchBlockDiag_mul_batchColStack,
    batchRowStack_mul_batchColStack]
  simp only [scenarioSchurTerm_def, Finset.sum_add_distrib, Matrix.mul_assoc]; abel

/-- Global reduction operator `Z` on `BlockFullVar N nx nu`. -/
def globalReductionOp {N nx nu : ℕ} (GxInv : Fin N → Matrix (Fin nx) (Fin nx) ℝ)
    (Gu : Fin N → Matrix (Fin nx) (Fin nu) ℝ) : Matrix (BlockFullVar N nx nu) (Fin nu) ℝ :=
  Matrix.fromRows (Matrix.of fun (p : Fin N × Fin nx) k ↦ (-(GxInv p.1 * Gu p.1)) p.2 k)
    (1 : Matrix (Fin nu) (Fin nu) ℝ)

theorem globalReductionOp_def {N nx nu : ℕ} (GxInv : Fin N → Matrix (Fin nx) (Fin nx) ℝ)
    (Gu : Fin N → Matrix (Fin nx) (Fin nu) ℝ) : globalReductionOp GxInv Gu = Matrix.fromRows
      (Matrix.of fun (p : Fin N × Fin nx) k ↦ (-(GxInv p.1 * Gu p.1)) p.2 k)
      (1 : Matrix (Fin nu) (Fin nu) ℝ) := rfl

/-- Global reduced KKT matrix `Zᵀ (K + Σ_p) Z : Matrix (Fin nu) (Fin nu) ℝ`. -/
noncomputable def globalReducedMatrix {N nx nu m : ℕ} (P : BlockNLP N nx nu m)
    (x : Fin N → Fin nx → ℝ) (u : Fin nu → ℝ) (y : Fin N → Fin nx → ℝ) (z : Fin N → Fin m → ℝ)
    (sigX : Fin N → Fin nx → ℝ) (sigU : Fin nu → ℝ) (sigS : Fin N → Fin m → ℝ)
    (GxInv : Fin N → Matrix (Fin nx) (Fin nx) ℝ) : Matrix (Fin nu) (Fin nu) ℝ :=
  let Z := globalReductionOp GxInv (fun i ↦ P.blockEqJacU i (x i) u)
  Zᵀ * regCondensedK P x u y z sigX sigU sigS * Z

theorem globalReducedMatrix_def {N nx nu m : ℕ} (P : BlockNLP N nx nu m) (x : Fin N → Fin nx → ℝ)
    (u : Fin nu → ℝ) (y : Fin N → Fin nx → ℝ) (z : Fin N → Fin m → ℝ) (sigX : Fin N → Fin nx → ℝ)
    (sigU : Fin nu → ℝ) (sigS : Fin N → Fin m → ℝ) (GxInv : Fin N → Matrix (Fin nx) (Fin nx) ℝ) :
    globalReducedMatrix P x u y z sigX sigU sigS GxInv =
      (globalReductionOp GxInv (fun i ↦ P.blockEqJacU i (x i) u))ᵀ *
        regCondensedK P x u y z sigX sigU sigS *
        globalReductionOp GxInv (fun i ↦ P.blockEqJacU i (x i) u) := rfl

/-- Local condensed `(x, x)` block on GPU rank `p : Fin P` for local scenario `l : Fin M`. -/
noncomputable def rankBlockKxx {P M nx nu m : ℕ} (P_nlp : BlockNLP (P * M) nx nu m)
    (x : Fin (P * M) → Fin nx → ℝ) (u : Fin nu → ℝ) (y : Fin (P * M) → Fin nx → ℝ)
    (z : Fin (P * M) → Fin m → ℝ) (sigX : Fin (P * M) → Fin nx → ℝ)
    (sigS : Fin (P * M) → Fin m → ℝ) (p : Fin P) (l : Fin M) : Matrix (Fin nx) (Fin nx) ℝ :=
  let i := scenarioIdx p l; P_nlp.blockHessXX i (x i) u (y i) (z i) +
    (P_nlp.blockIneqJacX i (x i) u)ᵀ * Matrix.diagonal (sigS i) * P_nlp.blockIneqJacX i (x i) u +
    Matrix.diagonal (sigX i)

/-- Local condensed `(x, u)` block on GPU rank `p : Fin P` for local scenario `l : Fin M`. -/
noncomputable def rankBlockKxu {P M nx nu m : ℕ} (P_nlp : BlockNLP (P * M) nx nu m)
    (x : Fin (P * M) → Fin nx → ℝ) (u : Fin nu → ℝ) (y : Fin (P * M) → Fin nx → ℝ)
    (z : Fin (P * M) → Fin m → ℝ) (sigS : Fin (P * M) → Fin m → ℝ) (p : Fin P) (l : Fin M) :
    Matrix (Fin nx) (Fin nu) ℝ := let i := scenarioIdx p l
  P_nlp.blockHessXU i (x i) u (y i) (z i) +
    (P_nlp.blockIneqJacX i (x i) u)ᵀ * Matrix.diagonal (sigS i) * P_nlp.blockIneqJacU i (x i) u

/-- Local condensed `(u, x)` block on GPU rank `p : Fin P` for local scenario `l : Fin M`. -/
noncomputable def rankBlockKux {P M nx nu m : ℕ} (P_nlp : BlockNLP (P * M) nx nu m)
    (x : Fin (P * M) → Fin nx → ℝ) (u : Fin nu → ℝ) (y : Fin (P * M) → Fin nx → ℝ)
    (z : Fin (P * M) → Fin m → ℝ) (sigS : Fin (P * M) → Fin m → ℝ) (p : Fin P) (l : Fin M) :
    Matrix (Fin nu) (Fin nx) ℝ := let i := scenarioIdx p l
  P_nlp.blockHessUX i (x i) u (y i) (z i) +
    (P_nlp.blockIneqJacU i (x i) u)ᵀ * Matrix.diagonal (sigS i) * P_nlp.blockIneqJacX i (x i) u

/-- Rankwise control block `K_{uu}^p` plus root-rank primal control regularization `Σ_u`. -/
noncomputable def rankBlockKuu {P M nx nu m : ℕ} [NeZero P] (P_nlp : BlockNLP (P * M) nx nu m)
    (x : Fin (P * M) → Fin nx → ℝ) (u : Fin nu → ℝ) (y : Fin (P * M) → Fin nx → ℝ)
    (z : Fin (P * M) → Fin m → ℝ) (sigU : Fin nu → ℝ) (sigS : Fin (P * M) → Fin m → ℝ)
    (p : Fin P) : Matrix (Fin nu) (Fin nu) ℝ := (∑ l : Fin M, (let i := scenarioIdx p l
  P_nlp.blockHessUUi i (x i) u (y i) (z i) + (P_nlp.blockIneqJacU i (x i) u)ᵀ *
    Matrix.diagonal (sigS i) * P_nlp.blockIneqJacU i (x i) u)) +
    (if p = 0 then Matrix.diagonal sigU else 0)

theorem rankBlockKuu_def {P M nx nu m : ℕ} [NeZero P] (P_nlp : BlockNLP (P * M) nx nu m)
    (x : Fin (P * M) → Fin nx → ℝ) (u : Fin nu → ℝ) (y : Fin (P * M) → Fin nx → ℝ)
    (z : Fin (P * M) → Fin m → ℝ) (sigU : Fin nu → ℝ) (sigS : Fin (P * M) → Fin m → ℝ)
    (p : Fin P) : rankBlockKuu P_nlp x u y z sigU sigS p = (∑ l : Fin M, (let i := scenarioIdx p l
      P_nlp.blockHessUUi i (x i) u (y i) (z i) + (P_nlp.blockIneqJacU i (x i) u)ᵀ *
        Matrix.diagonal (sigS i) * P_nlp.blockIneqJacU i (x i) u)) +
      (if p = 0 then Matrix.diagonal sigU else 0) := rfl

/-- Locally reduced matrix `\widehat{K}_{uu}^p` assembled on GPU rank `p : Fin P`. -/
noncomputable def rankReducedMatrix {P M nx nu m : ℕ} [NeZero P] (P_nlp : BlockNLP (P * M) nx nu m)
    (x : Fin (P * M) → Fin nx → ℝ) (u : Fin nu → ℝ) (y : Fin (P * M) → Fin nx → ℝ)
    (z : Fin (P * M) → Fin m → ℝ) (sigX : Fin (P * M) → Fin nx → ℝ) (sigU : Fin nu → ℝ)
    (sigS : Fin (P * M) → Fin m → ℝ) (GxInv : Fin (P * M) → Matrix (Fin nx) (Fin nx) ℝ)
    (p : Fin P) : Matrix (Fin nu) (Fin nu) ℝ :=
  localReducedMul (batchBlockDiag (fun l ↦ GxInv (scenarioIdx p l)))
    (batchColStack (fun l ↦ P_nlp.blockEqJacU (scenarioIdx p l) (x (scenarioIdx p l)) u))
    (batchBlockDiag (rankBlockKxx P_nlp x u y z sigX sigS p))
    (batchColStack (rankBlockKxu P_nlp x u y z sigS p))
    (batchRowStack (rankBlockKux P_nlp x u y z sigS p))
    (rankBlockKuu P_nlp x u y z sigU sigS p) 1

theorem rankReducedMatrix_def {P M nx nu m : ℕ} [NeZero P] (P_nlp : BlockNLP (P * M) nx nu m)
    (x : Fin (P * M) → Fin nx → ℝ) (u : Fin nu → ℝ) (y : Fin (P * M) → Fin nx → ℝ)
    (z : Fin (P * M) → Fin m → ℝ) (sigX : Fin (P * M) → Fin nx → ℝ) (sigU : Fin nu → ℝ)
    (sigS : Fin (P * M) → Fin m → ℝ) (GxInv : Fin (P * M) → Matrix (Fin nx) (Fin nx) ℝ)
    (p : Fin P) : rankReducedMatrix P_nlp x u y z sigX sigU sigS GxInv p =
      localReducedMul (batchBlockDiag (fun l ↦ GxInv (scenarioIdx p l)))
        (batchColStack (fun l ↦ P_nlp.blockEqJacU (scenarioIdx p l) (x (scenarioIdx p l)) u))
        (batchBlockDiag (rankBlockKxx P_nlp x u y z sigX sigS p))
        (batchColStack (rankBlockKxu P_nlp x u y z sigS p))
        (batchRowStack (rankBlockKux P_nlp x u y z sigS p))
        (rankBlockKuu P_nlp x u y z sigU sigS p) 1 := rfl

private theorem globalReducedMatrix_eq_sum {N nx nu m : ℕ} (P : BlockNLP N nx nu m)
    (x : Fin N → Fin nx → ℝ) (u : Fin nu → ℝ) (y : Fin N → Fin nx → ℝ) (z : Fin N → Fin m → ℝ)
    (sigX : Fin N → Fin nx → ℝ) (sigU : Fin nu → ℝ) (sigS : Fin N → Fin m → ℝ)
    (GxInv : Fin N → Matrix (Fin nx) (Fin nx) ℝ) :
    globalReducedMatrix P x u y z sigX sigU sigS GxInv =
      ((∑ i : Fin N, (P.blockHessUUi i (x i) u (y i) (z i) + (P.blockIneqJacU i (x i) u)ᵀ *
        Matrix.diagonal (sigS i) * P.blockIneqJacU i (x i) u)) + Matrix.diagonal sigU) +
      ∑ i : Fin N, scenarioSchurTerm (GxInv i) (P.blockEqJacU i (x i) u)
        (P.blockHessXX i (x i) u (y i) (z i) + (P.blockIneqJacX i (x i) u)ᵀ *
          Matrix.diagonal (sigS i) * P.blockIneqJacX i (x i) u + Matrix.diagonal (sigX i))
        (P.blockHessXU i (x i) u (y i) (z i) + (P.blockIneqJacX i (x i) u)ᵀ *
          Matrix.diagonal (sigS i) * P.blockIneqJacU i (x i) u)
        (P.blockHessUX i (x i) u (y i) (z i) + (P.blockIneqJacU i (x i) u)ᵀ *
          Matrix.diagonal (sigS i) * P.blockIneqJacX i (x i) u) := by
  have hK := condensedK_block P x u y z sigS
  set Z1 : Matrix (Fin N × Fin nx) (Fin nu) ℝ :=
    Matrix.of fun p k ↦ (-(GxInv p.1 * P.blockEqJacU p.1 (x p.1) u)) p.2 k
  set Kreg := regCondensedK P x u y z sigX sigU sigS
  have hsplit : globalReducedMatrix P x u y z sigX sigU sigS GxInv =
      Z1ᵀ * Kreg.toBlocks₁₁ * Z1 + Z1ᵀ * Kreg.toBlocks₁₂ + Kreg.toBlocks₂₁ * Z1 +
        Kreg.toBlocks₂₂ := by
    rw [globalReducedMatrix_def, globalReductionOp_def]
    change (Matrix.fromRows Z1 1)ᵀ * Kreg * Matrix.fromRows Z1 1 = _
    rw [← Matrix.fromBlocks_toBlocks Kreg, Matrix.mul_assoc, Matrix.fromBlocks_mul_fromRows,
      Matrix.transpose_fromRows, Matrix.fromCols_mul_fromRows, Matrix.transpose_one,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
    change Z1ᵀ * (Kreg.toBlocks₁₁ * Z1 + Kreg.toBlocks₁₂) + (Kreg.toBlocks₂₁ * Z1 + Kreg.toBlocks₂₂)
      = _
    rw [Matrix.mul_add, Matrix.mul_assoc]; abel
  rw [hsplit]
  have h22 : Kreg.toBlocks₂₂ = (∑ i : Fin N, (P.blockHessUUi i (x i) u (y i) (z i) +
      (P.blockIneqJacU i (x i) u)ᵀ * Matrix.diagonal (sigS i) * P.blockIneqJacU i (x i) u)) +
      Matrix.diagonal sigU := by
    ext k₁ k₂; change regCondensedK P x u y z sigX sigU sigS (Sum.inr k₁) (Sum.inr k₂) = _
    rw [regCondensedK_apply, Matrix.add_apply, hK.2.2.2, Matrix.add_apply, Matrix.sum_apply,
      Matrix.diagonal_apply, Matrix.diagonal_apply]
    split_ifs <;> simp_all
  have h12 : Z1ᵀ * Kreg.toBlocks₁₂ = ∑ i : Fin N, (-(GxInv i * P.blockEqJacU i (x i) u))ᵀ *
      (P.blockHessXU i (x i) u (y i) (z i) + (P.blockIneqJacX i (x i) u)ᵀ *
        Matrix.diagonal (sigS i) * P.blockIneqJacU i (x i) u) := by
    ext k₁ k₂; rw [Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Matrix.toBlocks₁₂, Matrix.of_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcell : Kreg (Sum.inl (i, j)) (Sum.inr k₂) = (P.blockHessXU i (x i) u (y i) (z i) +
        (P.blockIneqJacX i (x i) u)ᵀ * Matrix.diagonal (sigS i) * P.blockIneqJacU i (x i) u) j
        k₂ := by
      simp only [Kreg, regCondensedK_apply, Matrix.add_apply, hK.2.1,
        Matrix.diagonal_apply_ne _ (Sum.inl_ne_inr), add_zero]
    rw [hcell]; rfl
  have h21 : Kreg.toBlocks₂₁ * Z1 = ∑ i : Fin N, (P.blockHessUX i (x i) u (y i) (z i) +
      (P.blockIneqJacU i (x i) u)ᵀ * Matrix.diagonal (sigS i) * P.blockIneqJacX i (x i) u) *
      (-(GxInv i * P.blockEqJacU i (x i) u)) := by
    ext k₁ k₂; rw [Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [Matrix.mul_apply, Matrix.toBlocks₂₁, Matrix.of_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcell : Kreg (Sum.inr k₁) (Sum.inl (i, j)) = (P.blockHessUX i (x i) u (y i) (z i) +
        (P.blockIneqJacU i (x i) u)ᵀ * Matrix.diagonal (sigS i) * P.blockIneqJacX i (x i) u) k₁
        j := by
      simp only [Kreg, regCondensedK_apply, Matrix.add_apply, hK.2.2.1,
        Matrix.diagonal_apply_ne _ (Sum.inr_ne_inl), add_zero]
    rw [hcell]; rfl
  have h11 : Z1ᵀ * Kreg.toBlocks₁₁ * Z1 =
      ∑ i : Fin N, (-(GxInv i * P.blockEqJacU i (x i) u))ᵀ *
        (P.blockHessXX i (x i) u (y i) (z i) + (P.blockIneqJacX i (x i) u)ᵀ *
          Matrix.diagonal (sigS i) * P.blockIneqJacX i (x i) u + Matrix.diagonal (sigX i)) *
        (-(GxInv i * P.blockEqJacU i (x i) u)) := by
    ext k₁ k₂; rw [Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]
    simp_rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hrow : ∀ i j, (∑ i' : Fin N, ∑ j' : Fin nx,
        Z1ᵀ k₁ (i', j') * Kreg.toBlocks₁₁ (i', j') (i, j)) =
        ∑ j' : Fin nx, (-(GxInv i * P.blockEqJacU i (x i) u)) j' k₁ *
          (P.blockHessXX i (x i) u (y i) (z i) + (P.blockIneqJacX i (x i) u)ᵀ *
            Matrix.diagonal (sigS i) * P.blockIneqJacX i (x i) u + Matrix.diagonal (sigX i)) j' j :=
        fun i j ↦ by
      rw [Finset.sum_eq_single i]
      · refine Finset.sum_congr rfl fun j' _ ↦ ?_
        have hcell : Kreg.toBlocks₁₁ (i, j') (i, j) = (P.blockHessXX i (x i) u (y i) (z i) +
            (P.blockIneqJacX i (x i) u)ᵀ * Matrix.diagonal (sigS i) * P.blockIneqJacX i (x i) u +
            Matrix.diagonal (sigX i)) j' j := by
          change regCondensedK P x u y z sigX sigU sigS (Sum.inl (i, j')) (Sum.inl (i, j)) = _
          rw [regCondensedK_apply, Matrix.add_apply, hK.1, Matrix.add_apply, Matrix.add_apply,
            Matrix.diagonal_apply, Matrix.diagonal_apply]
          split_ifs <;> simp_all
        rw [hcell]; rfl
      · intro i' _ hi'; refine Finset.sum_eq_zero fun j' _ ↦ ?_
        have hcell : Kreg.toBlocks₁₁ (i', j') (i, j) = 0 := by
          change regCondensedK P x u y z sigX sigU sigS (Sum.inl (i', j')) (Sum.inl (i, j)) = 0
          rw [regCondensedK_apply, Matrix.add_apply, hK.1, Matrix.diagonal_apply]
          split_ifs <;> simp_all
        rw [hcell, mul_zero]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    simp_rw [hrow]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [Z1, Matrix.mul_apply, Finset.sum_mul]
  rw [h22, h12, h21, h11]; simp only [scenarioSchurTerm_def, Finset.sum_add_distrib]; abel

/-- **`MPI_Allreduce` sum theorem (`\S3.2`, Figure 3)**: summing `rankReducedMatrix ... p`
across all `P` GPUs (`P ≥ 1`) equals `globalReducedMatrix`. -/
theorem sum_rankReduced_eq_globalReduced {P M nx nu m : ℕ} [NeZero P]
    (P_nlp : BlockNLP (P * M) nx nu m) (x : Fin (P * M) → Fin nx → ℝ) (u : Fin nu → ℝ)
    (y : Fin (P * M) → Fin nx → ℝ) (z : Fin (P * M) → Fin m → ℝ) (sigX : Fin (P * M) → Fin nx → ℝ)
    (sigU : Fin nu → ℝ) (sigS : Fin (P * M) → Fin m → ℝ)
    (GxInv : Fin (P * M) → Matrix (Fin nx) (Fin nx) ℝ) :
    ∑ p : Fin P, rankReducedMatrix P_nlp x u y z sigX sigU sigS GxInv p =
      globalReducedMatrix P_nlp x u y z sigX sigU sigS GxInv := by
  have hrank : ∀ p : Fin P, rankReducedMatrix P_nlp x u y z sigX sigU sigS GxInv p =
      rankBlockKuu P_nlp x u y z sigU sigS p + ∑ l : Fin M, let i := scenarioIdx p l
        scenarioSchurTerm (GxInv i) (P_nlp.blockEqJacU i (x i) u)
          (rankBlockKxx P_nlp x u y z sigX sigS p l) (rankBlockKxu P_nlp x u y z sigS p l)
          (rankBlockKux P_nlp x u y z sigS p l) := fun _ ↦ batchReduced_eq_sum _ _ _ _ _ _
  simp_rw [hrank, rankBlockKuu_def]; rw [Finset.sum_add_distrib]
  conv_lhs => arg 1; rw [Finset.sum_add_distrib]
  have hsigU : (∑ p : Fin P, if p = 0 then Matrix.diagonal sigU else 0) = Matrix.diagonal sigU := by
    rw [Finset.sum_eq_single (0 : Fin P)]
    · simp
    · intro p _ hp; simp [hp]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  simp only [rankBlockKxx, rankBlockKxu, rankBlockKux]
  rw [hsigU, ← sum_scenarios_eq_sum_ranks (fun i ↦ P_nlp.blockHessUUi i (x i) u (y i) (z i) +
    (P_nlp.blockIneqJacU i (x i) u)ᵀ * Matrix.diagonal (sigS i) * P_nlp.blockIneqJacU i (x i) u),
    ← sum_scenarios_eq_sum_ranks (fun i ↦ scenarioSchurTerm (GxInv i) (P_nlp.blockEqJacU i (x i) u)
      (P_nlp.blockHessXX i (x i) u (y i) (z i) + (P_nlp.blockIneqJacX i (x i) u)ᵀ *
        Matrix.diagonal (sigS i) * P_nlp.blockIneqJacX i (x i) u + Matrix.diagonal (sigX i))
      (P_nlp.blockHessXU i (x i) u (y i) (z i) + (P_nlp.blockIneqJacX i (x i) u)ᵀ *
        Matrix.diagonal (sigS i) * P_nlp.blockIneqJacU i (x i) u)
      (P_nlp.blockHessUX i (x i) u (y i) (z i) + (P_nlp.blockIneqJacU i (x i) u)ᵀ *
        Matrix.diagonal (sigS i) * P_nlp.blockIneqJacX i (x i) u))]
  exact (globalReducedMatrix_eq_sum P_nlp x u y z sigX sigU sigS GxInv).symm

/-- Figure 3 4-GPU `MPI_Allreduce` sum (`P = 4, M = 4, N = 16`): summing the four local
reduced matrices equals `globalReducedMatrix`. -/
theorem fig3_allReduce_four_gpus {nx nu m : ℕ} (P_nlp : BlockNLP (4 * 4) nx nu m)
    (x : Fin (4 * 4) → Fin nx → ℝ) (u : Fin nu → ℝ) (y : Fin (4 * 4) → Fin nx → ℝ)
    (z : Fin (4 * 4) → Fin m → ℝ) (sigX : Fin (4 * 4) → Fin nx → ℝ) (sigU : Fin nu → ℝ)
    (sigS : Fin (4 * 4) → Fin m → ℝ) (GxInv : Fin (4 * 4) → Matrix (Fin nx) (Fin nx) ℝ) :
    let r := rankReducedMatrix P_nlp x u y z sigX sigU sigS GxInv
    r 0 + r 1 + r 2 + r 3 = globalReducedMatrix P_nlp x u y z sigX sigU sigS GxInv := by
  have h := sum_rankReduced_eq_globalReduced P_nlp x u y z sigX sigU sigS GxInv
  simpa [Fin.sum_univ_four, add_assoc] using h

end ParallelReductionAndAllReduce

end Papers.arxiv_2301_04869
