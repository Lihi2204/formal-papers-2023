module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peyman Alipour, "The dual reciprocity
   boundary elements method for one-dimensional nonlinear parabolic partial differential
   equations", arXiv:2305.12210, https://arxiv.org/abs/2305.12210v1, DOI:
   https://doi.org/10.22541/au.168434996.63834082/v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Logic.Function.Iterate
public import Papers.arxiv_2305_12210.MatrixDiscretization

import Mathlib.Analysis.SpecificLimits.Basic
import Papers.arxiv_2305_12210.ModelEquations
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.UniformSpace.Pi

/-!
# Linearization and Contraction Convergence of the Concrete DRBEM Predictor-Corrector Step

This module connects the abstract `supVecNorm` Banach contraction theory of
`Papers.arxiv_2305_12210.MatrixDiscretization` directly to the concrete linearized DRBEM
predictor-corrector equation `IsPredictorCorrectorLinearStep` and nonlinear time-step equation
`IsDRBEMTimeStepSolution` from Section 2.1 (Eqs. (25)–(29)) of Peyman Alipour, *"The dual
reciprocity boundary elements method for one-dimensional nonlinear parabolic partial differential
equations"* (`arXiv:2305.12210v1`).

## Main declarations

* `Papers.arxiv_2305_12210.matrixInfNorm`, `Papers.arxiv_2305_12210.supVecNorm_mulVec_le`:
  induced $\ell_\infty$ matrix norm $\max_i \sum_j |M_{ij}|$ and submultiplicative vector bound.
* `Papers.arxiv_2305_12210.predictorCorrectorMatrix`,
  `Papers.arxiv_2305_12210.predictorCorrectorConstRHS`,
  `Papers.arxiv_2305_12210.isPredictorCorrectorLinearStep_iff_predictorCorrectorMatrix_mulVec`:
  explicit $(m + 2) \times (m + 2)$ linear system equivalence for `IsPredictorCorrectorLinearStep`
  whenever the linear reaction part $F_l$ is $\mathbb{R}$-linear.
* `Papers.arxiv_2305_12210.predictorCorrectorSolvedVec`,
  `Papers.arxiv_2305_12210.predictorCorrectorNodalStep`,
  `Papers.arxiv_2305_12210.isPredictorCorrectorLinearStep_predictorCorrectorSolvedVec`,
  `Papers.arxiv_2305_12210.isDRBEMTimeStepSolution_iff_fixedPoint_predictorCorrectorNodalStep`:
  unique linear solve and concrete predictor-corrector step operator on nodal vectors.
* `Papers.arxiv_2305_12210.existsUnique_isDRBEMTimeStepSolution_of_lipschitz` and
  `Papers.arxiv_2305_12210.exists_isDRBEMTimeStepSolution_on_ball_of_localLipschitz`:
  global and local-ball contraction convergence of the concrete predictor-corrector iterates to an
  `IsDRBEMTimeStepSolution` with finite-step `SatisfiesStoppingCriterion` termination.
* `Papers.arxiv_2305_12210.isUnit_predictorCorrectorMatrix_uniformGrid_one` and
  `Papers.arxiv_2305_12210.exists_isDRBEMTimeStepSolution_allenCahn_one_node`:
  non-vacuous $3$-node ($m = 1$) Allen–Cahn instantiation on `uniformGrid (-1) 1 1`.
-/

public section

open scoped Matrix Topology

namespace Papers.arxiv_2305_12210

/-! ## 1. Matrix $\ell_\infty$ Operator Norm -/

/-- Induced $\ell_\infty$ matrix norm $\max_{0 \le i < N} \sum_{j=0}^{N-1} |M_{ij}|$ ($N \ge 1$).
-/
noncomputable def matrixInfNorm {N : ℕ} [NeZero N] (M : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ j : Fin N, |M i j|

/-- Definitional unfolding of `matrixInfNorm`. -/
theorem matrixInfNorm_def {N : ℕ} [NeZero N] (M : Matrix (Fin N) (Fin N) ℝ) :
    matrixInfNorm M = Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ j : Fin N, |M i j| := by
  rfl

/-- Each row absolute sum is bounded by `matrixInfNorm M`. -/
theorem sum_abs_le_matrixInfNorm {N : ℕ} [NeZero N] (M : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    (∑ j : Fin N, |M i j|) ≤ matrixInfNorm M :=
  Finset.le_sup' (fun k : Fin N ↦ ∑ j : Fin N, |M k j|) (Finset.mem_univ i)

/-- Nonnegativity $0 \le \|M\|_\infty$ of `matrixInfNorm`. -/
theorem matrixInfNorm_nonneg {N : ℕ} [NeZero N] (M : Matrix (Fin N) (Fin N) ℝ) :
    0 ≤ matrixInfNorm M :=
  (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans (sum_abs_le_matrixInfNorm M 0)

/-- Submultiplicativity $\|\mathbf{M}\mathbf{v}\|_\infty \le \|\mathbf{M}\|_\infty
\|\mathbf{v}\|_\infty$. -/
theorem supVecNorm_mulVec_le {N : ℕ} [NeZero N] (M : Matrix (Fin N) (Fin N) ℝ) (v : Fin N → ℝ) :
    supVecNorm (M.mulVec v) ≤ matrixInfNorm M * supVecNorm v := by
  rw [supVecNorm_le_iff]
  intro i
  rw [Matrix.mulVec, dotProduct]
  calc
    |∑ j : Fin N, M i j * v j|
        ≤ ∑ j : Fin N, |M i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin N, |M i j| * |v j| := by
        refine Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
    _ ≤ ∑ j : Fin N, |M i j| * supVecNorm v := by
        refine Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (abs_le_supVecNorm v j) (abs_nonneg _)
    _ = (∑ j : Fin N, |M i j|) * supVecNorm v := by rw [← Finset.sum_mul]
    _ ≤ matrixInfNorm M * supVecNorm v :=
        mul_le_mul_of_nonneg_right (sum_abs_le_matrixInfNorm M i) (supVecNorm_nonneg v)

/-! ## 2. Linearization of `IsPredictorCorrectorLinearStep` -/

private theorem boundaryPair_add (u₀ u₁ v₀ v₁ : ℝ) :
    boundaryPair (u₀ + v₀) (u₁ + v₁) = boundaryPair u₀ u₁ + boundaryPair v₀ v₁ := by
  ext k; fin_cases k <;> simp

private theorem boundaryPair_smul (c u₀ u₁ : ℝ) :
    boundaryPair (c * u₀) (c * u₁) = c • boundaryPair u₀ u₁ := by
  ext k; fin_cases k <;> simp

private theorem assembleNodal_add {m : ℕ} (ua₁ ub₁ ua₂ ub₂ : ℝ) (uIn₁ uIn₂ : Fin m → ℝ) :
    assembleNodal (ua₁ + ua₂) (ub₁ + ub₂) (uIn₁ + uIn₂) =
      assembleNodal ua₁ ub₁ uIn₁ + assembleNodal ua₂ ub₂ uIn₂ := by
  ext i
  refine Fin.lastCases (by simp) (fun j ↦ ?_) i
  refine Fin.cases (by simp) (fun k ↦ ?_) j
  have heq : k.succ.castSucc = Fin.succ (Fin.castSucc k) := by ext; simp [Fin.val_castSucc]
  rw [heq]; simp

private theorem assembleNodal_smul {m : ℕ} (c ua ub : ℝ) (uIn : Fin m → ℝ) :
    assembleNodal (c * ua) (c * ub) (c • uIn) = c • assembleNodal ua ub uIn := by
  ext i
  refine Fin.lastCases (by simp) (fun j ↦ ?_) i
  refine Fin.cases (by simp) (fun k ↦ ?_) j
  have heq : k.succ.castSucc = Fin.succ (Fin.castSucc k) := by ext; simp [Fin.val_castSucc]
  rw [heq]; simp

private theorem weightedNodalVec_add {N : ℕ} (a b : ℝ) (x u v : Fin N → ℝ) :
    weightedNodalVec a b x (u + v) = weightedNodalVec a b x u + weightedNodalVec a b x v := by
  ext i; simp [weightedNodalVec_apply]; ring

private theorem weightedNodalVec_smul {N : ℕ} (a b c : ℝ) (x u : Fin N → ℝ) :
    weightedNodalVec a b x (c • u) = c • weightedNodalVec a b x u := by
  ext i; simp [weightedNodalVec_apply]; ring

private noncomputable def predictorCorrectorLinMap {m : ℕ} (a b τ νn μn ηn cFl : ℝ)
    (x : Fin (m + 2) → ℝ) : (Fin (m + 2) → ℝ) →ₗ[ℝ] (Fin (m + 2) → ℝ) where
  toFun w :=
    let u0 := assembleNodal 0 0 (fun k ↦ w (Fin.succ (Fin.castSucc k)))
    (greenSingleLayerMatrix a b x).mulVec (boundaryPair (w 0) (w (Fin.last (m + 1)))) +
      weightedNodalVec a b x u0 -
      (drbemMatrixD a b x * (rbfMatrix x)⁻¹).mulVec
        (fun j ↦ (1 / (τ * μn) - (ηn / μn) * cFl) * u0 j +
          (νn / μn) * (collocationDiffMatrix x).mulVec u0 j)
  map_add' w₁ w₂ := by
    dsimp only
    have hfun : (fun k : Fin m ↦ (w₁ + w₂) (Fin.succ (Fin.castSucc k))) =
        (fun k ↦ w₁ (Fin.succ (Fin.castSucc k))) +
          (fun k ↦ w₂ (Fin.succ (Fin.castSucc k))) := rfl
    have hu0 : assembleNodal 0 0 (fun k ↦ (w₁ + w₂) (Fin.succ (Fin.castSucc k))) =
        assembleNodal 0 0 (fun k ↦ w₁ (Fin.succ (Fin.castSucc k))) +
          assembleNodal 0 0 (fun k ↦ w₂ (Fin.succ (Fin.castSucc k))) := by
      rw [hfun, ← assembleNodal_add 0 0 0 0, zero_add]
    have hsrc :
        (fun j ↦ (1 / (τ * μn) - (ηn / μn) * cFl) *
              (assembleNodal 0 0 (fun k ↦ w₁ (Fin.succ (Fin.castSucc k))) +
                assembleNodal 0 0 (fun k ↦ w₂ (Fin.succ (Fin.castSucc k)))) j +
            (νn / μn) * (collocationDiffMatrix x).mulVec
              (assembleNodal 0 0 (fun k ↦ w₁ (Fin.succ (Fin.castSucc k))) +
                assembleNodal 0 0 (fun k ↦ w₂ (Fin.succ (Fin.castSucc k)))) j) =
          (fun j ↦ (1 / (τ * μn) - (ηn / μn) * cFl) *
                assembleNodal 0 0 (fun k ↦ w₁ (Fin.succ (Fin.castSucc k))) j +
              (νn / μn) * (collocationDiffMatrix x).mulVec
                (assembleNodal 0 0 (fun k ↦ w₁ (Fin.succ (Fin.castSucc k)))) j) +
            (fun j ↦ (1 / (τ * μn) - (ηn / μn) * cFl) *
                assembleNodal 0 0 (fun k ↦ w₂ (Fin.succ (Fin.castSucc k))) j +
              (νn / μn) * (collocationDiffMatrix x).mulVec
                (assembleNodal 0 0 (fun k ↦ w₂ (Fin.succ (Fin.castSucc k)))) j) := by
      ext j
      rw [Pi.add_apply, Matrix.mulVec_add, Pi.add_apply, Pi.add_apply]
      ring
    rw [Pi.add_apply, Pi.add_apply, boundaryPair_add, Matrix.mulVec_add, hu0,
      weightedNodalVec_add, hsrc, Matrix.mulVec_add]
    abel
  map_smul' r w := by
    dsimp only
    have hfun : (fun k : Fin m ↦ (r • w) (Fin.succ (Fin.castSucc k))) =
        r • (fun k ↦ w (Fin.succ (Fin.castSucc k))) := rfl
    have hu0 : assembleNodal 0 0 (fun k ↦ (r • w) (Fin.succ (Fin.castSucc k))) =
        r • assembleNodal 0 0 (fun k ↦ w (Fin.succ (Fin.castSucc k))) := by
      rw [hfun, ← assembleNodal_smul r 0 0, mul_zero]
    have hsrc :
        (fun j ↦ (1 / (τ * μn) - (ηn / μn) * cFl) *
              (r • assembleNodal 0 0 (fun k ↦ w (Fin.succ (Fin.castSucc k)))) j +
            (νn / μn) * (collocationDiffMatrix x).mulVec
              (r • assembleNodal 0 0 (fun k ↦ w (Fin.succ (Fin.castSucc k)))) j) =
          r • (fun j ↦ (1 / (τ * μn) - (ηn / μn) * cFl) *
                assembleNodal 0 0 (fun k ↦ w (Fin.succ (Fin.castSucc k))) j +
              (νn / μn) * (collocationDiffMatrix x).mulVec
                (assembleNodal 0 0 (fun k ↦ w (Fin.succ (Fin.castSucc k)))) j) := by
      ext j
      rw [Pi.smul_apply, Matrix.mulVec_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
        smul_eq_mul, smul_eq_mul]
      ring
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, boundaryPair_smul,
      Matrix.mulVec_smul, hu0, weightedNodalVec_smul, hsrc, Matrix.mulVec_smul,
      RingHom.id_apply, smul_sub, smul_add]

/-- Concrete $(m + 2) \times (m + 2)$ system matrix for the linearized predictor-corrector step
`IsPredictorCorrectorLinearStep`, acting on $(u_x(a), \mathbf{u}_{\mathrm{in}}, u_x(b))^T$
packed as `assembleNodal uxa uxb uIn`. -/
noncomputable def predictorCorrectorMatrix {m : ℕ} (a b τ νn μn ηn cFl : ℝ)
    (x : Fin (m + 2) → ℝ) : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
  LinearMap.toMatrix' (predictorCorrectorLinMap a b τ νn μn ηn cFl x)

/-- Matrix-vector action of `predictorCorrectorMatrix`. -/
theorem predictorCorrectorMatrix_mulVec {m : ℕ} (a b τ νn μn ηn cFl : ℝ)
    (x w : Fin (m + 2) → ℝ) :
    (predictorCorrectorMatrix a b τ νn μn ηn cFl x).mulVec w =
      let u0 := assembleNodal 0 0 (fun k ↦ w (Fin.succ (Fin.castSucc k)))
      (greenSingleLayerMatrix a b x).mulVec (boundaryPair (w 0) (w (Fin.last (m + 1)))) +
        weightedNodalVec a b x u0 -
        (drbemMatrixD a b x * (rbfMatrix x)⁻¹).mulVec
          (fun j ↦ (1 / (τ * μn) - (ηn / μn) * cFl) * u0 j +
            (νn / μn) * (collocationDiffMatrix x).mulVec u0 j) :=
  LinearMap.toMatrix'_mulVec (predictorCorrectorLinMap a b τ νn μn ηn cFl x) w

/-- Entrywise characterization of `predictorCorrectorMatrix` via standard basis columns. -/
@[simp]
theorem predictorCorrectorMatrix_apply {m : ℕ} (a b τ νn μn ηn cFl : ℝ)
    (x : Fin (m + 2) → ℝ) (i j : Fin (m + 2)) :
    predictorCorrectorMatrix a b τ νn μn ηn cFl x i j =
      let e : Fin (m + 2) → ℝ := Pi.single j 1
      let u0 := assembleNodal 0 0 (fun k ↦ e (Fin.succ (Fin.castSucc k)))
      ((greenSingleLayerMatrix a b x).mulVec (boundaryPair (e 0) (e (Fin.last (m + 1)))) +
        weightedNodalVec a b x u0 -
        (drbemMatrixD a b x * (rbfMatrix x)⁻¹).mulVec
          (fun r ↦ (1 / (τ * μn) - (ηn / μn) * cFl) * u0 r +
            (νn / μn) * (collocationDiffMatrix x).mulVec u0 r)) i := by
  simpa [Matrix.mulVec_single] using
    congrFun (predictorCorrectorMatrix_mulVec a b τ νn μn ηn cFl x (Pi.single j 1)) i

/-- Constant right-hand side vector (depending on boundary data `ua, ub` and previous time-level
solution `uPrev`, independent of `uTilde` and `(uxa, uxb, uIn)`) of the linearized
predictor-corrector matrix system. -/
noncomputable def predictorCorrectorConstRHS {m : ℕ} (a b τ νn μn ηn cFl ua ub : ℝ)
    (x uPrev : Fin (m + 2) → ℝ) : Fin (m + 2) → ℝ :=
  let uB := assembleNodal ua ub 0
  (greenDoubleLayerMatrix a b x).mulVec (boundaryPair ua ub) -
    weightedNodalVec a b x uB +
    (drbemMatrixD a b x * (rbfMatrix x)⁻¹).mulVec
      (fun j ↦ (uB j - uPrev j) / (τ * μn) +
        (νn / μn) * (collocationDiffMatrix x).mulVec uB j -
        (ηn / μn) * (cFl * uB j))

/-- Definitional unfolding of `predictorCorrectorConstRHS`. -/
theorem predictorCorrectorConstRHS_def {m : ℕ} (a b τ νn μn ηn cFl ua ub : ℝ)
    (x uPrev : Fin (m + 2) → ℝ) :
    predictorCorrectorConstRHS a b τ νn μn ηn cFl ua ub x uPrev =
      let uB := assembleNodal ua ub 0
      (greenDoubleLayerMatrix a b x).mulVec (boundaryPair ua ub) -
        weightedNodalVec a b x uB +
        (drbemMatrixD a b x * (rbfMatrix x)⁻¹).mulVec
          (fun j ↦ (uB j - uPrev j) / (τ * μn) +
            (νn / μn) * (collocationDiffMatrix x).mulVec uB j -
            (ηn / μn) * (cFl * uB j)) := by rfl

/-- Exact matrix-system equivalence for `IsPredictorCorrectorLinearStep`: whenever the linear
reaction part satisfies $F_l(u) = c_{F_l} u$, solving `IsPredictorCorrectorLinearStep` is
equivalent to solving `(predictorCorrectorMatrix ...).mulVec (assembleNodal uxa uxb uIn) =
predictorCorrectorConstRHS ... - (ηn / μn) • (D Φ⁻¹).mulVec (Fn ∘ uTilde)`. -/
theorem isPredictorCorrectorLinearStep_iff_predictorCorrectorMatrix_mulVec
    {m : ℕ} {a b τ νn μn ηn cFl ua ub : ℝ} {Fl Fn : ℝ → ℝ}
    (hFl : ∀ u, Fl u = cFl * u)
    {x uPrev uTilde : Fin (m + 2) → ℝ} {uxa uxb : ℝ} {uIn : Fin m → ℝ} :
    IsPredictorCorrectorLinearStep a b τ νn μn ηn ua ub Fl Fn x uPrev uTilde uxa uxb uIn ↔
      (predictorCorrectorMatrix a b τ νn μn ηn cFl x).mulVec (assembleNodal uxa uxb uIn) =
        predictorCorrectorConstRHS a b τ νn μn ηn cFl ua ub x uPrev -
          (ηn / μn) • (drbemMatrixD a b x * (rbfMatrix x)⁻¹).mulVec (fun j ↦ Fn (uTilde j)) := by
  let uB : Fin (m + 2) → ℝ := assembleNodal ua ub 0
  let u0 : Fin (m + 2) → ℝ := assembleNodal 0 0 uIn
  have huCurr : assembleNodal ua ub uIn = uB + u0 := by
    have h1 : ua + 0 = ua := add_zero ua
    have h2 : ub + 0 = ub := add_zero ub
    have h3 : (0 : Fin m → ℝ) + uIn = uIn := zero_add uIn
    calc
      assembleNodal ua ub uIn = assembleNodal (ua + 0) (ub + 0) (0 + uIn) := by rw [h1, h2, h3]
      _ = uB + u0 := assembleNodal_add ua ub 0 0 0 uIn
  have hsrc :
      discreteSourceVec τ νn μn ηn Fl Fn x uPrev (assembleNodal ua ub uIn) uTilde =
        (fun j ↦ (uB j - uPrev j) / (τ * μn) +
            (νn / μn) * (collocationDiffMatrix x).mulVec uB j -
            (ηn / μn) * (cFl * uB j)) +
          (fun j ↦ (1 / (τ * μn) - (ηn / μn) * cFl) * u0 j +
            (νn / μn) * (collocationDiffMatrix x).mulVec u0 j) -
          (ηn / μn) • (fun j ↦ Fn (uTilde j)) := by
    ext j
    rw [discreteSourceVec_apply, huCurr, Matrix.mulVec_add, Pi.add_apply, Pi.sub_apply,
      Pi.add_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hFl (uB j + u0 j)]
    ring
  rw [isPredictorCorrectorLinearStep_iff, predictorCorrectorMatrix_mulVec,
    assembleNodal_zero, assembleNodal_last,
    show (fun k : Fin m ↦ assembleNodal uxa uxb uIn (Fin.succ (Fin.castSucc k))) = uIn from
      funext fun k ↦ assembleNodal_interior uxa uxb uIn k,
    predictorCorrectorConstRHS_def, hsrc, huCurr, weightedNodalVec_add, Matrix.mulVec_sub,
    Matrix.mulVec_add, Matrix.mulVec_smul]
  dsimp only [uB, u0]
  constructor <;> intro h <;> ext i
  · have hi := congrFun h i
    simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢
    linarith
  · have hi := congrFun h i
    simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢
    linarith

/-! ## 3. Concrete Predictor-Corrector Operator and Fixed-Point Equivalence -/

/-- Unique $(u_x(a), \mathbf{u}_{\mathrm{in}}, u_x(b))$ solution vector of the linearized
predictor-corrector matrix system at frozen iterate `uTilde`. -/
noncomputable def predictorCorrectorSolvedVec {m : ℕ} (a b τ νn μn ηn cFl ua ub : ℝ)
    (Fn : ℝ → ℝ) (x uPrev uTilde : Fin (m + 2) → ℝ) : Fin (m + 2) → ℝ :=
  (predictorCorrectorMatrix a b τ νn μn ηn cFl x)⁻¹.mulVec
    (predictorCorrectorConstRHS a b τ νn μn ηn cFl ua ub x uPrev -
      (ηn / μn) • (drbemMatrixD a b x * (rbfMatrix x)⁻¹).mulVec (fun j ↦ Fn (uTilde j)))

/-- Definitional unfolding of `predictorCorrectorSolvedVec`. -/
theorem predictorCorrectorSolvedVec_def {m : ℕ} (a b τ νn μn ηn cFl ua ub : ℝ)
    (Fn : ℝ → ℝ) (x uPrev uTilde : Fin (m + 2) → ℝ) :
    predictorCorrectorSolvedVec a b τ νn μn ηn cFl ua ub Fn x uPrev uTilde =
      (predictorCorrectorMatrix a b τ νn μn ηn cFl x)⁻¹.mulVec
        (predictorCorrectorConstRHS a b τ νn μn ηn cFl ua ub x uPrev -
          (ηn / μn) • (drbemMatrixD a b x * (rbfMatrix x)⁻¹).mulVec (fun j ↦ Fn (uTilde j))) := by
  rfl

/-- Concrete nodal predictor-corrector step map $\widetilde{\mathbf{u}} \mapsto \mathbf{u}^{n,l}$
assembling the boundary Dirichlet values `ua, ub` with the interior solution component of
`predictorCorrectorSolvedVec`. -/
noncomputable def predictorCorrectorNodalStep {m : ℕ} (a b τ νn μn ηn cFl ua ub : ℝ)
    (Fn : ℝ → ℝ) (x uPrev uTilde : Fin (m + 2) → ℝ) : Fin (m + 2) → ℝ :=
  assembleNodal ua ub
    (fun k ↦ predictorCorrectorSolvedVec a b τ νn μn ηn cFl ua ub Fn x uPrev uTilde
      (Fin.succ (Fin.castSucc k)))

/-- Definitional unfolding of `predictorCorrectorNodalStep`. -/
theorem predictorCorrectorNodalStep_def {m : ℕ} (a b τ νn μn ηn cFl ua ub : ℝ)
    (Fn : ℝ → ℝ) (x uPrev uTilde : Fin (m + 2) → ℝ) :
    predictorCorrectorNodalStep a b τ νn μn ηn cFl ua ub Fn x uPrev uTilde =
      assembleNodal ua ub
        (fun k ↦ predictorCorrectorSolvedVec a b τ νn μn ηn cFl ua ub Fn x uPrev uTilde
          (Fin.succ (Fin.castSucc k))) := by rfl

/-- When `predictorCorrectorMatrix` is invertible and `∀ u, Fl u = cFl * u`, the triple
extracted from `predictorCorrectorSolvedVec` is the unique solution of
`IsPredictorCorrectorLinearStep` at frozen iterate `uTilde`. -/
theorem isPredictorCorrectorLinearStep_predictorCorrectorSolvedVec {m : ℕ}
    {a b τ νn μn ηn cFl ua ub : ℝ} {Fl Fn : ℝ → ℝ} {x : Fin (m + 2) → ℝ}
    (hA : IsUnit (predictorCorrectorMatrix a b τ νn μn ηn cFl x))
    (hFl : ∀ u, Fl u = cFl * u) (uPrev uTilde : Fin (m + 2) → ℝ) :
    let sol := predictorCorrectorSolvedVec a b τ νn μn ηn cFl ua ub Fn x uPrev uTilde
    IsPredictorCorrectorLinearStep a b τ νn μn ηn ua ub Fl Fn x uPrev uTilde
      (sol 0) (sol (Fin.last (m + 1))) (fun k ↦ sol (Fin.succ (Fin.castSucc k))) := by
  intro sol
  rw [isPredictorCorrectorLinearStep_iff_predictorCorrectorMatrix_mulVec hFl, assembleNodal_eta]
  dsimp only [sol, predictorCorrectorSolvedVec]
  rw [Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hA), Matrix.one_mulVec]

/-- Uniqueness of the solution to `IsPredictorCorrectorLinearStep` when `predictorCorrectorMatrix`
is invertible and `Fl` is linear. -/
theorem isPredictorCorrectorLinearStep_eq_predictorCorrectorSolvedVec {m : ℕ}
    {a b τ νn μn ηn cFl ua ub : ℝ} {Fl Fn : ℝ → ℝ} {x : Fin (m + 2) → ℝ}
    (hA : IsUnit (predictorCorrectorMatrix a b τ νn μn ηn cFl x))
    (hFl : ∀ u, Fl u = cFl * u) {uPrev uTilde : Fin (m + 2) → ℝ}
    {uxa uxb : ℝ} {uIn : Fin m → ℝ}
    (hstep : IsPredictorCorrectorLinearStep a b τ νn μn ηn ua ub Fl Fn x uPrev uTilde uxa uxb uIn) :
    assembleNodal uxa uxb uIn =
      predictorCorrectorSolvedVec a b τ νn μn ηn cFl ua ub Fn x uPrev uTilde := by
  rw [isPredictorCorrectorLinearStep_iff_predictorCorrectorMatrix_mulVec hFl] at hstep
  have hmul := congrArg
    (predictorCorrectorMatrix a b τ νn μn ηn cFl x)⁻¹.mulVec hstep
  rw [Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hA), Matrix.one_mulVec] at hmul
  exact hmul

/-- Fixed points of `predictorCorrectorNodalStep` correspond exactly to solutions of the nonlinear
DRBEM time-step equation `IsDRBEMTimeStepSolution` (with boundary values `ua, ub`). -/
theorem isDRBEMTimeStepSolution_iff_fixedPoint_predictorCorrectorNodalStep {m : ℕ}
    {a b τ νn μn ηn cFl ua ub : ℝ} {Fl Fn : ℝ → ℝ} {x : Fin (m + 2) → ℝ}
    (hA : IsUnit (predictorCorrectorMatrix a b τ νn μn ηn cFl x))
    (hFl : ∀ u, Fl u = cFl * u) {uPrev uStar : Fin (m + 2) → ℝ} :
    predictorCorrectorNodalStep a b τ νn μn ηn cFl ua ub Fn x uPrev uStar = uStar ↔
      let sol := predictorCorrectorSolvedVec a b τ νn μn ηn cFl ua ub Fn x uPrev uStar
      uStar = assembleNodal ua ub (fun k ↦ sol (Fin.succ (Fin.castSucc k))) ∧
        IsDRBEMTimeStepSolution a b τ νn μn ηn ua ub Fl Fn x uPrev
          (sol 0) (sol (Fin.last (m + 1))) (fun k ↦ sol (Fin.succ (Fin.castSucc k))) := by
  constructor
  · intro hfp
    refine ⟨hfp.symm, ?_⟩
    rw [isDRBEMTimeStepSolution_iff, ← predictorCorrectorNodalStep_def, hfp]
    exact isPredictorCorrectorLinearStep_predictorCorrectorSolvedVec hA hFl uPrev uStar
  · rintro ⟨huStar, _⟩
    exact huStar.symm

/-! ## 4. Concrete Contraction Bounds and Convergence Theorems -/

/-- Explicit Lipschitz contraction bound for the concrete DRBEM predictor-corrector step operator
`predictorCorrectorNodalStep`: if `Fn` satisfies $|F_n(u_j) - F_n(v_j)| \le L_n |u_j - v_j|$ across
all collocation nodes $j$, then
$$\|\mathrm{step}(\mathbf{u}) - \mathrm{step}(\mathbf{v})\|_\infty \le
  \left|\frac{\eta_n}{\mu_n}\right| \|\mathbf{A}^{-1} \mathbf{D} \boldsymbol{\Phi}^{-1}\|_\infty
  L_n \|\mathbf{u} - \mathbf{v}\|_\infty.$$ -/
theorem supVecNorm_predictorCorrectorNodalStep_sub_le {m : ℕ}
    {a b τ νn μn ηn cFl ua ub Ln : ℝ} {Fn : ℝ → ℝ}
    (x uPrev u v : Fin (m + 2) → ℝ) (hLn : 0 ≤ Ln)
    (hlip : ∀ j : Fin (m + 2), |Fn (u j) - Fn (v j)| ≤ Ln * |u j - v j|) :
    supVecNorm
        (predictorCorrectorNodalStep a b τ νn μn ηn cFl ua ub Fn x uPrev u -
          predictorCorrectorNodalStep a b τ νn μn ηn cFl ua ub Fn x uPrev v) ≤
      |ηn / μn| *
        matrixInfNorm ((predictorCorrectorMatrix a b τ νn μn ηn cFl x)⁻¹ *
          (drbemMatrixD a b x * (rbfMatrix x)⁻¹)) *
        Ln * supVecNorm (u - v) := by
  let A := predictorCorrectorMatrix a b τ νn μn ηn cFl x
  let K := drbemMatrixD a b x * (rbfMatrix x)⁻¹
  let su := predictorCorrectorSolvedVec a b τ νn μn ηn cFl ua ub Fn x uPrev u
  let sv := predictorCorrectorSolvedVec a b τ νn μn ηn cFl ua ub Fn x uPrev v
  have hdiff_sol : su - sv =
      (-(ηn / μn)) • (A⁻¹ * K).mulVec (fun j ↦ Fn (u j) - Fn (v j)) := by
    dsimp only [su, sv, predictorCorrectorSolvedVec, A, K]
    rw [← Matrix.mulVec_sub]
    have hrhs :
        (predictorCorrectorConstRHS a b τ νn μn ηn cFl ua ub x uPrev -
            (ηn / μn) • K.mulVec (fun j ↦ Fn (u j))) -
          (predictorCorrectorConstRHS a b τ νn μn ηn cFl ua ub x uPrev -
            (ηn / μn) • K.mulVec (fun j ↦ Fn (v j))) =
          (-(ηn / μn)) • K.mulVec (fun j ↦ Fn (u j) - Fn (v j)) := by
      ext j
      rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul, smul_eq_mul]
      have hsub : K.mulVec (fun i ↦ Fn (u i)) j - K.mulVec (fun i ↦ Fn (v i)) j =
          K.mulVec (fun i ↦ Fn (u i) - Fn (v i)) j := by
        rw [← Pi.sub_apply, ← Matrix.mulVec_sub]; rfl
      have hring : ∀ c k a b : ℝ, (c - k * a) - (c - k * b) = -k * (a - b) :=
        fun c k a b ↦ by ring
      rw [hring, hsub]
    rw [hrhs, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
  have hnodal_le :
      supVecNorm
          (predictorCorrectorNodalStep a b τ νn μn ηn cFl ua ub Fn x uPrev u -
            predictorCorrectorNodalStep a b τ νn μn ηn cFl ua ub Fn x uPrev v) ≤
        supVecNorm (su - sv) := by
    rw [supVecNorm_le_iff]
    intro i
    rw [Pi.sub_apply, predictorCorrectorNodalStep_def, predictorCorrectorNodalStep_def]
    refine Fin.lastCases (by simp [supVecNorm_nonneg]) (fun j ↦ ?_) i
    refine Fin.cases (by simp [supVecNorm_nonneg]) (fun k ↦ ?_) j
    have heq : k.succ.castSucc = Fin.succ (Fin.castSucc k) := by ext; simp [Fin.val_castSucc]
    rw [heq, assembleNodal_interior, assembleNodal_interior]
    exact abs_le_supVecNorm (su - sv) (Fin.succ (Fin.castSucc k))
  have hfn_norm : supVecNorm (fun j ↦ Fn (u j) - Fn (v j)) ≤ Ln * supVecNorm (u - v) := by
    rw [supVecNorm_le_iff]
    intro j
    exact (hlip j).trans (mul_le_mul_of_nonneg_left (abs_le_supVecNorm (u - v) j) hLn)
  have hsol_norm : supVecNorm (su - sv) ≤
      |ηn / μn| * matrixInfNorm (A⁻¹ * K) * (Ln * supVecNorm (u - v)) := by
    rw [hdiff_sol]
    have hsmul : supVecNorm ((-(ηn / μn)) • (A⁻¹ * K).mulVec (fun j ↦ Fn (u j) - Fn (v j))) ≤
        |ηn / μn| * supVecNorm ((A⁻¹ * K).mulVec (fun j ↦ Fn (u j) - Fn (v j))) := by
      rw [supVecNorm_le_iff]
      intro j
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_neg]
      exact mul_le_mul_of_nonneg_left
        (abs_le_supVecNorm ((A⁻¹ * K).mulVec (fun j ↦ Fn (u j) - Fn (v j))) j) (abs_nonneg _)
    calc
      supVecNorm ((-(ηn / μn)) • (A⁻¹ * K).mulVec (fun j ↦ Fn (u j) - Fn (v j)))
          ≤ |ηn / μn| * supVecNorm ((A⁻¹ * K).mulVec (fun j ↦ Fn (u j) - Fn (v j))) := hsmul
      _ ≤ |ηn / μn| * (matrixInfNorm (A⁻¹ * K) * supVecNorm (fun j ↦ Fn (u j) - Fn (v j))) :=
          mul_le_mul_of_nonneg_left (supVecNorm_mulVec_le _ _) (abs_nonneg _)
      _ ≤ |ηn / μn| * (matrixInfNorm (A⁻¹ * K) * (Ln * supVecNorm (u - v))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hfn_norm (matrixInfNorm_nonneg _)) (abs_nonneg _)
      _ = |ηn / μn| * matrixInfNorm (A⁻¹ * K) * (Ln * supVecNorm (u - v)) := by ring
  exact hnodal_le.trans (hsol_norm.trans_eq (by ring))

/-- Global contraction theorem for the concrete DRBEM predictor-corrector scheme: if
$\tau \neq 0$, $\mu_n \neq 0$, `predictorCorrectorMatrix` is invertible, $F_l$ is linear
($F_l(u) = c_{F_l} u$), $F_n$ is globally $L_n$-Lipschitz, and the concrete contraction factor
satisfies
$\left|\frac{\eta_n}{\mu_n}\right| \|\mathbf{A}^{-1} \mathbf{D}\boldsymbol{\Phi}^{-1}\|_\infty
L_n \le q < 1$, then for any previous time-step vector `uPrev`:
1. There exists a unique fixed point $\mathbf{u}^*$ of `predictorCorrectorNodalStep`, whose
   extracted triple solves the nonlinear DRBEM time-step equation `IsDRBEMTimeStepSolution`;
2. Every iterate solves `IsPredictorCorrectorLinearStep` at the previous iterate;
3. The iterates satisfy the geometric error bound
   $\|\mathbf{u}^{(l)} - \mathbf{u}^*\|_\infty \le \frac{q^l}{1 - q}\|\mathbf{u}^{(1)} -
   \mathbf{u}^{(0)}\|_\infty$; and
4. For every $\varepsilon > 0$, `SatisfiesStoppingCriterion ε` holds for all $l \ge L$. -/
theorem existsUnique_isDRBEMTimeStepSolution_of_lipschitz {m : ℕ}
    {a b τ νn μn ηn cFl ua ub Ln q : ℝ} {Fl Fn : ℝ → ℝ} {x uPrev : Fin (m + 2) → ℝ}
    (_hτ : τ ≠ 0) (_hμn : μn ≠ 0)
    (hA : IsUnit (predictorCorrectorMatrix a b τ νn μn ηn cFl x))
    (hFl : ∀ u, Fl u = cFl * u) (hLn : 0 ≤ Ln)
    (hlip : ∀ u v : ℝ, |Fn u - Fn v| ≤ Ln * |u - v|)
    (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hbound : |ηn / μn| *
      matrixInfNorm ((predictorCorrectorMatrix a b τ νn μn ηn cFl x)⁻¹ *
        (drbemMatrixD a b x * (rbfMatrix x)⁻¹)) * Ln ≤ q) :
    let step := predictorCorrectorNodalStep a b τ νn μn ηn cFl ua ub Fn x uPrev
    ∃! uStar : Fin (m + 2) → ℝ,
      let sol := predictorCorrectorSolvedVec a b τ νn μn ηn cFl ua ub Fn x uPrev uStar
      uStar = assembleNodal ua ub (fun k ↦ sol (Fin.succ (Fin.castSucc k))) ∧
        IsDRBEMTimeStepSolution a b τ νn μn ηn ua ub Fl Fn x uPrev
          (sol 0) (sol (Fin.last (m + 1))) (fun k ↦ sol (Fin.succ (Fin.castSucc k))) ∧
        (∀ l : ℕ,
          let solL := predictorCorrectorSolvedVec a b τ νn μn ηn cFl ua ub Fn x uPrev
            (step^[l] uPrev)
          IsPredictorCorrectorLinearStep a b τ νn μn ηn ua ub Fl Fn x uPrev
            (step^[l] uPrev) (solL 0) (solL (Fin.last (m + 1)))
            (fun k ↦ solL (Fin.succ (Fin.castSucc k)))) ∧
        (∀ l : ℕ,
          supVecNorm (step^[l] uPrev - uStar) ≤
            q ^ l / (1 - q) * supVecNorm (step uPrev - uPrev)) ∧
        (∀ ε : ℝ, 0 < ε → ∃ L : ℕ, ∀ l ≥ L,
          SatisfiesStoppingCriterion ε (step^[l + 1] uPrev) (step^[l] uPrev)) := by
  intro step
  have hcontract : ∀ u v : Fin (m + 2) → ℝ,
      supVecNorm (step u - step v) ≤ q * supVecNorm (u - v) := fun u v ↦
    (supVecNorm_predictorCorrectorNodalStep_sub_le x uPrev u v hLn
      (fun j ↦ hlip (u j) (v j))).trans (mul_le_mul_of_nonneg_right hbound (supVecNorm_nonneg _))
  obtain ⟨uStar, huStar, huStar_uniq⟩ :=
    existsUnique_fixedPoint_of_supVecNorm_contraction hq0 hq1 hcontract
  have hsol_star := (isDRBEMTimeStepSolution_iff_fixedPoint_predictorCorrectorNodalStep hA hFl).mp
    huStar
  refine ⟨uStar, ⟨hsol_star.1, hsol_star.2,
    fun l ↦ isPredictorCorrectorLinearStep_predictorCorrectorSolvedVec hA hFl uPrev _,
    fun l ↦ supVecNorm_iterate_sub_fixedPoint_le hq0 hq1 hcontract huStar uPrev l,
    fun ε hε ↦ exists_stoppingCriterion_of_supVecNorm_contraction hq0 hq1 hcontract hε uPrev⟩, ?_⟩
  rintro v ⟨hv, _⟩
  exact huStar_uniq v hv.symm

private theorem exists_fixedPoint_on_ball_of_supVecNorm_contraction {N : ℕ} [NeZero N] {R q : ℝ}
    {step : (Fin N → ℝ) → (Fin N → ℝ)} {uPrev : Fin N → ℝ}
    (hR : 0 ≤ R) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hcontract : ∀ {u v : Fin N → ℝ}, supVecNorm u ≤ R → supVecNorm v ≤ R →
      supVecNorm (step u - step v) ≤ q * supVecNorm (u - v))
    (hstep0 : supVecNorm (step 0) ≤ (1 - q) * R)
    (huPrev : supVecNorm uPrev ≤ R) :
    ∃ uStar : Fin N → ℝ,
      supVecNorm uStar ≤ R ∧
      (∀ u : Fin N → ℝ, supVecNorm u ≤ R → step u = u → u = uStar) ∧
      step uStar = uStar ∧
      (∀ l : ℕ, supVecNorm (step^[l] uPrev) ≤ R) ∧
      (∀ l : ℕ,
        supVecNorm (step^[l] uPrev - uStar) ≤ q ^ l / (1 - q) * supVecNorm (step uPrev - uPrev)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ L : ℕ, ∀ l ≥ L,
        SatisfiesStoppingCriterion ε (step^[l + 1] uPrev) (step^[l] uPrev)) := by
  have hmem : ∀ {u : Fin N → ℝ}, supVecNorm u ≤ R → ∀ j, u j ∈ Set.Icc (-R) R :=
    fun {u} hu j ↦ abs_le.mp ((abs_le_supVecNorm u j).trans hu)
  have hball : ∀ {u : Fin N → ℝ}, supVecNorm u ≤ R → supVecNorm (step u) ≤ R := by
    intro u hu
    have h0 : supVecNorm (0 : Fin N → ℝ) ≤ R := by simpa using hR
    have htri : supVecNorm (step u) ≤ supVecNorm (step u - step 0) + supVecNorm (step 0) := by
      have heq : step u = (step u - step 0) + step 0 := by ext j; simp
      conv_lhs => rw [heq]
      exact supVecNorm_add_le (step u - step 0) (step 0)
    have hc : supVecNorm (step u - step 0) ≤ q * R := by
      have := hcontract hu h0
      rw [sub_zero] at this
      exact this.trans (mul_le_mul_of_nonneg_left hu hq0)
    linarith
  have hiter_ball : ∀ l : ℕ, supVecNorm (step^[l] uPrev) ≤ R := fun l ↦ by
    induction l with
    | zero => simpa using huPrev
    | succ l ih => rw [Function.iterate_succ_apply']; exact hball ih
  have hiter_diff : ∀ l : ℕ,
      supVecNorm (step^[l + 1] uPrev - step^[l] uPrev) ≤
        q ^ l * supVecNorm (step uPrev - uPrev) := fun l ↦ by
    induction l with
    | zero => simp
    | succ l ih =>
      calc
        supVecNorm (step^[l + 1 + 1] uPrev - step^[l + 1] uPrev)
            = supVecNorm (step (step^[l + 1] uPrev) - step (step^[l] uPrev)) := by
              rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        _ ≤ q * supVecNorm (step^[l + 1] uPrev - step^[l] uPrev) :=
              hcontract (hiter_ball (l + 1)) (hiter_ball l)
        _ ≤ q * (q ^ l * supVecNorm (step uPrev - uPrev)) := mul_le_mul_of_nonneg_left ih hq0
        _ = q ^ (l + 1) * supVecNorm (step uPrev - uPrev) := by ring
  let seq : ℕ → Fin N → ℝ := fun l ↦ step^[l] uPrev
  have hdist_eq : ∀ u v : Fin N → ℝ, supVecNorm (u - v) = dist u v := fun u v ↦
    le_antisymm
      (supVecNorm_le_iff.mpr fun j ↦ by simpa [Real.dist_eq] using dist_le_pi_dist u v j)
      ((dist_pi_le_iff (supVecNorm_nonneg (u - v))).mpr fun j ↦ by
        simpa [Real.dist_eq] using abs_le_supVecNorm (u - v) j)
  have hcauchy : CauchySeq seq := by
    refine cauchySeq_of_le_geometric q (supVecNorm (step uPrev - uPrev)) hq1 fun l ↦ ?_
    rw [← hdist_eq, supVecNorm_sub_comm]
    exact (hiter_diff l).trans_eq (mul_comm _ _)
  obtain ⟨uStar, huStar⟩ := cauchySeq_tendsto_of_complete hcauchy
  have huStar_ball : supVecNorm uStar ≤ R := by
    rw [supVecNorm_le_iff]
    intro j
    have hlim : Filter.Tendsto (fun l ↦ seq l j) Filter.atTop (𝓝 (uStar j)) :=
      (tendsto_pi_nhds.mp huStar) j
    exact abs_le.mpr ⟨ge_of_tendsto hlim (Filter.Eventually.of_forall fun l ↦
        (hmem (hiter_ball l) j).1),
      le_of_tendsto hlim (Filter.Eventually.of_forall fun l ↦ (hmem (hiter_ball l) j).2)⟩
  have hfp : step uStar = uStar := by
    have htend_succ : Filter.Tendsto (fun l ↦ seq (l + 1)) Filter.atTop (𝓝 uStar) :=
      (Filter.tendsto_add_atTop_iff_nat 1).mpr huStar
    have htend_dist : Filter.Tendsto (fun l ↦ dist (seq (l + 1)) (step uStar))
        Filter.atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ dist_nonneg) (fun l ↦ ?_)
        (by simpa [mul_zero] using (tendsto_iff_dist_tendsto_zero.mp huStar).const_mul q)
      rw [← hdist_eq, ← hdist_eq]
      change supVecNorm (step^[l + 1] uPrev - step uStar) ≤ q * supVecNorm (seq l - uStar)
      rw [Function.iterate_succ_apply']
      exact hcontract (hiter_ball l) huStar_ball
    exact (tendsto_nhds_unique htend_succ (tendsto_iff_dist_tendsto_zero.mpr htend_dist)).symm
  have huniq : ∀ u : Fin N → ℝ, supVecNorm u ≤ R → step u = u → u = uStar := by
    intro u hu hfu
    have hle : supVecNorm (u - uStar) ≤ q * supVecNorm (u - uStar) := by
      calc
        supVecNorm (u - uStar) = supVecNorm (step u - step uStar) := by rw [hfu, hfp]
        _ ≤ q * supVecNorm (u - uStar) := hcontract hu huStar_ball
    have hzero : supVecNorm (u - uStar) = 0 :=
      le_antisymm (by nlinarith [supVecNorm_nonneg (u - uStar)]) (supVecNorm_nonneg (u - uStar))
    exact sub_eq_zero.mp (supVecNorm_eq_zero_iff.mp hzero)
  have hrate : ∀ l : ℕ,
      supVecNorm (step^[l] uPrev - uStar) ≤
        q ^ l / (1 - q) * supVecNorm (step uPrev - uPrev) := fun l ↦ by
    let ul := step^[l] uPrev
    have htri : supVecNorm (ul - uStar) ≤
        supVecNorm (step ul - ul) + q * supVecNorm (ul - uStar) :=
      calc
        supVecNorm (ul - uStar) ≤ supVecNorm (ul - step ul) + supVecNorm (step ul - uStar) :=
          supVecNorm_sub_le ul (step ul) uStar
        _ = supVecNorm (step ul - ul) + supVecNorm (step ul - step uStar) := by
          rw [supVecNorm_sub_comm ul (step ul), hfp]
        _ ≤ supVecNorm (step ul - ul) + q * supVecNorm (ul - uStar) :=
          add_le_add_right (hcontract (hiter_ball l) huStar_ball) _
    have h1q : 0 < 1 - q := sub_pos.mpr hq1
    have hpost : supVecNorm (ul - uStar) ≤ supVecNorm (step ul - ul) / (1 - q) :=
      (le_div_iff₀ h1q).mpr (by linarith)
    have hstep_l : supVecNorm (step ul - ul) ≤ q ^ l * supVecNorm (step uPrev - uPrev) := by
      simpa only [ul, Function.iterate_succ_apply'] using hiter_diff l
    calc
      supVecNorm (ul - uStar) ≤ supVecNorm (step ul - ul) / (1 - q) := hpost
      _ ≤ (q ^ l * supVecNorm (step uPrev - uPrev)) / (1 - q) :=
          div_le_div_of_nonneg_right hstep_l h1q.le
      _ = q ^ l / (1 - q) * supVecNorm (step uPrev - uPrev) := by ring
  have hstop : ∀ ε : ℝ, 0 < ε → ∃ L : ℕ, ∀ l ≥ L,
      SatisfiesStoppingCriterion ε (step^[l + 1] uPrev) (step^[l] uPrev) := fun ε hε ↦ by
    have htend : Filter.Tendsto
        (fun l : ℕ ↦ q ^ l * supVecNorm (step uPrev - uPrev))
        Filter.atTop (𝓝 (0 * supVecNorm (step uPrev - uPrev))) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const _
    rw [zero_mul] at htend
    obtain ⟨L, hL⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds hε))
    refine ⟨L, fun l hl ↦ ?_⟩
    rw [satisfiesStoppingCriterion_iff]
    exact (hiter_diff l).trans (hL l hl).le
  exact ⟨uStar, huStar_ball, huniq, hfp, hiter_ball, hrate, hstop⟩

/-- Local closed-ball contraction theorem for the concrete DRBEM predictor-corrector scheme
(applicable to polynomial nonlinearities such as Allen–Cahn $F_n(u) = -u^3$ and Fisher
$F_n(u) = -u^2$ that are Lipschitz on bounded intervals $[-R, R]$): under $\tau \neq 0$,
$\mu_n \neq 0$, invertibility of `predictorCorrectorMatrix`, linearity of $F_l$, local
$L_n$-Lipschitzness of $F_n$ on $[-R, R]$, contraction bound
$\left|\frac{\eta_n}{\mu_n}\right| \|\mathbf{A}^{-1} \mathbf{D} \boldsymbol{\Phi}^{-1}\|_\infty
L_n \le q < 1$, ball self-mapping $\|\mathrm{step}(\mathbf{0})\|_\infty \le (1 - q) R$, and
initial predictor $\|\mathbf{u}^{n-1}\|_\infty \le R$, the iterates stay inside the closed ball
$\{\mathbf{u} : \|\mathbf{u}\|_\infty \le R\}$, satisfy `IsPredictorCorrectorLinearStep` at
every step, converge geometrically to a unique fixed point $\mathbf{u}^*$ solving
`IsDRBEMTimeStepSolution`, and terminate in finitely many steps under
`SatisfiesStoppingCriterion ε`. -/
theorem exists_isDRBEMTimeStepSolution_on_ball_of_localLipschitz {m : ℕ}
    {a b τ νn μn ηn cFl ua ub R Ln q : ℝ} {Fl Fn : ℝ → ℝ} {x uPrev : Fin (m + 2) → ℝ}
    (_hτ : τ ≠ 0) (_hμn : μn ≠ 0)
    (hA : IsUnit (predictorCorrectorMatrix a b τ νn μn ηn cFl x))
    (hFl : ∀ u, Fl u = cFl * u) (hR : 0 ≤ R) (hLn : 0 ≤ Ln)
    (hlip : ∀ u ∈ Set.Icc (-R) R, ∀ v ∈ Set.Icc (-R) R, |Fn u - Fn v| ≤ Ln * |u - v|)
    (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hbound : |ηn / μn| *
      matrixInfNorm ((predictorCorrectorMatrix a b τ νn μn ηn cFl x)⁻¹ *
        (drbemMatrixD a b x * (rbfMatrix x)⁻¹)) * Ln ≤ q)
    (hstep0 : supVecNorm
        (predictorCorrectorNodalStep a b τ νn μn ηn cFl ua ub Fn x uPrev 0) ≤ (1 - q) * R)
    (huPrev : supVecNorm uPrev ≤ R) :
    let step := predictorCorrectorNodalStep a b τ νn μn ηn cFl ua ub Fn x uPrev
    ∃ uStar : Fin (m + 2) → ℝ,
      supVecNorm uStar ≤ R ∧
      (∀ u : Fin (m + 2) → ℝ, supVecNorm u ≤ R → step u = u → u = uStar) ∧
      let sol := predictorCorrectorSolvedVec a b τ νn μn ηn cFl ua ub Fn x uPrev uStar
      uStar = assembleNodal ua ub (fun k ↦ sol (Fin.succ (Fin.castSucc k))) ∧
        IsDRBEMTimeStepSolution a b τ νn μn ηn ua ub Fl Fn x uPrev
          (sol 0) (sol (Fin.last (m + 1))) (fun k ↦ sol (Fin.succ (Fin.castSucc k))) ∧
        (∀ l : ℕ, supVecNorm (step^[l] uPrev) ≤ R) ∧
        (∀ l : ℕ,
          let solL := predictorCorrectorSolvedVec a b τ νn μn ηn cFl ua ub Fn x uPrev
            (step^[l] uPrev)
          IsPredictorCorrectorLinearStep a b τ νn μn ηn ua ub Fl Fn x uPrev
            (step^[l] uPrev) (solL 0) (solL (Fin.last (m + 1)))
            (fun k ↦ solL (Fin.succ (Fin.castSucc k)))) ∧
        (∀ l : ℕ,
          supVecNorm (step^[l] uPrev - uStar) ≤
            q ^ l / (1 - q) * supVecNorm (step uPrev - uPrev)) ∧
        (∀ ε : ℝ, 0 < ε → ∃ L : ℕ, ∀ l ≥ L,
          SatisfiesStoppingCriterion ε (step^[l + 1] uPrev) (step^[l] uPrev)) := by
  intro step
  have hmem : ∀ {u : Fin (m + 2) → ℝ}, supVecNorm u ≤ R → ∀ j, u j ∈ Set.Icc (-R) R :=
    fun {u} hu j ↦ abs_le.mp ((abs_le_supVecNorm u j).trans hu)
  have hcontract : ∀ {u v : Fin (m + 2) → ℝ}, supVecNorm u ≤ R → supVecNorm v ≤ R →
      supVecNorm (step u - step v) ≤ q * supVecNorm (u - v) := fun {u v} hu hv ↦
    (supVecNorm_predictorCorrectorNodalStep_sub_le x uPrev u v hLn
      (fun j ↦ hlip (u j) (hmem hu j) (v j) (hmem hv j))).trans
      (mul_le_mul_of_nonneg_right hbound (supVecNorm_nonneg _))
  obtain ⟨uStar, huStar_ball, huniq, hfp, hiter_ball, hrate, hstop⟩ :=
    exists_fixedPoint_on_ball_of_supVecNorm_contraction hR hq0 hq1 hcontract hstep0 huPrev
  have hsol_star := (isDRBEMTimeStepSolution_iff_fixedPoint_predictorCorrectorNodalStep hA hFl).mp
    hfp
  exact ⟨uStar, huStar_ball, huniq, hsol_star.1, hsol_star.2, hiter_ball,
    fun l ↦ isPredictorCorrectorLinearStep_predictorCorrectorSolvedVec hA hFl uPrev _,
    hrate, hstop⟩

/-- Linearization bridge directly from `IsReactionSplitting F Fl Fn`: since $F_l$ is
$\mathbb{R}$-linear (`Fl u = Fl 1 * u`), `IsPredictorCorrectorLinearStep` reduces to the
matrix equation with `predictorCorrectorMatrix` and `cFl = Fl 1`. -/
theorem isPredictorCorrectorLinearStep_iff_of_isReactionSplitting {m : ℕ}
    {a b τ νn μn ηn ua ub : ℝ} {F Fl Fn : ℝ → ℝ}
    (hsplit : IsReactionSplitting F Fl Fn)
    {x uPrev uTilde : Fin (m + 2) → ℝ} {uxa uxb : ℝ} {uIn : Fin m → ℝ} :
    IsPredictorCorrectorLinearStep a b τ νn μn ηn ua ub Fl Fn x uPrev uTilde uxa uxb uIn ↔
      (predictorCorrectorMatrix a b τ νn μn ηn (Fl 1) x).mulVec (assembleNodal uxa uxb uIn) =
        predictorCorrectorConstRHS a b τ νn μn ηn (Fl 1) ua ub x uPrev -
          (ηn / μn) • (drbemMatrixD a b x * (rbfMatrix x)⁻¹).mulVec (fun j ↦ Fn (uTilde j)) :=
  isPredictorCorrectorLinearStep_iff_predictorCorrectorMatrix_mulVec hsplit.linear_eq_mul

/-! ## 5. Non-Vacuous Concrete Instantiation on a $3$-Node Uniform Grid -/

private theorem assembleNodal_zero_zero {m : ℕ} :
    assembleNodal (0 : ℝ) 0 (0 : Fin m → ℝ) = 0 := by
  ext i
  refine Fin.lastCases (by rw [assembleNodal_last]; rfl) (fun j ↦ ?_) i
  refine Fin.cases ?_ (fun k ↦ ?_) j
  · rw [Fin.castSucc_zero, assembleNodal_zero]; rfl
  · have heq : k.succ.castSucc = Fin.succ (Fin.castSucc k) := by ext; simp [Fin.val_castSucc]
    rw [heq, assembleNodal_interior]; rfl

private theorem supVecNorm_assembleNodal_zero_zero {m : ℕ} (v : Fin (m + 2) → ℝ) :
    supVecNorm (assembleNodal 0 0 (fun k : Fin m ↦ v (Fin.succ (Fin.castSucc k)))) ≤
      supVecNorm v := by
  rw [supVecNorm_le_iff]
  intro i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [assembleNodal_last, abs_zero]
    exact supVecNorm_nonneg v
  · refine Fin.cases ?_ (fun k ↦ ?_) j
    · rw [Fin.castSucc_zero, assembleNodal_zero, abs_zero]
      exact supVecNorm_nonneg v
    · have heq : k.succ.castSucc = Fin.succ (Fin.castSucc k) := by ext; simp [Fin.val_castSucc]
      rw [heq, assembleNodal_interior]
      exact abs_le_supVecNorm v (Fin.succ (Fin.castSucc k))

/-- Explicit invertibility of the concrete predictor-corrector matrix
`predictorCorrectorMatrix (-1) 1 1 0 1 1 1 (uniformGrid (-1) 1 1)` on the $3$-node uniform
grid `![ -1, 0, 1 ]` ($\tau = 1, \nu = 0, \mu = 1, \eta = 1, c_{F_l} = 1$). -/
theorem isUnit_predictorCorrectorMatrix_uniformGrid_one :
    IsUnit (predictorCorrectorMatrix (-1) 1 1 0 1 1 1 (uniformGrid (-1) 1 1)) := by
  let A := predictorCorrectorMatrix (-1) 1 1 0 1 1 1 (uniformGrid (-1) 1 1)
  have hcol : ∀ i j : Fin 3, A i j = (A.mulVec (Pi.single j 1)) i := fun i j ↦ by
    simp [A, Matrix.mulVec_single]
  have hgrid : IsInteriorBoundaryGrid (-1) 1 (uniformGrid (-1) 1 1) :=
    isInteriorBoundaryGrid_uniformGrid 1 (by norm_num)
  have hzero : (fun _ : Fin 3 ↦ (0 : ℝ)) = 0 := rfl
  have hentry : ∀ i j : Fin 3,
      A i j =
        (greenSingleLayerMatrix (-1) 1 (uniformGrid (-1) 1 1)).mulVec
          (boundaryPair ((Pi.single j (1 : ℝ) : Fin 3 → ℝ) 0)
            ((Pi.single j (1 : ℝ) : Fin 3 → ℝ) (Fin.last 2))) i +
        weightedNodalVec (-1) 1 (uniformGrid (-1) 1 1)
          (assembleNodal 0 0 fun k : Fin 1 ↦ (Pi.single j (1 : ℝ) : Fin 3 → ℝ)
            (Fin.succ (Fin.castSucc k))) i := fun i j ↦ by
    rw [hcol i j, predictorCorrectorMatrix_mulVec]
    have hcoeff : (1 / ((1 : ℝ) * 1) - (1 / 1) * 1 : ℝ) = 0 := by norm_num
    have hnu : (0 / (1 : ℝ) : ℝ) = 0 := by norm_num
    simp only [hcoeff, hnu, zero_mul, add_zero]
    rw [hzero, Matrix.mulVec_zero, sub_zero]
    rfl
  have h00 : A 0 0 = 0 := by
    rw [hentry 0 0, weightedNodalVec_assembleNodal_zero hgrid]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h01 : A 0 1 = 0 := by
    rw [hentry 0 1, weightedNodalVec_assembleNodal_zero hgrid]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h02 : A 0 2 = 1 := by
    rw [hentry 0 2, weightedNodalVec_assembleNodal_zero hgrid]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  have h10 : A 1 0 = -1 / 2 := by
    rw [hentry 1 0]
    have h1 : (1 : Fin 3) = Fin.succ (Fin.castSucc (0 : Fin 1)) := rfl
    rw [h1, weightedNodalVec_assembleNodal_interior hgrid]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  have h11 : A 1 1 = 1 := by
    rw [hentry 1 1]
    have h1 : (1 : Fin 3) = Fin.succ (Fin.castSucc (0 : Fin 1)) := rfl
    rw [h1, weightedNodalVec_assembleNodal_interior hgrid]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h12 : A 1 2 = 1 / 2 := by
    rw [hentry 1 2]
    have h1 : (1 : Fin 3) = Fin.succ (Fin.castSucc (0 : Fin 1)) := rfl
    rw [h1, weightedNodalVec_assembleNodal_interior hgrid]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h20 : A 2 0 = -1 := by
    rw [hentry 2 0]
    have h2 : (2 : Fin 3) = Fin.last 2 := rfl
    rw [h2, weightedNodalVec_assembleNodal_last hgrid]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h21 : A 2 1 = 0 := by
    rw [hentry 2 1]
    have h2 : (2 : Fin 3) = Fin.last 2 := rfl
    rw [h2, weightedNodalVec_assembleNodal_last hgrid]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h22 : A 2 2 = 0 := by
    rw [hentry 2 2]
    have h2 : (2 : Fin 3) = Fin.last 2 := rfl
    rw [h2, weightedNodalVec_assembleNodal_last hgrid]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  have hdet : A.det = 1 := by
    rw [Matrix.det_fin_three, h00, h01, h02, h10, h11, h12, h20, h21, h22]
    norm_num
  rw [Matrix.isUnit_iff_isUnit_det, hdet]
  exact isUnit_one

/-- Non-vacuous concrete Allen–Cahn ($F_l(u) = u$, $F_n(u) = -u^3$) predictor-corrector
convergence witness on `uniformGrid (-1) 1 1` starting from a strictly positive initial predictor
`uPrev`, producing a genuine `IsDRBEMTimeStepSolution` and finite-step `SatisfiesStoppingCriterion`
termination. -/
theorem exists_isDRBEMTimeStepSolution_allenCahn_one_node :
    let x := uniformGrid (-1) 1 1
    let A := predictorCorrectorMatrix (-1) 1 1 0 1 1 1 x
    let K := drbemMatrixD (-1) 1 x * (rbfMatrix x)⁻¹
    let M := matrixInfNorm (A⁻¹ * K)
    let R := min (1 / 2 : ℝ) (1 / (4 * (1 + M)))
    let uPrev : Fin 3 → ℝ := fun _ ↦ R / (2 * (1 + M))
    let step := predictorCorrectorNodalStep (-1) 1 1 0 1 1 1 0 0 (fun u ↦ -u ^ 3) x uPrev
    ∃ uStar : Fin 3 → ℝ,
      supVecNorm uStar ≤ R ∧
      let sol := predictorCorrectorSolvedVec (-1) 1 1 0 1 1 1 0 0 (fun u ↦ -u ^ 3) x uPrev uStar
      IsDRBEMTimeStepSolution (-1) 1 1 0 1 1 0 0 (fun u ↦ u) (fun u ↦ -u ^ 3) x uPrev
        (sol 0) (sol (Fin.last 2)) (fun k ↦ sol (Fin.succ (Fin.castSucc k))) ∧
      (∀ ε : ℝ, 0 < ε → ∃ L : ℕ, ∀ l ≥ L,
        SatisfiesStoppingCriterion ε (step^[l + 1] uPrev) (step^[l] uPrev)) := by
  intro x A K M R uPrev step
  have hA := isUnit_predictorCorrectorMatrix_uniformGrid_one
  have hM : 0 ≤ M := matrixInfNorm_nonneg _
  have h1M : 0 < 1 + M := by linarith
  have hR_pos : 0 < R := lt_min (by norm_num) (by positivity)
  have hR_le_half : R ≤ 1 / 2 := min_le_left _ _
  have hR_le_inv : R ≤ 1 / (4 * (1 + M)) := min_le_right _ _
  have hMR : M * R ≤ 1 / 4 := by
    calc
      M * R ≤ M * (1 / (4 * (1 + M))) := mul_le_mul_of_nonneg_left hR_le_inv hM
      _ ≤ (1 + M) * (1 / (4 * (1 + M))) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 1 / 4 := by field_simp [h1M.ne']
  let Ln : ℝ := 3 * R ^ 2
  let q : ℝ := M * Ln
  have hLn : 0 ≤ Ln := by positivity
  have hq0 : 0 ≤ q := mul_nonneg hM hLn
  have hq_le : q ≤ 3 / 8 := by
    dsimp only [q, Ln]
    calc
      M * (3 * R ^ 2) = 3 * (M * R) * R := by ring
      _ ≤ 3 * (1 / 4) * (1 / 2) := by
          gcongr
      _ = 3 / 8 := by norm_num
  have hq1 : q < 1 := by linarith
  have hlip : ∀ u ∈ Set.Icc (-R) R, ∀ v ∈ Set.Icc (-R) R,
      |(-u ^ 3) - (-v ^ 3)| ≤ Ln * |u - v| := by
    intro u hu v hv
    have hau : |u| ≤ R := abs_le.mpr hu
    have hav : |v| ≤ R := abs_le.mpr hv
    have hfac : (-u ^ 3) - (-v ^ 3) = -(u - v) * (u ^ 2 + u * v + v ^ 2) := by ring
    rw [hfac, abs_mul, abs_neg, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have hpoly : |u ^ 2 + u * v + v ^ 2| ≤ |u| ^ 2 + |u| * |v| + |v| ^ 2 := by
      calc
        |u ^ 2 + u * v + v ^ 2| ≤ |u ^ 2 + u * v| + |v ^ 2| := abs_add_le _ _
        _ ≤ (|u ^ 2| + |u * v|) + |v ^ 2| := by gcongr; exact abs_add_le _ _
        _ = |u| ^ 2 + |u| * |v| + |v| ^ 2 := by simp [abs_mul, sq_abs]
    have hsq1 : |u| ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hau 2
    have hsq2 : |v| ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hav 2
    have hprod : |u| * |v| ≤ R ^ 2 := by nlinarith [abs_nonneg u, abs_nonneg v]
    dsimp only [Ln]; linarith
  have hbound : |(1 / 1 : ℝ)| * M * Ln ≤ q := by simp [q]
  have huPrev_norm : supVecNorm uPrev ≤ R := by
    rw [supVecNorm_le_iff]
    intro j
    dsimp only [uPrev]
    rw [abs_of_pos (by positivity)]
    have hden : 1 ≤ 2 * (1 + M) := by linarith
    exact div_le_self hR_pos.le hden
  have hstep0 : supVecNorm
      (predictorCorrectorNodalStep (-1) 1 1 0 1 1 1 0 0 (fun u ↦ -u ^ 3) x uPrev 0) ≤
      (1 - q) * R := by
    let s0 := predictorCorrectorSolvedVec (-1) 1 1 0 1 1 1 0 0 (fun u ↦ -u ^ 3) x uPrev 0
    have hnodal :
        supVecNorm
            (predictorCorrectorNodalStep (-1) 1 1 0 1 1 1 0 0 (fun u ↦ -u ^ 3) x uPrev 0) ≤
          supVecNorm s0 := by
      rw [predictorCorrectorNodalStep_def]
      exact supVecNorm_assembleNodal_zero_zero s0
    have hs0_eq : s0 = (A⁻¹ * K).mulVec (fun j ↦ -uPrev j) := by
      dsimp only [s0, predictorCorrectorSolvedVec, A, K]
      have hfn0 : (fun j : Fin 3 ↦ -((0 : Fin 3 → ℝ) j) ^ 3) = 0 := by ext; simp
      have huB0 : assembleNodal (0 : ℝ) 0 (0 : Fin 1 → ℝ) = 0 := assembleNodal_zero_zero
      have hrhs :
          predictorCorrectorConstRHS (-1) 1 1 0 1 1 1 0 0 x uPrev -
              (1 / 1 : ℝ) • K.mulVec (fun j : Fin 3 ↦ -((0 : Fin 3 → ℝ) j) ^ 3) =
            K.mulVec (fun j ↦ -uPrev j) := by
        rw [predictorCorrectorConstRHS_def]
        dsimp only
        simp only [huB0, hfn0, Matrix.mulVec_zero, smul_zero, sub_zero]
        have hbp0 : boundaryPair (0 : ℝ) 0 = 0 := by ext k; fin_cases k <;> simp
        have hwn0 : weightedNodalVec (-1) 1 x (0 : Fin 3 → ℝ) = 0 := by
          ext j; simp [weightedNodalVec_apply]
        rw [hbp0, Matrix.mulVec_zero, hwn0, sub_zero, zero_add]
        congr 1; ext j; simp
      rw [hrhs, Matrix.mulVec_mulVec]
    have hs0_le : supVecNorm s0 ≤ R / 2 := by
      rw [hs0_eq]
      have hneg : supVecNorm (fun j ↦ -uPrev j) = R / (2 * (1 + M)) := by
        refine le_antisymm ?_ ?_
        · rw [supVecNorm_le_iff]; intro j
          dsimp only [uPrev]; rw [abs_neg, abs_of_pos (by positivity)]
        · have h0 := abs_le_supVecNorm (fun j ↦ -uPrev j) 0
          dsimp only [uPrev] at h0
          rwa [abs_neg, abs_of_pos (by positivity)] at h0
      calc
        supVecNorm ((A⁻¹ * K).mulVec (fun j ↦ -uPrev j))
            ≤ M * supVecNorm (fun j ↦ -uPrev j) := supVecNorm_mulVec_le _ _
        _ = M * (R / (2 * (1 + M))) := by rw [hneg]
        _ ≤ (1 + M) * (R / (2 * (1 + M))) := by
            gcongr; linarith
        _ = R / 2 := by field_simp [h1M.ne']
    have hhalf_le : R / 2 ≤ (1 - q) * R := by nlinarith
    exact hnodal.trans (hs0_le.trans hhalf_le)
  obtain ⟨uStar, huStar_ball, _, _, hsol, _, _, _, hstop⟩ :=
    exists_isDRBEMTimeStepSolution_on_ball_of_localLipschitz (Fl := fun u ↦ u) (cFl := 1)
      one_ne_zero one_ne_zero hA (fun u ↦ (one_mul u).symm) hR_pos.le hLn hlip hq0 hq1 hbound
      hstep0 huPrev_norm
  exact ⟨uStar, huStar_ball, hsol, hstop⟩

end Papers.arxiv_2305_12210
