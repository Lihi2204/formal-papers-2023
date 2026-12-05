module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Vladimir Dvorkin, Audun Botterud,
"Differentially Private Algorithms for Synthetic Power System Datasets",
arXiv:2303.11079 (v1), https://arxiv.org/abs/2303.11079.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2303_11079.Preliminaries
public import PaperLib.Statistics.RidgeRegression.Basic
public import PaperLib.Analysis.Matrix.OperatorNormSchur
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Ridge Regression Operators, Erratum Analysis, and Lemma 1 Sensitivity Bounds

This module formalizes the downstream ridge regression model and sensitivity analysis in Section III
(`\label{sec:wpo}`, Equation (2) and Lemma 1 `\label{lm:reg_sens}`) and Appendix A
(`\label{app:lemma1}`, Equations (6a)–(6d) and (7a)–(7e)) of Dvorkin and Botterud
(`arXiv:2303.11079v1`), built directly on the canonical Tikhonov–ridge estimator in
`PaperLib.Statistics.RidgeRegression.Basic` (`ProbabilityTheory.ridgeMatrix`,
`ProbabilityTheory.ridgeObjective`, `ProbabilityTheory.ridgeEstimate`,
`ProbabilityTheory.ridgeResidual`) and the induced $\ell_1$ matrix operator norm
`Matrix.maxColL1Norm` in `PaperLib.Analysis.Matrix.OperatorNormSchur`:

1. **Ridge linear operator and residual loss**: the ridge operator
   $(X^\top X + \lambda I_p)^{-1} X^\top$ (`ridgeOperator`), its identity
   `ridgeOperator X lam *ᵥ y = ridgeEstimate X y lam`, the residual matrix
   $X (X^\top X + \lambda I_p)^{-1} X^\top - I_m$ (`ridgeResidualMatrix`), the Euclidean residual
   loss $\ell(y) = \|X \beta(y) - y\|_2$ (`ridgeLoss`), and continuity of `ridgeEstimate` and
   `ridgeLoss`.
2. **Unsquared vs. squared ridge objective (Erratum #1)**: the literal unsquared objective
   $\|X \beta - y\|_2 + \lambda \|\beta\|_2$ (`unsquaredRidgeObj`), a concrete $1 \times 1$
   counterexample (`not_isMinOn_unsquaredRidgeObj_ridgeEstimate`) showing that
   `ProbabilityTheory.ridgeEstimate` does not minimize `unsquaredRidgeObj`, and the repaired
   global optimality characterization (`isMinOn_ridgeObjective_iff`) delegating directly to
   `ProbabilityTheory.isMinOn_ridgeObjective_iff_eq_ridgeEstimate`.
3. **Lemma 1 regression sensitivity bounds**:
   - Weight $\ell_1$-sensitivity bound $\delta_\beta \le \|(X^\top X + \lambda I_p)^{-1} X^\top\|_1
     \alpha$ (`ridgeWeightSensitivityBound`, `sum_abs_ridgeEstimate_sub_le`,
     `hasAlphaL1Sensitivity_ridgeEstimate`), positivity for $X \ne 0$, $\lambda > 0$, $\alpha > 0$
     (`ridgeWeightSensitivityBound_pos`), and tightness attainment
     (`exists_alphaAdjacent_sum_abs_ridgeEstimate_sub_eq`).
   - Residual loss scalar sensitivity bound
     $\delta_\ell \le \max_{i=1,\dots,m} \|(X (X^\top X + \lambda I_p)^{-1} X^\top - I_m)
     (e_i \alpha)\|_2$ (`ridgeLossSensitivityBound`, `abs_ridgeLoss_sub_le`,
     `hasAlphaScalarSensitivity_ridgeLoss`), unconditional positivity for $m \ge 1$, $\lambda > 0$,
     $\alpha > 0$ (`ridgeLossSensitivityBound_pos`), and tightness attainment
     (`exists_alphaAdjacent_abs_ridgeLoss_sub_eq`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

From `main.tex`:

- Downstream ridge regression problem (Section III, Equation (2)) and closed
  form (Equations (4a)–(4b), (6b), (7b)):
  `ridgeOperator`, `ridgeOperator_mulVec_eq_ridgeEstimate`, `ridgeResidualMatrix`, `ridgeLoss`,
  `unsquaredRidgeObj`, `not_isMinOn_unsquaredRidgeObj_ridgeEstimate`, `isMinOn_ridgeObjective_iff`.
- Lemma 1 (`\label{lm:reg_sens}`, Appendix A `\label{app:lemma1}`, Equations (6a)–(6d), (7a)–(7e)):
  `ridgeWeightSensitivityBound`, `sum_abs_ridgeEstimate_sub_le`,
  `hasAlphaL1Sensitivity_ridgeEstimate`, `ridgeWeightSensitivityBound_pos`,
  `exists_alphaAdjacent_sum_abs_ridgeEstimate_sub_eq`, `ridgeLossSensitivityBound`,
  `abs_ridgeLoss_sub_le`, `hasAlphaScalarSensitivity_ridgeLoss`, `ridgeLossSensitivityBound_pos`,
  `exists_alphaAdjacent_abs_ridgeLoss_sub_eq`.
-/

public section

namespace Papers.arxiv_2303_11079

open InformationTheory MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators ENNReal Matrix

/-! ### Ridge linear operator, residual loss, and Erratum #1 -/

section RidgeOperators

variable {m p : ℕ}

/-- The ridge regression linear operator
$(X^\top X + \lambda I_p)^{-1} X^\top \in \mathbb{R}^{p \times m}$ mapping measurement vectors
$y \in \mathbb{R}^m$ to the closed-form Tikhonov–ridge weights `ridgeEstimate X y lam`. -/
noncomputable def ridgeOperator (X : Matrix (Fin m) (Fin p) ℝ) (lam : ℝ) :
    Matrix (Fin p) (Fin m) ℝ :=
  (ridgeMatrix X lam)⁻¹ * Xᵀ

/-- Unfolding formula for `ridgeOperator`. -/
lemma ridgeOperator_def (X : Matrix (Fin m) (Fin p) ℝ) (lam : ℝ) :
    ridgeOperator X lam = (ridgeMatrix X lam)⁻¹ * Xᵀ := by rfl

/-- Applying `ridgeOperator X lam` to a response vector `y` produces the canonical ridge estimator
`ProbabilityTheory.ridgeEstimate X y lam`. -/
@[simp, grind =]
lemma ridgeOperator_mulVec_eq_ridgeEstimate (X : Matrix (Fin m) (Fin p) ℝ) (lam : ℝ)
    (y : Fin m → ℝ) :
    ridgeOperator X lam *ᵥ y = ridgeEstimate X y lam := by
  rw [ridgeOperator_def, ridgeEstimate_def, Matrix.mulVec_mulVec]

/-- For $\lambda > 0$, $(X^\top X + \lambda I_p)\, \mathrm{ridgeOperator}(X, \lambda) = X^\top$. -/
lemma ridgeMatrix_mul_ridgeOperator (X : Matrix (Fin m) (Fin p) ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ridgeMatrix X lam * ridgeOperator X lam = Xᵀ := by
  rw [ridgeOperator_def, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv (ridgeMatrix X lam) (isUnit_det_ridgeMatrix X hlam), Matrix.one_mul]

/-- For $\lambda > 0$ and a nonzero design matrix $X \ne 0$, the ridge operator
$(X^\top X + \lambda I_p)^{-1} X^\top$ is nonzero. -/
lemma ridgeOperator_ne_zero_of_ne_zero {X : Matrix (Fin m) (Fin p) ℝ} {lam : ℝ}
    (hX : X ≠ 0) (hlam : 0 < lam) :
    ridgeOperator X lam ≠ 0 := by
  intro hZero
  have hMul := ridgeMatrix_mul_ridgeOperator X hlam
  rw [hZero, Matrix.mul_zero] at hMul
  exact hX (Matrix.transpose_eq_zero.mp hMul.symm)

/-- Linearity of `ProbabilityTheory.ridgeEstimate` on differences:
$\beta(y) - \beta(y') = (X^\top X + \lambda I_p)^{-1} X^\top (y - y')$. -/
lemma ridgeEstimate_sub (X : Matrix (Fin m) (Fin p) ℝ) (lam : ℝ) (y y' : Fin m → ℝ) :
    ridgeEstimate X y lam - ridgeEstimate X y' lam = ridgeOperator X lam *ᵥ (y - y') := by
  rw [← ridgeOperator_mulVec_eq_ridgeEstimate, ← ridgeOperator_mulVec_eq_ridgeEstimate,
    Matrix.mulVec_sub]

/-- Squared Euclidean norm on `WithLp 2 (Fin n → ℝ)` as the sum of squared coordinates. -/
lemma euclideanNorm_sq_eq_sum {n : ℕ} (u : Fin n → ℝ) :
    ‖WithLp.toLp 2 u‖ ^ 2 = ∑ i : Fin n, u i ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp

/-- Euclidean norm on `WithLp 2 (Fin n → ℝ)` as the square root of the sum of squared
coordinates. -/
lemma euclideanNorm_eq_sqrt_sum {n : ℕ} (u : Fin n → ℝ) :
    ‖WithLp.toLp 2 u‖ = Real.sqrt (∑ i : Fin n, u i ^ 2) := by
  rw [PiLp.norm_eq_of_L2]
  simp

/-- The ridge residual matrix $X (X^\top X + \lambda I_p)^{-1} X^\top - I_m \in
\mathbb{R}^{m \times m}$ mapping $y \in \mathbb{R}^m$ to the residual vector
$X \beta(y) - y$. -/
noncomputable def ridgeResidualMatrix (X : Matrix (Fin m) (Fin p) ℝ) (lam : ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  X * ridgeOperator X lam - 1

/-- Unfolding formula for `ridgeResidualMatrix`. -/
lemma ridgeResidualMatrix_def (X : Matrix (Fin m) (Fin p) ℝ) (lam : ℝ) :
    ridgeResidualMatrix X lam = X * ridgeOperator X lam - 1 := by rfl

/-- The residual vector $X \beta(y) - y$ equals `ridgeResidualMatrix X lam *ᵥ y`. -/
lemma mulVec_ridgeEstimate_sub_eq (X : Matrix (Fin m) (Fin p) ℝ) (lam : ℝ) (y : Fin m → ℝ) :
    X *ᵥ ridgeEstimate X y lam - y = ridgeResidualMatrix X lam *ᵥ y := by
  rw [← ridgeOperator_mulVec_eq_ridgeEstimate, ridgeResidualMatrix_def, Matrix.sub_mulVec,
    Matrix.mulVec_mulVec, Matrix.one_mulVec]

/-- Relation to the canonical residual vector `ProbabilityTheory.ridgeResidual`:
`ridgeResidualMatrix X lam *ᵥ y = -ridgeResidual X y lam`. -/
lemma ridgeResidualMatrix_mulVec_eq_neg_ridgeResidual (X : Matrix (Fin m) (Fin p) ℝ) (lam : ℝ)
    (y : Fin m → ℝ) :
    ridgeResidualMatrix X lam *ᵥ y = -ridgeResidual X y lam := by
  rw [← mulVec_ridgeEstimate_sub_eq]
  ext i
  simp [ridgeResidual_apply]

/-- Ridge regression residual loss $\ell(y) = \|X \beta(y) - y\|_2$ evaluated at the closed-form
Tikhonov–ridge estimator $\beta(y) = \mathrm{ridgeEstimate}\,X\,y\,\lambda$. -/
noncomputable def ridgeLoss (X : Matrix (Fin m) (Fin p) ℝ) (lam : ℝ) (y : Fin m → ℝ) : ℝ :=
  ‖WithLp.toLp 2 (X *ᵥ ridgeEstimate X y lam - y)‖

/-- Unfolding formula for `ridgeLoss`. -/
lemma ridgeLoss_def (X : Matrix (Fin m) (Fin p) ℝ) (lam : ℝ) (y : Fin m → ℝ) :
    ridgeLoss X lam y = ‖WithLp.toLp 2 (X *ᵥ ridgeEstimate X y lam - y)‖ := by rfl

/-- Square-root coordinate sum representation of `ridgeLoss`. -/
lemma ridgeLoss_eq_sqrt_sum (X : Matrix (Fin m) (Fin p) ℝ) (lam : ℝ) (y : Fin m → ℝ) :
    ridgeLoss X lam y = Real.sqrt (∑ i : Fin m, ((X *ᵥ ridgeEstimate X y lam) i - y i) ^ 2) := by
  rw [ridgeLoss_def, euclideanNorm_eq_sqrt_sum]
  rfl

/-- Representation of `ridgeLoss` in terms of `ProbabilityTheory.ridgeResidual`. -/
lemma ridgeLoss_eq_sqrt_sum_ridgeResidual (X : Matrix (Fin m) (Fin p) ℝ) (lam : ℝ)
    (y : Fin m → ℝ) :
    ridgeLoss X lam y = Real.sqrt (∑ i : Fin m, ridgeResidual X y lam i ^ 2) := by
  rw [ridgeLoss_eq_sqrt_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ridgeResidual_apply]
  ring

/-- Residual-operator formula for `ridgeLoss`:
$\ell(y) = \|(X (X^\top X + \lambda I_p)^{-1} X^\top - I_m) y\|_2$. -/
@[grind =]
lemma ridgeLoss_eq_norm_ridgeResidualMatrix_mulVec (X : Matrix (Fin m) (Fin p) ℝ) (lam : ℝ)
    (y : Fin m → ℝ) :
    ridgeLoss X lam y = ‖WithLp.toLp 2 (ridgeResidualMatrix X lam *ᵥ y)‖ := by
  rw [ridgeLoss_def, mulVec_ridgeEstimate_sub_eq]

/-- Nonnegativity of `ridgeLoss`: $\ell(y) \ge 0$. -/
lemma ridgeLoss_nonneg (X : Matrix (Fin m) (Fin p) ℝ) (lam : ℝ) (y : Fin m → ℝ) :
    0 ≤ ridgeLoss X lam y :=
  norm_nonneg _

/-- At $y = 0$, the ridge regression loss vanishes: $\ell(0) = 0$. -/
@[simp]
lemma ridgeLoss_zero (X : Matrix (Fin m) (Fin p) ℝ) (lam : ℝ) :
    ridgeLoss X lam 0 = 0 := by
  simp [ridgeLoss_eq_norm_ridgeResidualMatrix_mulVec]

/-- Reverse triangle inequality bound for `ridgeLoss`:
$|\ell(y) - \ell(y')| \le \|(X (X^\top X + \lambda I_p)^{-1} X^\top - I_m) (y - y')\|_2$. -/
lemma abs_ridgeLoss_sub_le_norm_residual (X : Matrix (Fin m) (Fin p) ℝ) (lam : ℝ)
    (y y' : Fin m → ℝ) :
    |ridgeLoss X lam y - ridgeLoss X lam y'| ≤
      ‖WithLp.toLp 2 (ridgeResidualMatrix X lam *ᵥ (y - y'))‖ := by
  rw [ridgeLoss_eq_norm_ridgeResidualMatrix_mulVec, ridgeLoss_eq_norm_ridgeResidualMatrix_mulVec]
  calc
    |‖WithLp.toLp 2 (ridgeResidualMatrix X lam *ᵥ y)‖ -
        ‖WithLp.toLp 2 (ridgeResidualMatrix X lam *ᵥ y')‖|
      ≤ ‖WithLp.toLp 2 (ridgeResidualMatrix X lam *ᵥ y) -
          WithLp.toLp 2 (ridgeResidualMatrix X lam *ᵥ y')‖ :=
        abs_norm_sub_norm_le _ _
    _ = ‖WithLp.toLp 2 (ridgeResidualMatrix X lam *ᵥ (y - y'))‖ := by
        rw [← WithLp.toLp_sub, ← Matrix.mulVec_sub]

/-- Continuity of matrix-vector multiplication $v \mapsto A v$ for any finite real matrix. -/
lemma continuous_mulVec {κ ι : Type*} [Fintype ι] (A : Matrix κ ι ℝ) :
    Continuous (fun v : ι → ℝ ↦ A *ᵥ v) := by
  rw [continuous_pi_iff]
  intro k
  simp only [Matrix.mulVec, dotProduct]
  fun_prop

/-- Continuity of the Euclidean norm map $u \mapsto \|u\|_2$ on $\mathrm{Fin}\,n \to \mathbb{R}$. -/
lemma continuous_euclideanNorm {n : ℕ} :
    Continuous (fun u : Fin n → ℝ ↦ ‖WithLp.toLp 2 u‖) := by
  have hEq : (fun u : Fin n → ℝ ↦ ‖WithLp.toLp 2 u‖) =
      fun u : Fin n → ℝ ↦ Real.sqrt (∑ i : Fin n, u i ^ 2) :=
    funext euclideanNorm_eq_sqrt_sum
  rw [hEq]
  fun_prop

/-- Continuity of the closed-form ridge regression estimator $y \mapsto \beta(y)$. -/
theorem continuous_ridgeEstimate (X : Matrix (Fin m) (Fin p) ℝ) (lam : ℝ) :
    Continuous (fun y : Fin m → ℝ ↦ ridgeEstimate X y lam) := by
  have hEq : (fun y : Fin m → ℝ ↦ ridgeEstimate X y lam) =
      fun y ↦ ridgeOperator X lam *ᵥ y :=
    funext fun y ↦ (ridgeOperator_mulVec_eq_ridgeEstimate X lam y).symm
  rw [hEq]
  exact continuous_mulVec (ridgeOperator X lam)

/-- Continuity of the ridge regression residual loss map $y \mapsto \ell(y)$. -/
theorem continuous_ridgeLoss (X : Matrix (Fin m) (Fin p) ℝ) (lam : ℝ) :
    Continuous (ridgeLoss X lam) := by
  have hEq : ridgeLoss X lam =
      (fun u : Fin m → ℝ ↦ ‖WithLp.toLp 2 u‖) ∘ (fun y ↦ ridgeResidualMatrix X lam *ᵥ y) :=
    funext (ridgeLoss_eq_norm_ridgeResidualMatrix_mulVec X lam)
  rw [hEq]
  exact continuous_euclideanNorm.comp (continuous_mulVec (ridgeResidualMatrix X lam))

/-- Norm-squared representation of the canonical Tikhonov–ridge objective
`ProbabilityTheory.ridgeObjective`:
$\mathcal{L}_\lambda(X, y; \beta) = \|X \beta - y\|_2^2 + \lambda \|\beta\|_2^2$. -/
lemma ridgeObjective_eq_norm_sq (X : Matrix (Fin m) (Fin p) ℝ) (y : Fin m → ℝ) (lam : ℝ)
    (β : Fin p → ℝ) :
    ridgeObjective X y lam β =
      ‖WithLp.toLp 2 (X *ᵥ β - y)‖ ^ 2 + lam * ‖WithLp.toLp 2 β‖ ^ 2 := by
  rw [ridgeObjective_apply, euclideanNorm_sq_eq_sum, euclideanNorm_sq_eq_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.sub_apply]
  ring

/-- Repaired global optimality characterization for the squared-$\ell_2$ ridge regression
objective: for $\lambda > 0$, $\beta$ uniquely minimizes `ProbabilityTheory.ridgeObjective` on
$\mathbb{R}^p$ if and only if $\beta = \mathrm{ridgeEstimate}\,X\,y\,\lambda$. -/
theorem isMinOn_ridgeObjective_iff (X : Matrix (Fin m) (Fin p) ℝ) (y : Fin m → ℝ) {lam : ℝ}
    (hlam : 0 < lam) (β : Fin p → ℝ) :
    IsMinOn (ridgeObjective X y lam) Set.univ β ↔ β = ridgeEstimate X y lam :=
  isMinOn_ridgeObjective_iff_eq_ridgeEstimate X y hlam β

/-- Literal unsquared-norm regression objective $\|X\beta - y\|_2 + \lambda \|\beta\|_2$ as printed
in the downstream regression problem statement. -/
noncomputable def unsquaredRidgeObj (X : Matrix (Fin m) (Fin p) ℝ) (lam : ℝ) (y : Fin m → ℝ)
    (β : Fin p → ℝ) : ℝ :=
  ‖WithLp.toLp 2 (X *ᵥ β - y)‖ + lam * ‖WithLp.toLp 2 β‖

/-- Unfolding formula for `unsquaredRidgeObj`. -/
lemma unsquaredRidgeObj_def (X : Matrix (Fin m) (Fin p) ℝ) (lam : ℝ) (y : Fin m → ℝ)
    (β : Fin p → ℝ) :
    unsquaredRidgeObj X lam y β = ‖WithLp.toLp 2 (X *ᵥ β - y)‖ + lam * ‖WithLp.toLp 2 β‖ := by
  rfl

/-- Coordinate-sum representation of `unsquaredRidgeObj`. -/
lemma unsquaredRidgeObj_eq_sqrt_sum (X : Matrix (Fin m) (Fin p) ℝ) (lam : ℝ) (y : Fin m → ℝ)
    (β : Fin p → ℝ) :
    unsquaredRidgeObj X lam y β =
      Real.sqrt (∑ i : Fin m, ((X *ᵥ β) i - y i) ^ 2) +
        lam * Real.sqrt (∑ j : Fin p, β j ^ 2) := by
  rw [unsquaredRidgeObj_def, euclideanNorm_eq_sqrt_sum, euclideanNorm_eq_sqrt_sum]
  rfl

/-- Erratum counterexample: on $m = 1$, $p = 1$ with design matrix $X = [1]$, normalized measurement
$y = [1/2] \in [0, 1]^1$, and regularization parameter $\lambda = 1/1000 > 0$, the closed-form
ridge estimate $\beta(y) = [500/1001]$ does not minimize the literal unsquared objective
$\|X \beta - y\|_2 + \lambda \|\beta\|_2$, which evaluates to $1/1001$ at $\beta(y)$ versus
$1/2000$ at $\beta = [1/2]$. -/
theorem not_isMinOn_unsquaredRidgeObj_ridgeEstimate :
    ¬ IsMinOn (unsquaredRidgeObj (Matrix.of ![![(1 : ℝ)]]) (1 / 1000) ![(1 / 2 : ℝ)]) Set.univ
        (ridgeEstimate (Matrix.of ![![(1 : ℝ)]]) ![(1 / 2 : ℝ)] (1 / 1000)) := by
  intro hMin
  let X : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)]]
  let y : Fin 1 → ℝ := ![(1 / 2 : ℝ)]
  have hle :
      unsquaredRidgeObj X (1 / 1000) y (ridgeEstimate X y (1 / 1000)) ≤
        unsquaredRidgeObj X (1 / 1000) y y :=
    hMin (Set.mem_univ y)
  have hNormEq :=
    congr_fun (ridgeMatrix_mulVec_ridgeEstimate X y (by norm_num : (0 : ℝ) < 1 / 1000)) 0
  have hW : ridgeEstimate X y (1 / 1000) 0 = 500 / 1001 := by
    simp only [X, y, Matrix.mulVec, dotProduct, Fin.sum_univ_one, ridgeMatrix_apply,
      Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero, ↓reduceIte] at hNormEq
    linarith
  have hNorm1 : ∀ u : Fin 1 → ℝ, ‖WithLp.toLp 2 u‖ = |u 0| := by
    intro u
    rw [euclideanNorm_eq_sqrt_sum, Fin.sum_univ_one, Real.sqrt_sq_eq_abs]
  have hValY : unsquaredRidgeObj X (1 / 1000) y y = 1 / 2000 := by
    rw [unsquaredRidgeObj_def, hNorm1, hNorm1]
    norm_num [X, y, Matrix.mulVec, dotProduct]
  have hValW : unsquaredRidgeObj X (1 / 1000) y (ridgeEstimate X y (1 / 1000)) = 1 / 1001 := by
    rw [unsquaredRidgeObj_def, hNorm1, hNorm1]
    have hXw : (X *ᵥ ridgeEstimate X y (1 / 1000) - y) 0 = -1 / 2002 := by
      simp only [X, y, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
        Matrix.cons_val_zero, Pi.sub_apply, hW]
      ring
    rw [hXw, hW]
    norm_num
  linarith

end RidgeOperators

/-! ### Lemma 1: Regression sensitivity bounds under $\alpha$-adjacency -/

section RegressionSensitivity

variable {m p : ℕ}

private lemma maxColL1Norm_pos_of_ne_zero {κ ι : Type*} [Fintype κ] [Fintype ι]
    {A : Matrix κ ι ℝ} (hA : A ≠ 0) :
    0 < maxColL1Norm A := by
  have hEntry : ∃ k : κ, ∃ i : ι, A k i ≠ 0 := by
    by_contra! hZero
    apply hA
    ext k i
    exact hZero k i
  rcases hEntry with ⟨k, i, hki⟩
  have hColPos : 0 < colL1Norm A i := by
    rw [colL1Norm_def]
    exact Finset.sum_pos' (fun k' _ ↦ norm_nonneg (A k' i))
      ⟨k, Finset.mem_univ k, norm_pos_iff.mpr hki⟩
  exact hColPos.trans_le (colL1Norm_le_maxColL1Norm A i)

private lemma exists_colL1Norm_eq_maxColL1Norm {κ ι : Type*} [Fintype κ] [Fintype ι] [Nonempty ι]
    (A : Matrix κ ι ℝ) :
    ∃ i : ι, colL1Norm A i = maxColL1Norm A := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image (Finset.univ : Finset ι) (colL1Norm A)
    Finset.univ_nonempty
  refine ⟨i, le_antisymm (colL1Norm_le_maxColL1Norm A i) ?_⟩
  exact (maxColL1Norm_le_iff A).mpr ⟨colL1Norm_nonneg A i, fun j ↦ hi j (Finset.mem_univ j)⟩

/-- Upper bound $\delta_\beta^{\mathrm{bound}} = \|(X^\top X + \lambda I_p)^{-1} X^\top\|_1 \alpha$
on the $\ell_1$-sensitivity of the ridge regression weights $\beta(y)$ under $\alpha$-adjacency,
expressed using `Matrix.maxColL1Norm`. -/
noncomputable def ridgeWeightSensitivityBound (X : Matrix (Fin m) (Fin p) ℝ) (lam α : ℝ) : ℝ :=
  maxColL1Norm (ridgeOperator X lam) * α

/-- Unfolding formula for `ridgeWeightSensitivityBound`. -/
lemma ridgeWeightSensitivityBound_def (X : Matrix (Fin m) (Fin p) ℝ) (lam α : ℝ) :
    ridgeWeightSensitivityBound X lam α = maxColL1Norm (ridgeOperator X lam) * α := by rfl

/-- Nonnegativity of `ridgeWeightSensitivityBound` when $\alpha \ge 0$. -/
lemma ridgeWeightSensitivityBound_nonneg (X : Matrix (Fin m) (Fin p) ℝ) (lam : ℝ) {α : ℝ}
    (hα : 0 ≤ α) :
    0 ≤ ridgeWeightSensitivityBound X lam α :=
  mul_nonneg (maxColL1Norm_nonneg _) hα

/-- Strict positivity of `ridgeWeightSensitivityBound` when $X \ne 0$, $\lambda > 0$, and
$\alpha > 0$. -/
theorem ridgeWeightSensitivityBound_pos {X : Matrix (Fin m) (Fin p) ℝ} {lam α : ℝ}
    (hX : X ≠ 0) (hlam : 0 < lam) (hα : 0 < α) :
    0 < ridgeWeightSensitivityBound X lam α :=
  mul_pos (maxColL1Norm_pos_of_ne_zero (ridgeOperator_ne_zero_of_ne_zero hX hlam)) hα

/-- Lemma 1, first bound: for any two $\alpha$-adjacent measurement vectors $y \sim_\alpha y'$,
$\|\beta(y) - \beta(y')\|_1 \le \|(X^\top X + \lambda I_p)^{-1} X^\top\|_1 \alpha$. -/
theorem sum_abs_ridgeEstimate_sub_le (X : Matrix (Fin m) (Fin p) ℝ) (lam : ℝ) {α : ℝ}
    {y y' : Fin m → ℝ} (hAdj : AlphaAdjacent α y y') :
    (∑ j : Fin p, |ridgeEstimate X y lam j - ridgeEstimate X y' lam j|) ≤
      ridgeWeightSensitivityBound X lam α := by
  calc
    (∑ j : Fin p, |ridgeEstimate X y lam j - ridgeEstimate X y' lam j|)
        = ∑ j : Fin p, ‖(ridgeOperator X lam *ᵥ (y - y')) j‖ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Pi.sub_apply, ridgeEstimate_sub, Real.norm_eq_abs]
    _ ≤ maxColL1Norm (ridgeOperator X lam) * ∑ i : Fin m, ‖(y - y') i‖ :=
          sum_norm_mulVec_le_maxColL1Norm_mul (ridgeOperator X lam) (y - y')
    _ = maxColL1Norm (ridgeOperator X lam) * ∑ i : Fin m, |y i - y' i| := by
          simp [Real.norm_eq_abs]
    _ ≤ maxColL1Norm (ridgeOperator X lam) * α :=
          mul_le_mul_of_nonneg_left hAdj.sum_abs_sub_le (maxColL1Norm_nonneg _)
    _ = ridgeWeightSensitivityBound X lam α := rfl

/-- The ridge regression estimator $y \mapsto \beta(y)$ has $\ell_1$-sensitivity
`ridgeWeightSensitivityBound X lam α` under $\alpha$-adjacency (Lemma 1). -/
theorem hasAlphaL1Sensitivity_ridgeEstimate (X : Matrix (Fin m) (Fin p) ℝ) (lam α : ℝ) :
    HasAlphaL1Sensitivity α (fun y ↦ ridgeEstimate X y lam)
      (ridgeWeightSensitivityBound X lam α) :=
  hasAlphaL1Sensitivity_iff.mpr fun _ _ hAdj ↦ sum_abs_ridgeEstimate_sub_le X lam hAdj

/-- Tightness of the Lemma 1 weight sensitivity bound: when $m \ge 1$ and $\alpha > 0$, there exist
$\alpha$-adjacent datasets $y, y' \in \mathbb{R}^m$ achieving equality
$\|\beta(y) - \beta(y')\|_1 = \|(X^\top X + \lambda I_p)^{-1} X^\top\|_1 \alpha$. -/
theorem exists_alphaAdjacent_sum_abs_ridgeEstimate_sub_eq [NeZero m]
    (X : Matrix (Fin m) (Fin p) ℝ) (lam : ℝ) {α : ℝ} (hα : 0 < α) :
    ∃ y y' : Fin m → ℝ, AlphaAdjacent α y y' ∧
      (∑ j : Fin p, |ridgeEstimate X y lam j - ridgeEstimate X y' lam j|) =
        ridgeWeightSensitivityBound X lam α := by
  obtain ⟨i, hi⟩ := exists_colL1Norm_eq_maxColL1Norm (ridgeOperator X lam)
  let y : Fin m → ℝ := Pi.single i α
  let y' : Fin m → ℝ := 0
  have hAdj : AlphaAdjacent α y y' := by
    have h := alphaAdjacent_add_single hα (0 : Fin m → ℝ) i (δ := α) (by rw [abs_of_pos hα])
    rw [zero_add] at h
    exact h.symm
  refine ⟨y, y', hAdj, ?_⟩
  have hMulSingle :
      ∀ j : Fin p, (ridgeOperator X lam *ᵥ Pi.single i α) j = ridgeOperator X lam j i * α := by
    intro j
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  calc
    (∑ j : Fin p, |ridgeEstimate X y lam j - ridgeEstimate X y' lam j|)
        = ∑ j : Fin p, |(ridgeOperator X lam *ᵥ Pi.single i α) j| := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Pi.sub_apply, ridgeEstimate_sub]
          simp [y, y']
    _ = ∑ j : Fin p, |ridgeOperator X lam j i| * α := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hMulSingle j, abs_mul, abs_of_pos hα]
    _ = (∑ j : Fin p, |ridgeOperator X lam j i|) * α := by
          rw [← Finset.sum_mul]
    _ = colL1Norm (ridgeOperator X lam) i * α := by
          rw [colL1Norm_def]
          simp [Real.norm_eq_abs]
    _ = ridgeWeightSensitivityBound X lam α := by
          rw [hi, ridgeWeightSensitivityBound_def]

/-- Exact worst-case sensitivity bound
$\delta_\ell^{\mathrm{bound}} = \max_{i=1,\dots,m}
\|(X (X^\top X + \lambda I_p)^{-1} X^\top - I_m)(e_i \alpha)\|_2$
for the ridge regression residual loss $\ell(y)$ under $\alpha$-adjacency (Lemma 1). -/
noncomputable def ridgeLossSensitivityBound (X : Matrix (Fin m) (Fin p) ℝ) (lam α : ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin m)).Nonempty then
    Finset.univ.sup' h
      (fun i : Fin m ↦ ‖WithLp.toLp 2 (ridgeResidualMatrix X lam *ᵥ Pi.single i α)‖)
  else 0

/-- Unfolding formula for `ridgeLossSensitivityBound`. -/
lemma ridgeLossSensitivityBound_def (X : Matrix (Fin m) (Fin p) ℝ) (lam α : ℝ) :
    ridgeLossSensitivityBound X lam α =
      if h : (Finset.univ : Finset (Fin m)).Nonempty then
        Finset.univ.sup' h
          (fun i : Fin m ↦ ‖WithLp.toLp 2 (ridgeResidualMatrix X lam *ᵥ Pi.single i α)‖)
      else 0 := by rfl

/-- Each basis residual norm $\|(X(X^\top X + \lambda I_p)^{-1} X^\top - I_m)(e_i \alpha)\|_2$ is
bounded above by `ridgeLossSensitivityBound X lam α`. -/
lemma norm_ridgeResidualMatrix_mulVec_single_le (X : Matrix (Fin m) (Fin p) ℝ) (lam α : ℝ)
    (i : Fin m) :
    ‖WithLp.toLp 2 (ridgeResidualMatrix X lam *ᵥ Pi.single i α)‖ ≤
      ridgeLossSensitivityBound X lam α := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨i, Finset.mem_univ i⟩
  simp only [ridgeLossSensitivityBound_def, hne, ↓reduceDIte]
  exact Finset.le_sup'
    (fun j : Fin m ↦ ‖WithLp.toLp 2 (ridgeResidualMatrix X lam *ᵥ Pi.single j α)‖)
    (Finset.mem_univ i)

/-- Nonnegativity of `ridgeLossSensitivityBound`. -/
lemma ridgeLossSensitivityBound_nonneg (X : Matrix (Fin m) (Fin p) ℝ) (lam α : ℝ) :
    0 ≤ ridgeLossSensitivityBound X lam α := by
  by_cases h : (Finset.univ : Finset (Fin m)).Nonempty
  · obtain ⟨i, _⟩ := h
    exact (norm_nonneg _).trans (norm_ridgeResidualMatrix_mulVec_single_le X lam α i)
  · simp [ridgeLossSensitivityBound_def, h]

/-- Lemma 1, second bound: for any two $\alpha$-adjacent measurement vectors $y \sim_\alpha y'$,
$|\ell(y) - \ell(y')| \le
\max_{i=1,\dots,m} \|(X(X^\top X + \lambda I_p)^{-1} X^\top - I_m)(e_i \alpha)\|_2$. -/
theorem abs_ridgeLoss_sub_le (X : Matrix (Fin m) (Fin p) ℝ) (lam : ℝ) {α : ℝ}
    {y y' : Fin m → ℝ} (hAdj : AlphaAdjacent α y y') :
    |ridgeLoss X lam y - ridgeLoss X lam y'| ≤ ridgeLossSensitivityBound X lam α := by
  have hα : 0 < α := hAdj.alpha_pos
  obtain ⟨i, d, hd, hSub⟩ := hAdj.exists_sub_eq_single
  have hScale : Pi.single i d = (d / α) • (Pi.single i α : Fin m → ℝ) := by
    ext j
    by_cases hj : j = i
    · subst hj
      simp [div_mul_cancel₀ d hα.ne']
    · simp [Pi.single_eq_of_ne hj]
  calc
    |ridgeLoss X lam y - ridgeLoss X lam y'|
        ≤ ‖WithLp.toLp 2 (ridgeResidualMatrix X lam *ᵥ (y - y'))‖ :=
          abs_ridgeLoss_sub_le_norm_residual X lam y y'
    _ = ‖WithLp.toLp 2 (ridgeResidualMatrix X lam *ᵥ Pi.single i d)‖ := by
          rw [hSub]
    _ = |d / α| * ‖WithLp.toLp 2 (ridgeResidualMatrix X lam *ᵥ Pi.single i α)‖ := by
          rw [hScale, Matrix.mulVec_smul, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]
    _ ≤ 1 * ‖WithLp.toLp 2 (ridgeResidualMatrix X lam *ᵥ Pi.single i α)‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          rw [abs_div, abs_of_pos hα, div_le_one hα]
          exact hd
    _ = ‖WithLp.toLp 2 (ridgeResidualMatrix X lam *ᵥ Pi.single i α)‖ := one_mul _
    _ ≤ ridgeLossSensitivityBound X lam α :=
          norm_ridgeResidualMatrix_mulVec_single_le X lam α i

/-- The ridge regression residual loss $y \mapsto \ell(y)$ has scalar sensitivity
`ridgeLossSensitivityBound X lam α` under $\alpha$-adjacency (Lemma 1). -/
theorem hasAlphaScalarSensitivity_ridgeLoss (X : Matrix (Fin m) (Fin p) ℝ) (lam α : ℝ) :
    HasAlphaScalarSensitivity α (ridgeLoss X lam) (ridgeLossSensitivityBound X lam α) :=
  hasAlphaScalarSensitivity_iff.mpr fun _ _ hAdj ↦ abs_ridgeLoss_sub_le X lam hAdj

private lemma ridgeResidualMatrix_mulVec_single_ne_zero (X : Matrix (Fin m) (Fin p) ℝ)
    {lam α : ℝ} (hlam : 0 < lam) (hα : α ≠ 0) (i : Fin m) :
    ridgeResidualMatrix X lam *ᵥ Pi.single i α ≠ 0 := by
  intro hZero
  let u : Fin m → ℝ := Pi.single i α
  have hResZero : ridgeResidual X u lam = 0 := by
    have hNeg : -ridgeResidual X u lam = 0 := by
      rw [← ridgeResidualMatrix_mulVec_eq_neg_ridgeResidual]
      exact hZero
    exact neg_eq_zero.mp hNeg
  have hLamW : lam • ridgeEstimate X u lam = 0 := by
    rw [← transpose_mulVec_ridgeResidual X u hlam, hResZero, Matrix.mulVec_zero]
  have hwZero : ridgeEstimate X u lam = 0 := (smul_eq_zero.mp hLamW).resolve_left hlam.ne'
  have huZero : u i = 0 := by
    simpa [ridgeResidual_apply, hwZero] using congr_fun hResZero i
  simp [u, hα] at huZero

/-- Unconditional strict positivity of `ridgeLossSensitivityBound` whenever $m \ge 1$,
$\lambda > 0$, and $\alpha > 0$. -/
theorem ridgeLossSensitivityBound_pos [NeZero m] (X : Matrix (Fin m) (Fin p) ℝ) {lam α : ℝ}
    (hlam : 0 < lam) (hα : 0 < α) :
    0 < ridgeLossSensitivityBound X lam α := by
  have hne := ridgeResidualMatrix_mulVec_single_ne_zero X hlam hα.ne' 0
  have hLpNe : WithLp.toLp 2 (ridgeResidualMatrix X lam *ᵥ Pi.single (0 : Fin m) α) ≠ 0 := by
    intro hZero
    exact hne (congr_arg WithLp.ofLp hZero)
  exact (norm_pos_iff.mpr hLpNe).trans_le (norm_ridgeResidualMatrix_mulVec_single_le X lam α 0)

/-- Tightness of the Lemma 1 loss sensitivity bound: when $m \ge 1$ and $\alpha > 0$, there exist
$\alpha$-adjacent datasets $y, y' \in \mathbb{R}^m$ achieving equality
$|\ell(y) - \ell(y')| = \mathrm{ridgeLossSensitivityBound}\,X\,\lambda\,\alpha$. -/
theorem exists_alphaAdjacent_abs_ridgeLoss_sub_eq [NeZero m]
    (X : Matrix (Fin m) (Fin p) ℝ) (lam : ℝ) {α : ℝ} (hα : 0 < α) :
    ∃ y y' : Fin m → ℝ, AlphaAdjacent α y y' ∧
      |ridgeLoss X lam y - ridgeLoss X lam y'| = ridgeLossSensitivityBound X lam α := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := Finset.univ_nonempty
  obtain ⟨i, _, hi⟩ :=
    Finset.exists_mem_eq_sup' hne
      (fun j : Fin m ↦ ‖WithLp.toLp 2 (ridgeResidualMatrix X lam *ᵥ Pi.single j α)‖)
  let y : Fin m → ℝ := Pi.single i α
  let y' : Fin m → ℝ := 0
  have hAdj : AlphaAdjacent α y y' := by
    have h := alphaAdjacent_add_single hα (0 : Fin m → ℝ) i (δ := α) (by rw [abs_of_pos hα])
    rw [zero_add] at h
    exact h.symm
  refine ⟨y, y', hAdj, ?_⟩
  rw [ridgeLoss_zero, sub_zero, abs_of_nonneg (ridgeLoss_nonneg X lam y),
    ridgeLoss_eq_norm_ridgeResidualMatrix_mulVec]
  simp only [ridgeLossSensitivityBound_def, hne, ↓reduceDIte]
  exact hi.symm

end RegressionSensitivity

end Papers.arxiv_2303_11079
