module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis Montoison, Dominique Orban, Michael
   A. Saunders, "M in A res : An Iterative Solver for Symmetric Linear Systems",
   arXiv:2310.01757, https://arxiv.org/abs/2310.01757, DOI: https://doi.org/10.1137/23m1605454.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.ConjugateDirections

import Mathlib.Algebra.Order.Star.Real

/-!
# Quadratic Objectives and `CG`/`CR`/`cAr` Conjugate Direction Families

Formalizes the quadratic objectives $f_{\mathrm{CG}}$, $f_{\mathrm{CR}}$, and $f_{\mathrm{cAr}}$,
the $A$-energy norm $\|v\|_A = \sqrt{\langle v, A v \rangle}$, the unified step-size and
conjugation-scalar characterization, and the explicit Conjugate
Gradients and Conjugate Residuals algorithms together with
their exact equivalences to `Matrix.conjDirIter A b 0` and `Matrix.conjDirIter A b 1`.

## Main declarations

- Quadratic objectives and energy norm: `Papers.arxiv_2310_01757.cgQuadObj`,
  `Papers.arxiv_2310_01757.crQuadObj`, `Papers.arxiv_2310_01757.carQuadObj`,
  `Papers.arxiv_2310_01757.aEnergyNorm`, `Papers.arxiv_2310_01757.cgQuadObj_eq_powQuadObj`,
  `Papers.arxiv_2310_01757.crQuadObj_eq_powQuadObj`,
  `Papers.arxiv_2310_01757.carQuadObj_eq_powQuadObj`.
- Unified step formulas:
  `Papers.arxiv_2310_01757.cg_cr_car_alpha_beta`,
  `Papers.arxiv_2310_01757.cg_alpha_beta`, `Papers.arxiv_2310_01757.cr_alpha_beta`,
  `Papers.arxiv_2310_01757.car_alpha_beta`.
- Explicit `CG`: `Papers.arxiv_2310_01757.CGState`,
  `Papers.arxiv_2310_01757.cgInit`, `Papers.arxiv_2310_01757.cgStep`,
  `Papers.arxiv_2310_01757.cgIter`, `Papers.arxiv_2310_01757.cgX`,
  `Papers.arxiv_2310_01757.cgR`, `Papers.arxiv_2310_01757.cgP`,
  `Papers.arxiv_2310_01757.cgQ`, `Papers.arxiv_2310_01757.cgIter_eq_conjDirIter`.
- Explicit `CR`: `Papers.arxiv_2310_01757.CRState`,
  `Papers.arxiv_2310_01757.crInit`, `Papers.arxiv_2310_01757.crStep`,
  `Papers.arxiv_2310_01757.crIter`, `Papers.arxiv_2310_01757.crX`,
  `Papers.arxiv_2310_01757.crR`, `Papers.arxiv_2310_01757.crP`,
  `Papers.arxiv_2310_01757.crS`, `Papers.arxiv_2310_01757.crQ`,
  `Papers.arxiv_2310_01757.crIter_eq_conjDirIter`.

## Source correspondence

- `minares.tex` (`arXiv:2310.01757`, Section `\label{sec:car}`):
  - Display objectives: `cgQuadObj`, `crQuadObj`, `carQuadObj`.
  - `\label{theorem:alpha_beta}`: `cg_cr_car_alpha_beta`, `cg_alpha_beta`, `cr_alpha_beta`,
    `car_alpha_beta`.
  - `\label{alg:cg}`: `CGState`, `cgInit`, `cgStep`, `cgIter`, `cgX`, `cgR`, `cgP`, `cgQ`,
    `cgRho`, `cgAlpha`, `cgBeta`, `cgIter_eq_conjDirIter`.
  - `\label{alg:cr}`: `CRState`, `crInit`, `crStep`, `crIter`, `crX`, `crR`, `crP`, `crS`,
    `crQ`, `crRho`, `crAlpha`, `crBeta`, `crIter_eq_conjDirIter`.

## Formalization Notes

None for the definitions and theorems in this module (in Section `\label{sec:car}` prose
preceding `\label{theorem:alpha_beta}`, $\nabla f(x_{k+1})^T p_k$ omits `= 0`).
-/

public section

noncomputable section

namespace Papers.arxiv_2310_01757

open Matrix PaperLib.Matrix
open scoped Matrix InnerProductSpace

/-! ### 1. Local Matrix and Inner-Product Helpers -/

section Helpers

private lemma isSymm_of_posDef {I : Type*} {A : Matrix I I ℝ} (hA : A.PosDef) : A.IsSymm := by
  rw [Matrix.IsSymm]
  simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hA.isHermitian

private lemma toEuclideanLin_mul_apply {I : Type*} [Fintype I] [DecidableEq I]
    (A B : Matrix I I ℝ) (v : EuclideanSpace ℝ I) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same]

private lemma toEuclideanLin_pow_two_apply {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (v : EuclideanSpace ℝ I) :
    (A ^ 2).toEuclideanLin v = A.toEuclideanLin (A.toEuclideanLin v) := by
  rw [sq, toEuclideanLin_mul_apply]

private lemma inner_toEuclideanLin_symm {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : A.IsSymm) (u v : EuclideanSpace ℝ I) :
    ⟪u, A.toEuclideanLin v⟫_ℝ = ⟪A.toEuclideanLin u, v⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, toEuclideanLin, toLpLin_apply]
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hA.eq, dotProduct_comm]

private lemma posDef_inner_self_nonneg {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : A.PosDef) (v : EuclideanSpace ℝ I) :
    0 ≤ ⟪v, A.toEuclideanLin v⟫_ℝ := by
  simpa only [pow_one] using PaperLib.Matrix.PosDef.inner_pow_nonneg hA 1 v

end Helpers

/-! ### 2. Quadratic Objectives, Energy Norm, and Unified Step Formulas -/

section ObjectivesAndAlphaBeta
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Quadratic objective minimized by Conjugate Gradients (`CG`):
$f_{\mathrm{CG}}(x) = \frac{1}{2} \langle x, A x \rangle - \langle b, x \rangle$. -/
def cgQuadObj (A : Matrix I I ℝ) (b x : EuclideanSpace ℝ I) : ℝ :=
  (1 / 2 : ℝ) * ⟪x, A.toEuclideanLin x⟫_ℝ - ⟪b, x⟫_ℝ

/-- Definitional expansion of `cgQuadObj`. -/
theorem cgQuadObj_def (A : Matrix I I ℝ) (b x : EuclideanSpace ℝ I) :
    cgQuadObj A b x = (1 / 2 : ℝ) * ⟪x, A.toEuclideanLin x⟫_ℝ - ⟪b, x⟫_ℝ := by rfl

@[simp, grind =] theorem cgQuadObj_zero (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) :
    cgQuadObj A b 0 = 0 := by simp [cgQuadObj_def]

/-- `cgQuadObj` agrees identically with the $s = 0$ power-weighted quadratic objective. -/
theorem cgQuadObj_eq_powQuadObj (A : Matrix I I ℝ) (b x : EuclideanSpace ℝ I) :
    cgQuadObj A b x = powQuadObj A b 0 x := by
  rw [cgQuadObj_def, powQuadObj_zero]

/-- Quadratic objective minimized by Conjugate Residuals (`CR`):
$f_{\mathrm{CR}}(x) = \frac{1}{2} \|A x - b\|^2$. -/
def crQuadObj (A : Matrix I I ℝ) (b x : EuclideanSpace ℝ I) : ℝ :=
  (1 / 2 : ℝ) * ‖A.toEuclideanLin x - b‖ ^ 2

/-- Definitional expansion of `crQuadObj`. -/
theorem crQuadObj_def (A : Matrix I I ℝ) (b x : EuclideanSpace ℝ I) :
    crQuadObj A b x = (1 / 2 : ℝ) * ‖A.toEuclideanLin x - b‖ ^ 2 := by rfl

@[simp, grind =] theorem crQuadObj_zero (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) :
    crQuadObj A b 0 = (1 / 2 : ℝ) * ‖b‖ ^ 2 := by simp [crQuadObj_def]

/-- For symmetric `A`, `crQuadObj` differs from the $s = 1$ power-weighted quadratic
objective by the constant $\frac{1}{2} \|b\|^2$. -/
theorem crQuadObj_eq_powQuadObj {A : Matrix I I ℝ} (hA : A.IsSymm) (b x : EuclideanSpace ℝ I) :
    crQuadObj A b x = powQuadObj A b 1 x + (1 / 2 : ℝ) * ‖b‖ ^ 2 := by
  rw [crQuadObj_def, powQuadObj_one hA]

/-- Quadratic objective minimized by Conjugate $A$-Residuals (`cAr`):
$f_{\mathrm{cAr}}(x) = \frac{1}{2} \|A^2 x - A b\|^2$. -/
def carQuadObj (A : Matrix I I ℝ) (b x : EuclideanSpace ℝ I) : ℝ :=
  (1 / 2 : ℝ) * ‖(A ^ 2).toEuclideanLin x - A.toEuclideanLin b‖ ^ 2

/-- Definitional expansion of `carQuadObj`. -/
theorem carQuadObj_def (A : Matrix I I ℝ) (b x : EuclideanSpace ℝ I) :
    carQuadObj A b x = (1 / 2 : ℝ) * ‖(A ^ 2).toEuclideanLin x - A.toEuclideanLin b‖ ^ 2 := by rfl

@[simp, grind =] theorem carQuadObj_zero (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) :
    carQuadObj A b 0 = (1 / 2 : ℝ) * ‖A.toEuclideanLin b‖ ^ 2 := by simp [carQuadObj_def]

/-- For symmetric `A`, `carQuadObj` differs from the $s = 3$ power-weighted quadratic
objective by the constant $\frac{1}{2} \|A b\|^2$. -/
theorem carQuadObj_eq_powQuadObj {A : Matrix I I ℝ} (hA : A.IsSymm) (b x : EuclideanSpace ℝ I) :
    carQuadObj A b x = powQuadObj A b 3 x + (1 / 2 : ℝ) * ‖A.toEuclideanLin b‖ ^ 2 := by
  rw [carQuadObj_def, powQuadObj_three hA]

/-- `carQuadObj` equals half the squared norm of the $A$-residual $A (b - A x)$. -/
theorem carQuadObj_eq_half_sq_norm_A_residual (A : Matrix I I ℝ) (b x : EuclideanSpace ℝ I) :
    carQuadObj A b x = (1 / 2 : ℝ) * ‖A.toEuclideanLin (b - A.toEuclideanLin x)‖ ^ 2 := by
  rw [carQuadObj_def, map_sub, ← toEuclideanLin_pow_two_apply, norm_sub_rev]

/-- The $A$-energy norm $\|v\|_A = \sqrt{\langle v, A v \rangle}$ associated to a matrix `A`. -/
def aEnergyNorm (A : Matrix I I ℝ) (v : EuclideanSpace ℝ I) : ℝ :=
  Real.sqrt ⟪v, A.toEuclideanLin v⟫_ℝ

/-- Definitional expansion of `aEnergyNorm`. -/
theorem aEnergyNorm_def (A : Matrix I I ℝ) (v : EuclideanSpace ℝ I) :
    aEnergyNorm A v = Real.sqrt ⟪v, A.toEuclideanLin v⟫_ℝ := by rfl

@[simp, grind =] theorem aEnergyNorm_zero (A : Matrix I I ℝ) : aEnergyNorm A 0 = 0 := by
  simp [aEnergyNorm_def]

/-- Nonnegativity of `aEnergyNorm`. -/
theorem aEnergyNorm_nonneg (A : Matrix I I ℝ) (v : EuclideanSpace ℝ I) :
    0 ≤ aEnergyNorm A v := Real.sqrt_nonneg _

/-- For positive-definite `A`, squaring `aEnergyNorm` recovers the quadratic form
$\langle v, A v \rangle$. -/
theorem aEnergyNorm_sq {A : Matrix I I ℝ} (hA : A.PosDef) (v : EuclideanSpace ℝ I) :
    aEnergyNorm A v ^ 2 = ⟪v, A.toEuclideanLin v⟫_ℝ := by
  rw [aEnergyNorm_def, Real.sq_sqrt (posDef_inner_self_nonneg hA v)]

/-- For positive-definite `A`, comparison in `aEnergyNorm` is equivalent to comparison
of quadratic forms $\langle \cdot, A \cdot \rangle$. -/
theorem aEnergyNorm_le_iff {A : Matrix I I ℝ} (hA : A.PosDef) (u v : EuclideanSpace ℝ I) :
    aEnergyNorm A u ≤ aEnergyNorm A v ↔
      ⟪u, A.toEuclideanLin u⟫_ℝ ≤ ⟪v, A.toEuclideanLin v⟫_ℝ := by
  rw [aEnergyNorm_def, aEnergyNorm_def]
  exact Real.sqrt_le_sqrt_iff (posDef_inner_self_nonneg hA v)

private lemma conjDirStepRho_eq_neg_inner_quadGrad (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I)
    (s k : ℕ) :
    conjDirStepRho A b s k = -⟪quadGrad A b s (conjDirX A b s k), conjDirR A b s k⟫_ℝ := by
  rw [conjDirStepRho_def, conjDirRho_def, conjDirX_def, conjDirR_def, quadGrad_def,
    ← conjDirIter_r_eq, inner_neg_left, neg_neg, real_inner_comm]

/-- Unified exact step-size and conjugation-scalar characterization for power-weighted conjugate
direction methods (`CG` at $s = 0$, `CR` at $s = 1$, `cAr` at $s = 3$): for positive-definite `A`,
with $\rho_k = -\langle \nabla \phi_s(x_k), r_k \rangle$ and Hessian $H = A^{s+1}$, $\alpha_k$
equals both $-\langle \nabla \phi_s(x_k), p_k \rangle / \langle p_k, H p_k \rangle$ and
$\rho_k / \langle p_k, H p_k \rangle$, and whenever $r_k \ne 0$, $\beta_k$ equals both
$-\langle p_k, H r_{k+1} \rangle / \langle p_k, H p_k \rangle$ and $\rho_{k+1} / \rho_k$. -/
theorem cg_cr_car_alpha_beta {A : Matrix I I ℝ} (hA : A.PosDef) (b : EuclideanSpace ℝ I)
    (s k : ℕ) :
    conjDirStepRho A b s k = -⟪quadGrad A b s (conjDirX A b s k), conjDirR A b s k⟫_ℝ ∧
    conjDirStepAlpha A b s k =
      -⟪quadGrad A b s (conjDirX A b s k), conjDirP A b s k⟫_ℝ /
        ⟪conjDirP A b s k, (A ^ (s + 1)).toEuclideanLin (conjDirP A b s k)⟫_ℝ ∧
    conjDirStepAlpha A b s k =
      (-⟪quadGrad A b s (conjDirX A b s k), conjDirR A b s k⟫_ℝ) /
        ⟪conjDirP A b s k, (A ^ (s + 1)).toEuclideanLin (conjDirP A b s k)⟫_ℝ ∧
    (conjDirR A b s k ≠ 0 →
      conjDirStepBeta A b s k =
        -⟪conjDirP A b s k, (A ^ (s + 1)).toEuclideanLin (conjDirR A b s (k + 1))⟫_ℝ /
          ⟪conjDirP A b s k, (A ^ (s + 1)).toEuclideanLin (conjDirP A b s k)⟫_ℝ ∧
      conjDirStepBeta A b s k =
        (-⟪quadGrad A b s (conjDirX A b s (k + 1)), conjDirR A b s (k + 1)⟫_ℝ) /
          (-⟪quadGrad A b s (conjDirX A b s k), conjDirR A b s k⟫_ℝ)) := by
  have hrho : ∀ m, conjDirStepRho A b s m =
      -⟪quadGrad A b s (conjDirX A b s m), conjDirR A b s m⟫_ℝ :=
    fun m ↦ conjDirStepRho_eq_neg_inner_quadGrad A b s m
  refine ⟨hrho k, ?_, ?_, ?_⟩
  · rw [conjDirStepAlpha_def, conjDirX_def, conjDirP_def]
    exact conjDirIter_alpha_eq_linesearch hA b s k
  · rw [conjDirStepAlpha_def, conjDirAlpha_def, conjDirP_def, ← conjDirStepRho_def, hrho k]
  · intro hrk
    refine ⟨?_, ?_⟩
    · rw [conjDirStepBeta_def, conjDirP_def, conjDirR_def]
      exact conjDirIter_beta_eq_conjugation hA b s (by rwa [conjDirR_def] at hrk)
    · rw [conjDirStepBeta_def, conjDirBeta_def, ← conjDirStepRho_def, ← conjDirStepRho_def,
        hrho (k + 1), hrho k]

/-- Exact step-size and conjugation-scalar formulas specialized to Conjugate Gradients ($s = 0$,
Hessian $H = A$). -/
theorem cg_alpha_beta {A : Matrix I I ℝ} (hA : A.PosDef) (b : EuclideanSpace ℝ I) (k : ℕ) :
    conjDirStepRho A b 0 k = -⟪quadGrad A b 0 (conjDirX A b 0 k), conjDirR A b 0 k⟫_ℝ ∧
    conjDirStepAlpha A b 0 k =
      -⟪quadGrad A b 0 (conjDirX A b 0 k), conjDirP A b 0 k⟫_ℝ /
        ⟪conjDirP A b 0 k, A.toEuclideanLin (conjDirP A b 0 k)⟫_ℝ ∧
    conjDirStepAlpha A b 0 k =
      (-⟪quadGrad A b 0 (conjDirX A b 0 k), conjDirR A b 0 k⟫_ℝ) /
        ⟪conjDirP A b 0 k, A.toEuclideanLin (conjDirP A b 0 k)⟫_ℝ ∧
    (conjDirR A b 0 k ≠ 0 →
      conjDirStepBeta A b 0 k =
        -⟪conjDirP A b 0 k, A.toEuclideanLin (conjDirR A b 0 (k + 1))⟫_ℝ /
          ⟪conjDirP A b 0 k, A.toEuclideanLin (conjDirP A b 0 k)⟫_ℝ ∧
      conjDirStepBeta A b 0 k =
        (-⟪quadGrad A b 0 (conjDirX A b 0 (k + 1)), conjDirR A b 0 (k + 1)⟫_ℝ) /
          (-⟪quadGrad A b 0 (conjDirX A b 0 k), conjDirR A b 0 k⟫_ℝ)) := by
  simpa only [zero_add, pow_one] using cg_cr_car_alpha_beta hA b 0 k

/-- Exact step-size and conjugation-scalar formulas specialized to Conjugate Residuals ($s = 1$,
Hessian $H = A^2$). -/
theorem cr_alpha_beta {A : Matrix I I ℝ} (hA : A.PosDef) (b : EuclideanSpace ℝ I) (k : ℕ) :
    conjDirStepRho A b 1 k = -⟪quadGrad A b 1 (conjDirX A b 1 k), conjDirR A b 1 k⟫_ℝ ∧
    conjDirStepAlpha A b 1 k =
      -⟪quadGrad A b 1 (conjDirX A b 1 k), conjDirP A b 1 k⟫_ℝ /
        ⟪conjDirP A b 1 k, (A ^ 2).toEuclideanLin (conjDirP A b 1 k)⟫_ℝ ∧
    conjDirStepAlpha A b 1 k =
      (-⟪quadGrad A b 1 (conjDirX A b 1 k), conjDirR A b 1 k⟫_ℝ) /
        ⟪conjDirP A b 1 k, (A ^ 2).toEuclideanLin (conjDirP A b 1 k)⟫_ℝ ∧
    (conjDirR A b 1 k ≠ 0 →
      conjDirStepBeta A b 1 k =
        -⟪conjDirP A b 1 k, (A ^ 2).toEuclideanLin (conjDirR A b 1 (k + 1))⟫_ℝ /
          ⟪conjDirP A b 1 k, (A ^ 2).toEuclideanLin (conjDirP A b 1 k)⟫_ℝ ∧
      conjDirStepBeta A b 1 k =
        (-⟪quadGrad A b 1 (conjDirX A b 1 (k + 1)), conjDirR A b 1 (k + 1)⟫_ℝ) /
          (-⟪quadGrad A b 1 (conjDirX A b 1 k), conjDirR A b 1 k⟫_ℝ)) :=
  cg_cr_car_alpha_beta hA b 1 k

/-- Exact step-size and conjugation-scalar formulas specialized to Conjugate $A$-Residuals ($s = 3$,
Hessian $H = A^4$). -/
theorem car_alpha_beta {A : Matrix I I ℝ} (hA : A.PosDef) (b : EuclideanSpace ℝ I) (k : ℕ) :
    conjDirStepRho A b 3 k = -⟪quadGrad A b 3 (conjDirX A b 3 k), conjDirR A b 3 k⟫_ℝ ∧
    conjDirStepAlpha A b 3 k =
      -⟪quadGrad A b 3 (conjDirX A b 3 k), conjDirP A b 3 k⟫_ℝ /
        ⟪conjDirP A b 3 k, (A ^ 4).toEuclideanLin (conjDirP A b 3 k)⟫_ℝ ∧
    conjDirStepAlpha A b 3 k =
      (-⟪quadGrad A b 3 (conjDirX A b 3 k), conjDirR A b 3 k⟫_ℝ) /
        ⟪conjDirP A b 3 k, (A ^ 4).toEuclideanLin (conjDirP A b 3 k)⟫_ℝ ∧
    (conjDirR A b 3 k ≠ 0 →
      conjDirStepBeta A b 3 k =
        -⟪conjDirP A b 3 k, (A ^ 4).toEuclideanLin (conjDirR A b 3 (k + 1))⟫_ℝ /
          ⟪conjDirP A b 3 k, (A ^ 4).toEuclideanLin (conjDirP A b 3 k)⟫_ℝ ∧
      conjDirStepBeta A b 3 k =
        (-⟪quadGrad A b 3 (conjDirX A b 3 (k + 1)), conjDirR A b 3 (k + 1)⟫_ℝ) /
          (-⟪quadGrad A b 3 (conjDirX A b 3 k), conjDirR A b 3 k⟫_ℝ)) :=
  cg_cr_car_alpha_beta hA b 3 k

end ObjectivesAndAlphaBeta

/-! ### 3. Explicit Conjugate Gradients (`CG`) Iteration -/

section CGAlgorithm

/-- Iteration state `(x, r, p, q)` of the Conjugate Gradients (`CG`) method on
`EuclideanSpace ℝ I`. -/
@[ext]
structure CGState (I : Type*) where
  /-- Current iterate $x_k$. -/
  x : EuclideanSpace ℝ I
  /-- Current residual $r_k = b - A x_k$. -/
  r : EuclideanSpace ℝ I
  /-- Current $A$-conjugate search direction $p_k$. -/
  p : EuclideanSpace ℝ I
  /-- Current $A$-transformed direction $q_k = A p_k$. -/
  q : EuclideanSpace ℝ I

variable {I : Type*} [Fintype I]

/-- Scalar $\rho = \langle r, r \rangle$ of a `CGState`. -/
def cgStateRho (st : CGState I) : ℝ := ⟪st.r, st.r⟫_ℝ

/-- Definitional expansion of `cgStateRho`. -/
theorem cgStateRho_def (st : CGState I) : cgStateRho st = ⟪st.r, st.r⟫_ℝ := by rfl

/-- Step size $\alpha = \rho / \langle p, q \rangle$ of a `CGState`. -/
def cgStateAlpha (st : CGState I) : ℝ := cgStateRho st / ⟪st.p, st.q⟫_ℝ

/-- Definitional expansion of `cgStateAlpha`. -/
theorem cgStateAlpha_def (st : CGState I) :
    cgStateAlpha st = cgStateRho st / ⟪st.p, st.q⟫_ℝ := by rfl

variable [DecidableEq I]

/-- Initial `CG` state `(0, b, b, A b)`. -/
def cgInit (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) : CGState I :=
  ⟨0, b, b, A.toEuclideanLin b⟩

/-- Definitional expansion of `cgInit`. -/
theorem cgInit_def (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) :
    cgInit A b = ⟨0, b, b, A.toEuclideanLin b⟩ := by rfl

@[simp, grind =] theorem cgInit_x (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) :
    (cgInit A b).x = 0 := by rfl
@[simp, grind =] theorem cgInit_r (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) :
    (cgInit A b).r = b := by rfl
@[simp, grind =] theorem cgInit_p (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) :
    (cgInit A b).p = b := by rfl
@[simp, grind =] theorem cgInit_q (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) :
    (cgInit A b).q = A.toEuclideanLin b := by rfl

/-- One step of Conjugate Gradients: single matrix-vector product `A p'`. -/
def cgStep (A : Matrix I I ℝ) (st : CGState I) : CGState I :=
  let α := cgStateAlpha st
  let x' := st.x + α • st.p
  let r' := st.r - α • st.q
  let β := ⟪r', r'⟫_ℝ / cgStateRho st
  let p' := r' + β • st.p
  let q' := A.toEuclideanLin p'
  ⟨x', r', p', q'⟩

/-- Definitional expansion of `cgStep`. -/
theorem cgStep_def (A : Matrix I I ℝ) (st : CGState I) :
    cgStep A st =
      let α := cgStateAlpha st
      let r' := st.r - α • st.q
      let p' := r' + (⟪r', r'⟫_ℝ / cgStateRho st) • st.p
      ⟨st.x + α • st.p, r', p', A.toEuclideanLin p'⟩ := by rfl

@[simp, grind =] theorem cgStep_x (A : Matrix I I ℝ) (st : CGState I) :
    (cgStep A st).x = st.x + cgStateAlpha st • st.p := by rfl
@[simp, grind =] theorem cgStep_r (A : Matrix I I ℝ) (st : CGState I) :
    (cgStep A st).r = st.r - cgStateAlpha st • st.q := by rfl
@[simp, grind =] theorem cgStep_p (A : Matrix I I ℝ) (st : CGState I) :
    (cgStep A st).p =
      (cgStep A st).r + (cgStateRho (cgStep A st) / cgStateRho st) • st.p := by rfl
@[simp, grind =] theorem cgStep_q (A : Matrix I I ℝ) (st : CGState I) :
    (cgStep A st).q = A.toEuclideanLin (cgStep A st).p := by rfl

/-- The `k`-th `CG` state from `cgInit A b`. -/
def cgIter (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) : CGState I :=
  (cgStep A)^[k] (cgInit A b)

/-- Definitional expansion of `cgIter`. -/
theorem cgIter_def (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    cgIter A b k = (cgStep A)^[k] (cgInit A b) := by rfl

@[simp, grind =] theorem cgIter_zero (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) :
    cgIter A b 0 = cgInit A b := by rfl

/-- Step recurrence for `cgIter`. -/
theorem cgIter_succ (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    cgIter A b (k + 1) = cgStep A (cgIter A b k) := by
  rw [cgIter_def, cgIter_def, Function.iterate_succ_apply']

/-- The `k`-th `CG` iterate $x_k$. -/
def cgX (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) : EuclideanSpace ℝ I :=
  (cgIter A b k).x
/-- The `k`-th `CG` residual $r_k$. -/
def cgR (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) : EuclideanSpace ℝ I :=
  (cgIter A b k).r
/-- The `k`-th `CG` search direction $p_k$. -/
def cgP (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) : EuclideanSpace ℝ I :=
  (cgIter A b k).p
/-- The `k`-th `CG` vector $q_k = A p_k$. -/
def cgQ (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) : EuclideanSpace ℝ I :=
  (cgIter A b k).q
/-- The `k`-th `CG` scalar $\rho_k = \langle r_k, r_k \rangle$. -/
def cgRho (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) : ℝ :=
  cgStateRho (cgIter A b k)
/-- The `k`-th `CG` step size $\alpha_k$. -/
def cgAlpha (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) : ℝ :=
  cgStateAlpha (cgIter A b k)
/-- The `k`-th `CG` conjugation scalar $\beta_k = \rho_{k+1} / \rho_k$. -/
def cgBeta (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) : ℝ :=
  cgRho A b (k + 1) / cgRho A b k

/-- Definitional expansion of `cgX`. -/
theorem cgX_def (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    cgX A b k = (cgIter A b k).x := by rfl
/-- Definitional expansion of `cgR`. -/
theorem cgR_def (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    cgR A b k = (cgIter A b k).r := by rfl
/-- Definitional expansion of `cgP`. -/
theorem cgP_def (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    cgP A b k = (cgIter A b k).p := by rfl
/-- Definitional expansion of `cgQ`. -/
theorem cgQ_def (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    cgQ A b k = (cgIter A b k).q := by rfl
/-- Definitional expansion of `cgRho`. -/
theorem cgRho_def (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    cgRho A b k = ⟪cgR A b k, cgR A b k⟫_ℝ := by rfl
/-- Definitional expansion of `cgAlpha`. -/
theorem cgAlpha_def (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    cgAlpha A b k = cgRho A b k / ⟪cgP A b k, cgQ A b k⟫_ℝ := by rfl
/-- Definitional expansion of `cgBeta`. -/
theorem cgBeta_def (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    cgBeta A b k = cgRho A b (k + 1) / cgRho A b k := by rfl

@[simp, grind =] theorem cgX_zero (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) :
    cgX A b 0 = 0 := by rfl
@[simp, grind =] theorem cgR_zero (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) :
    cgR A b 0 = b := by rfl
@[simp, grind =] theorem cgP_zero (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) :
    cgP A b 0 = b := by rfl
@[simp, grind =] theorem cgQ_zero (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) :
    cgQ A b 0 = A.toEuclideanLin b := by rfl

@[simp, grind =] theorem cgX_succ (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    cgX A b (k + 1) = cgX A b k + cgAlpha A b k • cgP A b k := by
  rw [cgX_def, cgIter_succ, cgStep_x]; rfl
@[simp, grind =] theorem cgR_succ (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    cgR A b (k + 1) = cgR A b k - cgAlpha A b k • cgQ A b k := by
  rw [cgR_def, cgIter_succ, cgStep_r]; rfl
@[simp, grind =] theorem cgP_succ (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    cgP A b (k + 1) = cgR A b (k + 1) + cgBeta A b k • cgP A b k := by
  change (cgIter A b (k + 1)).p =
    (cgIter A b (k + 1)).r +
      (cgStateRho (cgIter A b (k + 1)) / cgStateRho (cgIter A b k)) • (cgIter A b k).p
  rw [cgIter_succ, cgStep_p]
@[simp, grind =] theorem cgQ_succ (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    cgQ A b (k + 1) = A.toEuclideanLin (cgP A b (k + 1)) := by
  rw [cgQ_def, cgP_def, cgIter_succ, cgStep_q]

/-- Invariant `q_k = A p_k` along the `CG` iteration. -/
theorem cgQ_eq_apply_cgP (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) :
    ∀ k : ℕ, cgQ A b k = A.toEuclideanLin (cgP A b k)
  | 0 => rfl
  | k + 1 => cgQ_succ A b k

/-- Exact equivalence between the explicit `CG` iteration and `conjDirIter A b 0`. -/
theorem cgIter_eq_conjDirIter (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    cgX A b k = conjDirX A b 0 k ∧
    cgR A b k = conjDirR A b 0 k ∧
    cgP A b k = conjDirP A b 0 k ∧
    cgRho A b k = conjDirStepRho A b 0 k ∧
    cgAlpha A b k = conjDirStepAlpha A b 0 k ∧
    cgBeta A b k = conjDirStepBeta A b 0 k := by
  have hst : ∀ m, cgX A b m = conjDirX A b 0 m ∧
      cgR A b m = conjDirR A b 0 m ∧ cgP A b m = conjDirP A b 0 m := by
    intro m
    induction m with
    | zero => exact ⟨rfl, rfl, rfl⟩
    | succ m ih =>
      rcases ih with ⟨hx, hr, hp⟩
      have hrho : cgRho A b m = conjDirStepRho A b 0 m := by
        rw [cgRho_def, hr, conjDirStepRho_def, conjDirRho_def, conjDirR_def, pow_zero,
          toEuclideanLin, toLpLin_one, LinearMap.id_apply]
      have hα : cgAlpha A b m = conjDirStepAlpha A b 0 m := by
        rw [cgAlpha_def, hrho, cgQ_eq_apply_cgP, hp, conjDirStepAlpha_def, conjDirAlpha_def,
          conjDirStepRho_def, conjDirP_def, zero_add, pow_one]
      have hx' : cgX A b (m + 1) = conjDirX A b 0 (m + 1) := by
        rw [cgX_succ, conjDirX_succ, hx, hα, hp]
      have hr' : cgR A b (m + 1) = conjDirR A b 0 (m + 1) := by
        rw [cgR_succ, conjDirR_succ, hr, hα, cgQ_eq_apply_cgP, hp]
      have hrho' : cgRho A b (m + 1) = conjDirStepRho A b 0 (m + 1) := by
        rw [cgRho_def, hr', conjDirStepRho_def, conjDirRho_def, conjDirR_def, pow_zero,
          toEuclideanLin, toLpLin_one, LinearMap.id_apply]
      have hβ : cgBeta A b m = conjDirStepBeta A b 0 m := by
        rw [cgBeta_def, hrho', hrho, conjDirStepBeta_def, conjDirBeta_def,
          conjDirStepRho_def, conjDirStepRho_def]
      exact ⟨hx', hr', by rw [cgP_succ, conjDirP_succ, hr', hβ, hp]⟩
  have h0 := hst k
  have h1 := hst (k + 1)
  have hrho : cgRho A b k = conjDirStepRho A b 0 k := by
    rw [cgRho_def, h0.2.1, conjDirStepRho_def, conjDirRho_def, conjDirR_def, pow_zero,
      toEuclideanLin, toLpLin_one, LinearMap.id_apply]
  have hrho' : cgRho A b (k + 1) = conjDirStepRho A b 0 (k + 1) := by
    rw [cgRho_def, h1.2.1, conjDirStepRho_def, conjDirRho_def, conjDirR_def, pow_zero,
      toEuclideanLin, toLpLin_one, LinearMap.id_apply]
  have hα : cgAlpha A b k = conjDirStepAlpha A b 0 k := by
    rw [cgAlpha_def, hrho, cgQ_eq_apply_cgP, h0.2.2, conjDirStepAlpha_def, conjDirAlpha_def,
      conjDirStepRho_def, conjDirP_def, zero_add, pow_one]
  have hβ : cgBeta A b k = conjDirStepBeta A b 0 k := by
    rw [cgBeta_def, hrho', hrho, conjDirStepBeta_def, conjDirBeta_def,
      conjDirStepRho_def, conjDirStepRho_def]
  exact ⟨h0.1, h0.2.1, h0.2.2, hrho, hα, hβ⟩

end CGAlgorithm

/-! ### 4. Explicit Conjugate Residuals (`CR`) Iteration -/

section CRAlgorithm

/-- Iteration state `(x, r, p, s, q)` of the Conjugate Residuals (`CR`) method on
`EuclideanSpace ℝ I`. -/
@[ext]
structure CRState (I : Type*) where
  /-- Current iterate $x_k$. -/
  x : EuclideanSpace ℝ I
  /-- Current residual $r_k = b - A x_k$. -/
  r : EuclideanSpace ℝ I
  /-- Current $A^2$-conjugate search direction $p_k$. -/
  p : EuclideanSpace ℝ I
  /-- Current $A$-residual $s_k = A r_k$. -/
  s : EuclideanSpace ℝ I
  /-- Current $A$-transformed direction $q_k = A p_k$. -/
  q : EuclideanSpace ℝ I

variable {I : Type*} [Fintype I]

/-- Scalar $\rho = \langle r, s \rangle$ of a `CRState`. -/
def crStateRho (st : CRState I) : ℝ := ⟪st.r, st.s⟫_ℝ

/-- Definitional expansion of `crStateRho`. -/
theorem crStateRho_def (st : CRState I) : crStateRho st = ⟪st.r, st.s⟫_ℝ := by rfl

/-- Step size $\alpha = \rho / \|q\|^2$ of a `CRState`. -/
def crStateAlpha (st : CRState I) : ℝ := crStateRho st / ‖st.q‖ ^ 2

/-- Definitional expansion of `crStateAlpha`. -/
theorem crStateAlpha_def (st : CRState I) : crStateAlpha st = crStateRho st / ‖st.q‖ ^ 2 := by rfl

variable [DecidableEq I]

/-- Initial `CR` state `(0, b, b, A b, A b)`. -/
def crInit (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) : CRState I :=
  let s₀ := A.toEuclideanLin b
  ⟨0, b, b, s₀, s₀⟩

/-- Definitional expansion of `crInit`. -/
theorem crInit_def (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) :
    crInit A b = ⟨0, b, b, A.toEuclideanLin b, A.toEuclideanLin b⟩ := by rfl

@[simp, grind =] theorem crInit_x (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) :
    (crInit A b).x = 0 := by rfl
@[simp, grind =] theorem crInit_r (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) :
    (crInit A b).r = b := by rfl
@[simp, grind =] theorem crInit_p (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) :
    (crInit A b).p = b := by rfl
@[simp, grind =] theorem crInit_s (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) :
    (crInit A b).s = A.toEuclideanLin b := by rfl
@[simp, grind =] theorem crInit_q (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) :
    (crInit A b).q = A.toEuclideanLin b := by rfl

/-- One step of Conjugate Residuals: single matrix-vector product `A r'`. -/
def crStep (A : Matrix I I ℝ) (st : CRState I) : CRState I :=
  let α := crStateAlpha st
  let x' := st.x + α • st.p
  let r' := st.r - α • st.q
  let s' := A.toEuclideanLin r'
  let β := ⟪r', s'⟫_ℝ / crStateRho st
  let p' := r' + β • st.p
  let q' := s' + β • st.q
  ⟨x', r', p', s', q'⟩

/-- Definitional expansion of `crStep`. -/
theorem crStep_def (A : Matrix I I ℝ) (st : CRState I) :
    crStep A st =
      let α := crStateAlpha st
      let r' := st.r - α • st.q
      let s' := A.toEuclideanLin r'
      let β := ⟪r', s'⟫_ℝ / crStateRho st
      ⟨st.x + α • st.p, r', r' + β • st.p, s', s' + β • st.q⟩ := by rfl

@[simp, grind =] theorem crStep_x (A : Matrix I I ℝ) (st : CRState I) :
    (crStep A st).x = st.x + crStateAlpha st • st.p := by rfl
@[simp, grind =] theorem crStep_r (A : Matrix I I ℝ) (st : CRState I) :
    (crStep A st).r = st.r - crStateAlpha st • st.q := by rfl
@[simp, grind =] theorem crStep_s (A : Matrix I I ℝ) (st : CRState I) :
    (crStep A st).s = A.toEuclideanLin (st.r - crStateAlpha st • st.q) := by rfl
@[simp, grind =] theorem crStep_p (A : Matrix I I ℝ) (st : CRState I) :
    (crStep A st).p =
      (crStep A st).r + (crStateRho (crStep A st) / crStateRho st) • st.p := by rfl
@[simp, grind =] theorem crStep_q (A : Matrix I I ℝ) (st : CRState I) :
    (crStep A st).q =
      (crStep A st).s + (crStateRho (crStep A st) / crStateRho st) • st.q := by rfl

/-- The `k`-th `CR` state from `crInit A b`. -/
def crIter (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) : CRState I :=
  (crStep A)^[k] (crInit A b)

/-- Definitional expansion of `crIter`. -/
theorem crIter_def (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    crIter A b k = (crStep A)^[k] (crInit A b) := by rfl

@[simp, grind =] theorem crIter_zero (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) :
    crIter A b 0 = crInit A b := by rfl

/-- Step recurrence for `crIter`. -/
theorem crIter_succ (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    crIter A b (k + 1) = crStep A (crIter A b k) := by
  rw [crIter_def, crIter_def, Function.iterate_succ_apply']

/-- The `k`-th `CR` iterate $x_k$. -/
def crX (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) : EuclideanSpace ℝ I :=
  (crIter A b k).x
/-- The `k`-th `CR` residual $r_k$. -/
def crR (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) : EuclideanSpace ℝ I :=
  (crIter A b k).r
/-- The `k`-th `CR` search direction $p_k$. -/
def crP (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) : EuclideanSpace ℝ I :=
  (crIter A b k).p
/-- The `k`-th `CR` $A$-residual $s_k = A r_k$. -/
def crS (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) : EuclideanSpace ℝ I :=
  (crIter A b k).s
/-- The `k`-th `CR` vector $q_k = A p_k$. -/
def crQ (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) : EuclideanSpace ℝ I :=
  (crIter A b k).q
/-- The `k`-th `CR` scalar $\rho_k = \langle r_k, s_k \rangle$. -/
def crRho (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) : ℝ :=
  crStateRho (crIter A b k)
/-- The `k`-th `CR` step size $\alpha_k$. -/
def crAlpha (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) : ℝ :=
  crStateAlpha (crIter A b k)
/-- The `k`-th `CR` conjugation scalar $\beta_k = \rho_{k+1} / \rho_k$. -/
def crBeta (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) : ℝ :=
  crRho A b (k + 1) / crRho A b k

/-- Definitional expansion of `crX`. -/
theorem crX_def (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    crX A b k = (crIter A b k).x := by rfl
/-- Definitional expansion of `crR`. -/
theorem crR_def (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    crR A b k = (crIter A b k).r := by rfl
/-- Definitional expansion of `crP`. -/
theorem crP_def (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    crP A b k = (crIter A b k).p := by rfl
/-- Definitional expansion of `crS`. -/
theorem crS_def (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    crS A b k = (crIter A b k).s := by rfl
/-- Definitional expansion of `crQ`. -/
theorem crQ_def (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    crQ A b k = (crIter A b k).q := by rfl
/-- Definitional expansion of `crRho`. -/
theorem crRho_def (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    crRho A b k = ⟪crR A b k, crS A b k⟫_ℝ := by rfl
/-- Definitional expansion of `crAlpha`. -/
theorem crAlpha_def (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    crAlpha A b k = crRho A b k / ‖crQ A b k‖ ^ 2 := by rfl
/-- Definitional expansion of `crBeta`. -/
theorem crBeta_def (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    crBeta A b k = crRho A b (k + 1) / crRho A b k := by rfl

@[simp, grind =] theorem crX_zero (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) :
    crX A b 0 = 0 := by rfl
@[simp, grind =] theorem crR_zero (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) :
    crR A b 0 = b := by rfl
@[simp, grind =] theorem crP_zero (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) :
    crP A b 0 = b := by rfl
@[simp, grind =] theorem crS_zero (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) :
    crS A b 0 = A.toEuclideanLin b := by rfl
@[simp, grind =] theorem crQ_zero (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) :
    crQ A b 0 = A.toEuclideanLin b := by rfl

@[simp, grind =] theorem crX_succ (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    crX A b (k + 1) = crX A b k + crAlpha A b k • crP A b k := by
  rw [crX_def, crIter_succ, crStep_x]; rfl
@[simp, grind =] theorem crR_succ (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    crR A b (k + 1) = crR A b k - crAlpha A b k • crQ A b k := by
  rw [crR_def, crIter_succ, crStep_r]; rfl
@[simp, grind =] theorem crS_succ (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    crS A b (k + 1) = A.toEuclideanLin (crR A b (k + 1)) := by
  rw [crS_def, crR_def, crIter_succ, crStep_s, crStep_r]
@[simp, grind =] theorem crP_succ (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    crP A b (k + 1) = crR A b (k + 1) + crBeta A b k • crP A b k := by
  change (crIter A b (k + 1)).p =
    (crIter A b (k + 1)).r +
      (crStateRho (crIter A b (k + 1)) / crStateRho (crIter A b k)) • (crIter A b k).p
  rw [crIter_succ, crStep_p]
@[simp, grind =] theorem crQ_succ (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    crQ A b (k + 1) = crS A b (k + 1) + crBeta A b k • crQ A b k := by
  change (crIter A b (k + 1)).q =
    (crIter A b (k + 1)).s +
      (crStateRho (crIter A b (k + 1)) / crStateRho (crIter A b k)) • (crIter A b k).q
  rw [crIter_succ, crStep_q]

/-- Invariants `s_k = A r_k` and `q_k = A p_k` along the `CR` iteration. -/
theorem crIter_aux_eq (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    crS A b k = A.toEuclideanLin (crR A b k) ∧
    crQ A b k = A.toEuclideanLin (crP A b k) := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    have hs' : crS A b (k + 1) = A.toEuclideanLin (crR A b (k + 1)) := crS_succ A b k
    have hq' : crQ A b (k + 1) = A.toEuclideanLin (crP A b (k + 1)) := by
      rw [crQ_succ, crP_succ, map_add, map_smul, hs', ih.2]
    exact ⟨hs', hq'⟩

/-- Exact equivalence between the explicit `CR` iteration and `conjDirIter A b 1` for
symmetric `A`. -/
theorem crIter_eq_conjDirIter {A : Matrix I I ℝ} (hA : A.IsSymm) (b : EuclideanSpace ℝ I)
    (k : ℕ) :
    crX A b k = conjDirX A b 1 k ∧
    crR A b k = conjDirR A b 1 k ∧
    crP A b k = conjDirP A b 1 k ∧
    crRho A b k = conjDirStepRho A b 1 k ∧
    crAlpha A b k = conjDirStepAlpha A b 1 k ∧
    crBeta A b k = conjDirStepBeta A b 1 k := by
  have hnorm : ∀ m, ‖crQ A b m‖ ^ 2 =
      ⟪crP A b m, (A ^ 2).toEuclideanLin (crP A b m)⟫_ℝ := fun m ↦ by
    rw [← real_inner_self_eq_norm_sq, (crIter_aux_eq A b m).2, ← inner_toEuclideanLin_symm hA,
      toEuclideanLin_pow_two_apply]
  have hst : ∀ m, crX A b m = conjDirX A b 1 m ∧
      crR A b m = conjDirR A b 1 m ∧ crP A b m = conjDirP A b 1 m := by
    intro m
    induction m with
    | zero => exact ⟨rfl, rfl, rfl⟩
    | succ m ih =>
      rcases ih with ⟨hx, hr, hp⟩
      have hrho : crRho A b m = conjDirStepRho A b 1 m := by
        rw [crRho_def, (crIter_aux_eq A b m).1, hr, conjDirStepRho_def, conjDirRho_def,
          conjDirR_def, pow_one]
      have hα : crAlpha A b m = conjDirStepAlpha A b 1 m := by
        rw [crAlpha_def, hrho, hnorm, hp, conjDirStepAlpha_def, conjDirAlpha_def,
          conjDirStepRho_def, conjDirP_def]
      have hx' : crX A b (m + 1) = conjDirX A b 1 (m + 1) := by
        rw [crX_succ, conjDirX_succ, hx, hα, hp]
      have hr' : crR A b (m + 1) = conjDirR A b 1 (m + 1) := by
        rw [crR_succ, conjDirR_succ, hr, hα, (crIter_aux_eq A b m).2, hp]
      have hrho' : crRho A b (m + 1) = conjDirStepRho A b 1 (m + 1) := by
        rw [crRho_def, (crIter_aux_eq A b (m + 1)).1, hr', conjDirStepRho_def, conjDirRho_def,
          conjDirR_def, pow_one]
      have hβ : crBeta A b m = conjDirStepBeta A b 1 m := by
        rw [crBeta_def, hrho', hrho, conjDirStepBeta_def, conjDirBeta_def,
          conjDirStepRho_def, conjDirStepRho_def]
      exact ⟨hx', hr', by rw [crP_succ, conjDirP_succ, hr', hβ, hp]⟩
  have h0 := hst k
  have h1 := hst (k + 1)
  have hrho : crRho A b k = conjDirStepRho A b 1 k := by
    rw [crRho_def, (crIter_aux_eq A b k).1, h0.2.1, conjDirStepRho_def, conjDirRho_def,
      conjDirR_def, pow_one]
  have hrho' : crRho A b (k + 1) = conjDirStepRho A b 1 (k + 1) := by
    rw [crRho_def, (crIter_aux_eq A b (k + 1)).1, h1.2.1, conjDirStepRho_def, conjDirRho_def,
      conjDirR_def, pow_one]
  have hα : crAlpha A b k = conjDirStepAlpha A b 1 k := by
    rw [crAlpha_def, hrho, hnorm, h0.2.2, conjDirStepAlpha_def, conjDirAlpha_def,
      conjDirStepRho_def, conjDirP_def]
  have hβ : crBeta A b k = conjDirStepBeta A b 1 k := by
    rw [crBeta_def, hrho', hrho, conjDirStepBeta_def, conjDirBeta_def,
      conjDirStepRho_def, conjDirStepRho_def]
  exact ⟨h0.1, h0.2.1, h0.2.2, hrho, hα, hβ⟩

end CRAlgorithm

end Papers.arxiv_2310_01757
