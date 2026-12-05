module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Colin Cros, Pierre-Olivier Amblard,
   Christophe Prieur, Jean-François Da Rocha, "Optimality of Split Covariance Intersection
   Fusion", arXiv:2307.14741, https://arxiv.org/abs/2307.14741. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_14741.MatrixCalculus
public import Papers.arxiv_2307_14741.Model
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Split Covariance Intersection Differential Calculus, Concavity, and Correlation Admissibility

This module develops the differential calculus and structural properties of the Split Covariance
Intersection (SCI) precision and covariance bound families (`arXiv:2307.14741`, Sections 4 and 7).

## Main declarations

* `Papers.arxiv_2307_14741.sciPrecisionDeriv`,
  `Papers.arxiv_2307_14741.sciPrecisionSecondDeriv`: first and second derivatives of
  `sciPrecision` with respect to `ω`, together with symmetry and endpoint identities.
* `Papers.arxiv_2307_14741.hasDerivAt_sciPrecision_of_det_ne_zero`,
  `Papers.arxiv_2307_14741.hasDerivAt_sciPrecisionDeriv_of_det_ne_zero`,
  `Papers.arxiv_2307_14741.contDiffOn_sciPrecision_of_posDef`,
  `Papers.arxiv_2307_14741.contDiffOn_sciPrecisionDeriv_of_posDef`,
  `Papers.arxiv_2307_14741.continuousOn_sciPrecisionSecondDeriv_of_posDef`: derivatives and
  `C^∞` smoothness of the SCI precision family on positive-definite parameter sets.
* `Papers.arxiv_2307_14741.sciBoundDeriv`, `Papers.arxiv_2307_14741.sciBoundSecondDeriv`,
  `Papers.arxiv_2307_14741.hasDerivAt_sciBound`,
  `Papers.arxiv_2307_14741.hasDerivAt_sciBoundDeriv`: first and second derivatives of
  `sciBound`.
* `Papers.arxiv_2307_14741.sciPrecisionSecondDeriv_negDef`: strict negative definiteness of
  `sciPrecisionSecondDeriv` on `[0, 1]` for positive-definite `(P_A, Q_A, P_B, Q_B)`.
* `Papers.arxiv_2307_14741.exists_pos_Ioo_sciPrecision_calculus`,
  `Papers.arxiv_2307_14741.exists_pos_Ioo_sciPrecision_contDiffOn`: extension of positivity,
  differentiability, smoothness, and negative second derivative to an open interval `(-ε, 1 + ε)`.
* `Papers.arxiv_2307_14741.strictConcaveOn_dotProduct_sciPrecision`,
  `Papers.arxiv_2307_14741.strictAntiOn_dotProduct_sciPrecisionDeriv`,
  `Papers.arxiv_2307_14741.sciPrecisionDeriv_trichotomy`: strict concavity of `ω ↦ xᵀ H_SCI(ω) x`,
  strict monotonicity of its derivative, and the three-case maximizer trichotomy.
* `Papers.arxiv_2307_14741.sqrt_mul_mul_sqrt_mem_admissibleSplit`,
  `Papers.arxiv_2307_14741.cfcSqrt_mul_mul_cfcSqrt_mem_admissibleSplit`: split admissibility of
  square-root correlation sandwiches `S_A Ω S_B` for `Ωᵀ Ω ≤ 1`.
* `Papers.arxiv_2307_14741.sciBoundSecondDeriv_posDef`: positive definiteness of
  `sciBoundSecondDeriv` on `[0, 1]`.

## Source correspondence

* Section 4, eqs. (22a)–(23): `sciPrecisionDeriv`, `sciPrecisionSecondDeriv`,
  `sciPrecisionDeriv_zero`, `sciPrecisionDeriv_one`.
* Section 4, Lemma `lem: Concavity`: `sciPrecisionSecondDeriv_negDef`,
  `strictConcaveOn_dotProduct_sciPrecision`, `strictAntiOn_dotProduct_sciPrecisionDeriv`,
  `sciPrecisionDeriv_trichotomy`.
* Section 4, Lemma `lem: Correlation matrices`: `sqrt_mul_mul_sqrt_mem_admissibleSplit`,
  `cfcSqrt_mul_mul_cfcSqrt_mem_admissibleSplit`.
* Section 7, Lemma `lem: Convexity Trace` (second derivative of `B_SCI`): `sciBoundDeriv`,
  `sciBoundSecondDeriv`, `hasDerivAt_sciBound`, `hasDerivAt_sciBoundDeriv`,
  `sciBoundSecondDeriv_posDef`.

## Formalization Notes

* In `cros_optimality_2023.tex` (`arXiv:2307.14741`, Section 4, eq. (22b)), the second term of
  `H_SCI'(ω)` is printed as `B(ω) P_B B(1 - ω)` instead of `B(1 - ω) P_B B(1 - ω)`. Even for
  `P_A = P_B = Q_A = Q_B = 1` on `Fin 2` at `ω = 0`, the printed expression yields `1 - 1/2 = 1/2`
  rather than the true derivative `1 - 1/4 = 3/4` (`sciPrecisionDeriv_ne_printed_asym_witness`);
  the paper itself uses the corrected form `B(1) P_B B(1)` at `ω = 0` later in Section 4.
  `sciPrecisionDeriv` formalizes the exact derivative `B(1 - ω) P_B B(1 - ω)`.
-/

@[expose] public section

namespace Papers.arxiv_2307_14741

open Filter Matrix Topology
open scoped MatrixOrder

noncomputable section

section PrecisionDerivatives

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private lemma isSymm_mul_mul_same {A P : Matrix ι ι ℝ} (hA : A.IsSymm) (hP : P.IsSymm) :
    (A * P * A).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hA.eq, hP.eq, Matrix.mul_assoc]

/-- First derivative `H_SCI'(ω) = A(ω) P_A A(ω) - B(1 - ω) P_B B(1 - ω)` of the SCI precision
matrix `sciPrecision P_A Q_A P_B Q_B ω` with respect to `ω`. -/
def sciPrecisionDeriv (P_A Q_A P_B Q_B : Matrix ι ι ℝ) (ω : ℝ) : Matrix ι ι ℝ :=
  sciA P_A Q_A ω * P_A * sciA P_A Q_A ω -
    sciB P_B Q_B (1 - ω) * P_B * sciB P_B Q_B (1 - ω)

theorem sciPrecisionDeriv_def (P_A Q_A P_B Q_B : Matrix ι ι ℝ) (ω : ℝ) :
    sciPrecisionDeriv P_A Q_A P_B Q_B ω =
      sciA P_A Q_A ω * P_A * sciA P_A Q_A ω -
        sciB P_B Q_B (1 - ω) * P_B * sciB P_B Q_B (1 - ω) := rfl

/-- Symmetry of `sciPrecisionDeriv` when `P_A, Q_A, P_B, Q_B` are symmetric. -/
theorem sciPrecisionDeriv_isSymm {P_A Q_A P_B Q_B : Matrix ι ι ℝ}
    (hPA : P_A.IsSymm) (hQA : Q_A.IsSymm) (hPB : P_B.IsSymm) (hQB : Q_B.IsSymm)
    (ω : ℝ) : (sciPrecisionDeriv P_A Q_A P_B Q_B ω).IsSymm := by
  rw [sciPrecisionDeriv_def]
  exact (isSymm_mul_mul_same (sciA_isSymm hPA hQA ω) hPA).sub
    (isSymm_mul_mul_same (sciB_isSymm hPB hQB (1 - ω)) hPB)

/-- Endpoint evaluation of `sciPrecisionDeriv` at `ω = 0`. -/
theorem sciPrecisionDeriv_zero {P_A Q_A P_B Q_B : Matrix ι ι ℝ} (hPA : IsUnit P_A) :
    sciPrecisionDeriv P_A Q_A P_B Q_B 0 =
      P_A⁻¹ - (P_B + Q_B)⁻¹ * P_B * (P_B + Q_B)⁻¹ := by
  rw [sciPrecisionDeriv_def, sciA_zero, sub_zero, sciB_one,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hPA), Matrix.one_mul]

/-- Endpoint evaluation of `sciPrecisionDeriv` at `ω = 1`. -/
theorem sciPrecisionDeriv_one {P_A Q_A P_B Q_B : Matrix ι ι ℝ} (hPB : IsUnit P_B) :
    sciPrecisionDeriv P_A Q_A P_B Q_B 1 =
      (P_A + Q_A)⁻¹ * P_A * (P_A + Q_A)⁻¹ - P_B⁻¹ := by
  rw [sciPrecisionDeriv_def, sub_self, sciA_one, sciB_zero,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hPB), Matrix.one_mul]

/-- Second derivative `H_SCI''(ω)` of the SCI precision matrix `sciPrecision P_A Q_A P_B Q_B ω`
with respect to `ω`. -/
def sciPrecisionSecondDeriv (P_A Q_A P_B Q_B : Matrix ι ι ℝ) (ω : ℝ) : Matrix ι ι ℝ :=
  -(sciA P_A Q_A ω * (Q_A * sciA P_A Q_A ω * P_A + P_A * sciA P_A Q_A ω * Q_A) *
      sciA P_A Q_A ω) -
    sciB P_B Q_B (1 - ω) *
        (Q_B * sciB P_B Q_B (1 - ω) * P_B + P_B * sciB P_B Q_B (1 - ω) * Q_B) *
      sciB P_B Q_B (1 - ω)

theorem sciPrecisionSecondDeriv_def (P_A Q_A P_B Q_B : Matrix ι ι ℝ) (ω : ℝ) :
    sciPrecisionSecondDeriv P_A Q_A P_B Q_B ω =
      -(sciA P_A Q_A ω * (Q_A * sciA P_A Q_A ω * P_A + P_A * sciA P_A Q_A ω * Q_A) *
          sciA P_A Q_A ω) -
        sciB P_B Q_B (1 - ω) *
            (Q_B * sciB P_B Q_B (1 - ω) * P_B + P_B * sciB P_B Q_B (1 - ω) * Q_B) *
          sciB P_B Q_B (1 - ω) := rfl

omit [DecidableEq ι] in
private lemma isSymm_sandwich_add {A P Q : Matrix ι ι ℝ}
    (hA : A.IsSymm) (hP : P.IsSymm) (hQ : Q.IsSymm) :
    (Q * A * P + P * A * Q).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_mul, hA.eq, hP.eq, hQ.eq, add_comm]
  simp only [Matrix.mul_assoc]

/-- Symmetry of `sciPrecisionSecondDeriv` when `P_A, Q_A, P_B, Q_B` are symmetric. -/
theorem sciPrecisionSecondDeriv_isSymm {P_A Q_A P_B Q_B : Matrix ι ι ℝ}
    (hPA : P_A.IsSymm) (hQA : Q_A.IsSymm) (hPB : P_B.IsSymm) (hQB : Q_B.IsSymm)
    (ω : ℝ) : (sciPrecisionSecondDeriv P_A Q_A P_B Q_B ω).IsSymm := by
  rw [sciPrecisionSecondDeriv_def]
  have h1 := isSymm_mul_mul_same (sciA_isSymm hPA hQA ω)
    (isSymm_sandwich_add (sciA_isSymm hPA hQA ω) hPA hQA)
  have h2 := isSymm_mul_mul_same (sciB_isSymm hPB hQB (1 - ω))
    (isSymm_sandwich_add (sciB_isSymm hPB hQB (1 - ω)) hPB hQB)
  exact h1.neg.sub h2

/-- Witness on positive-definite `2 × 2` matrices showing that the true derivative
`sciPrecisionDeriv` at `ω = 0` differs from the mismatched-argument formula `B(0) P_B B(1)`. -/
theorem sciPrecisionDeriv_ne_printed_asym_witness :
    let I : Matrix (Fin 2) (Fin 2) ℝ := 1
    I.PosDef ∧
      sciPrecisionDeriv I I I I 0 ≠ sciA I I 0 * I * sciA I I 0 - sciB I I 0 * I * sciB I I 1 := by
  intro I
  refine ⟨Matrix.PosDef.one, ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
  have h2inv :
      ((I + I)⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) = (2⁻¹ : ℝ) • I := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;> simp [I] <;> norm_num
  rw [sciPrecisionDeriv_zero isUnit_one, sciA_zero, sciB_zero, sciB_one, h2inv] at h00
  simp only [I, inv_one, Matrix.mul_one, Matrix.one_mul, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul] at h00
  norm_num at h00

end PrecisionDerivatives

section DifferentiationAndSmoothness

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- First derivative of `sciPrecision` at `ω` whenever `P_A + ω • Q_A` and `P_B + (1 - ω) • Q_B`
are invertible. -/
theorem hasDerivAt_sciPrecision_of_det_ne_zero
    {P_A Q_A P_B Q_B : Matrix ι ι ℝ} {ω : ℝ}
    (hA : (P_A + ω • Q_A).det ≠ 0) (hB : (P_B + (1 - ω) • Q_B).det ≠ 0) :
    HasDerivAt (sciPrecision P_A Q_A P_B Q_B)
      (sciPrecisionDeriv P_A Q_A P_B Q_B ω) ω := by
  have hfun : sciPrecision P_A Q_A P_B Q_B =
      fun t ↦ t • (P_A + t • Q_A)⁻¹ + (1 - t) • (P_B + (1 - t) • Q_B)⁻¹ := by
    funext t
    rw [sciPrecision_def, sciA_def, sciB_def]
  have h1 := hasDerivAt_smul_affine_inv hA
  have h2 := hasDerivAt_one_sub_smul_affine_inv hB
  have hsum := hasDerivAt_matrix_add h1 h2
  have heq : (P_A + ω • Q_A)⁻¹ * P_A * (P_A + ω • Q_A)⁻¹ +
      -((P_B + (1 - ω) • Q_B)⁻¹ * P_B * (P_B + (1 - ω) • Q_B)⁻¹) =
      sciPrecisionDeriv P_A Q_A P_B Q_B ω := by
    rw [sciPrecisionDeriv_def, sciA_def, sciB_def]
    abel
  rw [hfun]
  exact heq ▸ hsum

/-- First derivative of `sciPrecisionDeriv` at `ω` whenever `P_A + ω • Q_A` and
`P_B + (1 - ω) • Q_B` are invertible. -/
theorem hasDerivAt_sciPrecisionDeriv_of_det_ne_zero
    {P_A Q_A P_B Q_B : Matrix ι ι ℝ} {ω : ℝ}
    (hA : (P_A + ω • Q_A).det ≠ 0) (hB : (P_B + (1 - ω) • Q_B).det ≠ 0) :
    HasDerivAt (sciPrecisionDeriv P_A Q_A P_B Q_B)
      (sciPrecisionSecondDeriv P_A Q_A P_B Q_B ω) ω := by
  have hfun : sciPrecisionDeriv P_A Q_A P_B Q_B =
      fun t ↦ (P_A + t • Q_A)⁻¹ * P_A * (P_A + t • Q_A)⁻¹ -
        (P_B + (1 - t) • Q_B)⁻¹ * P_B * (P_B + (1 - t) • Q_B)⁻¹ := by
    funext t
    rw [sciPrecisionDeriv_def, sciA_def, sciB_def]
  have h1 := hasDerivAt_affine_inv_mul_mul_affine_inv hA
  have h2 := hasDerivAt_affine_one_sub_inv_mul_mul_affine_one_sub_inv hB
  have hdiff := hasDerivAt_matrix_sub h1 h2
  have heq : -( (P_A + ω • Q_A)⁻¹ * (Q_A * (P_A + ω • Q_A)⁻¹ * P_A +
      P_A * (P_A + ω • Q_A)⁻¹ * Q_A) * (P_A + ω • Q_A)⁻¹ ) -
      (P_B + (1 - ω) • Q_B)⁻¹ * (Q_B * (P_B + (1 - ω) • Q_B)⁻¹ * P_B +
        P_B * (P_B + (1 - ω) • Q_B)⁻¹ * Q_B) * (P_B + (1 - ω) • Q_B)⁻¹ =
      sciPrecisionSecondDeriv P_A Q_A P_B Q_B ω := by
    rw [sciPrecisionSecondDeriv_def, sciA_def, sciB_def]
  rw [hfun]
  exact heq ▸ hdiff

/-- First derivative `B_SCI'(ω) = -B_SCI(ω) H_SCI'(ω) B_SCI(ω)` of `sciBound`. -/
def sciBoundDeriv (P_A Q_A P_B Q_B : Matrix ι ι ℝ) (ω : ℝ) : Matrix ι ι ℝ :=
  -(sciBound P_A Q_A P_B Q_B ω * sciPrecisionDeriv P_A Q_A P_B Q_B ω *
      sciBound P_A Q_A P_B Q_B ω)

theorem sciBoundDeriv_def (P_A Q_A P_B Q_B : Matrix ι ι ℝ) (ω : ℝ) :
    sciBoundDeriv P_A Q_A P_B Q_B ω =
      -(sciBound P_A Q_A P_B Q_B ω * sciPrecisionDeriv P_A Q_A P_B Q_B ω *
          sciBound P_A Q_A P_B Q_B ω) := rfl

/-- Symmetry of `sciBoundDeriv` when `P_A, Q_A, P_B, Q_B` are symmetric. -/
theorem sciBoundDeriv_isSymm {P_A Q_A P_B Q_B : Matrix ι ι ℝ}
    (hPA : P_A.IsSymm) (hQA : Q_A.IsSymm) (hPB : P_B.IsSymm) (hQB : Q_B.IsSymm)
    (ω : ℝ) : (sciBoundDeriv P_A Q_A P_B Q_B ω).IsSymm := by
  rw [sciBoundDeriv_def]
  have hB : (sciBound P_A Q_A P_B Q_B ω).IsSymm := by
    rw [sciBound_def]
    exact (sciPrecision_isSymm hPA hQA hPB hQB ω).inv
  exact (isSymm_mul_mul_same hB (sciPrecisionDeriv_isSymm hPA hQA hPB hQB ω)).neg

/-- Second derivative
`B_SCI''(ω) = 2 B_SCI(ω) H_SCI'(ω) B_SCI(ω) H_SCI'(ω) B_SCI(ω) - B_SCI(ω) H_SCI''(ω) B_SCI(ω)`
of `sciBound`. -/
def sciBoundSecondDeriv (P_A Q_A P_B Q_B : Matrix ι ι ℝ) (ω : ℝ) : Matrix ι ι ℝ :=
  2 • (sciBound P_A Q_A P_B Q_B ω * sciPrecisionDeriv P_A Q_A P_B Q_B ω *
      sciBound P_A Q_A P_B Q_B ω * sciPrecisionDeriv P_A Q_A P_B Q_B ω *
      sciBound P_A Q_A P_B Q_B ω) -
    sciBound P_A Q_A P_B Q_B ω * sciPrecisionSecondDeriv P_A Q_A P_B Q_B ω *
      sciBound P_A Q_A P_B Q_B ω

theorem sciBoundSecondDeriv_def (P_A Q_A P_B Q_B : Matrix ι ι ℝ) (ω : ℝ) :
    sciBoundSecondDeriv P_A Q_A P_B Q_B ω =
      2 • (sciBound P_A Q_A P_B Q_B ω * sciPrecisionDeriv P_A Q_A P_B Q_B ω *
          sciBound P_A Q_A P_B Q_B ω * sciPrecisionDeriv P_A Q_A P_B Q_B ω *
          sciBound P_A Q_A P_B Q_B ω) -
        sciBound P_A Q_A P_B Q_B ω * sciPrecisionSecondDeriv P_A Q_A P_B Q_B ω *
          sciBound P_A Q_A P_B Q_B ω := rfl

/-- Symmetry of `sciBoundSecondDeriv` when `P_A, Q_A, P_B, Q_B` are symmetric. -/
theorem sciBoundSecondDeriv_isSymm {P_A Q_A P_B Q_B : Matrix ι ι ℝ}
    (hPA : P_A.IsSymm) (hQA : Q_A.IsSymm) (hPB : P_B.IsSymm) (hQB : Q_B.IsSymm)
    (ω : ℝ) : (sciBoundSecondDeriv P_A Q_A P_B Q_B ω).IsSymm := by
  rw [sciBoundSecondDeriv_def]
  have hB : (sciBound P_A Q_A P_B Q_B ω).IsSymm := by
    rw [sciBound_def]
    exact (sciPrecision_isSymm hPA hQA hPB hQB ω).inv
  have hH' := sciPrecisionDeriv_isSymm hPA hQA hPB hQB ω
  have hH'' := sciPrecisionSecondDeriv_isSymm hPA hQA hPB hQB ω
  have h5 : (sciBound P_A Q_A P_B Q_B ω * sciPrecisionDeriv P_A Q_A P_B Q_B ω *
      sciBound P_A Q_A P_B Q_B ω * sciPrecisionDeriv P_A Q_A P_B Q_B ω *
      sciBound P_A Q_A P_B Q_B ω).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_mul, hB.eq, hH'.eq]
    simp only [Matrix.mul_assoc]
  rw [two_smul]
  exact (h5.add h5).sub (isSymm_mul_mul_same hB hH'')

/-- First derivative of `sciBound` at `ω` when `P_A + ω • Q_A`, `P_B + (1 - ω) • Q_B`, and
`sciPrecision P_A Q_A P_B Q_B ω` are invertible. -/
theorem hasDerivAt_sciBound
    {P_A Q_A P_B Q_B : Matrix ι ι ℝ} {ω : ℝ}
    (hA : (P_A + ω • Q_A).det ≠ 0) (hB : (P_B + (1 - ω) • Q_B).det ≠ 0)
    (hH : (sciPrecision P_A Q_A P_B Q_B ω).det ≠ 0) :
    HasDerivAt (sciBound P_A Q_A P_B Q_B) (sciBoundDeriv P_A Q_A P_B Q_B ω) ω := by
  have hfun : sciBound P_A Q_A P_B Q_B = fun t ↦ (sciPrecision P_A Q_A P_B Q_B t)⁻¹ := by
    funext t
    rw [sciBound_def]
  have hderiv := hasDerivAt_matrix_inv (hasDerivAt_sciPrecision_of_det_ne_zero hA hB) hH
  have heq : -((sciPrecision P_A Q_A P_B Q_B ω)⁻¹ * sciPrecisionDeriv P_A Q_A P_B Q_B ω *
      (sciPrecision P_A Q_A P_B Q_B ω)⁻¹) = sciBoundDeriv P_A Q_A P_B Q_B ω := by
    rw [sciBoundDeriv_def, sciBound_def]
  rw [hfun]
  exact heq ▸ hderiv

/-- Second-order `HasDerivAt` for `sciBoundDeriv` at `ω` when `P_A + ω • Q_A`,
`P_B + (1 - ω) • Q_B`, and `sciPrecision P_A Q_A P_B Q_B ω` are invertible. -/
theorem hasDerivAt_sciBoundDeriv
    {P_A Q_A P_B Q_B : Matrix ι ι ℝ} {ω : ℝ}
    (hA : (P_A + ω • Q_A).det ≠ 0) (hB : (P_B + (1 - ω) • Q_B).det ≠ 0)
    (hH : (sciPrecision P_A Q_A P_B Q_B ω).det ≠ 0) :
    HasDerivAt (sciBoundDeriv P_A Q_A P_B Q_B)
      (sciBoundSecondDeriv P_A Q_A P_B Q_B ω) ω := by
  have hfun : sciBoundDeriv P_A Q_A P_B Q_B =
      fun t ↦ -((sciPrecision P_A Q_A P_B Q_B t)⁻¹ * sciPrecisionDeriv P_A Q_A P_B Q_B t *
        (sciPrecision P_A Q_A P_B Q_B t)⁻¹) := by
    funext t
    rw [sciBoundDeriv_def, sciBound_def]
  have hderiv := hasDerivAt_matrix_inv_second (hasDerivAt_sciPrecision_of_det_ne_zero hA hB)
    (hasDerivAt_sciPrecisionDeriv_of_det_ne_zero hA hB) hH
  have heq :
      2 • ((sciPrecision P_A Q_A P_B Q_B ω)⁻¹ * sciPrecisionDeriv P_A Q_A P_B Q_B ω *
          (sciPrecision P_A Q_A P_B Q_B ω)⁻¹ * sciPrecisionDeriv P_A Q_A P_B Q_B ω *
          (sciPrecision P_A Q_A P_B Q_B ω)⁻¹) -
        (sciPrecision P_A Q_A P_B Q_B ω)⁻¹ * sciPrecisionSecondDeriv P_A Q_A P_B Q_B ω *
          (sciPrecision P_A Q_A P_B Q_B ω)⁻¹ =
      sciBoundSecondDeriv P_A Q_A P_B Q_B ω := by
    rw [sciBoundSecondDeriv_def, sciBound_def]
  rw [hfun]
  exact heq ▸ hderiv

section Smoothness

open scoped ContDiff Matrix.Norms.Elementwise

private lemma contDiffOn_sciA_of_posDef
    {P_A Q_A : Matrix ι ι ℝ} {s : Set ℝ}
    (hA : ∀ w ∈ s, (P_A + w • Q_A).PosDef) :
    ContDiffOn ℝ ⊤ (sciA P_A Q_A) s := by
  have hfun : sciA P_A Q_A = fun w ↦ (P_A + w • Q_A)⁻¹ := by
    funext w
    rw [sciA_def]
  rw [hfun]
  exact contDiffOn_matrix_inv
    (contDiffOn_const.add (contDiffOn_id.smul contDiffOn_const))
    fun w hw ↦ (hA w hw).det_pos.ne'

private lemma contDiffOn_sciB_one_sub_of_posDef
    {P_B Q_B : Matrix ι ι ℝ} {s : Set ℝ}
    (hB : ∀ w ∈ s, (P_B + (1 - w) • Q_B).PosDef) :
    ContDiffOn ℝ ⊤ (fun w ↦ sciB P_B Q_B (1 - w)) s := by
  have hfun : (fun w ↦ sciB P_B Q_B (1 - w)) = fun w ↦ (P_B + (1 - w) • Q_B)⁻¹ := by
    funext w
    rw [sciB_def]
  rw [hfun]
  exact contDiffOn_matrix_inv
    (contDiffOn_const.add ((contDiffOn_const.sub contDiffOn_id).smul contDiffOn_const))
    fun w hw ↦ (hB w hw).det_pos.ne'

/-- Smoothness (`C^∞` in the elementwise norm) of `sciPrecision` on any parameter set where both
affine pencils remain positive definite. -/
theorem contDiffOn_sciPrecision_of_posDef
    {P_A Q_A P_B Q_B : Matrix ι ι ℝ} {s : Set ℝ}
    (hA : ∀ w ∈ s, (P_A + w • Q_A).PosDef)
    (hB : ∀ w ∈ s, (P_B + (1 - w) • Q_B).PosDef) :
    ContDiffOn ℝ ⊤ (sciPrecision P_A Q_A P_B Q_B) s := by
  have hfun : sciPrecision P_A Q_A P_B Q_B =
      fun w ↦ w • sciA P_A Q_A w + (1 - w) • sciB P_B Q_B (1 - w) := by
    funext w
    rw [sciPrecision_def]
  rw [hfun]
  exact (contDiffOn_id.smul (contDiffOn_sciA_of_posDef hA)).add
    ((contDiffOn_const.sub contDiffOn_id).smul (contDiffOn_sciB_one_sub_of_posDef hB))

/-- Smoothness (`C^∞` in the elementwise norm) of `sciPrecisionDeriv` on any parameter set where
both affine pencils remain positive definite. -/
theorem contDiffOn_sciPrecisionDeriv_of_posDef
    {P_A Q_A P_B Q_B : Matrix ι ι ℝ} {s : Set ℝ}
    (hA : ∀ w ∈ s, (P_A + w • Q_A).PosDef)
    (hB : ∀ w ∈ s, (P_B + (1 - w) • Q_B).PosDef) :
    ContDiffOn ℝ ⊤ (sciPrecisionDeriv P_A Q_A P_B Q_B) s := by
  have hfun : sciPrecisionDeriv P_A Q_A P_B Q_B =
      fun w ↦ sciA P_A Q_A w * P_A * sciA P_A Q_A w -
        sciB P_B Q_B (1 - w) * P_B * sciB P_B Q_B (1 - w) := by
    funext w
    rw [sciPrecisionDeriv_def]
  rw [hfun]
  have hAs := contDiffOn_sciA_of_posDef hA
  have hBs := contDiffOn_sciB_one_sub_of_posDef hB
  exact (contDiffOn_matrix_mul (contDiffOn_matrix_mul hAs contDiffOn_const) hAs).sub
    (contDiffOn_matrix_mul (contDiffOn_matrix_mul hBs contDiffOn_const) hBs)

/-- Smoothness (`C^∞` in the elementwise norm) of `sciPrecisionSecondDeriv` on any parameter set
where both affine pencils remain positive definite. -/
theorem contDiffOn_sciPrecisionSecondDeriv_of_posDef
    {P_A Q_A P_B Q_B : Matrix ι ι ℝ} {s : Set ℝ}
    (hA : ∀ w ∈ s, (P_A + w • Q_A).PosDef)
    (hB : ∀ w ∈ s, (P_B + (1 - w) • Q_B).PosDef) :
    ContDiffOn ℝ ⊤ (sciPrecisionSecondDeriv P_A Q_A P_B Q_B) s := by
  have hfun : sciPrecisionSecondDeriv P_A Q_A P_B Q_B =
      fun w ↦ -(sciA P_A Q_A w * (Q_A * sciA P_A Q_A w * P_A +
          P_A * sciA P_A Q_A w * Q_A) * sciA P_A Q_A w) -
        sciB P_B Q_B (1 - w) *
            (Q_B * sciB P_B Q_B (1 - w) * P_B + P_B * sciB P_B Q_B (1 - w) * Q_B) *
          sciB P_B Q_B (1 - w) := by
    funext w
    rw [sciPrecisionSecondDeriv_def]
  rw [hfun]
  have hAs := contDiffOn_sciA_of_posDef hA
  have hBs := contDiffOn_sciB_one_sub_of_posDef hB
  have hmidA := (contDiffOn_matrix_mul
    (contDiffOn_matrix_mul (contDiffOn_const (c := Q_A)) hAs)
    (contDiffOn_const (c := P_A))).add
    (contDiffOn_matrix_mul
      (contDiffOn_matrix_mul (contDiffOn_const (c := P_A)) hAs)
      (contDiffOn_const (c := Q_A)))
  have hmidB := (contDiffOn_matrix_mul
    (contDiffOn_matrix_mul (contDiffOn_const (c := Q_B)) hBs)
    (contDiffOn_const (c := P_B))).add
    (contDiffOn_matrix_mul
      (contDiffOn_matrix_mul (contDiffOn_const (c := P_B)) hBs)
      (contDiffOn_const (c := Q_B)))
  exact (contDiffOn_matrix_mul (contDiffOn_matrix_mul hAs hmidA) hAs).neg.sub
    (contDiffOn_matrix_mul (contDiffOn_matrix_mul hBs hmidB) hBs)

end Smoothness

/-- Continuity of `sciPrecisionSecondDeriv` on any parameter set where both affine pencils remain
positive definite. -/
theorem continuousOn_sciPrecisionSecondDeriv_of_posDef
    {P_A Q_A P_B Q_B : Matrix ι ι ℝ} {s : Set ℝ}
    (hA : ∀ w ∈ s, (P_A + w • Q_A).PosDef)
    (hB : ∀ w ∈ s, (P_B + (1 - w) • Q_B).PosDef) :
    ContinuousOn (sciPrecisionSecondDeriv P_A Q_A P_B Q_B) s := by
  open scoped Matrix.Norms.Elementwise in
  have hcd := (contDiffOn_sciPrecisionSecondDeriv_of_posDef hA hB).continuousOn
  exact continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
    (continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn hcd)

end DifferentiationAndSmoothness

section ConcavityAndTrichotomy

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Negative definiteness of `sciPrecisionSecondDeriv` on `[0, 1]` when `P_A, Q_A, P_B, Q_B` are
positive definite. -/
theorem sciPrecisionSecondDeriv_negDef {P_A Q_A P_B Q_B : Matrix ι ι ℝ}
    (hPA : P_A.PosDef) (hQA : Q_A.PosDef) (hPB : P_B.PosDef) (hQB : Q_B.PosDef)
    {ω : ℝ} (hω : ω ∈ Set.Icc 0 1) :
    (-sciPrecisionSecondDeriv P_A Q_A P_B Q_B ω).PosDef := by
  rw [sciPrecisionSecondDeriv_def, sciA_def, sciB_def]
  have hA := posDef_inv_mul_add_mul_inv hPA hQA hω.1
  have hB := posDef_inv_mul_add_mul_inv hPB hQB (sub_nonneg.mpr hω.2)
  have hsum : -( -( (P_A + ω • Q_A)⁻¹ *
      (Q_A * (P_A + ω • Q_A)⁻¹ * P_A + P_A * (P_A + ω • Q_A)⁻¹ * Q_A) *
      (P_A + ω • Q_A)⁻¹ ) -
      (P_B + (1 - ω) • Q_B)⁻¹ *
        (Q_B * (P_B + (1 - ω) • Q_B)⁻¹ * P_B + P_B * (P_B + (1 - ω) • Q_B)⁻¹ * Q_B) *
        (P_B + (1 - ω) • Q_B)⁻¹ ) =
      (P_A + ω • Q_A)⁻¹ *
        (Q_A * (P_A + ω • Q_A)⁻¹ * P_A + P_A * (P_A + ω • Q_A)⁻¹ * Q_A) *
        (P_A + ω • Q_A)⁻¹ +
      (P_B + (1 - ω) • Q_B)⁻¹ *
        (Q_B * (P_B + (1 - ω) • Q_B)⁻¹ * P_B + P_B * (P_B + (1 - ω) • Q_B)⁻¹ * Q_B) *
        (P_B + (1 - ω) • Q_B)⁻¹ := by abel
  rw [hsum]
  exact hA.add hB

omit [Fintype ι] [DecidableEq ι] in
private lemma exists_pos_Ioo_posDef_of_continuousOn [Finite ι]
    {M : ℝ → Matrix ι ι ℝ} {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hcont : ContinuousOn M (Set.Ioo (-ε₀) (1 + ε₀)))
    (hsymm : ∀ w, (M w).IsSymm)
    (hIcc : ∀ w ∈ Set.Icc 0 1, (M w).PosDef) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₀ ∧ ∀ w ∈ Set.Ioo (-ε) (1 + ε), (M w).PosDef := by
  let r : ℝ → ℝ := fun w ↦ max (-ε₀ / 2) (min (1 + ε₀ / 2) w)
  have hr_mem : ∀ w : ℝ, r w ∈ Set.Ioo (-ε₀) (1 + ε₀) := fun w ↦ by
    refine ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _), ?_⟩
    exact max_lt (by linarith) (lt_of_le_of_lt (min_le_left _ _) (by linarith))
  have hr_eq : ∀ w ∈ Set.Ioo (-ε₀ / 2) (1 + ε₀ / 2), r w = w := fun w hw ↦ by
    dsimp only [r]
    rw [min_eq_right hw.2.le, max_eq_right hw.1.le]
  have hcont_r : Continuous (fun w ↦ M (r w)) :=
    hcont.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hr_mem
  have hopen : IsOpen {w : ℝ | (M (r w)).PosDef} :=
    isOpen_setOf_posDef_of_continuous_isSymm hcont_r fun w ↦ hsymm (r w)
  have h0 : (0 : ℝ) ∈ {w : ℝ | (M (r w)).PosDef} := by
    rw [Set.mem_ofPred_eq, hr_eq 0 ⟨by linarith, by linarith⟩]
    exact hIcc 0 ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ {w : ℝ | (M (r w)).PosDef} := by
    rw [Set.mem_ofPred_eq, hr_eq 1 ⟨by linarith, by linarith⟩]
    exact hIcc 1 ⟨zero_le_one, le_rfl⟩
  obtain ⟨δ₀, hδ₀, hball0⟩ := Metric.isOpen_iff.mp hopen 0 h0
  obtain ⟨δ₁, hδ₁, hball1⟩ := Metric.isOpen_iff.mp hopen 1 h1
  let ε : ℝ := min (ε₀ / 2) (min δ₀ δ₁)
  refine ⟨ε, lt_min (half_pos hε₀) (lt_min hδ₀ hδ₁),
    (min_le_left _ _).trans (half_le_self hε₀.le), fun w hw ↦ ?_⟩
  have hε_half : ε ≤ ε₀ / 2 := min_le_left _ _
  have hε_δ0 : ε ≤ δ₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hε_δ1 : ε ≤ δ₁ := (min_le_right _ _).trans (min_le_right _ _)
  have hrw : r w = w := hr_eq w ⟨by linarith [hw.1], by linarith [hw.2]⟩
  rcases le_or_gt w 0 with hw0 | hw0
  · have hmem : w ∈ Metric.ball (0 : ℝ) δ₀ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [hw.1], by linarith⟩
    simpa [hrw] using hball0 hmem
  · rcases le_or_gt w 1 with hw1 | hw1
    · exact hIcc w ⟨hw0.le, hw1⟩
    · have hmem : w ∈ Metric.ball (1 : ℝ) δ₁ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith, by linarith [hw.2]⟩
      simpa [hrw] using hball1 hmem

/-- Existence of an open neighborhood `(-ε, 1 + ε)` of `[0, 1]` on which both affine pencils,
`sciPrecision`, and `-sciPrecisionSecondDeriv` remain positive definite and `sciPrecision` is
twice differentiable. -/
theorem exists_pos_Ioo_sciPrecision_calculus {P_A Q_A P_B Q_B : Matrix ι ι ℝ}
    (hPA : P_A.PosDef) (hQA : Q_A.PosDef) (hPB : P_B.PosDef) (hQB : Q_B.PosDef) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w ∈ Set.Ioo (-ε) (1 + ε),
      (P_A + w • Q_A).PosDef ∧
      (P_B + (1 - w) • Q_B).PosDef ∧
      (sciPrecision P_A Q_A P_B Q_B w).PosDef ∧
      HasDerivAt (sciPrecision P_A Q_A P_B Q_B) (sciPrecisionDeriv P_A Q_A P_B Q_B w) w ∧
      HasDerivAt (sciPrecisionDeriv P_A Q_A P_B Q_B)
        (sciPrecisionSecondDeriv P_A Q_A P_B Q_B w) w ∧
      (-sciPrecisionSecondDeriv P_A Q_A P_B Q_B w).PosDef := by
  obtain ⟨ε₀, hε₀, hAB⟩ := exists_pos_Ioo_posDef_split_pencils
    hPA hQA.posSemidef hPB hQB.posSemidef
  have hPAs := hPA.isHermitian.isSymm
  have hQAs := hQA.isHermitian.isSymm
  have hPBs := hPB.isHermitian.isSymm
  have hQBs := hQB.isHermitian.isSymm
  have hcontH : ContinuousOn (sciPrecision P_A Q_A P_B Q_B) (Set.Ioo (-ε₀) (1 + ε₀)) := by
    open scoped Matrix.Norms.Elementwise in
    have hcd := (contDiffOn_sciPrecision_of_posDef
      (fun w hw ↦ (hAB w hw).1) (fun w hw ↦ (hAB w hw).2)).continuousOn
    exact continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
      (continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn hcd)
  have hcontH2 :
      ContinuousOn (fun w ↦ -sciPrecisionSecondDeriv P_A Q_A P_B Q_B w)
        (Set.Ioo (-ε₀) (1 + ε₀)) :=
    (continuousOn_sciPrecisionSecondDeriv_of_posDef
      (fun w hw ↦ (hAB w hw).1) (fun w hw ↦ (hAB w hw).2)).neg
  obtain ⟨ε₁, hε₁, hε₁le, hHpos⟩ := exists_pos_Ioo_posDef_of_continuousOn hε₀ hcontH
    (fun w ↦ sciPrecision_isSymm hPAs hQAs hPBs hQBs w)
    (fun w hw ↦ sciPrecision_posDef hPA hQA.posSemidef hPB hQB.posSemidef hw)
  obtain ⟨ε₂, hε₂, hε₂le, hH2pos⟩ := exists_pos_Ioo_posDef_of_continuousOn hε₀ hcontH2
    (fun w ↦ (sciPrecisionSecondDeriv_isSymm hPAs hQAs hPBs hQBs w).neg)
    (fun w hw ↦ sciPrecisionSecondDeriv_negDef hPA hQA hPB hQB hw)
  let ε : ℝ := min ε₁ ε₂
  refine ⟨ε, lt_min hε₁ hε₂, fun w hw ↦ ?_⟩
  have hw0 : w ∈ Set.Ioo (-ε₀) (1 + ε₀) := ⟨by linarith [hw.1, min_le_left ε₁ ε₂, hε₁le],
    by linarith [hw.2, min_le_left ε₁ ε₂, hε₁le]⟩
  have hw1 : w ∈ Set.Ioo (-ε₁) (1 + ε₁) := ⟨by linarith [hw.1, min_le_left ε₁ ε₂],
    by linarith [hw.2, min_le_left ε₁ ε₂]⟩
  have hw2 : w ∈ Set.Ioo (-ε₂) (1 + ε₂) := ⟨by linarith [hw.1, min_le_right ε₁ ε₂],
    by linarith [hw.2, min_le_right ε₁ ε₂]⟩
  have ⟨hAw, hBw⟩ := hAB w hw0
  exact ⟨hAw, hBw, hHpos w hw1,
    hasDerivAt_sciPrecision_of_det_ne_zero hAw.det_pos.ne' hBw.det_pos.ne',
    hasDerivAt_sciPrecisionDeriv_of_det_ne_zero hAw.det_pos.ne' hBw.det_pos.ne',
    hH2pos w hw2⟩

section SmoothNeighborhood

open scoped ContDiff Matrix.Norms.Elementwise

/-- Neighborhood extension bundling `exists_pos_Ioo_sciPrecision_calculus` with `C^∞` smoothness
(in the elementwise norm) of `sciPrecision` and `sciPrecisionDeriv` on `Set.Ioo (-ε) (1 + ε)`. -/
theorem exists_pos_Ioo_sciPrecision_contDiffOn {P_A Q_A P_B Q_B : Matrix ι ι ℝ}
    (hPA : P_A.PosDef) (hQA : Q_A.PosDef) (hPB : P_B.PosDef) (hQB : Q_B.PosDef) :
    ∃ ε : ℝ, 0 < ε ∧
      (∀ w ∈ Set.Ioo (-ε) (1 + ε),
        (P_A + w • Q_A).PosDef ∧
        (P_B + (1 - w) • Q_B).PosDef ∧
        (sciPrecision P_A Q_A P_B Q_B w).PosDef ∧
        (-sciPrecisionSecondDeriv P_A Q_A P_B Q_B w).PosDef) ∧
      ContDiffOn ℝ ⊤ (sciPrecision P_A Q_A P_B Q_B) (Set.Ioo (-ε) (1 + ε)) ∧
      ContDiffOn ℝ ⊤ (sciPrecisionDeriv P_A Q_A P_B Q_B) (Set.Ioo (-ε) (1 + ε)) := by
  obtain ⟨ε, hε, hcalc⟩ := exists_pos_Ioo_sciPrecision_calculus hPA hQA hPB hQB
  refine ⟨ε, hε, fun w hw ↦ ?_, ?_, ?_⟩
  · have h := hcalc w hw
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2⟩
  · exact contDiffOn_sciPrecision_of_posDef
      (fun w hw ↦ (hcalc w hw).1) (fun w hw ↦ (hcalc w hw).2.1)
  · exact contDiffOn_sciPrecisionDeriv_of_posDef
      (fun w hw ↦ (hcalc w hw).1) (fun w hw ↦ (hcalc w hw).2.1)

end SmoothNeighborhood

private lemma hasDerivAt_dotProduct_sciPrecision {P_A Q_A P_B Q_B : Matrix ι ι ℝ}
    (hPA : P_A.PosDef) (hQA : Q_A.PosSemidef) (hPB : P_B.PosDef) (hQB : Q_B.PosSemidef)
    (x : ι → ℝ) {ω : ℝ} (hω : ω ∈ Set.Icc 0 1) :
    HasDerivAt (fun w ↦ x ⬝ᵥ sciPrecision P_A Q_A P_B Q_B w *ᵥ x)
      (x ⬝ᵥ sciPrecisionDeriv P_A Q_A P_B Q_B ω *ᵥ x) ω := by
  have hA : (P_A + ω • Q_A).PosDef := hPA.add_posSemidef (hQA.smul hω.1)
  have hB : (P_B + (1 - ω) • Q_B).PosDef := hPB.add_posSemidef (hQB.smul (sub_nonneg.mpr hω.2))
  exact hasDerivAt_const_dotProduct_mulVec x
    (hasDerivAt_sciPrecision_of_det_ne_zero hA.det_pos.ne' hB.det_pos.ne')

private lemma hasDerivAt_dotProduct_sciPrecisionDeriv {P_A Q_A P_B Q_B : Matrix ι ι ℝ}
    (hPA : P_A.PosDef) (hQA : Q_A.PosSemidef) (hPB : P_B.PosDef) (hQB : Q_B.PosSemidef)
    (x : ι → ℝ) {ω : ℝ} (hω : ω ∈ Set.Icc 0 1) :
    HasDerivAt (fun w ↦ x ⬝ᵥ sciPrecisionDeriv P_A Q_A P_B Q_B w *ᵥ x)
      (x ⬝ᵥ sciPrecisionSecondDeriv P_A Q_A P_B Q_B ω *ᵥ x) ω := by
  have hA : (P_A + ω • Q_A).PosDef := hPA.add_posSemidef (hQA.smul hω.1)
  have hB : (P_B + (1 - ω) • Q_B).PosDef := hPB.add_posSemidef (hQB.smul (sub_nonneg.mpr hω.2))
  exact hasDerivAt_const_dotProduct_mulVec x
    (hasDerivAt_sciPrecisionDeriv_of_det_ne_zero hA.det_pos.ne' hB.det_pos.ne')

private lemma dotProduct_sciPrecisionSecondDeriv_neg {P_A Q_A P_B Q_B : Matrix ι ι ℝ}
    (hPA : P_A.PosDef) (hQA : Q_A.PosDef) (hPB : P_B.PosDef) (hQB : Q_B.PosDef)
    {x : ι → ℝ} (hx : x ≠ 0) {ω : ℝ} (hω : ω ∈ Set.Icc 0 1) :
    x ⬝ᵥ sciPrecisionSecondDeriv P_A Q_A P_B Q_B ω *ᵥ x < 0 := by
  have hpos : 0 < x ⬝ᵥ (-sciPrecisionSecondDeriv P_A Q_A P_B Q_B ω) *ᵥ x := by
    simpa using (sciPrecisionSecondDeriv_negDef hPA hQA hPB hQB hω).dotProduct_mulVec_pos hx
  rw [Matrix.neg_mulVec, dotProduct_neg, neg_pos] at hpos
  exact hpos

/-- Strict concavity of `ω ↦ x ⬝ᵥ sciPrecision P_A Q_A P_B Q_B ω *ᵥ x` on `[0, 1]` for every
nonzero `x`. -/
theorem strictConcaveOn_dotProduct_sciPrecision {P_A Q_A P_B Q_B : Matrix ι ι ℝ}
    (hPA : P_A.PosDef) (hQA : Q_A.PosDef) (hPB : P_B.PosDef) (hQB : Q_B.PosDef)
    {x : ι → ℝ} (hx : x ≠ 0) :
    StrictConcaveOn ℝ (Set.Icc 0 1)
      (fun ω ↦ x ⬝ᵥ sciPrecision P_A Q_A P_B Q_B ω *ᵥ x) := by
  refine strictConcaveOn_Icc_of_hasDerivAt2_neg ?_
    (fun ω hω ↦ hasDerivAt_dotProduct_sciPrecision hPA hQA.posSemidef hPB hQB.posSemidef x
      ⟨hω.1.le, hω.2.le⟩)
    (fun ω hω ↦ hasDerivAt_dotProduct_sciPrecisionDeriv hPA hQA.posSemidef hPB hQB.posSemidef x
      ⟨hω.1.le, hω.2.le⟩)
    (fun ω hω ↦ dotProduct_sciPrecisionSecondDeriv_neg hPA hQA hPB hQB hx ⟨hω.1.le, hω.2.le⟩)
  intro ω hω
  exact (hasDerivAt_dotProduct_sciPrecision hPA hQA.posSemidef hPB hQB.posSemidef x
    hω).continuousAt.continuousWithinAt

/-- Strict antitonicity of `ω ↦ x ⬝ᵥ sciPrecisionDeriv P_A Q_A P_B Q_B ω *ᵥ x` on `[0, 1]` for
every nonzero `x`. -/
theorem strictAntiOn_dotProduct_sciPrecisionDeriv {P_A Q_A P_B Q_B : Matrix ι ι ℝ}
    (hPA : P_A.PosDef) (hQA : Q_A.PosDef) (hPB : P_B.PosDef) (hQB : Q_B.PosDef)
    {x : ι → ℝ} (hx : x ≠ 0) :
    StrictAntiOn (fun ω ↦ x ⬝ᵥ sciPrecisionDeriv P_A Q_A P_B Q_B ω *ᵥ x) (Set.Icc 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 1) ?_ fun ω hω ↦ ?_
  · intro w hw
    exact (hasDerivAt_dotProduct_sciPrecisionDeriv hPA hQA.posSemidef hPB hQB.posSemidef x
      hw).continuousAt.continuousWithinAt
  · rw [interior_Icc] at hω
    have hw : ω ∈ Set.Icc 0 1 := ⟨hω.1.le, hω.2.le⟩
    rw [(hasDerivAt_dotProduct_sciPrecisionDeriv hPA hQA.posSemidef hPB hQB.posSemidef x hw).deriv]
    exact dotProduct_sciPrecisionSecondDeriv_neg hPA hQA hPB hQB hx hw

/-- Three-case maximizer trichotomy for `ω ↦ x ⬝ᵥ sciPrecision P_A Q_A P_B Q_B ω *ᵥ x` on `[0, 1]`:
the boundary derivative signs `f'(0) < 0`, `0 < f'(1)`, and interior/boundary stationarity
`∃ ω₀ ∈ [0, 1], f'(ω₀) = 0` are mutually exclusive and collectively exhaustive, `ω₀` is unique in
the third case, and the corresponding point uniquely maximizes `f` on `[0, 1]`. -/
theorem sciPrecisionDeriv_trichotomy {P_A Q_A P_B Q_B : Matrix ι ι ℝ}
    (hPA : P_A.PosDef) (hQA : Q_A.PosDef) (hPB : P_B.PosDef) (hQB : Q_B.PosDef)
    {x : ι → ℝ} (hx : x ≠ 0) :
    (x ⬝ᵥ sciPrecisionDeriv P_A Q_A P_B Q_B 0 *ᵥ x < 0 ∨
        0 < x ⬝ᵥ sciPrecisionDeriv P_A Q_A P_B Q_B 1 *ᵥ x ∨
        ∃ ω₀ ∈ Set.Icc 0 1, x ⬝ᵥ sciPrecisionDeriv P_A Q_A P_B Q_B ω₀ *ᵥ x = 0) ∧
      ¬ (x ⬝ᵥ sciPrecisionDeriv P_A Q_A P_B Q_B 0 *ᵥ x < 0 ∧
        0 < x ⬝ᵥ sciPrecisionDeriv P_A Q_A P_B Q_B 1 *ᵥ x) ∧
      ¬ (x ⬝ᵥ sciPrecisionDeriv P_A Q_A P_B Q_B 0 *ᵥ x < 0 ∧
        ∃ ω₀ ∈ Set.Icc 0 1, x ⬝ᵥ sciPrecisionDeriv P_A Q_A P_B Q_B ω₀ *ᵥ x = 0) ∧
      ¬ (0 < x ⬝ᵥ sciPrecisionDeriv P_A Q_A P_B Q_B 1 *ᵥ x ∧
        ∃ ω₀ ∈ Set.Icc 0 1, x ⬝ᵥ sciPrecisionDeriv P_A Q_A P_B Q_B ω₀ *ᵥ x = 0) ∧
      (x ⬝ᵥ sciPrecisionDeriv P_A Q_A P_B Q_B 0 *ᵥ x < 0 →
        ∀ ω ∈ Set.Icc 0 1, ω ≠ 0 →
          x ⬝ᵥ sciPrecision P_A Q_A P_B Q_B ω *ᵥ x <
            x ⬝ᵥ sciPrecision P_A Q_A P_B Q_B 0 *ᵥ x) ∧
      (0 < x ⬝ᵥ sciPrecisionDeriv P_A Q_A P_B Q_B 1 *ᵥ x →
        ∀ ω ∈ Set.Icc 0 1, ω ≠ 1 →
          x ⬝ᵥ sciPrecision P_A Q_A P_B Q_B ω *ᵥ x <
            x ⬝ᵥ sciPrecision P_A Q_A P_B Q_B 1 *ᵥ x) ∧
      (∀ ω₀ ∈ Set.Icc 0 1, x ⬝ᵥ sciPrecisionDeriv P_A Q_A P_B Q_B ω₀ *ᵥ x = 0 →
        (∀ ω₁ ∈ Set.Icc 0 1, x ⬝ᵥ sciPrecisionDeriv P_A Q_A P_B Q_B ω₁ *ᵥ x = 0 → ω₁ = ω₀) ∧
        (∀ ω ∈ Set.Icc 0 1, ω ≠ ω₀ →
          x ⬝ᵥ sciPrecision P_A Q_A P_B Q_B ω *ᵥ x <
            x ⬝ᵥ sciPrecision P_A Q_A P_B Q_B ω₀ *ᵥ x)) := by
  let f : ℝ → ℝ := fun ω ↦ x ⬝ᵥ sciPrecision P_A Q_A P_B Q_B ω *ᵥ x
  let f' : ℝ → ℝ := fun ω ↦ x ⬝ᵥ sciPrecisionDeriv P_A Q_A P_B Q_B ω *ᵥ x
  have hanti : StrictAntiOn f' (Set.Icc 0 1) :=
    strictAntiOn_dotProduct_sciPrecisionDeriv hPA hQA hPB hQB hx
  have hf_cont : ContinuousOn f (Set.Icc 0 1) := fun ω hω ↦
    (hasDerivAt_dotProduct_sciPrecision hPA hQA.posSemidef hPB hQB.posSemidef x
      hω).continuousAt.continuousWithinAt
  have hf'_cont : ContinuousOn f' (Set.Icc 0 1) := fun ω hω ↦
    (hasDerivAt_dotProduct_sciPrecisionDeriv hPA hQA.posSemidef hPB hQB.posSemidef x
      hω).continuousAt.continuousWithinAt
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have h1_mem : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hexh : f' 0 < 0 ∨ 0 < f' 1 ∨ ∃ ω₀ ∈ Set.Icc 0 1, f' ω₀ = 0 := by
    rcases lt_or_ge (f' 0) 0 with h0 | h0
    · exact Or.inl h0
    · rcases lt_or_ge 0 (f' 1) with h1 | h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr
          (intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hf'_cont ⟨h1, h0⟩))
  have h12 : ¬ (f' 0 < 0 ∧ 0 < f' 1) := fun ⟨h0, h1⟩ ↦
    (hanti h0_mem h1_mem zero_lt_one).not_gt (h0.trans h1)
  have h13 : ¬ (f' 0 < 0 ∧ ∃ ω₀ ∈ Set.Icc 0 1, f' ω₀ = 0) := by
    rintro ⟨h0, ω₀, hω₀, hzero⟩
    have hle : f' ω₀ ≤ f' 0 := hanti.antitoneOn h0_mem hω₀ hω₀.1
    linarith
  have h23 : ¬ (0 < f' 1 ∧ ∃ ω₀ ∈ Set.Icc 0 1, f' ω₀ = 0) := by
    rintro ⟨h1, ω₀, hω₀, hzero⟩
    have hle : f' 1 ≤ f' ω₀ := hanti.antitoneOn hω₀ h1_mem hω₀.2
    linarith
  have hmax1 : f' 0 < 0 → ∀ ω ∈ Set.Icc 0 1, ω ≠ 0 → f ω < f 0 := by
    intro h0 ω hω hne
    have hanti_f : StrictAntiOn f (Set.Icc 0 1) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc 0 1) hf_cont fun t ht ↦ ?_
      rw [interior_Icc] at ht
      have ht_mem : t ∈ Set.Icc 0 1 := ⟨ht.1.le, ht.2.le⟩
      rw [(hasDerivAt_dotProduct_sciPrecision hPA hQA.posSemidef hPB hQB.posSemidef x ht_mem).deriv]
      exact (hanti h0_mem ht_mem ht.1).trans h0
    exact hanti_f h0_mem hω (lt_of_le_of_ne hω.1 hne.symm)
  have hmax2 : 0 < f' 1 → ∀ ω ∈ Set.Icc 0 1, ω ≠ 1 → f ω < f 1 := by
    intro h1 ω hω hne
    have hmono_f : StrictMonoOn f (Set.Icc 0 1) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) hf_cont fun t ht ↦ ?_
      rw [interior_Icc] at ht
      have ht_mem : t ∈ Set.Icc 0 1 := ⟨ht.1.le, ht.2.le⟩
      rw [(hasDerivAt_dotProduct_sciPrecision hPA hQA.posSemidef hPB hQB.posSemidef x ht_mem).deriv]
      exact h1.trans (hanti ht_mem h1_mem ht.2)
    exact hmono_f hω h1_mem (lt_of_le_of_ne hω.2 hne)
  have hmax3 : ∀ ω₀ ∈ Set.Icc 0 1, f' ω₀ = 0 →
      (∀ ω₁ ∈ Set.Icc 0 1, f' ω₁ = 0 → ω₁ = ω₀) ∧
      (∀ ω ∈ Set.Icc 0 1, ω ≠ ω₀ → f ω < f ω₀) := by
    intro ω₀ hω₀ hzero
    refine ⟨fun ω₁ hω₁ hzero₁ ↦ hanti.injOn hω₁ hω₀ (hzero₁.trans hzero.symm), fun ω hω hne ↦ ?_⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmonoL : StrictMonoOn f (Set.Icc 0 ω₀) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc 0 ω₀)
          (hf_cont.mono (Set.Icc_subset_Icc_right hω₀.2)) fun t ht ↦ ?_
        rw [interior_Icc] at ht
        have ht_mem : t ∈ Set.Icc 0 1 := ⟨ht.1.le, ht.2.le.trans hω₀.2⟩
        rw [(hasDerivAt_dotProduct_sciPrecision hPA hQA.posSemidef hPB hQB.posSemidef x
          ht_mem).deriv]
        exact hzero ▸ hanti ht_mem hω₀ ht.2
      exact hmonoL ⟨hω.1, hlt.le⟩ ⟨hω₀.1, le_rfl⟩ hlt
    · have hantiR : StrictAntiOn f (Set.Icc ω₀ 1) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc ω₀ 1)
          (hf_cont.mono (Set.Icc_subset_Icc_left hω₀.1)) fun t ht ↦ ?_
        rw [interior_Icc] at ht
        have ht_mem : t ∈ Set.Icc 0 1 := ⟨hω₀.1.trans ht.1.le, ht.2.le⟩
        rw [(hasDerivAt_dotProduct_sciPrecision hPA hQA.posSemidef hPB hQB.posSemidef x
          ht_mem).deriv]
        exact hzero ▸ hanti hω₀ ht_mem ht.1
      exact hantiR ⟨le_rfl, hω₀.2⟩ ⟨hgt.le, hω.2⟩ hgt
  exact ⟨hexh, h12, h13, h23, hmax1, hmax2, hmax3⟩

end ConcavityAndTrichotomy

section CorrelationMatrices

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Any correlation-bounded matrix `S_A * Ω * S_B` constructed from positive-definite square roots
`S_A, S_B` (`S_A * S_A = P_A`, `S_B * S_B = P_B`) and `Ωᵀ * Ω ≤ 1` belongs to
`admissibleSplit P_A P_B`. -/
theorem sqrt_mul_mul_sqrt_mem_admissibleSplit {P_A P_B S_A S_B Ω : Matrix ι ι ℝ}
    (hSA : S_A.PosDef) (hSB : S_B.PosDef)
    (hA : S_A * S_A = P_A) (hB : S_B * S_B = P_B) (hΩ : Ωᵀ * Ω ≤ 1) :
    S_A * Ω * S_B ∈ admissibleSplit P_A P_B := by
  rw [mem_admissibleSplit_iff]
  exact posSemidef_fromBlocks_of_mul_self hSA hSB hA hB hΩ

/-- Correlation admissibility for the canonical `CFC.sqrt` square roots: if `P_A, P_B` are
positive definite and `Ωᵀ * Ω ≤ 1`, then `CFC.sqrt P_A * Ω * CFC.sqrt P_B` belongs to
`admissibleSplit P_A P_B`. -/
theorem cfcSqrt_mul_mul_cfcSqrt_mem_admissibleSplit {P_A P_B Ω : Matrix ι ι ℝ}
    (hPA : P_A.PosDef) (hPB : P_B.PosDef) (hΩ : Ωᵀ * Ω ≤ 1) :
    CFC.sqrt P_A * Ω * CFC.sqrt P_B ∈ admissibleSplit P_A P_B := by
  have posDef_sqrt : ∀ {P : Matrix ι ι ℝ}, P.PosDef → (CFC.sqrt P).PosDef := by
    intro P hP
    have hsq : CFC.sqrt P * CFC.sqrt P = P := CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg
    have hpsd : (CFC.sqrt P).PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg P)
    have hdet : (CFC.sqrt P).det ≠ 0 := fun h ↦ by
      have hpos := hP.det_pos
      rw [← hsq, Matrix.det_mul, h, mul_zero] at hpos
      exact lt_irrefl 0 hpos
    exact hpsd.posDef_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))
  exact sqrt_mul_mul_sqrt_mem_admissibleSplit (posDef_sqrt hPA) (posDef_sqrt hPB)
    (CFC.sqrt_mul_sqrt_self P_A hPA.posSemidef.nonneg)
    (CFC.sqrt_mul_sqrt_self P_B hPB.posSemidef.nonneg) hΩ

end CorrelationMatrices

section BoundSecondDerivPosDef

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Positive definiteness of `sciBoundSecondDeriv` on `[0, 1]` when `P_A, Q_A, P_B, Q_B` are
positive definite. -/
theorem sciBoundSecondDeriv_posDef {P_A Q_A P_B Q_B : Matrix ι ι ℝ}
    (hPA : P_A.PosDef) (hQA : Q_A.PosDef) (hPB : P_B.PosDef) (hQB : Q_B.PosDef)
    {ω : ℝ} (hω : ω ∈ Set.Icc 0 1) :
    (sciBoundSecondDeriv P_A Q_A P_B Q_B ω).PosDef := by
  have hB : (sciBound P_A Q_A P_B Q_B ω).PosDef :=
    sciBound_posDef hPA hQA.posSemidef hPB hQB.posSemidef hω
  have hBs : (sciBound P_A Q_A P_B Q_B ω).IsSymm := hB.isHermitian.isSymm
  have hH's : (sciPrecisionDeriv P_A Q_A P_B Q_B ω).IsSymm :=
    sciPrecisionDeriv_isSymm hPA.isHermitian.isSymm hQA.isHermitian.isSymm
      hPB.isHermitian.isSymm hQB.isHermitian.isSymm ω
  have hterm1 : (2 • (sciBound P_A Q_A P_B Q_B ω * sciPrecisionDeriv P_A Q_A P_B Q_B ω *
      sciBound P_A Q_A P_B Q_B ω * sciPrecisionDeriv P_A Q_A P_B Q_B ω *
      sciBound P_A Q_A P_B Q_B ω)).PosSemidef := by
    rw [two_smul]
    exact (posSemidef_mul_symm_mul_symm_mul hB hH's).add
      (posSemidef_mul_symm_mul_symm_mul hB hH's)
  have hH2neg : (-sciPrecisionSecondDeriv P_A Q_A P_B Q_B ω).PosDef :=
    sciPrecisionSecondDeriv_negDef hPA hQA hPB hQB hω
  have hterm2 : (sciBound P_A Q_A P_B Q_B ω * (-sciPrecisionSecondDeriv P_A Q_A P_B Q_B ω) *
      sciBound P_A Q_A P_B Q_B ω).PosDef :=
    posDef_symm_mul_mul_of_isUnit hH2neg hBs hB.isUnit
  have heq : sciBoundSecondDeriv P_A Q_A P_B Q_B ω =
      2 • (sciBound P_A Q_A P_B Q_B ω * sciPrecisionDeriv P_A Q_A P_B Q_B ω *
        sciBound P_A Q_A P_B Q_B ω * sciPrecisionDeriv P_A Q_A P_B Q_B ω *
        sciBound P_A Q_A P_B Q_B ω) +
      sciBound P_A Q_A P_B Q_B ω * (-sciPrecisionSecondDeriv P_A Q_A P_B Q_B ω) *
        sciBound P_A Q_A P_B Q_B ω := by
    rw [sciBoundSecondDeriv_def, Matrix.mul_neg, Matrix.neg_mul, sub_eq_add_neg]
  rw [heq]
  exact hterm2.posSemidef_add hterm1

end BoundSecondDerivPosDef

end

end Papers.arxiv_2307_14741
