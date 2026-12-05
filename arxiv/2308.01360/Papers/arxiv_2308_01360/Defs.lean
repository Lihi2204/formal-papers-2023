module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shafiu Jibrin, James W. Swift,
   "On Second-Order Cone Functions", arXiv:2308.01360, https://arxiv.org/abs/2308.01360.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Convex.Deriv
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Definitions, Concavity, and Parameterizations of Second-Order Cone Functions

Foundational definitions, Gram and Moore–Penrose least-squares bridges, concavity and
strict-concavity characterizations, quadratic-form reparameterization, canonical matrix-square-root
realization, and benchmark examples from Shafiu Jibrin and James W. Swift, *On Second-Order Cone
Functions* (`arXiv:2308.01360`).

## Main declarations

- **Core definitions, regularity, critical points, and orthogonal invariance**:
  `socf`, `socf_def`, `socf_apply`, `continuous_socf`, `IsSOCF`, `isSOCF_def`, `isSOCF_iff`,
  `isSOCF_socf_fin`, `isSOCF_socf`, `IsSOCF.continuous`, `socfQuad`, `socfQuad_def`,
  `socfQuad_apply`, `socfQuad_at_xStar`, `socfQuad_at_xStar_of_nonneg`, `socfQuad_neg_delta`,
  `continuous_socfQuad`, `socf1D`, `socf1D_def`, `socf1D_apply`, `continuous_socf1D`, `socf1DQuad`,
  `socf1DQuad_def`, `socf1DQuad_apply`, `continuous_socf1DQuad`, `socfFeasibleSet`,
  `socfFeasibleSet_def`, `mem_socfFeasibleSet_iff`, `IsCriticalPoint`, `isCriticalPoint_def`,
  `isCriticalPoint_iff`, `isCriticalPoint_iff_of_differentiableAt`,
  `isCriticalPoint_iff_not_differentiableAt_or_fderiv_eq_zero`, `isCriticalPoint_comp_add_right`,
  `isCriticalPoint_add_const`, `norm_toEuclideanLin_of_mem_orthogonalGroup`,
  `socf_orthogonal_invariant`.
- **Gram matrices and Moore–Penrose least-squares bridges**:
  `posSemidef_transpose_mul_self`, `posDef_transpose_mul_self_iff_injective_mulVec`,
  `posDef_transpose_mul_self_iff_rank`, `injective_toEuclideanLin_iff_rank`,
  `posDef_transpose_mul_self_iff_injective_toEuclideanLin`,
  `norm_sq_toEuclideanLin_eq_inner_transpose_mul_self`,
  `inner_toEuclideanLin_mul_pinv_sub_eq_zero`, `norm_sq_toEuclideanLin_add_eq`,
  `norm_sq_toEuclideanLin_add_eq_quad`, `mem_range_toEuclideanLin_iff_pinv_eq`,
  `mem_range_toEuclideanLin_iff_norm_pinv_eq_zero`.
- **Affine restrictions, concavity, strict concavity, and Section 2 examples**:
  `socf_example_1d`, `socf_example_1d_delta_zero`, `socf_example_1d_at_xStar`,
  `socf_comp_affine_apply`, `socf_comp_affine`, `isSOCF_comp_affine`, `socf_line_eq_socf1D`,
  `concaveOn_socf1D`, `socf1D_eq_socf1DQuad`, `deriv2_socf1DQuad`, `strictConcaveOn_socf1DQuad`,
  `strictConcaveOn_socf1D_iff`, `concaveOn_socf`, `strictConcaveOn_socf_iff`,
  `not_strictConcaveOn_socf_square`, `ex4aMat`, `ex4aVec`, `ex4a`, `ex4a_def`, `ex4a_apply`,
  `rank_ex4aMat`, `ex4aVec_notMem_range`, `strictConcaveOn_ex4a`, `ex4bMat`, `ex4bVec`, `ex4b`,
  `ex4b_def`, `ex4b_apply`, `rank_ex4bMat`, `ex4bVec_mem_range`, `concaveOn_ex4b`,
  `not_strictConcaveOn_ex4b`, `ex4cMat`, `ex4cVec`, `ex4c`, `ex4c_def`, `ex4c_apply`,
  `rank_ex4cMat`, `ex4cVec_notMem_range`, `concaveOn_ex4c`, `not_strictConcaveOn_ex4c`, `ex4dMat`,
  `ex4dVec`, `ex4d`, `ex4d_def`, `ex4d_apply`, `rank_ex4dMat`, `ex4dVec_mem_range`,
  `concaveOn_ex4d`, `not_strictConcaveOn_ex4d`.
- **Moore–Penrose quadratic parameterization and canonical square-root realization**:
  `socf_eq_socfQuad`, `socf_eq_socfQuad_params`, `IsSOCF.exists_socfQuad`, `ex23Mat`, `ex23Vec`,
  `ex23Mat_pinv`, `ex23Mat_transpose_mul_self`, `ex23_xStar`, `ex23_proj`, `ex23_delta`,
  `socf_ex23_at_xStar`, `socf_ex23_eq_socfQuad`, `canonicalMat`, `canonicalMat_def`,
  `canonicalMat_castSucc`, `canonicalMat_last`, `canonicalVec`, `canonicalVec_def`,
  `canonicalVec_castSucc`, `canonicalVec_last`, `sq_add_quad_eq_norm_sq_canonical`,
  `socfQuad_eq_socf_canonical`, `exists_canonical_socf_of_socfQuad`, `isSOCF_socfQuad`,
  `concaveOn_socfQuad`, `strictConcaveOn_socfQuad_iff`, `strictConcaveOn_socfQuad_iff_pos`.

## Source correspondence

Coverage of `socf.tex` (`arXiv:2308.01360`):
- Definition 1 (`\label{SOCFdef}`, Eq. `\label{socfOld}`, lines 168–177) & orthogonal invariance
  (lines 210–211, 470): `socf`, `IsSOCF`, `socfFeasibleSet`, `socf_orthogonal_invariant`.
- Example 2 (`\label{SOCFonR1}`, lines 253–264): `socf_example_1d`, `socf_example_1d_delta_zero`,
  `socf_example_1d_at_xStar`.
- Remark 3 (`\label{restrictionToAffine}`, lines 291–299): `socf_comp_affine`, `isSOCF_comp_affine`.
- Lemma 4 (`\label{SOCF1D}`, lines 305–356): `socf1D`, `socf1DQuad`, `concaveOn_socf1D`,
  `socf1D_eq_socf1DQuad`, `deriv2_socf1DQuad`, `strictConcaveOn_socf1D_iff`.
- Theorem 5 (`\label{strictlyConcave}`, lines 357–390): `concaveOn_socf`,
  `strictConcaveOn_socf_iff`, `not_strictConcaveOn_socf_square`.
- Example 6 (`\label{4SOCFexample}`, lines 419–466): `ex4a`–`ex4d` and their formulas, ranks,
  column-space memberships, concavity, and strict concavity.
- Theorem 7 (`\label{MdeltaForm}`, Eq. `\label{socf}`, lines 481–504) & Remark 8 (lines 506–514):
  `socfQuad`, `socf_eq_socfQuad`, `socf_eq_socfQuad_params`, `concaveOn_socfQuad`,
  `strictConcaveOn_socfQuad_iff`, `strictConcaveOn_socfQuad_iff_pos`.
- Example 9 (`\label{socf23example}`, lines 515–546): `ex23Mat`, `ex23Vec`, `ex23Mat_pinv`,
  `ex23Mat_transpose_mul_self`, `ex23_xStar`, `ex23_proj`, `ex23_delta`, `socf_ex23_at_xStar`,
  `socf_ex23_eq_socfQuad`.
- Theorem 12 & Remark 13 (lines 782–806): `canonicalMat`, `canonicalVec`,
  `sq_add_quad_eq_norm_sq_canonical`, `socfQuad_eq_socf_canonical`,
  `exists_canonical_socf_of_socfQuad`, `isSOCF_socfQuad`.
- Critical-point convention & translation invariance (lines 844–853, 902–904): `IsCriticalPoint`,
  `isCriticalPoint_iff_not_differentiableAt_or_fderiv_eq_zero`, `isCriticalPoint_comp_add_right`,
  `isCriticalPoint_add_const`.
-/

@[expose] public section

open scoped InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2308_01360

/-! ### Core definitions, basic APIs, continuity, and orthogonal invariance -/

section CoreDefs

/-- A **second-order cone function (SOCF)** `f(x) = ⟪c, x⟫_ℝ + d - ‖A x + b‖` on
`EuclideanSpace ℝ ι` with linear vector `c`, scalar shift `d`, matrix `A : Matrix κ ι ℝ`, and
shift vector `b : EuclideanSpace ℝ κ`. -/
noncomputable def socf {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (c : EuclideanSpace ℝ ι) (d : ℝ) (A : Matrix κ ι ℝ) (b : EuclideanSpace ℝ κ)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  ⟪c, x⟫_ℝ + d - ‖A.toEuclideanLin x + b‖

/-- Definitional unfolding of `socf` as a function on `EuclideanSpace ℝ ι`. -/
theorem socf_def {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (c : EuclideanSpace ℝ ι) (d : ℝ) (A : Matrix κ ι ℝ) (b : EuclideanSpace ℝ κ) :
    socf c d A b = fun x ↦ ⟪c, x⟫_ℝ + d - ‖A.toEuclideanLin x + b‖ := rfl

@[simp, grind =]
theorem socf_apply {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (c : EuclideanSpace ℝ ι) (d : ℝ) (A : Matrix κ ι ℝ) (b : EuclideanSpace ℝ κ)
    (x : EuclideanSpace ℝ ι) :
    socf c d A b x = ⟪c, x⟫_ℝ + d - ‖A.toEuclideanLin x + b‖ := rfl

/-- Every second-order cone function `socf c d A b` is continuous on `EuclideanSpace ℝ ι`. -/
theorem continuous_socf {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (c : EuclideanSpace ℝ ι) (d : ℝ) (A : Matrix κ ι ℝ) (b : EuclideanSpace ℝ κ) :
    Continuous (socf c d A b) :=
  ((continuous_const.inner continuous_id).add continuous_const).sub
    ((A.toEuclideanLin.continuous_of_finiteDimensional.add continuous_const).norm)

/-- Predicate asserting that `f : EuclideanSpace ℝ ι → ℝ` is a **second-order cone function**, i.e.,
`f = socf c d A b` for some positive integer `m` (`NeZero m`), `c`, `d`, `A : Matrix (Fin m) ι ℝ`,
and `b : EuclideanSpace ℝ (Fin m)`. -/
def IsSOCF {ι : Type*} [Fintype ι] [DecidableEq ι] (f : EuclideanSpace ℝ ι → ℝ) : Prop :=
  ∃ (m : ℕ) (_ : NeZero m) (c : EuclideanSpace ℝ ι) (d : ℝ)
    (A : Matrix (Fin m) ι ℝ) (b : EuclideanSpace ℝ (Fin m)), f = socf c d A b

/-- Definitional unfolding of `IsSOCF`. -/
theorem isSOCF_def {ι : Type*} [Fintype ι] [DecidableEq ι] (f : EuclideanSpace ℝ ι → ℝ) :
    IsSOCF f ↔ ∃ (m : ℕ) (_ : NeZero m) (c : EuclideanSpace ℝ ι) (d : ℝ)
      (A : Matrix (Fin m) ι ℝ) (b : EuclideanSpace ℝ (Fin m)), f = socf c d A b := Iff.rfl

@[grind =]
theorem isSOCF_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {f : EuclideanSpace ℝ ι → ℝ} :
    IsSOCF f ↔ ∃ (m : ℕ) (_ : NeZero m) (c : EuclideanSpace ℝ ι) (d : ℝ)
      (A : Matrix (Fin m) ι ℝ) (b : EuclideanSpace ℝ (Fin m)), f = socf c d A b := Iff.rfl

/-- Any `socf c d A b` indexed by `Fin m` for a positive integer `m` satisfies `IsSOCF`. -/
theorem isSOCF_socf_fin {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} [NeZero m]
    (c : EuclideanSpace ℝ ι) (d : ℝ) (A : Matrix (Fin m) ι ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    IsSOCF (socf c d A b) :=
  ⟨m, inferInstance, c, d, A, b, rfl⟩

/-- Any `socf c d A b` whose row index type `κ` is finite and nonempty satisfies `IsSOCF`. -/
theorem isSOCF_socf {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ] [DecidableEq ι]
    (c : EuclideanSpace ℝ ι) (d : ℝ) (A : Matrix κ ι ℝ) (b : EuclideanSpace ℝ κ) :
    IsSOCF (socf c d A b) := by
  let e : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  have hm : NeZero (Fintype.card κ) := ⟨Fintype.card_ne_zero⟩
  refine ⟨Fintype.card κ, hm, c, d, A.submatrix e.symm id, WithLp.toLp 2 (b.ofLp ∘ e.symm), ?_⟩
  ext x
  simp only [socf_apply, sub_right_inj]
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, ← e.sum_comp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- Every function satisfying `IsSOCF` is continuous. -/
theorem IsSOCF.continuous {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : EuclideanSpace ℝ ι → ℝ} (hf : IsSOCF f) : Continuous f := by
  obtain ⟨_, _, c, d, A, b, rfl⟩ := hf
  exact continuous_socf c d A b

/-- Quadratic-form parameterization
`f(x) = ⟪c, x⟫_ℝ + d - √(δ ^ 2 + ⟪x - xStar, M (x - xStar)⟫_ℝ)` on `EuclideanSpace ℝ ι`. -/
noncomputable def socfQuad {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : EuclideanSpace ℝ ι) (d δ : ℝ) (M : Matrix ι ι ℝ)
    (xStar : EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) : ℝ :=
  ⟪c, x⟫_ℝ + d - √(δ ^ 2 + ⟪x - xStar, M.toEuclideanLin (x - xStar)⟫_ℝ)

/-- Definitional unfolding of `socfQuad` as a function on `EuclideanSpace ℝ ι`. -/
theorem socfQuad_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : EuclideanSpace ℝ ι) (d δ : ℝ) (M : Matrix ι ι ℝ) (xStar : EuclideanSpace ℝ ι) :
    socfQuad c d δ M xStar =
      fun x ↦ ⟪c, x⟫_ℝ + d - √(δ ^ 2 + ⟪x - xStar, M.toEuclideanLin (x - xStar)⟫_ℝ) := rfl

@[simp, grind =]
theorem socfQuad_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : EuclideanSpace ℝ ι) (d δ : ℝ) (M : Matrix ι ι ℝ) (xStar x : EuclideanSpace ℝ ι) :
    socfQuad c d δ M xStar x =
      ⟪c, x⟫_ℝ + d - √(δ ^ 2 + ⟪x - xStar, M.toEuclideanLin (x - xStar)⟫_ℝ) := rfl

/-- Evaluation of `socfQuad c d δ M xStar` at `xStar` yields `⟪c, xStar⟫_ℝ + d - |δ|`. -/
theorem socfQuad_at_xStar {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : EuclideanSpace ℝ ι) (d δ : ℝ) (M : Matrix ι ι ℝ) (xStar : EuclideanSpace ℝ ι) :
    socfQuad c d δ M xStar xStar = ⟪c, xStar⟫_ℝ + d - |δ| := by
  simp [Real.sqrt_sq_eq_abs]

/-- When `0 ≤ δ`, evaluating `socfQuad c d δ M xStar` at `xStar` yields `⟪c, xStar⟫_ℝ + d - δ`. -/
theorem socfQuad_at_xStar_of_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : EuclideanSpace ℝ ι) (d : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (M : Matrix ι ι ℝ)
    (xStar : EuclideanSpace ℝ ι) :
    socfQuad c d δ M xStar xStar = ⟪c, xStar⟫_ℝ + d - δ := by
  rw [socfQuad_at_xStar, abs_of_nonneg hδ]

/-- Sign symmetry of `socfQuad` in the scalar parameter `δ`. -/
@[simp]
theorem socfQuad_neg_delta {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : EuclideanSpace ℝ ι) (d δ : ℝ) (M : Matrix ι ι ℝ) (xStar : EuclideanSpace ℝ ι) :
    socfQuad c d (-δ) M xStar = socfQuad c d δ M xStar := by
  ext x; simp

/-- Every `socfQuad c d δ M xStar` is continuous on `EuclideanSpace ℝ ι`. -/
theorem continuous_socfQuad {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : EuclideanSpace ℝ ι) (d δ : ℝ) (M : Matrix ι ι ℝ) (xStar : EuclideanSpace ℝ ι) :
    Continuous (socfQuad c d δ M xStar) := by
  have hsub : Continuous fun x : EuclideanSpace ℝ ι ↦ x - xStar :=
    continuous_id.sub continuous_const
  exact ((continuous_const.inner continuous_id).add continuous_const).sub
    ((continuous_const.add
      (hsub.inner (M.toEuclideanLin.continuous_of_finiteDimensional.comp hsub))).sqrt)

/-- One-dimensional second-order cone function `f(x) = c * x + d - ‖x • a + b‖` on `ℝ`. -/
noncomputable def socf1D {κ : Type*} [Fintype κ]
    (c d : ℝ) (a b : EuclideanSpace ℝ κ) (x : ℝ) : ℝ :=
  c * x + d - ‖x • a + b‖

/-- Definitional unfolding of `socf1D` as a function on `ℝ`. -/
theorem socf1D_def {κ : Type*} [Fintype κ] (c d : ℝ) (a b : EuclideanSpace ℝ κ) :
    socf1D c d a b = fun x ↦ c * x + d - ‖x • a + b‖ := rfl

@[simp, grind =]
theorem socf1D_apply {κ : Type*} [Fintype κ] (c d : ℝ) (a b : EuclideanSpace ℝ κ) (x : ℝ) :
    socf1D c d a b x = c * x + d - ‖x • a + b‖ := rfl

/-- Every one-dimensional second-order cone function `socf1D c d a b` is continuous on `ℝ`. -/
theorem continuous_socf1D {κ : Type*} [Fintype κ] (c d : ℝ) (a b : EuclideanSpace ℝ κ) :
    Continuous (socf1D c d a b) :=
  ((continuous_const.mul continuous_id).add continuous_const).sub
    (((continuous_id.smul continuous_const).add continuous_const).norm)

/-- One-dimensional quadratic-form parameterization
`f(x) = c * x + d - √(δ ^ 2 + α * (x - xStar) ^ 2)` on `ℝ`. -/
noncomputable def socf1DQuad (c d δ α xStar : ℝ) (x : ℝ) : ℝ :=
  c * x + d - √(δ ^ 2 + α * (x - xStar) ^ 2)

/-- Definitional unfolding of `socf1DQuad` as a function on `ℝ`. -/
theorem socf1DQuad_def (c d δ α xStar : ℝ) :
    socf1DQuad c d δ α xStar = fun x ↦ c * x + d - √(δ ^ 2 + α * (x - xStar) ^ 2) := rfl

@[simp, grind =]
theorem socf1DQuad_apply (c d δ α xStar x : ℝ) :
    socf1DQuad c d δ α xStar x = c * x + d - √(δ ^ 2 + α * (x - xStar) ^ 2) := rfl

/-- Every `socf1DQuad c d δ α xStar` is continuous on `ℝ`. -/
theorem continuous_socf1DQuad (c d δ α xStar : ℝ) :
    Continuous (socf1DQuad c d δ α xStar) :=
  ((continuous_const.mul continuous_id).add continuous_const).sub <|
    (continuous_const.add
      (continuous_const.mul ((continuous_id.sub continuous_const).pow 2))).sqrt

/-- The **feasible region** `{x | 0 ≤ f x}` of a second-order cone constraint `0 ≤ f(x)`. -/
def socfFeasibleSet {ι : Type*} (f : EuclideanSpace ℝ ι → ℝ) : Set (EuclideanSpace ℝ ι) :=
  {x | 0 ≤ f x}

/-- Definitional unfolding of `socfFeasibleSet`. -/
theorem socfFeasibleSet_def {ι : Type*} (f : EuclideanSpace ℝ ι → ℝ) :
    socfFeasibleSet f = {x | 0 ≤ f x} := rfl

@[simp, grind =]
theorem mem_socfFeasibleSet_iff {ι : Type*} {f : EuclideanSpace ℝ ι → ℝ}
    {x : EuclideanSpace ℝ ι} :
    x ∈ socfFeasibleSet f ↔ 0 ≤ f x := Iff.rfl

/-- A point `x : E` in a real Hilbert space `E` is a **critical point** of `f : E → ℝ` if `f` is
not Fréchet differentiable at `x` or its gradient vanishes at `x`. -/
def IsCriticalPoint {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (x : E) : Prop :=
  ¬ DifferentiableAt ℝ f x ∨ gradient f x = 0

/-- Definitional unfolding of `IsCriticalPoint`. -/
theorem isCriticalPoint_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (x : E) :
    IsCriticalPoint f x ↔ ¬ DifferentiableAt ℝ f x ∨ gradient f x = 0 := Iff.rfl

@[grind =]
theorem isCriticalPoint_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {x : E} :
    IsCriticalPoint f x ↔ ¬ DifferentiableAt ℝ f x ∨ gradient f x = 0 := Iff.rfl

/-- At a point where `f` is Fréchet differentiable, `IsCriticalPoint f x` holds if and only if
`gradient f x = 0`. -/
theorem isCriticalPoint_iff_of_differentiableAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) :
    IsCriticalPoint f x ↔ gradient f x = 0 := by
  simp [IsCriticalPoint, hf]

/-- Characterization of `IsCriticalPoint f x` via non-differentiability or vanishing Fréchet
derivative `fderiv ℝ f x = 0`. -/
theorem isCriticalPoint_iff_not_differentiableAt_or_fderiv_eq_zero {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (f : E → ℝ) (x : E) :
    IsCriticalPoint f x ↔ ¬ DifferentiableAt ℝ f x ∨ fderiv ℝ f x = 0 := by
  rw [isCriticalPoint_def, gradient, LinearIsometryEquiv.map_eq_zero_iff]

/-- Translation invariance of critical points under `y ↦ y + x₀`. -/
theorem isCriticalPoint_comp_add_right {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (f : E → ℝ) (x x₀ : E) :
    IsCriticalPoint (fun y ↦ f (y + x₀)) x ↔ IsCriticalPoint f (x + x₀) := by
  rw [isCriticalPoint_iff_not_differentiableAt_or_fderiv_eq_zero,
    isCriticalPoint_iff_not_differentiableAt_or_fderiv_eq_zero,
    differentiableAt_comp_add_right, fderiv_comp_add_right]

/-- Adding a constant scalar shift preserves critical points. -/
@[simp]
theorem isCriticalPoint_add_const {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (f : E → ℝ) (k : ℝ) (x : E) :
    IsCriticalPoint (fun y ↦ f y + k) x ↔ IsCriticalPoint f x := by
  rw [isCriticalPoint_iff_not_differentiableAt_or_fderiv_eq_zero,
    isCriticalPoint_iff_not_differentiableAt_or_fderiv_eq_zero, differentiableAt_add_const_iff]
  by_cases hf : DifferentiableAt ℝ f x
  · simp only [hf, not_true_eq_false, false_or, (hf.hasFDerivAt.add_const k).fderiv]
  · simp only [hf, not_false_eq_true, true_or]

/-- Orthogonal matrices preserve the Euclidean norm on `EuclideanSpace ℝ κ`. -/
theorem norm_toEuclideanLin_of_mem_orthogonalGroup {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Q : Matrix κ κ ℝ} (hQ : Q ∈ Matrix.orthogonalGroup κ ℝ) (y : EuclideanSpace ℝ κ) :
    ‖Q.toEuclideanLin y‖ = ‖y‖ := by
  have hQ' : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' κ ℝ).mp hQ
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  calc ⟪Q.toEuclideanLin y, Q.toEuclideanLin y⟫_ℝ
      = ⟪Q.toEuclideanLin y, (1 : Matrix κ κ ℝ).toEuclideanLin (Q.toEuclideanLin y)⟫_ℝ := by
          simp [Matrix.toEuclideanLin]
    _ = ⟪y, (Qᴴ * 1 * Q).toEuclideanLin y⟫_ℝ := Matrix.inner_toEuclideanLin_toEuclideanLin Q 1 y
    _ = ⟪y, y⟫_ℝ := by
          rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_one, hQ']
          simp [Matrix.toEuclideanLin]

/-- Left-multiplying `A` and `b` by an orthogonal matrix `Q ∈ Matrix.orthogonalGroup κ ℝ` leaves
`socf c d A b` unchanged. -/
theorem socf_orthogonal_invariant {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (c : EuclideanSpace ℝ ι) (d : ℝ)
    (A : Matrix κ ι ℝ) (b : EuclideanSpace ℝ κ) {Q : Matrix κ κ ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup κ ℝ) :
    socf c d (Q * A) (Q.toEuclideanLin b) = socf c d A b := by
  ext x
  have hlin : (Q * A).toEuclideanLin x + Q.toEuclideanLin b =
      Q.toEuclideanLin (A.toEuclideanLin x + b) := by
    rw [map_add, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  rw [socf_apply, socf_apply, hlin, norm_toEuclideanLin_of_mem_orthogonalGroup hQ]

end CoreDefs

/-! ### Gram matrices and Moore–Penrose least-squares bridges -/

section LinearAlgebraBridges

/-- For any real matrix `A : Matrix κ ι ℝ`, its Gram matrix `Aᵀ * A` is positive semidefinite. -/
theorem posSemidef_transpose_mul_self {ι κ : Type*} [Finite ι] [Fintype κ]
    (A : Matrix κ ι ℝ) : (Aᵀ * A).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self A

/-- For `A : Matrix κ ι ℝ`, `Aᵀ * A` is positive definite if and only if `A.mulVec` is injective. -/
theorem posDef_transpose_mul_self_iff_injective_mulVec {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix κ ι ℝ) :
    (Aᵀ * A).PosDef ↔ Function.Injective A.mulVec := by
  classical
  rw [(posSemidef_transpose_mul_self A).posDef_iff_isUnit,
    ← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective]

/-- For `A : Matrix κ ι ℝ`, `Aᵀ * A` is positive definite if and only if `A` has full column rank
`A.rank = Fintype.card ι`. -/
theorem posDef_transpose_mul_self_iff_rank {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix κ ι ℝ) :
    (Aᵀ * A).PosDef ↔ A.rank = Fintype.card ι := by
  classical
  rw [(posSemidef_transpose_mul_self A).posDef_iff_isUnit,
    ← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.isUnit_conjTranspose_mul_self_iff_rank_eq_card]

/-- Injectivity of `A.toEuclideanLin` is equivalent to full column rank
`A.rank = Fintype.card ι`. -/
theorem injective_toEuclideanLin_iff_rank {ι κ : Type*} [Fintype ι] [Finite κ]
    [DecidableEq ι] (A : Matrix κ ι ℝ) :
    Function.Injective A.toEuclideanLin ↔ A.rank = Fintype.card ι := by
  have _ := Fintype.ofFinite κ
  have hinj : Function.Injective A.toEuclideanLin ↔ Function.Injective A.mulVec := by
    refine ⟨fun h u v huv ↦ ?_, fun h u v huv ↦ ?_⟩
    · have hlp : A.toEuclideanLin (WithLp.toLp 2 u) = A.toEuclideanLin (WithLp.toLp 2 v) := by
        simp only [Matrix.toLpLin_apply, huv]
      exact congrArg WithLp.ofLp (h hlp)
    · ext i
      exact congrFun (h (congrArg WithLp.ofLp huv)) i
  rw [hinj, Matrix.rank_eq_card_iff_mulVec_injective]

/-- For `A : Matrix κ ι ℝ`, `Aᵀ * A` is positive definite if and only if `A.toEuclideanLin` is
injective. -/
theorem posDef_transpose_mul_self_iff_injective_toEuclideanLin {ι κ : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq ι] (A : Matrix κ ι ℝ) :
    (Aᵀ * A).PosDef ↔ Function.Injective A.toEuclideanLin := by
  rw [posDef_transpose_mul_self_iff_rank, injective_toEuclideanLin_iff_rank]

/-- The squared Euclidean norm `‖A.toEuclideanLin v‖ ^ 2` equals the Gram quadratic form
`⟪v, (Aᵀ * A).toEuclideanLin v⟫_ℝ`. -/
theorem norm_sq_toEuclideanLin_eq_inner_transpose_mul_self {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] (A : Matrix κ ι ℝ) (v : EuclideanSpace ℝ ι) :
    ‖A.toEuclideanLin v‖ ^ 2 = ⟪v, (Aᵀ * A).toEuclideanLin v⟫_ℝ := by
  classical
  rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.toEuclideanLin,
    Matrix.toLpLin_mul_same, LinearMap.comp_apply]

section LeastSquares

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Least-squares orthogonality of the Moore–Penrose residual: for any `A : Matrix κ ι ℝ`,
`b : EuclideanSpace ℝ κ`, and `v : EuclideanSpace ℝ ι`, `A (A⁺ b) - b` is orthogonal to `A v`. -/
theorem inner_toEuclideanLin_mul_pinv_sub_eq_zero (A : Matrix κ ι ℝ) (b : EuclideanSpace ℝ κ)
    (v : EuclideanSpace ℝ ι) :
    ⟪A.toEuclideanLin v, A.toEuclideanLin (A.pinv.toEuclideanLin b) - b⟫_ℝ = 0 := by
  have hcomp : A.toEuclideanLin (A.pinv.toEuclideanLin b) = (A * A.pinv).toEuclideanLin b := by
    simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
  have hadj : ((A * A.pinv).toEuclideanLin).adjoint = (A * A.pinv).toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, (Matrix.isHermitian_mul_pinv A).eq]
  have hmul : (A * A.pinv).toEuclideanLin (A.toEuclideanLin v) = A.toEuclideanLin v := by
    calc (A * A.pinv).toEuclideanLin (A.toEuclideanLin v)
        = (A * A.pinv * A).toEuclideanLin v := by
            simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
      _ = A.toEuclideanLin v := by rw [Matrix.mul_pinv_mul_self]
  rw [hcomp, inner_sub_right, ← LinearMap.adjoint_inner_left, hadj, hmul, sub_self]

/-- Pythagorean decomposition of `‖A x + b‖ ^ 2` around `xStar = -A.pinv.toEuclideanLin b`. -/
theorem norm_sq_toEuclideanLin_add_eq (A : Matrix κ ι ℝ) (b : EuclideanSpace ℝ κ)
    (x : EuclideanSpace ℝ ι) :
    ‖A.toEuclideanLin x + b‖ ^ 2 =
      ‖A.toEuclideanLin (-A.pinv.toEuclideanLin b) + b‖ ^ 2 +
        ‖A.toEuclideanLin (x - (-A.pinv.toEuclideanLin b))‖ ^ 2 := by
  set xStar : EuclideanSpace ℝ ι := -A.pinv.toEuclideanLin b
  have hsplit : A.toEuclideanLin x + b =
      (A.toEuclideanLin xStar + b) + A.toEuclideanLin (x - xStar) := by
    rw [map_sub]; abel
  have horth : ⟪A.toEuclideanLin xStar + b, A.toEuclideanLin (x - xStar)⟫_ℝ = 0 := by
    have hneg : A.toEuclideanLin xStar + b = -(A.toEuclideanLin (A.pinv.toEuclideanLin b) - b) := by
      simp only [xStar, map_neg]; abel
    rw [hneg, inner_neg_left, real_inner_comm,
      inner_toEuclideanLin_mul_pinv_sub_eq_zero A b (x - xStar), neg_zero]
  rw [hsplit, norm_add_sq_real, horth, mul_zero, add_zero]

/-- Quadratic-form Pythagorean decomposition of `‖A x + b‖ ^ 2` around
`xStar = -A.pinv.toEuclideanLin b`. -/
theorem norm_sq_toEuclideanLin_add_eq_quad (A : Matrix κ ι ℝ) (b : EuclideanSpace ℝ κ)
    (x : EuclideanSpace ℝ ι) :
    ‖A.toEuclideanLin x + b‖ ^ 2 =
      ‖A.toEuclideanLin (-A.pinv.toEuclideanLin b) + b‖ ^ 2 +
        ⟪x - (-A.pinv.toEuclideanLin b),
          (Aᵀ * A).toEuclideanLin (x - (-A.pinv.toEuclideanLin b))⟫_ℝ := by
  rw [norm_sq_toEuclideanLin_add_eq, norm_sq_toEuclideanLin_eq_inner_transpose_mul_self]

/-- `b ∈ LinearMap.range A.toEuclideanLin` holds if and only if
`A.toEuclideanLin (A.pinv.toEuclideanLin b) = b`. -/
theorem mem_range_toEuclideanLin_iff_pinv_eq (A : Matrix κ ι ℝ) (b : EuclideanSpace ℝ κ) :
    b ∈ LinearMap.range A.toEuclideanLin ↔ A.toEuclideanLin (A.pinv.toEuclideanLin b) = b := by
  refine ⟨?_, fun hb ↦ ⟨A.pinv.toEuclideanLin b, hb⟩⟩
  rintro ⟨x, rfl⟩
  calc A.toEuclideanLin (A.pinv.toEuclideanLin (A.toEuclideanLin x))
      = (A * A.pinv * A).toEuclideanLin x := by
          simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
            Matrix.mul_assoc]
    _ = A.toEuclideanLin x := by rw [Matrix.mul_pinv_mul_self]

/-- `b ∈ LinearMap.range A.toEuclideanLin` holds if and only if
`‖A.toEuclideanLin (-A.pinv.toEuclideanLin b) + b‖ = 0`. -/
theorem mem_range_toEuclideanLin_iff_norm_pinv_eq_zero (A : Matrix κ ι ℝ)
    (b : EuclideanSpace ℝ κ) :
    b ∈ LinearMap.range A.toEuclideanLin ↔
      ‖A.toEuclideanLin (-A.pinv.toEuclideanLin b) + b‖ = 0 := by
  rw [mem_range_toEuclideanLin_iff_pinv_eq, norm_eq_zero, map_neg, neg_add_eq_zero, eq_comm]

end LeastSquares

end LinearAlgebraBridges

/-! ### One-dimensional example, affine restrictions, and 1D concavity -/

section OneDimAndAffine

/-- Explicit evaluation of the `2 × 1` second-order cone function on `EuclideanSpace ℝ (Fin 1)` with
`A = [1; 0]` and `b = [-xStar, δ]`. -/
theorem socf_example_1d (c d δ xStar x : ℝ) :
    socf (WithLp.toLp 2 ![c]) d (Matrix.of ![![1], ![0]]) (WithLp.toLp 2 ![-xStar, δ])
        (WithLp.toLp 2 ![x]) =
      c * x + d - √(δ ^ 2 + (x - xStar) ^ 2) := by
  have hlin : ⟪WithLp.toLp 2 ![c], WithLp.toLp 2 ![x]⟫_ℝ = c * x := by
    simp [PiLp.inner_apply, mul_comm]
  have hnorm : ‖(Matrix.of ![![(1 : ℝ)], ![0]]).toEuclideanLin (WithLp.toLp 2 ![x]) +
      WithLp.toLp 2 ![-xStar, δ]‖ ^ 2 = δ ^ 2 + (x - xStar) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.add_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
    ring
  rw [socf_apply, hlin, ← Real.sqrt_sq (norm_nonneg _), hnorm]

/-- When `δ = 0`, the `2 × 1` second-order cone function reduces to `c * x + d - |x - xStar|`. -/
theorem socf_example_1d_delta_zero (c d xStar x : ℝ) :
    socf (WithLp.toLp 2 ![c]) d (Matrix.of ![![1], ![0]]) (WithLp.toLp 2 ![-xStar, 0])
        (WithLp.toLp 2 ![x]) =
      c * x + d - |x - xStar| := by
  rw [socf_example_1d, sq, zero_mul, zero_add, Real.sqrt_sq_eq_abs]

/-- Evaluating the `2 × 1` second-order cone function at `xStar` yields `c * xStar + d - |δ|`. -/
theorem socf_example_1d_at_xStar (c d δ xStar : ℝ) :
    socf (WithLp.toLp 2 ![c]) d (Matrix.of ![![1], ![0]]) (WithLp.toLp 2 ![-xStar, δ])
        (WithLp.toLp 2 ![xStar]) =
      c * xStar + d - |δ| := by
  rw [socf_example_1d, sub_self, sq (0 : ℝ), mul_zero, add_zero, Real.sqrt_sq_eq_abs]

/-- Pointwise formula for restricting `socf c d A b` to an affine map `y ↦ x₀ + B y`. -/
theorem socf_comp_affine_apply {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
    [DecidableEq ι] [DecidableEq ν] (c : EuclideanSpace ℝ ι) (d : ℝ)
    (A : Matrix κ ι ℝ) (b : EuclideanSpace ℝ κ) (x₀ : EuclideanSpace ℝ ι)
    (B : Matrix ι ν ℝ) (y : EuclideanSpace ℝ ν) :
    socf c d A b (x₀ + B.toEuclideanLin y) =
      socf (Bᵀ.toEuclideanLin c) (⟪c, x₀⟫_ℝ + d) (A * B) (A.toEuclideanLin x₀ + b) y := by
  simp only [socf_apply]
  have hinner : ⟪c, x₀ + B.toEuclideanLin y⟫_ℝ + d =
      ⟪Bᵀ.toEuclideanLin c, y⟫_ℝ + (⟪c, x₀⟫_ℝ + d) := by
    rw [inner_add_right, ← LinearMap.adjoint_inner_left,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    ring
  have hvec : A.toEuclideanLin (x₀ + B.toEuclideanLin y) + b =
      (A * B).toEuclideanLin y + (A.toEuclideanLin x₀ + b) := by
    rw [map_add, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    abel
  rw [hinner, hvec]

/-- Composing `socf c d A b` with `y ↦ x₀ + B y` produces `socf (Bᵀ c) (⟪c, x₀⟫_ℝ + d) (A * B)
(A x₀ + b)`. -/
theorem socf_comp_affine {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
    [DecidableEq ι] [DecidableEq ν] (c : EuclideanSpace ℝ ι) (d : ℝ)
    (A : Matrix κ ι ℝ) (b : EuclideanSpace ℝ κ) (x₀ : EuclideanSpace ℝ ι)
    (B : Matrix ι ν ℝ) :
    (fun y ↦ socf c d A b (x₀ + B.toEuclideanLin y)) =
      socf (Bᵀ.toEuclideanLin c) (⟪c, x₀⟫_ℝ + d) (A * B) (A.toEuclideanLin x₀ + b) :=
  funext (socf_comp_affine_apply c d A b x₀ B)

/-- The class `IsSOCF` is closed under precomposition with affine maps `y ↦ x₀ + B y`. -/
theorem isSOCF_comp_affine {ι ν : Type*} [Fintype ι] [Fintype ν] [DecidableEq ι]
    [DecidableEq ν] {f : EuclideanSpace ℝ ι → ℝ} (hf : IsSOCF f)
    (x₀ : EuclideanSpace ℝ ι) (B : Matrix ι ν ℝ) :
    IsSOCF (fun y ↦ f (x₀ + B.toEuclideanLin y)) := by
  obtain ⟨m, hm, c, d, A, b, rfl⟩ := hf
  exact ⟨m, hm, Bᵀ.toEuclideanLin c, ⟪c, x₀⟫_ℝ + d, A * B, A.toEuclideanLin x₀ + b,
    socf_comp_affine c d A b x₀ B⟩

/-- Restricting `socf c d A b` to the line `t ↦ x₀ + t • v` gives `socf1D`. -/
theorem socf_line_eq_socf1D {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (c : EuclideanSpace ℝ ι) (d : ℝ) (A : Matrix κ ι ℝ) (b : EuclideanSpace ℝ κ)
    (x₀ v : EuclideanSpace ℝ ι) (t : ℝ) :
    socf c d A b (x₀ + t • v) =
      socf1D ⟪c, v⟫_ℝ (⟪c, x₀⟫_ℝ + d) (A.toEuclideanLin v) (A.toEuclideanLin x₀ + b) t := by
  simp only [socf_apply, socf1D_apply, inner_add_right, real_inner_smul_right, map_add, map_smul]
  have hvec : A.toEuclideanLin x₀ + t • A.toEuclideanLin v + b =
      t • A.toEuclideanLin v + (A.toEuclideanLin x₀ + b) := by abel
  rw [hvec]; ring

/-- Every one-dimensional second-order cone function `socf1D c d a b` is concave on `Set.univ`. -/
theorem concaveOn_socf1D {κ : Type*} [Fintype κ] (c d : ℝ) (a b : EuclideanSpace ℝ κ) :
    ConcaveOn ℝ Set.univ (socf1D c d a b) := by
  refine ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩
  simp only [socf1D_apply, smul_eq_mul]
  have hcomb : (u * x + v * y) • a + b = u • (x • a + b) + v • (y • a + b) := by
    calc (u * x + v * y) • a + b
        = (u * x) • a + (v * y) • a + (u + v) • b := by rw [add_smul, huv, one_smul]
      _ = u • (x • a + b) + v • (y • a + b) := by
            rw [mul_smul, mul_smul, add_smul, smul_add, smul_add]; abel
  have htri : ‖(u * x + v * y) • a + b‖ ≤ u * ‖x • a + b‖ + v * ‖y • a + b‖ := by
    rw [hcomb]
    exact (norm_add_le _ _).trans (by rw [norm_smul_of_nonneg hu, norm_smul_of_nonneg hv])
  have hlin : c * (u * x + v * y) + d = u * (c * x + d) + v * (c * y + d) := by
    calc c * (u * x + v * y) + d = c * (u * x + v * y) + (u + v) * d := by rw [huv, one_mul]
      _ = u * (c * x + d) + v * (c * y + d) := by ring
  linarith

private lemma norm_sq_smul_add_eq_orth {κ : Type*} [Fintype κ]
    {a : EuclideanSpace ℝ κ} (ha : a ≠ 0) (b : EuclideanSpace ℝ κ) (x : ℝ) :
    let xStar := -⟪a, b⟫_ℝ / ‖a‖ ^ 2
    ‖x • a + b‖ ^ 2 = ‖xStar • a + b‖ ^ 2 + ‖a‖ ^ 2 * (x - xStar) ^ 2 := by
  intro xStar
  have ha_sq : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
  have horth : ⟪(x - xStar) • a, xStar • a + b⟫_ℝ = 0 := by
    rw [inner_smul_left, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
      RCLike.conj_to_real]
    have hxStar : xStar * ‖a‖ ^ 2 + ⟪a, b⟫_ℝ = 0 := by dsimp only [xStar]; field_simp; ring
    rw [hxStar, mul_zero]
  have hsplit : x • a + b = (xStar • a + b) + (x - xStar) • a := by rw [sub_smul]; abel
  rw [hsplit, norm_add_sq_real, real_inner_comm, horth, mul_zero, add_zero, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  ring

private lemma norm_orthProj_add_eq_zero_iff {κ : Type*} [Fintype κ]
    {a : EuclideanSpace ℝ κ} (ha : a ≠ 0) (b : EuclideanSpace ℝ κ) :
    ‖(-⟪a, b⟫_ℝ / ‖a‖ ^ 2) • a + b‖ = 0 ↔ b ∈ Submodule.span ℝ {a} := by
  rw [norm_eq_zero, Submodule.mem_span_singleton]
  refine ⟨fun h ↦ ⟨-(-⟪a, b⟫_ℝ / ‖a‖ ^ 2), ?_⟩, ?_⟩
  · rw [neg_smul, (eq_neg_of_add_eq_zero_right h).symm]
  · rintro ⟨r, rfl⟩
    have ha_sq : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
    have hcoef : -⟪a, r • a⟫_ℝ / ‖a‖ ^ 2 = -r := by
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp
    rw [hcoef, neg_smul, neg_add_cancel]

/-- When `a ≠ 0`, `socf1D c d a b` equals `socf1DQuad c d δ (‖a‖ ^ 2) xStar` with
`xStar = -⟪a, b⟫_ℝ / ‖a‖ ^ 2` and `δ = ‖xStar • a + b‖`. -/
theorem socf1D_eq_socf1DQuad {κ : Type*} [Fintype κ] (c d : ℝ)
    {a : EuclideanSpace ℝ κ} (ha : a ≠ 0) (b : EuclideanSpace ℝ κ) (x : ℝ) :
    let xStar := -⟪a, b⟫_ℝ / ‖a‖ ^ 2
    socf1D c d a b x = socf1DQuad c d ‖xStar • a + b‖ (‖a‖ ^ 2) xStar x := by
  intro xStar
  simp only [socf1D_apply, socf1DQuad_apply]
  rw [← Real.sqrt_sq (norm_nonneg (x • a + b)), norm_sq_smul_add_eq_orth ha b x]

private lemma hasDerivAt_sqrt_quad {δ α : ℝ} (hδ : δ ≠ 0) (hα : 0 ≤ α) (xStar x : ℝ) :
    HasDerivAt (fun t ↦ √(δ ^ 2 + α * (t - xStar) ^ 2))
      (α * (x - xStar) / √(δ ^ 2 + α * (x - xStar) ^ 2)) x := by
  have hu_pos : 0 < δ ^ 2 + α * (x - xStar) ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hδ) (mul_nonneg hα (sq_nonneg _))
  have hsq : HasDerivAt (fun t ↦ (t - xStar) ^ 2) (2 * (x - xStar)) x := by
    convert ((hasDerivAt_id' x).sub_const xStar).fun_pow 2 using 1
    ring
  have hu : HasDerivAt (fun t ↦ δ ^ 2 + α * (t - xStar) ^ 2) (2 * α * (x - xStar)) x := by
    convert (hasDerivAt_const x (δ ^ 2)).fun_add (hsq.const_mul α) using 1
    ring
  convert hu.sqrt hu_pos.ne' using 1
  field_simp

private lemma hasDerivAt_socf1DQuad (c d : ℝ) {δ α : ℝ} (hδ : δ ≠ 0) (hα : 0 ≤ α)
    (xStar x : ℝ) :
    HasDerivAt (socf1DQuad c d δ α xStar)
      (c - α * (x - xStar) / √(δ ^ 2 + α * (x - xStar) ^ 2)) x := by
  have hlin : HasDerivAt (fun t ↦ c * t + d) c x := by
    convert ((hasDerivAt_id' x).const_mul c).add_const d using 1
    ring
  exact hlin.fun_sub (hasDerivAt_sqrt_quad hδ hα xStar x)

/-- Second derivative formula
`deriv^[2] (socf1DQuad c d δ α xStar) x = -(δ ^ 2 * α) / √(δ ^ 2 + α * (x - xStar) ^ 2) ^ 3`
when `δ ≠ 0` and `0 ≤ α`. -/
theorem deriv2_socf1DQuad (c d : ℝ) {δ α : ℝ} (hδ : δ ≠ 0) (hα : 0 ≤ α) (xStar x : ℝ) :
    deriv^[2] (socf1DQuad c d δ α xStar) x =
      -(δ ^ 2 * α) / √(δ ^ 2 + α * (x - xStar) ^ 2) ^ 3 := by
  rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply]
  have hderiv_eq : deriv (socf1DQuad c d δ α xStar) =
      fun t ↦ c - α * (t - xStar) / √(δ ^ 2 + α * (t - xStar) ^ 2) :=
    funext fun t ↦ (hasDerivAt_socf1DQuad c d hδ hα xStar t).deriv
  rw [hderiv_eq]
  have hu_pos : 0 < δ ^ 2 + α * (x - xStar) ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hδ) (mul_nonneg hα (sq_nonneg _))
  have hsqrt_ne : √(δ ^ 2 + α * (x - xStar) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hu_pos).ne'
  have hnum : HasDerivAt (fun t ↦ α * (t - xStar)) α x := by
    convert ((hasDerivAt_id' x).sub_const xStar).const_mul α using 1
    ring
  have hden := hasDerivAt_sqrt_quad hδ hα xStar x
  have hfull : HasDerivAt (fun t ↦ c - α * (t - xStar) / √(δ ^ 2 + α * (t - xStar) ^ 2)) _ x :=
    (hasDerivAt_const x c).fun_sub (hnum.fun_div hden hsqrt_ne)
  rw [hfull.deriv]
  have hsq_sqrt : √(δ ^ 2 + α * (x - xStar) ^ 2) ^ 2 = δ ^ 2 + α * (x - xStar) ^ 2 :=
    Real.sq_sqrt hu_pos.le
  field_simp
  rw [hsq_sqrt]
  ring

/-- For `δ ≠ 0` and `0 < α`, `socf1DQuad c d δ α xStar` is strictly concave on `Set.univ`. -/
theorem strictConcaveOn_socf1DQuad (c d : ℝ) {δ α : ℝ} (hδ : δ ≠ 0) (hα : 0 < α) (xStar : ℝ) :
    StrictConcaveOn ℝ Set.univ (socf1DQuad c d δ α xStar) := by
  refine strictConcaveOn_of_deriv2_neg' convex_univ
    (continuous_socf1DQuad c d δ α xStar).continuousOn fun x _ ↦ ?_
  rw [deriv2_socf1DQuad c d hδ hα.le xStar x]
  have hu_pos : 0 < δ ^ 2 + α * (x - xStar) ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hδ) (mul_nonneg hα.le (sq_nonneg _))
  have hpos : 0 < (δ ^ 2 * α) / √(δ ^ 2 + α * (x - xStar) ^ 2) ^ 3 :=
    div_pos (mul_pos (sq_pos_of_ne_zero hδ) hα) (pow_pos (Real.sqrt_pos.mpr hu_pos) 3)
  linarith [neg_div (√(δ ^ 2 + α * (x - xStar) ^ 2) ^ 3) (δ ^ 2 * α)]

/-- `socf1D c d a b` is strictly concave on `Set.univ` if and only if `a ≠ 0` and
`b ∉ Submodule.span ℝ {a}`. -/
theorem strictConcaveOn_socf1D_iff {κ : Type*} [Fintype κ] (c d : ℝ)
    (a b : EuclideanSpace ℝ κ) :
    StrictConcaveOn ℝ Set.univ (socf1D c d a b) ↔ a ≠ 0 ∧ b ∉ Submodule.span ℝ {a} := by
  refine ⟨fun hS ↦ ⟨?_, ?_⟩, fun ⟨ha, hb⟩ ↦ ?_⟩
  · rintro rfl
    have hmid := hS.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (2 : ℝ)) (by norm_num)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [socf1D_apply, smul_zero, zero_add, smul_eq_mul] at hmid
    linarith
  · intro hb
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hb
    have hmid := hS.2 (Set.mem_univ (-r)) (Set.mem_univ (-r + 2)) (by linarith)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have h0 : (-r : ℝ) • a + r • a = 0 := by rw [neg_smul, neg_add_cancel]
    have h2 : (-r + 2 : ℝ) • a + r • a = (2 : ℝ) • a := by rw [← add_smul]; ring_nf
    have h1 : ((1 / 2 : ℝ) • (-r) + (1 / 2 : ℝ) • (-r + 2)) • a + r • a = (1 : ℝ) • a := by
      rw [smul_eq_mul, smul_eq_mul, ← add_smul]; ring_nf
    simp only [socf1D_apply] at hmid
    rw [h0, h2, h1, norm_zero, norm_smul_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), one_smul] at hmid
    simp only [smul_eq_mul] at hmid
    linarith
  · have hδ : ‖(-⟪a, b⟫_ℝ / ‖a‖ ^ 2) • a + b‖ ≠ 0 :=
      mt (norm_orthProj_add_eq_zero_iff ha b).mp hb
    have hα : 0 < ‖a‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr ha)
    rw [funext (socf1D_eq_socf1DQuad c d ha b)]
    exact strictConcaveOn_socf1DQuad c d hδ hα _

end OneDimAndAffine

/-! ### Concavity, strict concavity, and the four benchmark examples on `ℝ²` -/

section MultivariateConcavity

/-- Every second-order cone function `socf c d A b` is concave on `Set.univ`. -/
theorem concaveOn_socf {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (c : EuclideanSpace ℝ ι) (d : ℝ) (A : Matrix κ ι ℝ) (b : EuclideanSpace ℝ κ) :
    ConcaveOn ℝ Set.univ (socf c d A b) := by
  refine ⟨convex_univ, fun x₀ _ x₁ _ u v hu hv huv ↦ ?_⟩
  have h1d := (concaveOn_socf1D ⟪c, x₁ - x₀⟫_ℝ (⟪c, x₀⟫_ℝ + d)
    (A.toEuclideanLin (x₁ - x₀)) (A.toEuclideanLin x₀ + b)).2
    (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) hu hv huv
  have hxv : x₀ + (u • (0 : ℝ) + v • (1 : ℝ)) • (x₁ - x₀) = u • x₀ + v • x₁ := by
    have hu' : u = 1 - v := by linarith
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add]
    rw [hu', sub_smul, one_smul, smul_sub]; abel
  rw [← socf_line_eq_socf1D, ← socf_line_eq_socf1D, ← socf_line_eq_socf1D, hxv] at h1d
  simpa using h1d

/-- On a nonempty finite index type `ι`, `socf c d A b` is strictly concave on `Set.univ` if and
only if `A.rank = Fintype.card ι` and `b ∉ LinearMap.range A.toEuclideanLin`. -/
theorem strictConcaveOn_socf_iff {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    [DecidableEq ι] (c : EuclideanSpace ℝ ι) (d : ℝ) (A : Matrix κ ι ℝ)
    (b : EuclideanSpace ℝ κ) :
    StrictConcaveOn ℝ Set.univ (socf c d A b) ↔
      A.rank = Fintype.card ι ∧ b ∉ LinearMap.range A.toEuclideanLin := by
  have hline : ∀ (x₀ v : EuclideanSpace ℝ ι), v ≠ 0 →
      StrictConcaveOn ℝ Set.univ (socf c d A b) →
      StrictConcaveOn ℝ Set.univ
        (socf1D ⟪c, v⟫_ℝ (⟪c, x₀⟫_ℝ + d) (A.toEuclideanLin v) (A.toEuclideanLin x₀ + b)) := by
    intro x₀ v hv hS
    refine ⟨convex_univ, fun t₀ _ t₁ _ ht u w hu hw huw ↦ ?_⟩
    have hne : x₀ + t₀ • v ≠ x₀ + t₁ • v := by
      intro heq
      have hsub : (t₀ - t₁) • v = 0 := by rw [sub_smul, sub_eq_zero]; exact add_left_cancel heq
      exact sub_ne_zero.mpr ht ((smul_eq_zero.mp hsub).resolve_right hv)
    have hmid := hS.2 (Set.mem_univ _) (Set.mem_univ _) hne hu hw huw
    have hcomb : u • (x₀ + t₀ • v) + w • (x₀ + t₁ • v) = x₀ + (u • t₀ + w • t₁) • v := by
      calc u • (x₀ + t₀ • v) + w • (x₀ + t₁ • v)
          = (u + w) • x₀ + (u * t₀ + w * t₁) • v := by
              rw [smul_add, smul_add, add_smul, add_smul, smul_smul, smul_smul]; abel
        _ = x₀ + (u • t₀ + w • t₁) • v := by rw [huw, one_smul, smul_eq_mul, smul_eq_mul]
    rw [hcomb, socf_line_eq_socf1D, socf_line_eq_socf1D, socf_line_eq_socf1D] at hmid
    exact hmid
  refine ⟨fun hS ↦ ⟨?_, ?_⟩, fun ⟨hrank, hb⟩ ↦ ?_⟩
  · rw [← injective_toEuclideanLin_iff_rank, ← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    by_contra hv0
    exact ((strictConcaveOn_socf1D_iff _ _ _ _).mp (hline 0 v hv0 hS)).1 (LinearMap.mem_ker.mp hv)
  · rintro ⟨y, rfl⟩
    let i₀ : ι := Classical.arbitrary ι
    let v : EuclideanSpace ℝ ι := EuclideanSpace.single i₀ 1
    have hv0 : v ≠ 0 := fun h ↦ by simpa [v] using congrArg (fun u ↦ u i₀) h
    have h1d := (strictConcaveOn_socf1D_iff _ _ _ _).mp (hline (-y) v hv0 hS)
    exact h1d.2 (by rw [map_neg, neg_add_cancel]; exact Submodule.zero_mem _)
  · have hinj := (injective_toEuclideanLin_iff_rank A).mpr hrank
    refine ⟨convex_univ, fun x₀ _ x₁ _ hx u w hu hw huw ↦ ?_⟩
    set v : EuclideanSpace ℝ ι := x₁ - x₀
    have hv0 : v ≠ 0 := sub_ne_zero.mpr hx.symm
    have hav : A.toEuclideanLin v ≠ 0 := fun h ↦ hv0 (hinj (by rwa [map_zero]))
    have hb' : A.toEuclideanLin x₀ + b ∉ Submodule.span ℝ {A.toEuclideanLin v} := by
      intro hspan
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hspan
      exact hb ⟨r • v - x₀, by rw [map_sub, map_smul, hr, add_sub_cancel_left]⟩
    have hstep := ((strictConcaveOn_socf1D_iff ⟪c, v⟫_ℝ (⟪c, x₀⟫_ℝ + d)
      (A.toEuclideanLin v) (A.toEuclideanLin x₀ + b)).mpr ⟨hav, hb'⟩).2
      (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) zero_ne_one hu hw huw
    have hxw : x₀ + (u • (0 : ℝ) + w • (1 : ℝ)) • v = u • x₀ + w • x₁ := by
      have hu' : u = 1 - w := by linarith
      simp only [smul_eq_mul, mul_zero, mul_one, zero_add]
      rw [hu', sub_smul, one_smul, smul_sub]; abel
    rw [← socf_line_eq_socf1D, ← socf_line_eq_socf1D, ← socf_line_eq_socf1D, hxw] at hstep
    simpa [v] using hstep

/-- For a square matrix `A : Matrix ι ι ℝ` on a nonempty finite index type `ι`, `socf c d A b` is
never strictly concave on `Set.univ`. -/
theorem not_strictConcaveOn_socf_square {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (c : EuclideanSpace ℝ ι) (d : ℝ) (A : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) :
    ¬ StrictConcaveOn ℝ Set.univ (socf c d A b) := by
  rw [strictConcaveOn_socf_iff]
  rintro ⟨hrank, hb⟩
  rw [Matrix.rank_eq_finrank_range_toEuclideanLin] at hrank
  have htop : LinearMap.range A.toEuclideanLin = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [hrank, finrank_euclideanSpace])
  exact hb (htop ▸ Submodule.mem_top)

/-- Matrix `A = [[1, 0], [0, 1], [0, 0]]` of the first `ℝ²` benchmark example. -/
def ex4aMat : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1], ![0, 0]]

/-- Shift vector `b = [0, 0, 3 / 10]` of the first `ℝ²` benchmark example. -/
noncomputable def ex4aVec : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 3 / 10]

/-- First `ℝ²` benchmark second-order cone function `ex4a(x) = -‖ex4aMat x + ex4aVec‖`. -/
noncomputable def ex4a (x : EuclideanSpace ℝ (Fin 2)) : ℝ := socf 0 0 ex4aMat ex4aVec x

/-- Definitional unfolding of `ex4a`. -/
theorem ex4a_def : ex4a = socf 0 0 ex4aMat ex4aVec := rfl

@[simp, grind =]
theorem ex4a_apply (x : EuclideanSpace ℝ (Fin 2)) :
    ex4a x = -√(9 / 100 + x 0 ^ 2 + x 1 ^ 2) := by
  simp only [ex4a, socf_apply, inner_zero_left, add_zero, zero_sub, neg_inj]
  have hnorm : ‖ex4aMat.toEuclideanLin x + ex4aVec‖ ^ 2 = 9 / 100 + x 0 ^ 2 + x 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [ex4aMat, ex4aVec, PiLp.add_apply, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
    ring
  rw [← Real.sqrt_sq (norm_nonneg _), hnorm]

/-- `ex4aMat` has full column rank `2`. -/
theorem rank_ex4aMat : ex4aMat.rank = 2 := by
  change ex4aMat.rank = Fintype.card (Fin 2)
  rw [← posDef_transpose_mul_self_iff_rank]
  have hgram : ex4aMatᵀ * ex4aMat = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ex4aMat, Matrix.mul_apply, Fin.sum_univ_three]
  exact hgram ▸ Matrix.PosDef.one

/-- `ex4aVec` does not lie in the column space of `ex4aMat`. -/
theorem ex4aVec_notMem_range : ex4aVec ∉ LinearMap.range ex4aMat.toEuclideanLin := by
  rintro ⟨x, hx⟩
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hx
  simp only [ex4aMat, ex4aVec, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h2
  norm_num at h2

/-- `ex4a` is strictly concave on `Set.univ`. -/
theorem strictConcaveOn_ex4a : StrictConcaveOn ℝ Set.univ ex4a :=
  (strictConcaveOn_socf_iff 0 0 ex4aMat ex4aVec).mpr ⟨rank_ex4aMat, ex4aVec_notMem_range⟩

/-- Matrix `A = [[1, 0], [0, 1]]` of the second `ℝ²` benchmark example. -/
def ex4bMat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1]]

/-- Shift vector `b = [0, 0]` of the second `ℝ²` benchmark example. -/
noncomputable def ex4bVec : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]

/-- Second `ℝ²` benchmark second-order cone function `ex4b(x) = -‖ex4bMat x + ex4bVec‖`. -/
noncomputable def ex4b (x : EuclideanSpace ℝ (Fin 2)) : ℝ := socf 0 0 ex4bMat ex4bVec x

/-- Definitional unfolding of `ex4b`. -/
theorem ex4b_def : ex4b = socf 0 0 ex4bMat ex4bVec := rfl

@[simp, grind =]
theorem ex4b_apply (x : EuclideanSpace ℝ (Fin 2)) :
    ex4b x = -√(x 0 ^ 2 + x 1 ^ 2) := by
  simp only [ex4b, socf_apply, inner_zero_left, add_zero, zero_sub, neg_inj]
  have hnorm : ‖ex4bMat.toEuclideanLin x + ex4bVec‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [ex4bMat, ex4bVec, PiLp.add_apply, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
    ring
  rw [← Real.sqrt_sq (norm_nonneg _), hnorm]

/-- `ex4bMat` has full column rank `2`. -/
theorem rank_ex4bMat : ex4bMat.rank = 2 := by
  have heq : ex4bMat = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [ex4bMat]
  rw [heq, Matrix.rank_one, Fintype.card_fin]

/-- `ex4bVec` lies in the column space of `ex4bMat`. -/
theorem ex4bVec_mem_range : ex4bVec ∈ LinearMap.range ex4bMat.toEuclideanLin :=
  ⟨0, by ext i; fin_cases i <;> simp [ex4bVec]⟩

/-- `ex4b` is concave on `Set.univ`. -/
theorem concaveOn_ex4b : ConcaveOn ℝ Set.univ ex4b := concaveOn_socf 0 0 ex4bMat ex4bVec

/-- `ex4b` is not strictly concave on `Set.univ`. -/
theorem not_strictConcaveOn_ex4b : ¬ StrictConcaveOn ℝ Set.univ ex4b :=
  not_strictConcaveOn_socf_square 0 0 ex4bMat ex4bVec

/-- Matrix `A = [[1, 0], [0, 0], [0, 0]]` of the third `ℝ²` benchmark example. -/
def ex4cMat : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0], ![0, 0]]

/-- Shift vector `b = [0, 0, 3 / 10]` of the third `ℝ²` benchmark example. -/
noncomputable def ex4cVec : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 3 / 10]

/-- Third `ℝ²` benchmark second-order cone function `ex4c(x) = -‖ex4cMat x + ex4cVec‖`. -/
noncomputable def ex4c (x : EuclideanSpace ℝ (Fin 2)) : ℝ := socf 0 0 ex4cMat ex4cVec x

/-- Definitional unfolding of `ex4c`. -/
theorem ex4c_def : ex4c = socf 0 0 ex4cMat ex4cVec := rfl

@[simp, grind =]
theorem ex4c_apply (x : EuclideanSpace ℝ (Fin 2)) :
    ex4c x = -√(9 / 100 + x 0 ^ 2) := by
  simp only [ex4c, socf_apply, inner_zero_left, add_zero, zero_sub, neg_inj]
  have hnorm : ‖ex4cMat.toEuclideanLin x + ex4cVec‖ ^ 2 = 9 / 100 + x 0 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [ex4cMat, ex4cVec, PiLp.add_apply, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
    ring
  rw [← Real.sqrt_sq (norm_nonneg _), hnorm]

/-- `ex4cMat` has rank `1`. -/
theorem rank_ex4cMat : ex4cMat.rank = 1 := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  have hrange : LinearMap.range ex4cMat.toEuclideanLin = Submodule.span ℝ {e₀} := by
    ext y
    simp only [LinearMap.mem_range, Submodule.mem_span_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x 0, by ext i; fin_cases i <;> simp [ex4cMat, e₀, Matrix.toLpLin_apply, dotProduct]⟩
    · rintro ⟨r, rfl⟩
      refine ⟨WithLp.toLp 2 ![r, 0], ?_⟩
      ext i; fin_cases i <;> simp [ex4cMat, e₀, Matrix.toLpLin_apply]
  rw [Matrix.rank_eq_finrank_range_toEuclideanLin, hrange, finrank_span_singleton]
  intro h0
  simpa [e₀] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h0

/-- `ex4cVec` does not lie in the column space of `ex4cMat`. -/
theorem ex4cVec_notMem_range : ex4cVec ∉ LinearMap.range ex4cMat.toEuclideanLin := by
  rintro ⟨x, hx⟩
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hx
  simp only [ex4cMat, ex4cVec, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h2
  norm_num at h2

/-- `ex4c` is concave on `Set.univ`. -/
theorem concaveOn_ex4c : ConcaveOn ℝ Set.univ ex4c := concaveOn_socf 0 0 ex4cMat ex4cVec

/-- `ex4c` is not strictly concave on `Set.univ`. -/
theorem not_strictConcaveOn_ex4c : ¬ StrictConcaveOn ℝ Set.univ ex4c := by
  rw [ex4c_def, strictConcaveOn_socf_iff, rank_ex4cMat, Fintype.card_fin]; omega

/-- Matrix `A = [[1, 0], [0, 0]]` of the fourth `ℝ²` benchmark example. -/
def ex4dMat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]

/-- Shift vector `b = [0, 0]` of the fourth `ℝ²` benchmark example. -/
noncomputable def ex4dVec : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]

/-- Fourth `ℝ²` benchmark second-order cone function `ex4d(x) = -‖ex4dMat x + ex4dVec‖`. -/
noncomputable def ex4d (x : EuclideanSpace ℝ (Fin 2)) : ℝ := socf 0 0 ex4dMat ex4dVec x

/-- Definitional unfolding of `ex4d`. -/
theorem ex4d_def : ex4d = socf 0 0 ex4dMat ex4dVec := rfl

@[simp, grind =]
theorem ex4d_apply (x : EuclideanSpace ℝ (Fin 2)) :
    ex4d x = -|x 0| := by
  simp only [ex4d, socf_apply, inner_zero_left, add_zero, zero_sub, neg_inj]
  have hnorm : ‖ex4dMat.toEuclideanLin x + ex4dVec‖ ^ 2 = |x 0| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [ex4dMat, ex4dVec, PiLp.add_apply, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hnorm

/-- `ex4dMat` has rank `1`. -/
theorem rank_ex4dMat : ex4dMat.rank = 1 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hrange : LinearMap.range ex4dMat.toEuclideanLin = Submodule.span ℝ {e₀} := by
    ext y
    simp only [LinearMap.mem_range, Submodule.mem_span_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x 0, by ext i; fin_cases i <;> simp [ex4dMat, e₀, Matrix.toLpLin_apply, dotProduct]⟩
    · rintro ⟨r, rfl⟩
      refine ⟨WithLp.toLp 2 ![r, 0], ?_⟩
      ext i; fin_cases i <;> simp [ex4dMat, e₀, Matrix.toLpLin_apply]
  rw [Matrix.rank_eq_finrank_range_toEuclideanLin, hrange, finrank_span_singleton]
  intro h0
  simpa [e₀] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0

/-- `ex4dVec` lies in the column space of `ex4dMat`. -/
theorem ex4dVec_mem_range : ex4dVec ∈ LinearMap.range ex4dMat.toEuclideanLin :=
  ⟨0, by ext i; fin_cases i <;> simp [ex4dVec]⟩

/-- `ex4d` is concave on `Set.univ`. -/
theorem concaveOn_ex4d : ConcaveOn ℝ Set.univ ex4d := concaveOn_socf 0 0 ex4dMat ex4dVec

/-- `ex4d` is not strictly concave on `Set.univ`. -/
theorem not_strictConcaveOn_ex4d : ¬ StrictConcaveOn ℝ Set.univ ex4d :=
  not_strictConcaveOn_socf_square 0 0 ex4dMat ex4dVec

end MultivariateConcavity

/-! ### Moore–Penrose quadratic parameterization and the `3 × 2` geometric example -/

section MDeltaForm

/-- Every `socf c d A b` is identically equal to `socfQuad c d δ (Aᵀ * A) xStar` with
`xStar = -A.pinv.toEuclideanLin b` and `δ = ‖A.toEuclideanLin xStar + b‖`. -/
theorem socf_eq_socfQuad {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (c : EuclideanSpace ℝ ι) (d : ℝ) (A : Matrix κ ι ℝ) (b : EuclideanSpace ℝ κ) :
    socf c d A b =
      socfQuad c d ‖A.toEuclideanLin (-A.pinv.toEuclideanLin b) + b‖ (Aᵀ * A)
        (-A.pinv.toEuclideanLin b) := by
  ext x
  simp only [socf_apply, socfQuad_apply]
  rw [← Real.sqrt_sq (norm_nonneg (A.toEuclideanLin x + b)),
    norm_sq_toEuclideanLin_add_eq_quad A b x]

/-- Packaged properties of the Moore–Penrose quadratic-form parameters `M = Aᵀ * A`,
`xStar = -A.pinv.toEuclideanLin b`, and `δ = ‖A.toEuclideanLin xStar + b‖`. -/
theorem socf_eq_socfQuad_params {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (c : EuclideanSpace ℝ ι) (d : ℝ)
    (A : Matrix κ ι ℝ) (b : EuclideanSpace ℝ κ) :
    let M := Aᵀ * A
    let xStar := -A.pinv.toEuclideanLin b
    let δ := ‖A.toEuclideanLin xStar + b‖
    socf c d A b = socfQuad c d δ M xStar ∧
      M.PosSemidef ∧ 0 ≤ δ ∧ (δ = 0 ↔ b ∈ LinearMap.range A.toEuclideanLin) :=
  ⟨socf_eq_socfQuad c d A b, posSemidef_transpose_mul_self A, norm_nonneg _,
    (mem_range_toEuclideanLin_iff_norm_pinv_eq_zero A b).symm⟩

/-- Every function satisfying `IsSOCF` admits a positive-semidefinite `socfQuad` representation with
`0 ≤ δ`. -/
theorem IsSOCF.exists_socfQuad {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : EuclideanSpace ℝ ι → ℝ} (hf : IsSOCF f) :
    ∃ (c : EuclideanSpace ℝ ι) (d δ : ℝ) (M : Matrix ι ι ℝ) (xStar : EuclideanSpace ℝ ι),
      M.PosSemidef ∧ 0 ≤ δ ∧ f = socfQuad c d δ M xStar := by
  obtain ⟨_, _, c, d, A, b, rfl⟩ := hf
  exact ⟨c, d, ‖A.toEuclideanLin (-A.pinv.toEuclideanLin b) + b‖, Aᵀ * A,
    -A.pinv.toEuclideanLin b, posSemidef_transpose_mul_self A, norm_nonneg _,
    socf_eq_socfQuad c d A b⟩

/-- `3 × 2` matrix `A = [[1, 0], [-1, 1], [0, 2]]` illustrating least-squares geometry. -/
def ex23Mat : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![-1, 1], ![0, 2]]

/-- Shift vector `b = [1, 1, -1]` paired with `ex23Mat`. -/
noncomputable def ex23Vec : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, -1]

/-- Exact Moore–Penrose pseudoinverse of `ex23Mat`. -/
theorem ex23Mat_pinv :
    ex23Mat.pinv = (1 / 9 : ℝ) • Matrix.of ![![5, -4, 2], ![1, 1, 4]] := by
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  rw [Matrix.isMoorePenroseInverse_def]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [ex23Mat, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [ex23Mat, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · refine Matrix.IsHermitian.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [ex23Mat, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · refine Matrix.IsHermitian.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp [ex23Mat, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

/-- Gram matrix `ex23Matᵀ * ex23Mat = [[2, -1], [-1, 5]]`. -/
theorem ex23Mat_transpose_mul_self :
    ex23Matᵀ * ex23Mat = Matrix.of ![![2, -1], ![-1, 5]] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [ex23Mat, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

/-- Least-squares center `xStar = -ex23Mat⁺ ex23Vec = [1 / 9, 2 / 9]`. -/
theorem ex23_xStar :
    -ex23Mat.pinv.toEuclideanLin ex23Vec = WithLp.toLp 2 ![1 / 9, 2 / 9] := by
  rw [ex23Mat_pinv]
  ext i; fin_cases i <;>
    simp [ex23Vec, Matrix.toLpLin_apply] <;> norm_num

/-- Column-space projection `ex23Mat xStar = [1 / 9, 1 / 9, 4 / 9]`. -/
theorem ex23_proj :
    ex23Mat.toEuclideanLin (WithLp.toLp 2 ![1 / 9, 2 / 9]) =
      WithLp.toLp 2 ![1 / 9, 1 / 9, 4 / 9] := by
  ext i; fin_cases i <;>
    simp [ex23Mat, Matrix.toLpLin_apply] <;> norm_num

/-- Least-squares residual distance `δ = ‖ex23Mat xStar + ex23Vec‖ = 5 / 3`. -/
theorem ex23_delta :
    ‖ex23Mat.toEuclideanLin (WithLp.toLp 2 ![1 / 9, 2 / 9]) + ex23Vec‖ = 5 / 3 := by
  rw [ex23_proj]
  have hsq : ‖WithLp.toLp 2 ![(1 / 9 : ℝ), 1 / 9, 4 / 9] + ex23Vec‖ ^ 2 = (5 / 3 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [ex23Vec, PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Real.norm_eq_abs, sq_abs]
    norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq

/-- Maximum value `socf 0 0 ex23Mat ex23Vec xStar = -5 / 3` at `xStar = [1 / 9, 2 / 9]`. -/
theorem socf_ex23_at_xStar :
    socf 0 0 ex23Mat ex23Vec (WithLp.toLp 2 ![1 / 9, 2 / 9]) = -5 / 3 := by
  rw [socf_apply, inner_zero_left, add_zero, ex23_delta]; ring

/-- Explicit quadratic-form representation of `socf 0 0 ex23Mat ex23Vec`. -/
theorem socf_ex23_eq_socfQuad :
    socf 0 0 ex23Mat ex23Vec =
      socfQuad 0 0 (5 / 3) (Matrix.of ![![2, -1], ![-1, 5]]) (WithLp.toLp 2 ![1 / 9, 2 / 9]) := by
  rw [socf_eq_socfQuad, ex23Mat_transpose_mul_self, ex23_xStar, ex23_delta]

end MDeltaForm

/-! ### Canonical `(n + 1) × n` matrix-square-root realization and `socfQuad` concavity -/

section CanonicalRealization

/-- Canonical `(n + 1) × n` matrix `[M^{1/2}; 0]` whose top `n × n` block is `CFC.sqrt M` and whose
last row is zero. -/
noncomputable def canonicalMat {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin (n + 1)) (Fin n) ℝ :=
  Matrix.of (Fin.lastCases 0 fun i j ↦ CFC.sqrt M i j)

/-- Definitional unfolding of `canonicalMat`. -/
theorem canonicalMat_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    canonicalMat M = Matrix.of (Fin.lastCases 0 fun i j ↦ CFC.sqrt M i j) := rfl

@[simp, grind =]
theorem canonicalMat_castSucc {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    canonicalMat M i.castSucc j = CFC.sqrt M i j := by simp [canonicalMat]

@[simp, grind =]
theorem canonicalMat_last {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    canonicalMat M (Fin.last n) j = 0 := by simp [canonicalMat]

/-- Canonical shift vector `[-(M^{1/2}) xStar; δ]` in `EuclideanSpace ℝ (Fin (n + 1))` whose first
`n` entries are `-(CFC.sqrt M).toEuclideanLin xStar` and whose last entry is `δ`. -/
noncomputable def canonicalVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) (δ : ℝ) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.lastCases δ fun i ↦ -((CFC.sqrt M).toEuclideanLin xStar i))

/-- Definitional unfolding of `canonicalVec`. -/
theorem canonicalVec_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
    canonicalVec M xStar δ =
      WithLp.toLp 2 (Fin.lastCases δ fun i ↦ -((CFC.sqrt M).toEuclideanLin xStar i)) := rfl

@[simp, grind =]
theorem canonicalVec_castSucc {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) (δ : ℝ) (i : Fin n) :
    canonicalVec M xStar δ i.castSucc = -((CFC.sqrt M).toEuclideanLin xStar i) := by
  simp [canonicalVec]

@[simp, grind =]
theorem canonicalVec_last {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
    canonicalVec M xStar δ (Fin.last n) = δ := by
  simp [canonicalVec]

private lemma transpose_mul_self_sqrt {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) : (CFC.sqrt M)ᵀ * CFC.sqrt M = M := by
  have hsymm : (CFC.sqrt M)ᵀ = CFC.sqrt M := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg M)).isHermitian.eq
  simpa only [hsymm] using hM.sqrt_mul_transpose_sqrt

/-- For positive-semidefinite `M : Matrix (Fin n) (Fin n) ℝ`, `xStar`, `δ`, and `x`,
`δ ^ 2 + ⟪x - xStar, M (x - xStar)⟫_ℝ` equals
`‖(canonicalMat M) x + canonicalVec M xStar δ‖ ^ 2`. -/
theorem sq_add_quad_eq_norm_sq_canonical {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (xStar : EuclideanSpace ℝ (Fin n)) (δ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    δ ^ 2 + ⟪x - xStar, M.toEuclideanLin (x - xStar)⟫_ℝ =
      ‖(canonicalMat M).toEuclideanLin x + canonicalVec M xStar δ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  have hcast : ∀ i : Fin n,
      ((canonicalMat M).toEuclideanLin x + canonicalVec M xStar δ) i.castSucc =
        (CFC.sqrt M).toEuclideanLin (x - xStar) i := by
    intro i
    rw [PiLp.add_apply, canonicalVec_castSucc, map_sub, PiLp.sub_apply]
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, sub_eq_add_neg]
  have hlast : ((canonicalMat M).toEuclideanLin x + canonicalVec M xStar δ) (Fin.last n) = δ := by
    rw [PiLp.add_apply, canonicalVec_last]
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  simp only [hcast, hlast, Real.norm_eq_abs, sq_abs]
  have htop : (∑ i : Fin n, ((CFC.sqrt M).toEuclideanLin (x - xStar) i) ^ 2) =
      ⟪x - xStar, M.toEuclideanLin (x - xStar)⟫_ℝ := by
    calc (∑ i : Fin n, ((CFC.sqrt M).toEuclideanLin (x - xStar) i) ^ 2)
        = ‖(CFC.sqrt M).toEuclideanLin (x - xStar)‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
      _ = ⟪x - xStar, ((CFC.sqrt M)ᵀ * CFC.sqrt M).toEuclideanLin (x - xStar)⟫_ℝ :=
            norm_sq_toEuclideanLin_eq_inner_transpose_mul_self (CFC.sqrt M) (x - xStar)
      _ = ⟪x - xStar, M.toEuclideanLin (x - xStar)⟫_ℝ := by rw [transpose_mul_self_sqrt hM]
  rw [htop, add_comm]

/-- For positive-semidefinite `M : Matrix (Fin n) (Fin n) ℝ`, `socfQuad c d δ M xStar` equals
`socf c d (canonicalMat M) (canonicalVec M xStar δ)`. -/
theorem socfQuad_eq_socf_canonical {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (d δ : ℝ)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef)
    (xStar : EuclideanSpace ℝ (Fin n)) :
    socfQuad c d δ M xStar = socf c d (canonicalMat M) (canonicalVec M xStar δ) := by
  ext x
  simp only [socfQuad_apply, socf_apply, sq_add_quad_eq_norm_sq_canonical hM xStar δ x,
    Real.sqrt_sq (norm_nonneg _)]

private lemma canonical_submatrix_props {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (xStar : EuclideanSpace ℝ ι) (δ : ℝ) :
    let e := Fintype.equivFin ι
    let M' := M.submatrix e.symm e.symm
    let xStar' : EuclideanSpace ℝ (Fin (Fintype.card ι)) := WithLp.toLp 2 (xStar.ofLp ∘ e.symm)
    let A : Matrix (Fin (Fintype.card ι + 1)) ι ℝ := (canonicalMat M').submatrix id e
    let b : EuclideanSpace ℝ (Fin (Fintype.card ι + 1)) := canonicalVec M' xStar' δ
    (∀ c d, socfQuad c d δ M xStar = socf c d A b) ∧
      Aᵀ * A = M ∧ (b ∈ LinearMap.range A.toEuclideanLin ↔ δ = 0) := by
  intro e M' xStar' A b
  have hM' : M'.PosSemidef := hM.submatrix e.symm
  have hAx : ∀ x : EuclideanSpace ℝ ι,
      A.toEuclideanLin x =
        (canonicalMat M').toEuclideanLin (WithLp.toLp 2 (x.ofLp ∘ e.symm)) := by
    intro x; ext k
    simp only [A, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
      Matrix.submatrix_apply, id_eq]
    rw [← e.sum_comp]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [Function.comp_apply]
  refine ⟨fun c d ↦ ?_, ?_, ?_⟩
  · ext x
    let x' : EuclideanSpace ℝ (Fin (Fintype.card ι)) := WithLp.toLp 2 (x.ofLp ∘ e.symm)
    have hquad : ⟪x - xStar, M.toEuclideanLin (x - xStar)⟫_ℝ =
        ⟪x' - xStar', M'.toEuclideanLin (x' - xStar')⟫_ℝ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, PiLp.sub_apply]
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      · rw [← e.sum_comp]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [M', x', xStar', Function.comp_apply]
      · simp [x', xStar', Function.comp_apply]
    simp only [socfQuad_apply, socf_apply]
    rw [hquad, sq_add_quad_eq_norm_sq_canonical hM' xStar' δ x', ← hAx x,
      Real.sqrt_sq (norm_nonneg _)]
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    simp only [A, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, canonicalMat_castSucc,
      canonicalMat_last, mul_zero, add_zero]
    have hmul : (∑ k : Fin (Fintype.card ι), CFC.sqrt M' k (e i) * CFC.sqrt M' k (e j)) =
        ((CFC.sqrt M')ᵀ * CFC.sqrt M') (e i) (e j) := by simp [Matrix.mul_apply]
    rw [hmul, transpose_mul_self_sqrt hM']
    simp [M']
  · refine ⟨?_, fun hδ0 ↦ ?_⟩
    · rintro ⟨x, hx⟩
      have hlast := congrArg (fun v : EuclideanSpace ℝ (Fin (Fintype.card ι + 1)) ↦
        v (Fin.last (Fintype.card ι))) hx
      rw [hAx x] at hlast
      simpa [b, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] using hlast.symm
    · subst hδ0
      refine ⟨-xStar, ?_⟩
      rw [hAx (-xStar)]
      ext k
      refine Fin.lastCases ?_ (fun i ↦ ?_) k
      · simp [b, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      · simp [b, xStar', Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Function.comp_apply]

/-- For any finite index type `ι` and positive-semidefinite `M : Matrix ι ι ℝ`,
`socfQuad c d δ M xStar` can be realized as `socf c d A b` with `A` of size
`(Fintype.card ι + 1) × ι`. -/
theorem exists_canonical_socf_of_socfQuad {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : EuclideanSpace ℝ ι) (d δ : ℝ) {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (xStar : EuclideanSpace ℝ ι) :
    ∃ (A : Matrix (Fin (Fintype.card ι + 1)) ι ℝ)
      (b : EuclideanSpace ℝ (Fin (Fintype.card ι + 1))),
      socfQuad c d δ M xStar = socf c d A b := by
  obtain ⟨hEq, _, _⟩ := canonical_submatrix_props hM xStar δ
  exact ⟨_, _, hEq c d⟩

/-- Every `socfQuad c d δ M xStar` with `M.PosSemidef` satisfies `IsSOCF`, realized with row
dimension `m = Fintype.card ι + 1`. -/
theorem isSOCF_socfQuad {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : EuclideanSpace ℝ ι) (d δ : ℝ) {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (xStar : EuclideanSpace ℝ ι) :
    IsSOCF (socfQuad c d δ M xStar) := by
  obtain ⟨A, b, hAb⟩ := exists_canonical_socf_of_socfQuad c d δ hM xStar
  exact ⟨Fintype.card ι + 1, inferInstance, c, d, A, b, hAb⟩

/-- For any positive-semidefinite matrix `M`, `socfQuad c d δ M xStar` is concave on `Set.univ`. -/
theorem concaveOn_socfQuad {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : EuclideanSpace ℝ ι) (d δ : ℝ) {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (xStar : EuclideanSpace ℝ ι) :
    ConcaveOn ℝ Set.univ (socfQuad c d δ M xStar) := by
  obtain ⟨A, b, hAb⟩ := exists_canonical_socf_of_socfQuad c d δ hM xStar
  exact hAb ▸ concaveOn_socf c d A b

/-- On a nonempty finite index type `ι`, `socfQuad c d δ M xStar` with `M.PosSemidef` is strictly
concave on `Set.univ` if and only if `M` is positive definite and `δ ≠ 0`. -/
theorem strictConcaveOn_socfQuad_iff {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (c : EuclideanSpace ℝ ι) (d δ : ℝ) {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (xStar : EuclideanSpace ℝ ι) :
    StrictConcaveOn ℝ Set.univ (socfQuad c d δ M xStar) ↔ M.PosDef ∧ δ ≠ 0 := by
  obtain ⟨hEq, hGram, hRange⟩ := canonical_submatrix_props hM xStar δ
  rw [hEq c d, strictConcaveOn_socf_iff, ← posDef_transpose_mul_self_iff_rank, hGram, hRange]

/-- On a nonempty finite index type `ι` with `0 ≤ δ`, `socfQuad c d δ M xStar` (`M.PosSemidef`) is
strictly concave on `Set.univ` if and only if `M` is positive definite and `0 < δ`. -/
theorem strictConcaveOn_socfQuad_iff_pos {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (c : EuclideanSpace ℝ ι) (d : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) {M : Matrix ι ι ℝ}
    (hM : M.PosSemidef) (xStar : EuclideanSpace ℝ ι) :
    StrictConcaveOn ℝ Set.univ (socfQuad c d δ M xStar) ↔ M.PosDef ∧ 0 < δ := by
  rw [strictConcaveOn_socfQuad_iff c d δ hM xStar]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, lt_of_le_of_ne hδ h2.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2.ne'⟩⟩

end CanonicalRealization

end Papers.arxiv_2308_01360
