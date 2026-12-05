module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenneth Beard, Aaron Welters, "Matrix
   monotonicity and concavity of the principal pivot transform", arXiv:2302.04293,
   https://arxiv.org/abs/2302.04293. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.PrincipalPivot.Basic
public import PaperLib.Analysis.Matrix.PrincipalPivot.Monotonicity
public import PaperLib.Analysis.Matrix.PrincipalPivot.Variational

/-!
# Generalized Principal Pivot Transform: Definitions, Lift, and Imaginary Part

Formalization of the foundational definitions, block identities, lifted Schur-complement
realization, and imaginary-part passivity results from Section 1 and Section 2 (through the
imaginary-part corollary) of Beard and Welters, *Matrix monotonicity and concavity of the
principal pivot transform* (`main.tex`), over any `RCLike` scalar
field `𝕜` ($\mathbb{R}$ or $\mathbb{C}$).

## Main declarations

- `Papers.arxiv_2302_04293.schurComplement_eq_sub`
- `Papers.arxiv_2302_04293.ppt_eq_fromBlocks`
- `Papers.arxiv_2302_04293.signedPrincipalPivot_eq_blockSignature_mul`
- `Papers.arxiv_2302_04293.signedPrincipalPivot_eq_fromBlocks`
- `Papers.arxiv_2302_04293.isHermitian_block_rels`
- `Papers.arxiv_2302_04293.toBlocks₂₂_le_of_le`
- `Papers.arxiv_2302_04293.principalPivotLift_eq_fromBlocks`
- `Papers.arxiv_2302_04293.prop_gppt_is_schurComplement`
- `Papers.arxiv_2302_04293.imagPart_eq_smul_sub`
- `Papers.arxiv_2302_04293.lem_imPart_schurComplement_of_isEP`
- `Papers.arxiv_2302_04293.lem_imPart_schurComplement_nonneg`
- `Papers.arxiv_2302_04293.cor_imPart_signedPrincipalPivot_of_isEP`
- `Papers.arxiv_2302_04293.cor_imPart_signedPrincipalPivot_nonneg`

## Source correspondence

Specification file: `main.tex`:
- Section 1 (`\label{notat:AMatrixPartitioned}`, Eqs. (2)–(5), lines 76–117):
  `schurComplement_eq_sub`, `ppt_eq_fromBlocks`, `signedPrincipalPivot_eq_blockSignature_mul`,
  `signedPrincipalPivot_eq_fromBlocks`, `isHermitian_block_rels`, `toBlocks₂₂_le_of_le`.
- `\label{prop:GPPTIsASchurCompl}` (lines 179–196):
  `principalPivotLift_eq_fromBlocks`, `prop_gppt_is_schurComplement`.
- `\label{lem:ImPartSchurComplementFormula}` (lines 221–244):
  `imagPart_eq_smul_sub`, `lem_imPart_schurComplement_of_isEP`,
  `lem_imPart_schurComplement_nonneg`.
- Unlabelled corollary following `\label{lem:ImPartSchurComplementFormula}` (lines 268–290):
  `cor_imPart_signedPrincipalPivot_of_isEP`, `cor_imPart_signedPrincipalPivot_nonneg`.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_04293

open Matrix
open scoped MatrixOrder ComplexOrder

/-! ### 1. Partitioned Block Identities and Principal Pivot Definitions -/

/-- Explicit block formula for the generalized `(2,2)` Schur complement
`A.toBlocks₁₁ - A.toBlocks₁₂ * A.toBlocks₂₂.pinv * A.toBlocks₂₁`. -/
theorem schurComplement_eq_sub {𝕜 m n : Type*} [RCLike 𝕜] [Fintype n]
    (A : Matrix (m ⊕ n) (m ⊕ n) 𝕜) :
    A.schurComplement₂₂ = A.toBlocks₁₁ - A.toBlocks₁₂ * A.toBlocks₂₂.pinv * A.toBlocks₂₁ :=
  Matrix.schurComplement₂₂_def A

/-- Explicit `2 × 2` block representation of the generalized principal pivot transform
`A.principalPivot`. -/
theorem ppt_eq_fromBlocks {𝕜 m n : Type*} [RCLike 𝕜] [Fintype n]
    (A : Matrix (m ⊕ n) (m ⊕ n) 𝕜) :
    A.principalPivot = Matrix.fromBlocks A.schurComplement₂₂
      (A.toBlocks₁₂ * A.toBlocks₂₂.pinv) (-(A.toBlocks₂₂.pinv * A.toBlocks₂₁))
      A.toBlocks₂₂.pinv :=
  Matrix.principalPivot_def A

/-- Realization of the signed principal pivot transform as `J * A.principalPivot`, where `J` is
the conformal block signature matrix `Matrix.blockSignature m n 𝕜`. -/
theorem signedPrincipalPivot_eq_blockSignature_mul {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix (m ⊕ n) (m ⊕ n) 𝕜) :
    A.signedPrincipalPivot = Matrix.blockSignature m n 𝕜 * A.principalPivot :=
  (Matrix.blockSignature_mul_principalPivot A).symm

/-- Explicit `2 × 2` block representation of the signed principal pivot transform
`A.signedPrincipalPivot`. -/
theorem signedPrincipalPivot_eq_fromBlocks {𝕜 m n : Type*} [RCLike 𝕜] [Fintype n]
    (A : Matrix (m ⊕ n) (m ⊕ n) 𝕜) :
    A.signedPrincipalPivot = Matrix.fromBlocks A.schurComplement₂₂
      (A.toBlocks₁₂ * A.toBlocks₂₂.pinv) (A.toBlocks₂₂.pinv * A.toBlocks₂₁)
      (-A.toBlocks₂₂.pinv) :=
  Matrix.signedPrincipalPivot_def A

/-- If a partitioned matrix `A` is Hermitian, then its diagonal blocks are Hermitian, its
off-diagonal blocks are conjugate transposes of each other, and `A.signedPrincipalPivot` is
Hermitian. -/
theorem isHermitian_block_rels {𝕜 m n : Type*} [RCLike 𝕜] [Fintype n]
    {A : Matrix (m ⊕ n) (m ⊕ n) 𝕜} (hA : A.IsHermitian) :
    A.toBlocks₁₁.IsHermitian ∧ A.toBlocks₁₂ᴴ = A.toBlocks₂₁ ∧
      A.toBlocks₂₁ᴴ = A.toBlocks₁₂ ∧ A.toBlocks₂₂.IsHermitian ∧
      A.signedPrincipalPivot.IsHermitian := by
  have ⟨h11, h12, h21, h22⟩ := isHermitian_fromBlocks_iff.mp (A.fromBlocks_toBlocks.symm ▸ hA)
  exact ⟨h11, h12, h21, h22, hA.signedPrincipalPivot⟩

/-- Loewner order `A ≤ B` on partitioned matrices implies `A.toBlocks₂₂ ≤ B.toBlocks₂₂` on the
`(2,2)` block. -/
theorem toBlocks₂₂_le_of_le {𝕜 m n : Type*} [RCLike 𝕜]
    {A B : Matrix (m ⊕ n) (m ⊕ n) 𝕜} (hAB : A ≤ B) :
    A.toBlocks₂₂ ≤ B.toBlocks₂₂ := by
  rw [Matrix.le_iff] at hAB ⊢
  have h22 : (B - A).submatrix Sum.inr Sum.inr = B.toBlocks₂₂ - A.toBlocks₂₂ := rfl
  exact h22 ▸ hAB.submatrix Sum.inr

/-! ### 2. Lifted Schur-Complement Realization -/

/-- Explicit block form of the augmented matrix `A.principalPivotLift`. -/
theorem principalPivotLift_eq_fromBlocks {𝕜 m n : Type*} [RCLike 𝕜] [Fintype n]
    (A : Matrix (m ⊕ n) (m ⊕ n) 𝕜) :
    A.principalPivotLift =
      Matrix.fromBlocks (Matrix.fromBlocks A.toBlocks₁₁ 0 0 0)
        (Matrix.fromRows A.toBlocks₁₂ (-(A.toBlocks₂₂.pinv * A.toBlocks₂₂)))
        (Matrix.fromCols A.toBlocks₂₁ (-(A.toBlocks₂₂ * A.toBlocks₂₂.pinv))) A.toBlocks₂₂ :=
  Matrix.principalPivotLift_def A

/-- The signed principal pivot transform `A.signedPrincipalPivot` equals the generalized `(2,2)`
Schur complement of `A.principalPivotLift`, and `A.toBlocks₂₂ * A.toBlocks₂₂.pinv` and
`A.toBlocks₂₂.pinv * A.toBlocks₂₂` induce the orthogonal projections onto
`LinearMap.range A.toBlocks₂₂.toEuclideanLin` and `LinearMap.range A.toBlocks₂₂ᴴ.toEuclideanLin`,
respectively. -/
theorem prop_gppt_is_schurComplement {𝕜 m n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (A : Matrix (m ⊕ n) (m ⊕ n) 𝕜) :
    A.signedPrincipalPivot = A.principalPivotLift.schurComplement₂₂ ∧
      (A.toBlocks₂₂ * A.toBlocks₂₂.pinv).toEuclideanLin =
        (LinearMap.range A.toBlocks₂₂.toEuclideanLin).starProjection ∧
      (A.toBlocks₂₂.pinv * A.toBlocks₂₂).toEuclideanLin =
        (LinearMap.range A.toBlocks₂₂ᴴ.toEuclideanLin).starProjection :=
  ⟨Matrix.signedPrincipalPivot_eq_schurComplement₂₂_principalPivotLift A,
    Matrix.toEuclideanLin_mul_pinv_eq_starProjection A.toBlocks₂₂,
    Matrix.toEuclideanLin_pinv_mul_eq_starProjection A.toBlocks₂₂⟩

/-! ### 3. Imaginary-Part Congruence for the Schur Complement -/

/-- Explicit formula for the imaginary part `M.imagPart` in `Matrix m m ℂ` via `cplxEmbed 𝕜`. -/
theorem imagPart_eq_smul_sub {𝕜 m : Type*} [RCLike 𝕜] (M : Matrix m m 𝕜) :
    M.imagPart = ((2 * Complex.I)⁻¹ : ℂ) • (M.map (cplxEmbed 𝕜) - (M.map (cplxEmbed 𝕜))ᴴ) :=
  Matrix.imagPart_def M

/-- If `A.toBlocks₂₂` is an EP matrix, then both `A.schurComplement₂₂` and
`A.schurComplement₂₂.imagPart` are given by congruence with
`fromRows 1 (-(A.toBlocks₂₂.pinv * A.toBlocks₂₁))`. -/
theorem lem_imPart_schurComplement_of_isEP {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq m] {A : Matrix (m ⊕ n) (m ⊕ n) 𝕜}
    (hEP : A.toBlocks₂₂.IsEP) :
    A.schurComplement₂₂ =
        (fromRows (1 : Matrix m m 𝕜) (-(A.toBlocks₂₂.pinv * A.toBlocks₂₁)))ᴴ * A *
          fromRows 1 (-(A.toBlocks₂₂.pinv * A.toBlocks₂₁)) ∧
      A.schurComplement₂₂.imagPart =
        ((fromRows (1 : Matrix m m 𝕜) (-(A.toBlocks₂₂.pinv * A.toBlocks₂₁))).map
          (cplxEmbed 𝕜))ᴴ * A.imagPart *
          (fromRows (1 : Matrix m m 𝕜) (-(A.toBlocks₂₂.pinv * A.toBlocks₂₁))).map
            (cplxEmbed 𝕜) :=
  ⟨hEP.schurComplement₂₂_eq_conj, hEP.imagPart_schurComplement₂₂⟩

/-- If `0 ≤ A.imagPart`, then `A.toBlocks₂₂` is an EP matrix and
`0 ≤ A.schurComplement₂₂.imagPart`. -/
theorem lem_imPart_schurComplement_nonneg {𝕜 m n : Type*} [RCLike 𝕜] [Finite m] [Fintype n]
    {A : Matrix (m ⊕ n) (m ⊕ n) 𝕜} (hIm : 0 ≤ A.imagPart) :
    A.toBlocks₂₂.IsEP ∧ 0 ≤ A.schurComplement₂₂.imagPart := by
  have h22 : 0 ≤ A.toBlocks₂₂.imagPart :=
    Matrix.nonneg_iff_posSemidef.mpr (Matrix.nonneg_iff_posSemidef.mp hIm).imagPart_toBlocks₂₂
  exact ⟨IsEP.of_imagPart_posSemidef h22,
    schurComplement₂₂_imagPart_posSemidef_of_posSemidef hIm⟩

/-! ### 4. Imaginary-Part Congruence for the Signed Principal Pivot Transform -/

/-- If `A.toBlocks₂₂` is an EP matrix, then `A.signedPrincipalPivot` is congruent to
`A.principalPivotLift` via
`fromRows 1 (-(A.principalPivotLift.toBlocks₂₂.pinv * A.principalPivotLift.toBlocks₂₁))`,
and `A.signedPrincipalPivot.imagPart` is congruent to `A.imagPart` via
`fromBlocks 1 0 (-(A.toBlocks₂₂.pinv * A.toBlocks₂₁)) A.toBlocks₂₂.pinv`. -/
theorem cor_imPart_signedPrincipalPivot_of_isEP {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] {A : Matrix (m ⊕ n) (m ⊕ n) 𝕜}
    (hEP : A.toBlocks₂₂.IsEP) :
    A.signedPrincipalPivot =
        (fromRows (1 : Matrix (m ⊕ n) (m ⊕ n) 𝕜)
          (-(A.principalPivotLift.toBlocks₂₂.pinv * A.principalPivotLift.toBlocks₂₁)))ᴴ *
          A.principalPivotLift *
          fromRows 1
            (-(A.principalPivotLift.toBlocks₂₂.pinv * A.principalPivotLift.toBlocks₂₁)) ∧
      A.signedPrincipalPivot.imagPart =
        ((fromBlocks 1 0 (-(A.toBlocks₂₂.pinv * A.toBlocks₂₁)) A.toBlocks₂₂.pinv).map
          (cplxEmbed 𝕜))ᴴ * A.imagPart *
          (fromBlocks 1 0 (-(A.toBlocks₂₂.pinv * A.toBlocks₂₁)) A.toBlocks₂₂.pinv).map
            (cplxEmbed 𝕜) := by
  refine ⟨?_, hEP.imagPart_signedPrincipalPivot⟩
  rw [signedPrincipalPivot_eq_schurComplement₂₂_principalPivotLift]
  have hEP' : A.principalPivotLift.toBlocks₂₂.IsEP := by rwa [principalPivotLift_toBlocks₂₂]
  exact hEP'.schurComplement₂₂_eq_conj

/-- If `0 ≤ A.imagPart`, then `0 ≤ A.signedPrincipalPivot.imagPart`. -/
theorem cor_imPart_signedPrincipalPivot_nonneg {𝕜 m n : Type*} [RCLike 𝕜] [Finite m] [Fintype n]
    {A : Matrix (m ⊕ n) (m ⊕ n) 𝕜} (hIm : 0 ≤ A.imagPart) :
    0 ≤ A.signedPrincipalPivot.imagPart :=
  signedPrincipalPivot_imagPart_posSemidef_of_posSemidef hIm

end Papers.arxiv_2302_04293
