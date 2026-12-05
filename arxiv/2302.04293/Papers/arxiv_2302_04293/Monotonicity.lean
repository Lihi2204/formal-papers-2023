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
public import PaperLib.Analysis.Matrix.PseudoinverseOrder

/-!
# Matrix Monotonicity of the Generalized Principal Pivot Transform

Paper-faithful Lean 4 formalization of the Loewner monotonicity results from Kenneth Beard and
Aaron Welters, *Matrix monotonicity and concavity of the principal pivot transform*
(`main.tex`, Section `\label{sec:MainResultsMotivAndRelevWork}`,
Theorem `\label{thm:IntroMainThmPaperMonoGPPT}` / Eq. `\label{IntroMainThmPaperMonoSchurCompl}`,
and Section `\label{sec:PrfMonoPPT}`, lines 495–933 and 990–1066), reusing the theorems in
`PaperLib.Analysis.Matrix.PrincipalPivot` and `PaperLib.Analysis.Matrix.PseudoinverseOrder`.

## Main declarations

- `Papers.arxiv_2302_04293.formula_diffPPT_eq_fromBlocks`,
  `Papers.arxiv_2302_04293.formula_schurComplDiffPPT`: block and Schur-complement difference
  formulas for `Matrix.signedPrincipalPivot`.
- `Papers.arxiv_2302_04293.lem_albert_posSemidef_iff`,
  `Papers.arxiv_2302_04293.rem_ker_range_block_duality`,
  `Papers.arxiv_2302_04293.cor_signedPrincipalPivot_le_iff`: Albert's nonnegative definiteness
  criterion, block kernel–range duality, and the block Loewner criterion for
  `Matrix.signedPrincipalPivot`.
- `Papers.arxiv_2302_04293.lem_monotMoorePenrosePseudoInv`,
  `Papers.arxiv_2302_04293.lem_monotMoorePenrosePseudoInv_psd`: kernel–inertia and
  positive-semidefinite characterizations of Moore–Penrose pseudoinverse monotonicity.
- `Papers.arxiv_2302_04293.lem_genAitken_blockDiag`,
  `Papers.arxiv_2302_04293.lem_genAitken_unique`,
  `Papers.arxiv_2302_04293.prop_kerRan_diff_schurComplement`: generalized Aitken block
  diagonalization and the difference-block kernel/range and Schur-complement identities.
- `Papers.arxiv_2302_04293.lem_monotMPInv_det_iff_disjoint_spectrum`,
  `Papers.arxiv_2302_04293.lem_monotMPInv_spectral_of_le`: spectral characterization of inverse
  Loewner monotonicity.
- `Papers.arxiv_2302_04293.thm_mono_signedPrincipalPivot`,
  `Papers.arxiv_2302_04293.thm_mono_signedPrincipalPivot_iff_pinv_le`,
  `Papers.arxiv_2302_04293.thm_mono_signedPrincipalPivot_iff_rank_const`,
  `Papers.arxiv_2302_04293.thm_mono_schurComplement₂₂_le_of_signedPrincipalPivot_le`,
  `Papers.arxiv_2302_04293.thm_mono_schurComplement₂₂_le_of_pinv_le`,
  `Papers.arxiv_2302_04293.thm_mono_schurComplement₂₂_le_of_rank_const`: main Loewner
  monotonicity equivalence for `Matrix.signedPrincipalPivot` and implied Schur-complement
  monotonicity.

## Source correspondence

Corresponds to `main.tex`:
- Theorem `\label{thm:IntroMainThmPaperMonoGPPT}` & Eq. `\label{IntroMainThmPaperMonoSchurCompl}`
  (lines 119–134): `thm_mono_signedPrincipalPivot`,
  `thm_mono_signedPrincipalPivot_iff_pinv_le`, `thm_mono_signedPrincipalPivot_iff_rank_const`,
  `thm_mono_schurComplement₂₂_le_of_signedPrincipalPivot_le`,
  `thm_mono_schurComplement₂₂_le_of_pinv_le`, `thm_mono_schurComplement₂₂_le_of_rank_const`.
- Eqs. `\label{formula:DiffPPTOfAAndBMatrixPartitioned}` &
  `\label{formula:SchurComplDiffPPTOfAAndBMatrixPartitioned}` (lines 507–514):
  `formula_diffPPT_eq_fromBlocks`, `formula_schurComplDiffPPT`.
- Lemma `\label{lem:NecSuffCondPosMatrixUsingSchurCompl}` (lines 517–522):
  `lem_albert_posSemidef_iff`.
- Unlabelled Remark (lines 523–525): `rem_ker_range_block_duality`.
- Corollary `\label{cor:NecSuffCondMatricesForMonotJPPT}` (lines 528–538):
  `cor_signedPrincipalPivot_le_iff`.
- Lemma `\label{lem:MonotMoorePenosePseudoInv}` (lines 544–550):
  `lem_monotMoorePenrosePseudoInv`, `lem_monotMoorePenrosePseudoInv_psd`.
- Lemma `\label{lem:GenLem6_1In01CW}` (lines 553–576):
  `lem_genAitken_blockDiag`, `lem_genAitken_unique`.
- Proposition `\label{prop:KerRanConditionForJPPTMonoResult}` (lines 665–681):
  `prop_kerRan_diff_schurComplement`.
- Lemma `\label{lem:MonotMPInvSpectralCharacterization}` (lines 992–1001):
  `lem_monotMPInv_det_iff_disjoint_spectrum`, `lem_monotMPInv_spectral_of_le`.

## Formalization notes

Minor proof-text typos in `main.tex` (`A/A_{11}` for `A/A_{22}`
on lines 595 and 620, and `\mathrm{Im} z > 0` for `\mathrm{Im} t > 0` on line 1008) do not affect
any theorem statements.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_04293

open Matrix
open scoped MatrixOrder ComplexOrder

/-! ### 1. Block Difference Formulas for `signedPrincipalPivot` -/

section DiffPPTFormulas

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype n]

/-- **Difference block formula for `Matrix.signedPrincipalPivot`**: for conformally partitioned
matrices `A` and `B`, `B.signedPrincipalPivot - A.signedPrincipalPivot` decomposes blockwise into
differences of generalized Schur complements, off-diagonal pseudoinverse products, and negated
pseudoinverses. -/
theorem formula_diffPPT_eq_fromBlocks (A B : Matrix (m ⊕ n) (m ⊕ n) 𝕜) :
    B.signedPrincipalPivot - A.signedPrincipalPivot =
      fromBlocks (B.schurComplement₂₂ - A.schurComplement₂₂)
        (B.toBlocks₁₂ * B.toBlocks₂₂.pinv - A.toBlocks₁₂ * A.toBlocks₂₂.pinv)
        (B.toBlocks₂₂.pinv * B.toBlocks₂₁ - A.toBlocks₂₂.pinv * A.toBlocks₂₁)
        (A.toBlocks₂₂.pinv - B.toBlocks₂₂.pinv) := by
  rw [signedPrincipalPivot_def, signedPrincipalPivot_def]
  ext (i | i) (j | j) <;> simp [sub_eq_add_neg, add_comm]

/-- **Schur complement of `B.signedPrincipalPivot - A.signedPrincipalPivot`**: expresses the
generalized `(2,2)` Schur complement of `B.signedPrincipalPivot - A.signedPrincipalPivot` in terms
of the block differences of `A` and `B`. -/
theorem formula_schurComplDiffPPT (A B : Matrix (m ⊕ n) (m ⊕ n) 𝕜) :
    (B.signedPrincipalPivot - A.signedPrincipalPivot).schurComplement₂₂ =
      B.schurComplement₂₂ - A.schurComplement₂₂ -
        (B.toBlocks₁₂ * B.toBlocks₂₂.pinv - A.toBlocks₁₂ * A.toBlocks₂₂.pinv) *
          (A.toBlocks₂₂.pinv - B.toBlocks₂₂.pinv).pinv *
          (B.toBlocks₂₂.pinv * B.toBlocks₂₁ - A.toBlocks₂₂.pinv * A.toBlocks₂₁) := by
  rw [formula_diffPPT_eq_fromBlocks, schurComplement₂₂_fromBlocks]

end DiffPPTFormulas

/-! ### 2. Albert Conditions, Kernel–Range Dualities, and Pivot Difference Criterion -/

section AlbertAndDualities

/-- **Albert's nonnegative definiteness conditions**: a Hermitian partitioned matrix `A` satisfies
`0 ≤ A` if and only if `0 ≤ A.toBlocks₂₂`,
`LinearMap.ker A.toBlocks₂₂.mulVecLin ≤ LinearMap.ker A.toBlocks₁₂.mulVecLin`, and
`0 ≤ A.schurComplement₂₂`. -/
theorem lem_albert_posSemidef_iff {𝕜 m n : Type*} [RCLike 𝕜] [Finite m] [Fintype n]
    {A : Matrix (m ⊕ n) (m ⊕ n) 𝕜} (hA : A.IsHermitian) :
    0 ≤ A ↔
      0 ≤ A.toBlocks₂₂ ∧
        LinearMap.ker A.toBlocks₂₂.mulVecLin ≤ LinearMap.ker A.toBlocks₁₂.mulVecLin ∧
        0 ≤ A.schurComplement₂₂ := by
  simp only [Matrix.nonneg_iff_posSemidef]
  exact hA.posSemidef_iff_toBlocks₂₂_and_ker_le_and_schurComplement₂₂

/-- **Block kernel–range duality**: for any partitioned matrix `A`,
`ker A.toBlocks₂₂ ≤ ker A.toBlocks₁₂` if and only if `ran Aᴴ.toBlocks₂₁ ≤ ran Aᴴ.toBlocks₂₂`, and
`ran A.toBlocks₂₁ ≤ ran A.toBlocks₂₂` if and only if `ker Aᴴ.toBlocks₂₂ ≤ ker Aᴴ.toBlocks₁₂`. -/
theorem rem_ker_range_block_duality {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (A : Matrix (m ⊕ n) (m ⊕ n) 𝕜) :
    (LinearMap.ker A.toBlocks₂₂.mulVecLin ≤ LinearMap.ker A.toBlocks₁₂.mulVecLin ↔
        LinearMap.range Aᴴ.toBlocks₂₁.mulVecLin ≤ LinearMap.range Aᴴ.toBlocks₂₂.mulVecLin) ∧
      (LinearMap.range A.toBlocks₂₁.mulVecLin ≤ LinearMap.range A.toBlocks₂₂.mulVecLin ↔
        LinearMap.ker Aᴴ.toBlocks₂₂.mulVecLin ≤ LinearMap.ker Aᴴ.toBlocks₁₂.mulVecLin) :=
  ⟨ker_toBlocks₂₂_le_ker_toBlocks₁₂_iff_range_conjTranspose A,
    range_toBlocks₂₁_le_range_toBlocks₂₂_iff_ker_conjTranspose A⟩

/-- **Difference criterion for `Matrix.signedPrincipalPivot`**: for Hermitian partitioned
matrices `A` and `B`, `A.signedPrincipalPivot ≤ B.signedPrincipalPivot` holds if and only if
`B.toBlocks₂₂.pinv ≤ A.toBlocks₂₂.pinv`,
`ker (A.toBlocks₂₂.pinv - B.toBlocks₂₂.pinv) ≤`
`ker (B.toBlocks₁₂ * B.toBlocks₂₂.pinv - A.toBlocks₁₂ * A.toBlocks₂₂.pinv)`,
and the generalized `(2,2)` Schur complement of `B.signedPrincipalPivot - A.signedPrincipalPivot`
is positive semidefinite. -/
theorem cor_signedPrincipalPivot_le_iff {𝕜 m n : Type*} [RCLike 𝕜] [Finite m] [Fintype n]
    {A B : Matrix (m ⊕ n) (m ⊕ n) 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    A.signedPrincipalPivot ≤ B.signedPrincipalPivot ↔
      B.toBlocks₂₂.pinv ≤ A.toBlocks₂₂.pinv ∧
        LinearMap.ker (A.toBlocks₂₂.pinv - B.toBlocks₂₂.pinv).mulVecLin ≤
          LinearMap.ker (B.toBlocks₁₂ * B.toBlocks₂₂.pinv -
            A.toBlocks₁₂ * A.toBlocks₂₂.pinv).mulVecLin ∧
        0 ≤ B.schurComplement₂₂ - A.schurComplement₂₂ -
          (B.toBlocks₁₂ * B.toBlocks₂₂.pinv - A.toBlocks₁₂ * A.toBlocks₂₂.pinv) *
            (A.toBlocks₂₂.pinv - B.toBlocks₂₂.pinv).pinv *
            (B.toBlocks₂₂.pinv * B.toBlocks₂₁ - A.toBlocks₂₂.pinv * A.toBlocks₂₁) :=
  hA.signedPrincipalPivot_le_iff hB

end AlbertAndDualities

/-! ### 3. Monotonicity of the Moore–Penrose Pseudoinverse -/

section PinvMonotonicity

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m]

/-- **Kernel–inertia characterization of pseudoinverse monotonicity**: for Hermitian matrices
`C ≤ D`, `D.pinv ≤ C.pinv` holds if and only if `ker C = ker D` and
`hC.negInertia = hD.negInertia`. -/
theorem lem_monotMoorePenrosePseudoInv {C D : Matrix m m 𝕜}
    (hC : C.IsHermitian) (hD : D.IsHermitian) (hCD : C ≤ D) :
    D.pinv ≤ C.pinv ↔
      LinearMap.ker C.mulVecLin = LinearMap.ker D.mulVecLin ∧ hC.negInertia = hD.negInertia :=
  hC.pinv_le_pinv_iff_ker_eq_and_negInertia_eq hD hCD

/-- **Positive-semidefinite pseudoinverse monotonicity**: if `0 ≤ C` and `C ≤ D`, then
`D.pinv ≤ C.pinv` holds if and only if `ker C = ker D`. -/
theorem lem_monotMoorePenrosePseudoInv_psd {C D : Matrix m m 𝕜} (hC : 0 ≤ C) (hCD : C ≤ D) :
    D.pinv ≤ C.pinv ↔ LinearMap.ker C.mulVecLin = LinearMap.ker D.mulVecLin :=
  (Matrix.nonneg_iff_posSemidef.mp hC).pinv_le_pinv_iff_ker_eq hCD

end PinvMonotonicity

/-! ### 4. Generalized Aitken Diagonalization and Difference Schur-Complement Identity -/

section AitkenAndDiffSchur

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

/-- **Generalized Aitken block diagonalization**: a unitriangular block diagonalization
`blockUpperShear (-X) * A * blockLowerShear (-Y) = fromBlocks W 0 0 Z` exists if and only if
`LinearMap.ker A.toBlocks₂₂.mulVecLin ≤ LinearMap.ker A.toBlocks₁₂.mulVecLin` and
`LinearMap.range A.toBlocks₂₁.mulVecLin ≤ LinearMap.range A.toBlocks₂₂.mulVecLin`. -/
theorem lem_genAitken_blockDiag [DecidableEq m] [DecidableEq n] (A : Matrix (m ⊕ n) (m ⊕ n) 𝕜) :
    (∃ (X : Matrix m n 𝕜) (Y : Matrix n m 𝕜) (W : Matrix m m 𝕜) (Z : Matrix n n 𝕜),
        blockUpperShear (-X) * A * blockLowerShear (-Y) = fromBlocks W 0 0 Z) ↔
      LinearMap.ker A.toBlocks₂₂.mulVecLin ≤ LinearMap.ker A.toBlocks₁₂.mulVecLin ∧
        LinearMap.range A.toBlocks₂₁.mulVecLin ≤ LinearMap.range A.toBlocks₂₂.mulVecLin :=
  genAitken_eq_fromBlocks_iff A

/-- **Uniqueness of diagonal blocks in generalized Aitken block diagonalization**: whenever
`blockUpperShear (-X) * A * blockLowerShear (-Y) = fromBlocks W 0 0 Z`, necessarily
`Z = A.toBlocks₂₂` and `W = A.schurComplement₂₂`. -/
theorem lem_genAitken_unique [DecidableEq m] [DecidableEq n]
    {A : Matrix (m ⊕ n) (m ⊕ n) 𝕜} {X : Matrix m n 𝕜} {Y : Matrix n m 𝕜}
    {W : Matrix m m 𝕜} {Z : Matrix n n 𝕜}
    (h : blockUpperShear (-X) * A * blockLowerShear (-Y) = fromBlocks W 0 0 Z) :
    Z = A.toBlocks₂₂ ∧ W = A.schurComplement₂₂ :=
  let ⟨hZ, hW, _⟩ := eq_of_blockUpperShear_mul_mul_blockLowerShear h
  ⟨hZ, hW⟩

/-- **Difference-block kernel/range inclusions and Schur-complement identity**: under equal
kernels and ranges of `A.toBlocks₂₂` and `B.toBlocks₂₂`, together with
`ker (B.toBlocks₂₂ - A.toBlocks₂₂) ≤ ker (B.toBlocks₁₂ - A.toBlocks₁₂)` and
`ran (B.toBlocks₂₁ - A.toBlocks₂₁) ≤ ran (B.toBlocks₂₂ - A.toBlocks₂₂)`, establishes all four
difference-block kernel, range, quadratic-form, and Schur-complement identities. -/
theorem prop_kerRan_diff_schurComplement {A B : Matrix (m ⊕ n) (m ⊕ n) 𝕜}
    (hker : LinearMap.ker A.toBlocks₂₂.mulVecLin = LinearMap.ker B.toBlocks₂₂.mulVecLin)
    (hrange : LinearMap.range A.toBlocks₂₂.mulVecLin = LinearMap.range B.toBlocks₂₂.mulVecLin)
    (hker_diff : LinearMap.ker (B.toBlocks₂₂ - A.toBlocks₂₂).mulVecLin ≤
      LinearMap.ker (B.toBlocks₁₂ - A.toBlocks₁₂).mulVecLin)
    (hrange_diff : LinearMap.range (B.toBlocks₂₁ - A.toBlocks₂₁).mulVecLin ≤
      LinearMap.range (B.toBlocks₂₂ - A.toBlocks₂₂).mulVecLin) :
    LinearMap.ker (A.toBlocks₂₂.pinv - B.toBlocks₂₂.pinv).mulVecLin ≤
        LinearMap.ker (B.toBlocks₁₂ * B.toBlocks₂₂.pinv -
          A.toBlocks₁₂ * A.toBlocks₂₂.pinv).mulVecLin ∧
      LinearMap.range (B.toBlocks₂₂.pinv * B.toBlocks₂₁ -
          A.toBlocks₂₂.pinv * A.toBlocks₂₁).mulVecLin ≤
        LinearMap.range (A.toBlocks₂₂.pinv - B.toBlocks₂₂.pinv).mulVecLin ∧
      (A.toBlocks₁₂ * A.toBlocks₂₂.pinv - B.toBlocks₁₂ * B.toBlocks₂₂.pinv) *
          (A.toBlocks₂₂.pinv - B.toBlocks₂₂.pinv).pinv *
          (A.toBlocks₂₂.pinv * A.toBlocks₂₁ - B.toBlocks₂₂.pinv * B.toBlocks₂₁) =
        (A.toBlocks₁₂ * A.toBlocks₂₂.pinv - B.toBlocks₁₂ * B.toBlocks₂₂.pinv) *
          (A.toBlocks₂₂ + A.toBlocks₂₂ * (B.toBlocks₂₂ - A.toBlocks₂₂).pinv * A.toBlocks₂₂) *
          (A.toBlocks₂₂.pinv * A.toBlocks₂₁ - B.toBlocks₂₂.pinv * B.toBlocks₂₁) ∧
      (B - A).schurComplement₂₂ = B.schurComplement₂₂ - A.schurComplement₂₂ -
        (B.toBlocks₁₂ * B.toBlocks₂₂.pinv - A.toBlocks₁₂ * A.toBlocks₂₂.pinv) *
          (A.toBlocks₂₂.pinv - B.toBlocks₂₂.pinv).pinv *
          (B.toBlocks₂₂.pinv * B.toBlocks₂₁ - A.toBlocks₂₂.pinv * A.toBlocks₂₁) :=
  ⟨ker_pinv_sub_pinv_le_of_ker_eq hrange hker_diff,
    range_pinv_mul_sub_le_of_range_eq hker hrange_diff,
    quad_pinv_sub_pinv_eq hker hrange hker_diff hrange_diff,
    schurComplement₂₂_sub_eq_sub_schurComplement₂₂ hker hrange hker_diff hrange_diff⟩

end AitkenAndDiffSchur

/-! ### 5. Spectral Characterization of Inverse Loewner Monotonicity -/

section SpectralCharacterization

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]

/-- **Pencil nonsingularity vs. nonpositive real spectrum**: for square matrices `C, D` with
`IsUnit D`, `((1 - t) • C + t • D).det ≠ 0` for all `t ∈ [0, 1]` if and only if
`spectrum ℂ ((D⁻¹ * C).map (cplxEmbed 𝕜))` is disjoint from `(-∞, 0]`. -/
theorem lem_monotMPInv_det_iff_disjoint_spectrum {C D : Matrix m m 𝕜} (hDu : IsUnit D) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, (((1 - t) • C + t • D)).det ≠ 0) ↔
      ∀ r : ℝ, r ≤ 0 → (r : ℂ) ∉ spectrum ℂ ((D⁻¹ * C).map (cplxEmbed 𝕜)) :=
  det_convex_combo_ne_zero_iff_disjoint_spectrum hDu

/-- **Spectral characterization of inverse Loewner monotonicity**: if `D` is Hermitian and
invertible and `C ≤ D`, then every complex eigenvalue of `D⁻¹ * C` is real and
`spectrum ℂ ((D⁻¹ * C).map (cplxEmbed 𝕜))` is disjoint from `(-∞, 0]` if and only if
`D⁻¹ ≤ C⁻¹`. -/
theorem lem_monotMPInv_spectral_of_le {C D : Matrix m m 𝕜}
    (hD : D.IsHermitian) (hDu : IsUnit D) (hCD : C ≤ D) :
    (∀ μ ∈ spectrum ℂ ((D⁻¹ * C).map (cplxEmbed 𝕜)), μ.im = 0) ∧
      ((∀ r : ℝ, r ≤ 0 → (r : ℂ) ∉ spectrum ℂ ((D⁻¹ * C).map (cplxEmbed 𝕜))) ↔ D⁻¹ ≤ C⁻¹) :=
  ⟨hD.spectrum_cplxEmbed_inv_mul_subset_real hDu hCD, hD.disjoint_spectrum_iff_inv_le_inv hDu hCD⟩

end SpectralCharacterization

/-! ### 6. Main Theorem: Loewner Monotonicity of `signedPrincipalPivot` -/

section MainTheorem

/-- **Main Loewner monotonicity theorem for the generalized principal pivot transform**: for
conformally partitioned Hermitian matrices `A ≤ B`, the three conditions
`A.signedPrincipalPivot ≤ B.signedPrincipalPivot`, `B.toBlocks₂₂.pinv ≤ A.toBlocks₂₂.pinv`, and
constancy of `((1 - t) • A.toBlocks₂₂ + t • B.toBlocks₂₂).rank` on `t ∈ [0, 1]` are equivalent,
and any of them implies `A.schurComplement₂₂ ≤ B.schurComplement₂₂`. -/
theorem thm_mono_signedPrincipalPivot {𝕜 m n : Type*} [RCLike 𝕜] [Finite m] [Fintype n]
    {A B : Matrix (m ⊕ n) (m ⊕ n) 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : A ≤ B) :
    List.TFAE [
      A.signedPrincipalPivot ≤ B.signedPrincipalPivot,
      B.toBlocks₂₂.pinv ≤ A.toBlocks₂₂.pinv,
      ∃ r : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1, ((1 - t) • A.toBlocks₂₂ + t • B.toBlocks₂₂).rank = r
    ] ∧
      ((A.signedPrincipalPivot ≤ B.signedPrincipalPivot ∨
          B.toBlocks₂₂.pinv ≤ A.toBlocks₂₂.pinv ∨
          ∃ r : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
            ((1 - t) • A.toBlocks₂₂ + t • B.toBlocks₂₂).rank = r) →
        A.schurComplement₂₂ ≤ B.schurComplement₂₂) := by
  refine ⟨?_, ?_⟩
  · tfae_have 1 ↔ 2 := hA.signedPrincipalPivot_le_iff_pinv_le hB hAB
    tfae_have 1 ↔ 3 := hA.signedPrincipalPivot_le_iff_rank_convex_combo_const hB hAB
    tfae_finish
  · rintro (h | h | h)
    · exact schurComplement₂₂_le_of_signedPrincipalPivot_le h
    · exact hA.schurComplement₂₂_le_of_pinv_le hB hAB h
    · exact hA.schurComplement₂₂_le_of_rank_convex_combo_const hB hAB h

/-- Under `A ≤ B` for Hermitian `A, B`, `A.signedPrincipalPivot ≤ B.signedPrincipalPivot` holds
if and only if `B.toBlocks₂₂.pinv ≤ A.toBlocks₂₂.pinv`. -/
theorem thm_mono_signedPrincipalPivot_iff_pinv_le {𝕜 m n : Type*} [RCLike 𝕜] [Finite m] [Fintype n]
    {A B : Matrix (m ⊕ n) (m ⊕ n) 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : A ≤ B) :
    A.signedPrincipalPivot ≤ B.signedPrincipalPivot ↔ B.toBlocks₂₂.pinv ≤ A.toBlocks₂₂.pinv :=
  hA.signedPrincipalPivot_le_iff_pinv_le hB hAB

/-- Under `A ≤ B` for Hermitian `A, B`, `A.signedPrincipalPivot ≤ B.signedPrincipalPivot` holds
if and only if `t ↦ ((1 - t) • A.toBlocks₂₂ + t • B.toBlocks₂₂).rank` is constant on `[0, 1]`. -/
theorem thm_mono_signedPrincipalPivot_iff_rank_const {𝕜 m n : Type*} [RCLike 𝕜] [Finite m]
    [Fintype n] {A B : Matrix (m ⊕ n) (m ⊕ n) 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hAB : A ≤ B) :
    A.signedPrincipalPivot ≤ B.signedPrincipalPivot ↔
      ∃ r : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1, ((1 - t) • A.toBlocks₂₂ + t • B.toBlocks₂₂).rank = r :=
  hA.signedPrincipalPivot_le_iff_rank_convex_combo_const hB hAB

/-- Monotonicity of the signed principal pivot transform implies monotonicity of the generalized
`(2,2)` Schur complement: `A.signedPrincipalPivot ≤ B.signedPrincipalPivot` yields
`A.schurComplement₂₂ ≤ B.schurComplement₂₂`. -/
theorem thm_mono_schurComplement₂₂_le_of_signedPrincipalPivot_le {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype n] {A B : Matrix (m ⊕ n) (m ⊕ n) 𝕜}
    (h : A.signedPrincipalPivot ≤ B.signedPrincipalPivot) :
    A.schurComplement₂₂ ≤ B.schurComplement₂₂ :=
  schurComplement₂₂_le_of_signedPrincipalPivot_le h

/-- Under `A ≤ B` for Hermitian `A, B`, `B.toBlocks₂₂.pinv ≤ A.toBlocks₂₂.pinv` implies
`A.schurComplement₂₂ ≤ B.schurComplement₂₂`. -/
theorem thm_mono_schurComplement₂₂_le_of_pinv_le {𝕜 m n : Type*} [RCLike 𝕜] [Finite m]
    [Fintype n] {A B : Matrix (m ⊕ n) (m ⊕ n) 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hAB : A ≤ B) (hpinv : B.toBlocks₂₂.pinv ≤ A.toBlocks₂₂.pinv) :
    A.schurComplement₂₂ ≤ B.schurComplement₂₂ :=
  hA.schurComplement₂₂_le_of_pinv_le hB hAB hpinv

/-- Under `A ≤ B` for Hermitian `A, B`, constant rank of
`t ↦ ((1 - t) • A.toBlocks₂₂ + t • B.toBlocks₂₂)` on `[0, 1]` implies
`A.schurComplement₂₂ ≤ B.schurComplement₂₂`. -/
theorem thm_mono_schurComplement₂₂_le_of_rank_const {𝕜 m n : Type*} [RCLike 𝕜] [Finite m]
    [Fintype n] {A B : Matrix (m ⊕ n) (m ⊕ n) 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hAB : A ≤ B)
    (hrank : ∃ r : ℕ,
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ((1 - t) • A.toBlocks₂₂ + t • B.toBlocks₂₂).rank = r) :
    A.schurComplement₂₂ ≤ B.schurComplement₂₂ :=
  hA.schurComplement₂₂_le_of_rank_convex_combo_const hB hAB hrank

end MainTheorem

end Papers.arxiv_2302_04293
