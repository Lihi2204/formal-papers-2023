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
# Variational Principles and Loewner Concavity of the Principal Pivot Transform

Paper-level formalization of Section 2 (variational principles, block-swapped linear system, and
fixed-kernel PSD Loewner concavity/monotonicity) of Kenneth Beard and Aaron Welters,
*Matrix monotonicity and concavity of the principal pivot transform*
(`main.tex`, lines 313–485), proved directly from
`PaperLib.Analysis.Matrix.PrincipalPivot` over any `RCLike` field `𝕜` ($\mathbb{R}$
or $\mathbb{C}$).

## Main declarations

- `Papers.arxiv_2302_04293.lem_schurCompMinPrinc`: variational minimization principle, minimizer
  affine subspace, and Hermitian uniqueness for `Matrix.schurComplement₂₂`.
- `Papers.arxiv_2302_04293.erratum_prop_solnOfLinearEqsProbForA_counterexample`: compiling
  disproof on `Fin 1 ⊕ Fin 1` over any `RCLike` scalar field showing that the unguarded claim of
  `\label{prop:SolnOfLinearEqsProbForA}` is false when
  `y₂ ∉ LinearMap.range A.toBlocks₂₂.mulVecLin`.
- `Papers.arxiv_2302_04293.prop_solnOfLinearEqsProbForA_repaired`: repaired block-swapped linear
  system characterization under `y₂ ∈ LinearMap.range A.toBlocks₂₂.mulVecLin`, including the
  particular solution produced by `A.signedPrincipalPivot`.
- `Papers.arxiv_2302_04293.thm_pptMinVarPrinc`: variational minimization principle, minimizer
  affine subspace, and Hermitian uniqueness for `Matrix.signedPrincipalPivot`.
- `Papers.arxiv_2302_04293.thm_jppt_concave_psd_same_ker`: Loewner concavity of
  `Matrix.signedPrincipalPivot` on positive semidefinite matrices sharing `ker A.toBlocks₂₂`.
- `Papers.arxiv_2302_04293.cor_schurComplement_concave_of_ker_eq`: Loewner concavity of
  `Matrix.schurComplement₂₂` on positive semidefinite matrices sharing `ker A.toBlocks₂₂`.
- `Papers.arxiv_2302_04293.cor_pinv_convex_of_ker_eq`: Loewner convexity of `Matrix.pinv` on
  positive semidefinite matrices sharing the same kernel.
- `Papers.arxiv_2302_04293.rem_signedPrincipalPivot_mono_of_ker_eq`: Loewner monotonicity of
  `Matrix.signedPrincipalPivot` on positive semidefinite matrices sharing `ker A.toBlocks₂₂`.

## Source correspondence

`main.tex`, lines 313–485:
- Lemma `\label{lem:SchurCompMinPrinc}` (lines 314–323): `lem_schurCompMinPrinc`.
- Problem `\label{prob:LinearEqsProbForA}` & Proposition `\label{prop:SolnOfLinearEqsProbForA}`
  (lines 343–361): `erratum_prop_solnOfLinearEqsProbForA_counterexample` (disproof of the
  unguarded statement) and `prop_solnOfLinearEqsProbForA_repaired` (sharp repaired theorem).
- Theorem `\label{thm:PptMinVarPrinc}` (lines 384–393): `thm_pptMinVarPrinc`.
- Theorem `\label{thm:JPPTIsConcaveOnPosSemiDefMatricesWithSameKer}` (lines 418–423):
  `thm_jppt_concave_psd_same_ker`.
- Unlabelled Corollary 1 (lines 453–458): `cor_schurComplement_concave_of_ker_eq`.
- Unlabelled Corollary 2 (lines 467–472): `cor_pinv_convex_of_ker_eq`.
- Unlabelled Remark (lines 481–483): `rem_signedPrincipalPivot_mono_of_ker_eq`.

## Formalization notes

- **`\label{prop:SolnOfLinearEqsProbForA}` (`main.tex`,
  lines 349–361)**: the source proposition omits the solvability hypothesis
  $y_2 \in \mathrm{ran}(A_{22})$. In the proof (line 370), the equivalence
  $A_{21} x_1 + A_{22} x_2 = y_2 \iff A_{22}^+ A_{21} x_1 + A_{22}^+ A_{22} x_2 = A_{22}^+ y_2$
  only holds when $y_2 \in \mathrm{ran}(A_{22})$ (under $\mathrm{ran}(A_{21}) \subseteq
  \mathrm{ran}(A_{22})$). Taking $A = 0$ on `Fin 1 ⊕ Fin 1` and $(x_1, x_2, y_1, y_2) =
  (0, 0, 0, 1)$ satisfies all stated hypotheses and the right-hand side while $A (x_1, x_2)^T
  = 0 \ne (0, 1)^T$; formalized unconditionally over `[RCLike 𝕜]` in
  `erratum_prop_solnOfLinearEqsProbForA_counterexample` and repaired sharply in
  `prop_solnOfLinearEqsProbForA_repaired`.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_04293

open Matrix
open scoped MatrixOrder ComplexOrder

/-- Schur-complement quadratic variational principle: if `A` is Hermitian with `0 ≤ A.toBlocks₂₂`
and `LinearMap.ker A.toBlocks₂₂.mulVecLin ≤ LinearMap.ker A.toBlocks₁₂.mulVecLin`, then
`A.schurComplement₂₂` is Hermitian and is the unique Hermitian matrix whose real quadratic form
equals the minimum over `x₂ : n → 𝕜` of `RCLike.re (star (Sum.elim x₁ x₂) ⬝ᵥ A *ᵥ Sum.elim x₁ x₂)`
for all `x₁ : m → 𝕜`, with affine minimizer set
`{-(A.toBlocks₂₂.pinv *ᵥ (A.toBlocks₂₁ *ᵥ x₁))} + LinearMap.ker A.toBlocks₂₂.mulVecLin`. -/
theorem lem_schurCompMinPrinc {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    {A : Matrix (m ⊕ n) (m ⊕ n) 𝕜} (hA : A.IsHermitian) (h22 : 0 ≤ A.toBlocks₂₂)
    (hker : LinearMap.ker A.toBlocks₂₂.mulVecLin ≤ LinearMap.ker A.toBlocks₁₂.mulVecLin) :
    A.schurComplement₂₂.IsHermitian ∧
      (∀ x₁ : m → 𝕜, IsLeast
        {r : ℝ | ∃ x₂ : n → 𝕜,
          r = RCLike.re (star (Sum.elim x₁ x₂) ⬝ᵥ A *ᵥ Sum.elim x₁ x₂)}
        (RCLike.re (star x₁ ⬝ᵥ A.schurComplement₂₂ *ᵥ x₁))) ∧
      (∀ x₁ : m → 𝕜,
        {x₂ : n → 𝕜 |
          RCLike.re (star (Sum.elim x₁ x₂) ⬝ᵥ A *ᵥ Sum.elim x₁ x₂) =
            RCLike.re (star x₁ ⬝ᵥ A.schurComplement₂₂ *ᵥ x₁)} =
          Set.image (fun z ↦ -(A.toBlocks₂₂.pinv *ᵥ (A.toBlocks₂₁ *ᵥ x₁)) + z)
            (LinearMap.ker A.toBlocks₂₂.mulVecLin : Set (n → 𝕜))) ∧
      (∀ S : Matrix m m 𝕜, S.IsHermitian →
        (∀ x₁ : m → 𝕜, IsLeast
          {r : ℝ | ∃ x₂ : n → 𝕜,
            r = RCLike.re (star (Sum.elim x₁ x₂) ⬝ᵥ A *ᵥ Sum.elim x₁ x₂)}
          (RCLike.re (star x₁ ⬝ᵥ S *ᵥ x₁))) →
        S = A.schurComplement₂₂) :=
  ⟨hA.schurComplement₂₂,
    fun x₁ ↦ isLeast_re_dotProduct_schurComplement₂₂ hA (nonneg_iff_posSemidef.mp h22) hker x₁,
    fun x₁ ↦ minimizers_schurComplement₂₂_eq hA (nonneg_iff_posSemidef.mp h22) hker x₁,
    fun _ hS hleast ↦
      eq_schurComplement₂₂_of_isLeast_re_dotProduct hA (nonneg_iff_posSemidef.mp h22) hker hS
        hleast⟩

/-- Disproof on `Fin 1 ⊕ Fin 1` over any `RCLike` scalar field `𝕜` showing that the unguarded
block-swapped linear-system equivalence fails without `y₂ ∈ LinearMap.range A.toBlocks₂₂.mulVecLin`.
-/
theorem erratum_prop_solnOfLinearEqsProbForA_counterexample {𝕜 : Type*} [RCLike 𝕜] :
    ¬ (∀ (A : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) 𝕜),
      LinearMap.range A.toBlocks₂₁.mulVecLin ≤ LinearMap.range A.toBlocks₂₂.mulVecLin →
      LinearMap.ker A.toBlocks₂₂.mulVecLin ≤ LinearMap.ker A.toBlocks₁₂.mulVecLin →
      ∀ (x₁ : Fin 1 → 𝕜) (y₂ : Fin 1 → 𝕜) (y₁ : Fin 1 → 𝕜) (x₂ : Fin 1 → 𝕜),
        A *ᵥ Sum.elim x₁ x₂ = Sum.elim y₁ y₂ ↔
          (x₂ - (-(A.toBlocks₂₂.pinv *ᵥ (A.toBlocks₂₁ *ᵥ x₁)) + A.toBlocks₂₂.pinv *ᵥ y₂) ∈
              LinearMap.ker A.toBlocks₂₂.mulVecLin ∧
            y₁ = A.schurComplement₂₂ *ᵥ x₁ + (A.toBlocks₁₂ * A.toBlocks₂₂.pinv) *ᵥ y₂)) := by
  obtain ⟨A, x₁, x₂, y₁, y₂, hrange, hker, _, hrhs, hne⟩ :=
    exists_not_mulVec_sumElim_iff_of_notMem_range (𝕜 := 𝕜)
  exact fun h ↦ hne ((h A hrange hker x₁ y₂ y₁ x₂).mpr hrhs)

/-- Repaired block-swapped linear-system characterization: under
`LinearMap.range A.toBlocks₂₁.mulVecLin ≤ LinearMap.range A.toBlocks₂₂.mulVecLin`,
`LinearMap.ker A.toBlocks₂₂.mulVecLin ≤ LinearMap.ker A.toBlocks₁₂.mulVecLin`, and the necessary
solvability guard `y₂ ∈ LinearMap.range A.toBlocks₂₂.mulVecLin`, characterizes all solutions
`(y₁, x₂)` to `A *ᵥ Sum.elim x₁ x₂ = Sum.elim y₁ y₂` and exhibits the particular solution
`(y₁', x₂')` generated by `A.signedPrincipalPivot *ᵥ Sum.elim x₁ y₂ = Sum.elim y₁' (-x₂')`. -/
theorem prop_solnOfLinearEqsProbForA_repaired {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    {A : Matrix (m ⊕ n) (m ⊕ n) 𝕜}
    (hrange : LinearMap.range A.toBlocks₂₁.mulVecLin ≤ LinearMap.range A.toBlocks₂₂.mulVecLin)
    (hker : LinearMap.ker A.toBlocks₂₂.mulVecLin ≤ LinearMap.ker A.toBlocks₁₂.mulVecLin)
    (x₁ : m → 𝕜) {y₂ : n → 𝕜} (hy₂ : y₂ ∈ LinearMap.range A.toBlocks₂₂.mulVecLin) :
    (∀ (y₁ : m → 𝕜) (x₂ : n → 𝕜),
      A *ᵥ Sum.elim x₁ x₂ = Sum.elim y₁ y₂ ↔
        (x₂ - (-(A.toBlocks₂₂.pinv *ᵥ (A.toBlocks₂₁ *ᵥ x₁)) + A.toBlocks₂₂.pinv *ᵥ y₂) ∈
            LinearMap.ker A.toBlocks₂₂.mulVecLin ∧
          y₁ = A.schurComplement₂₂ *ᵥ x₁ + (A.toBlocks₁₂ * A.toBlocks₂₂.pinv) *ᵥ y₂)) ∧
      (∃ (y₁' : m → 𝕜) (x₂' : n → 𝕜),
        x₂' = -(A.toBlocks₂₂.pinv *ᵥ (A.toBlocks₂₁ *ᵥ x₁)) + A.toBlocks₂₂.pinv *ᵥ y₂ ∧
        y₁' = A.schurComplement₂₂ *ᵥ x₁ + (A.toBlocks₁₂ * A.toBlocks₂₂.pinv) *ᵥ y₂ ∧
        A.signedPrincipalPivot *ᵥ Sum.elim x₁ y₂ = Sum.elim y₁' (-x₂') ∧
        A *ᵥ Sum.elim x₁ x₂' = Sum.elim y₁' y₂) :=
  ⟨fun _ _ ↦ mulVec_sumElim_eq_sumElim_iff hrange hker hy₂,
    ⟨_, _, rfl, rfl, signedPrincipalPivot_mulVec_sumElim A x₁ y₂,
      mulVec_particular_sol_eq hrange x₁ hy₂⟩⟩

/-- Signed principal pivot variational minimization principle: if `A` is Hermitian with
`0 ≤ A.toBlocks₂₂` and
`LinearMap.ker A.toBlocks₂₂.mulVecLin ≤ LinearMap.ker A.toBlocks₁₂.mulVecLin`, then
`A.signedPrincipalPivot` is Hermitian and is the unique Hermitian matrix representing the minimum
over `x₂ : n → 𝕜` of `(1 / 2) * RCLike.re (star (Sum.elim x₁ x₂) ⬝ᵥ A *ᵥ Sum.elim x₁ x₂) -`
`RCLike.re (star y₂ ⬝ᵥ (A.toBlocks₂₂ * A.toBlocks₂₂.pinv) *ᵥ x₂)` for all `(x₁, y₂)`, with affine
minimizer set `{-(A.toBlocks₂₂.pinv *ᵥ (A.toBlocks₂₁ *ᵥ x₁)) + A.toBlocks₂₂.pinv *ᵥ y₂} +`
`LinearMap.ker A.toBlocks₂₂.mulVecLin`. -/
theorem thm_pptMinVarPrinc {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    {A : Matrix (m ⊕ n) (m ⊕ n) 𝕜} (hA : A.IsHermitian) (h22 : 0 ≤ A.toBlocks₂₂)
    (hker : LinearMap.ker A.toBlocks₂₂.mulVecLin ≤ LinearMap.ker A.toBlocks₁₂.mulVecLin) :
    A.signedPrincipalPivot.IsHermitian ∧
      (∀ (x₁ : m → 𝕜) (y₂ : n → 𝕜), IsLeast
        {r : ℝ | ∃ x₂ : n → 𝕜,
          r = (1 / 2 : ℝ) * RCLike.re (star (Sum.elim x₁ x₂) ⬝ᵥ A *ᵥ Sum.elim x₁ x₂) -
            RCLike.re (star y₂ ⬝ᵥ (A.toBlocks₂₂ * A.toBlocks₂₂.pinv) *ᵥ x₂)}
        ((1 / 2 : ℝ) *
          RCLike.re (star (Sum.elim x₁ y₂) ⬝ᵥ A.signedPrincipalPivot *ᵥ Sum.elim x₁ y₂))) ∧
      (∀ (x₁ : m → 𝕜) (y₂ : n → 𝕜),
        {x₂ : n → 𝕜 |
          (1 / 2 : ℝ) * RCLike.re (star (Sum.elim x₁ x₂) ⬝ᵥ A *ᵥ Sum.elim x₁ x₂) -
              RCLike.re (star y₂ ⬝ᵥ (A.toBlocks₂₂ * A.toBlocks₂₂.pinv) *ᵥ x₂) =
            (1 / 2 : ℝ) *
              RCLike.re (star (Sum.elim x₁ y₂) ⬝ᵥ A.signedPrincipalPivot *ᵥ Sum.elim x₁ y₂)} =
          Set.image
            (fun z ↦ -(A.toBlocks₂₂.pinv *ᵥ (A.toBlocks₂₁ *ᵥ x₁)) + A.toBlocks₂₂.pinv *ᵥ y₂ + z)
            (LinearMap.ker A.toBlocks₂₂.mulVecLin : Set (n → 𝕜))) ∧
      (∀ S : Matrix (m ⊕ n) (m ⊕ n) 𝕜, S.IsHermitian →
        (∀ (x₁ : m → 𝕜) (y₂ : n → 𝕜), IsLeast
          {r : ℝ | ∃ x₂ : n → 𝕜,
            r = (1 / 2 : ℝ) * RCLike.re (star (Sum.elim x₁ x₂) ⬝ᵥ A *ᵥ Sum.elim x₁ x₂) -
              RCLike.re (star y₂ ⬝ᵥ (A.toBlocks₂₂ * A.toBlocks₂₂.pinv) *ᵥ x₂)}
          ((1 / 2 : ℝ) * RCLike.re (star (Sum.elim x₁ y₂) ⬝ᵥ S *ᵥ Sum.elim x₁ y₂))) →
        S = A.signedPrincipalPivot) :=
  ⟨hA.signedPrincipalPivot,
    fun x₁ y₂ ↦ isLeast_re_dotProduct_signedPrincipalPivot hA (nonneg_iff_posSemidef.mp h22) hker
      x₁ y₂,
    fun x₁ y₂ ↦ minimizers_signedPrincipalPivot_eq hA (nonneg_iff_posSemidef.mp h22) hker x₁ y₂,
    fun _ hS hleast ↦
      eq_signedPrincipalPivot_of_isLeast_re_dotProduct hA (nonneg_iff_posSemidef.mp h22) hker hS
        hleast⟩

/-- Loewner concavity of `Matrix.signedPrincipalPivot` on positive semidefinite block matrices
sharing `LinearMap.ker A.toBlocks₂₂.mulVecLin = LinearMap.ker B.toBlocks₂₂.mulVecLin`. -/
theorem thm_jppt_concave_psd_same_ker {𝕜 m n : Type*} [RCLike 𝕜] [Finite m] [Fintype n]
    {A B : Matrix (m ⊕ n) (m ⊕ n) 𝕜} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hker : LinearMap.ker A.toBlocks₂₂.mulVecLin = LinearMap.ker B.toBlocks₂₂.mulVecLin) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 - t) • A.signedPrincipalPivot + t • B.signedPrincipalPivot ≤
        ((1 - t) • A + t • B).signedPrincipalPivot :=
  fun _ ht ↦
    (nonneg_iff_posSemidef.mp hA).signedPrincipalPivot_concave_of_ker_eq
      (nonneg_iff_posSemidef.mp hB) hker ht

/-- Loewner concavity of `Matrix.schurComplement₂₂` on positive semidefinite block matrices sharing
`LinearMap.ker A.toBlocks₂₂.mulVecLin = LinearMap.ker B.toBlocks₂₂.mulVecLin`. -/
theorem cor_schurComplement_concave_of_ker_eq {𝕜 m n : Type*} [RCLike 𝕜] [Finite m] [Fintype n]
    {A B : Matrix (m ⊕ n) (m ⊕ n) 𝕜} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hker : LinearMap.ker A.toBlocks₂₂.mulVecLin = LinearMap.ker B.toBlocks₂₂.mulVecLin) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 - t) • A.schurComplement₂₂ + t • B.schurComplement₂₂ ≤
        ((1 - t) • A + t • B).schurComplement₂₂ :=
  fun _ ht ↦
    (nonneg_iff_posSemidef.mp hA).schurComplement₂₂_concave_of_ker_eq
      (nonneg_iff_posSemidef.mp hB) hker ht

/-- Loewner convexity of `Matrix.pinv` on positive semidefinite matrices sharing the same kernel.
-/
theorem cor_pinv_convex_of_ker_eq {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] {C D : Matrix m m 𝕜}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hker : LinearMap.ker C.mulVecLin = LinearMap.ker D.mulVecLin) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ((1 - t) • C + t • D).pinv ≤ (1 - t) • C.pinv + t • D.pinv :=
  fun _ ht ↦
    (nonneg_iff_posSemidef.mp hC).pinv_convex_of_ker_eq (nonneg_iff_posSemidef.mp hD) hker ht

/-- Loewner monotonicity of `Matrix.signedPrincipalPivot` on positive semidefinite block matrices
sharing `LinearMap.ker A.toBlocks₂₂.mulVecLin = LinearMap.ker B.toBlocks₂₂.mulVecLin`. -/
theorem rem_signedPrincipalPivot_mono_of_ker_eq {𝕜 m n : Type*} [RCLike 𝕜] [Finite m] [Fintype n]
    {A B : Matrix (m ⊕ n) (m ⊕ n) 𝕜} (hA : 0 ≤ A) (hAB : A ≤ B)
    (hker : LinearMap.ker A.toBlocks₂₂.mulVecLin = LinearMap.ker B.toBlocks₂₂.mulVecLin) :
    A.signedPrincipalPivot ≤ B.signedPrincipalPivot :=
  (nonneg_iff_posSemidef.mp hA).signedPrincipalPivot_mono_of_ker_eq hAB hker

end Papers.arxiv_2302_04293
