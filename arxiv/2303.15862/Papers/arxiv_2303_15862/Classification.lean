module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jiuzhao Hua, "Canonical forms for pairs of
commuting nilpotent 4x4 matrices under simultaneous similarity", arXiv:2303.15862 (v1),
https://arxiv.org/abs/2303.15862v1. Original paper copyright (c) 2023 Jiuzhao Hua, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See Papers/arxiv_2303_15862/README.md.
-/

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Papers.arxiv_2303_15862.CaseThree

import Papers.arxiv_2303_15862.CaseFour
import Papers.arxiv_2303_15862.CasesOneTwoFive
import Papers.arxiv_2303_15862.JordanNormalForm

/-!
# Classification of Indecomposable Commuting Nilpotent 4×4 Matrix Pairs and Orbit Cell Decomposition

This module synthesizes the Jordan normal form invariants and per-partition stabilizer reductions to
establish the complete simultaneous-similarity classification of indecomposable pairs of commuting
nilpotent $4 \times 4$ matrices from Jiuzhao Hua, *Canonical forms for pairs of commuting nilpotent
$4 \times 4$ matrices under simultaneous similarity* (`arXiv:2303.15862v1`), together with the
resulting decomposition of the space of indecomposable orbits into nine affine cells.

Over an arbitrary field `F`:
- Every canonical pair in `canonicalForms4 F` (equivalently `toCanonicalPair4 c` for
  `c : CanonicalParam4 F`) is an indecomposable pair of commuting nilpotent `4 × 4` matrices.
- The five `4 × 4` nilpotent Jordan representatives `jordanFourOne` through `jordanFourFive` are
  separated by the conjugation-invariant kernel-dimension pair
  `(finrank (ker A), finrank (ker (A ^ 2)))`, taking the distinct values `(1, 2)`, `(2, 3)`,
  `(2, 4)`, `(3, 4)`, and `(4, 4)`.
- Two canonical pairs `toCanonicalPair4 c₁` and `toCanonicalPair4 c₂` are simultaneously similar if
  and only if `c₁ = c₂`, so distinct members of `canonicalForms4 F` lie in distinct simultaneous
  similarity orbits.

Over an algebraically closed field `F`:
- Every indecomposable pair of commuting nilpotent `4 × 4` matrices is simultaneously similar to a
  unique canonical pair in `canonicalForms4 F` (`existsUnique_canonicalForms4`,
  `existsUnique_canonicalForms4_of_isNilpotent`, `existsUnique_canonicalParam4`), witnessed by the
  canonical parameter selector `canonicalParamOf4`.
- The quotient of indecomposable commuting nilpotent `4 × 4` pairs by simultaneous similarity is in
  canonical bijection with `CanonicalParam4 F` (`indecomposableOrbitEquivCanonicalParam4`) and hence
  decomposes as a disjoint union of nine affine cells
  `F³ ⊔ F² ⊔ F ⊔ F² ⊔ F ⊔ F ⊔ F⁰ ⊔ F⁰ ⊔ F⁰` (`indecomposableOrbitEquivCells`).

Finally, `complexNonCanonicalBenchmark` provides a concrete non-canonical complex benchmark pair
with non-real parameter `Complex.I` that is commuting nilpotent and indecomposable, does not belong
to `canonicalForms4 ℂ`, and has canonical parameter `CanonicalParam4.form31 Complex.I 2`.

## Main declarations

- **Converse soundness over any field**:
  - `Papers.arxiv_2303_15862.isCommNilpotentPair_toCanonicalPair4`,
    `Papers.arxiv_2303_15862.isIndecomposablePair_toCanonicalPair4`.
  - `Papers.arxiv_2303_15862.isCommNilpotentPair_of_mem_canonicalForms4`,
    `Papers.arxiv_2303_15862.isIndecomposablePair_of_mem_canonicalForms4`.
- **Kernel-dimension invariants and global uniqueness over any field**:
  - `Papers.arxiv_2303_15862.finrank_ker_toLin'_pair_jordanFourOne`,
    `Papers.arxiv_2303_15862.finrank_ker_toLin'_pair_jordanFourTwo`,
    `Papers.arxiv_2303_15862.finrank_ker_toLin'_pair_jordanFourThree`,
    `Papers.arxiv_2303_15862.finrank_ker_toLin'_pair_jordanFourFour`,
    `Papers.arxiv_2303_15862.finrank_ker_toLin'_pair_jordanFourFive`.
  - `Papers.arxiv_2303_15862.isSimSimilarPair_toCanonicalPair4_iff`,
    `Papers.arxiv_2303_15862.eq_of_mem_canonicalForms4_of_isSimSimilarPair`.
- **Main classification over algebraically closed fields**:
  - `Papers.arxiv_2303_15862.exists_canonicalParam4`,
    `Papers.arxiv_2303_15862.existsUnique_canonicalParam4`,
    `Papers.arxiv_2303_15862.existsUnique_canonicalForms4`,
    `Papers.arxiv_2303_15862.existsUnique_canonicalForms4_of_isNilpotent`.
  - `Papers.arxiv_2303_15862.canonicalParamOf4`,
    `Papers.arxiv_2303_15862.canonicalParamOf4_def`,
    `Papers.arxiv_2303_15862.isSimSimilarPair_canonicalParamOf4`,
    `Papers.arxiv_2303_15862.canonicalParamOf4_eq_iff`,
    `Papers.arxiv_2303_15862.canonicalParamOf4_eq_of_isSimSimilarPair`,
    `Papers.arxiv_2303_15862.canonicalParamOf4_toCanonicalPair4`.
- **Affine cell decomposition of indecomposable orbits**:
  - `Papers.arxiv_2303_15862.indecSimSimilarSetoid4`,
    `Papers.arxiv_2303_15862.indecSimSimilarSetoid4_def`,
    `Papers.arxiv_2303_15862.indecSimSimilarSetoid4_r`.
  - `Papers.arxiv_2303_15862.indecomposableOrbitEquivCanonicalParam4`,
    `Papers.arxiv_2303_15862.indecomposableOrbitEquivCanonicalParam4_def`,
    `Papers.arxiv_2303_15862.indecomposableOrbitEquivCanonicalParam4_mk`,
    `Papers.arxiv_2303_15862.indecomposableOrbitEquivCanonicalParam4_symm_apply`.
  - `Papers.arxiv_2303_15862.indecomposableOrbitEquivCells`,
    `Papers.arxiv_2303_15862.indecomposableOrbitEquivCells_def`,
    `Papers.arxiv_2303_15862.indecomposableOrbitEquivCells_apply`,
    `Papers.arxiv_2303_15862.indecomposableOrbitEquivCells_symm_apply`.
- **Complex non-canonical benchmark**:
  - `Papers.arxiv_2303_15862.complexNonCanonicalBenchmark`,
    `Papers.arxiv_2303_15862.complexNonCanonicalBenchmark_def`,
    `Papers.arxiv_2303_15862.complexNonCanonicalBenchmark_fst`,
    `Papers.arxiv_2303_15862.isSimSimilarPair_complexNonCanonicalBenchmark`,
    `Papers.arxiv_2303_15862.isCommNilpotentPair_complexNonCanonicalBenchmark`,
    `Papers.arxiv_2303_15862.isIndecomposablePair_complexNonCanonicalBenchmark`,
    `Papers.arxiv_2303_15862.complexNonCanonicalBenchmark_notMem_canonicalForms4`,
    `Papers.arxiv_2303_15862.canonicalParamOf4_complexNonCanonicalBenchmark`.

## Source correspondence

- **Section 2, main classification theorem** (`arXiv:2303.15862v1`, `main.tex` lines 79–333 and
  334–1570): `Papers.arxiv_2303_15862.existsUnique_canonicalForms4`,
  `Papers.arxiv_2303_15862.existsUnique_canonicalForms4_of_isNilpotent`,
  `Papers.arxiv_2303_15862.existsUnique_canonicalParam4`,
  `Papers.arxiv_2303_15862.isCommNilpotentPair_of_mem_canonicalForms4`,
  `Papers.arxiv_2303_15862.isIndecomposablePair_of_mem_canonicalForms4`, and
  `Papers.arxiv_2303_15862.eq_of_mem_canonicalForms4_of_isSimSimilarPair`.
- **Section 2, concluding affine cell decomposition remark** (`arXiv:2303.15862v1`, `main.tex`
  lines 1572–1573): `Papers.arxiv_2303_15862.indecomposableOrbitEquivCanonicalParam4` and
  `Papers.arxiv_2303_15862.indecomposableOrbitEquivCells`.

## Formalization notes

None in the main classification theorem statement or the orbit cell decomposition remark (see
`Papers/arxiv_2303_15862/README.md`, `## Formalization Notes`, and the case modules for local
proof-step notes in Cases 3, 4, and 5).
-/

public section

namespace Papers.arxiv_2303_15862

open Matrix

/-! ### 1. Converse soundness of all canonical forms over any field -/

section Soundness

variable {F : Type*} [Field F]

/-- Over any field, every canonical parameter `c : CanonicalParam4 F` evaluates to a commuting
nilpotent pair of `4 × 4` matrices. -/
theorem isCommNilpotentPair_toCanonicalPair4 (c : CanonicalParam4 F) :
    IsCommNilpotentPair (toCanonicalPair4 c) := by
  cases c with
  | form11 l m n =>
    rw [toCanonicalPair4_form11]
    exact isCommNilpotentPair_canonicalPair11 l m n
  | form21 l m =>
    rw [toCanonicalPair4_form21]
    exact isCommNilpotentPair_canonicalPair21 l m
  | form22 l =>
    rw [toCanonicalPair4_form22]
    exact isCommNilpotentPair_canonicalPair22 l
  | form31 l m =>
    rw [toCanonicalPair4_form31]
    exact isCommNilpotentPair_canonicalPair31 l m
  | form32 l =>
    rw [toCanonicalPair4_form32]
    exact isCommNilpotentPair_canonicalPair32 l
  | form41 l =>
    rw [toCanonicalPair4_form41]
    exact isCommNilpotentPair_canonicalPair41 l
  | form42 =>
    rw [toCanonicalPair4_form42]
    exact isCommNilpotentPair_canonicalPair42
  | form43 =>
    rw [toCanonicalPair4_form43]
    exact isCommNilpotentPair_canonicalPair43
  | form51 =>
    rw [toCanonicalPair4_form51]
    exact isCommNilpotentPair_canonicalPair51

/-- Over any field, every canonical parameter `c : CanonicalParam4 F` evaluates to an
indecomposable pair of `4 × 4` matrices. -/
theorem isIndecomposablePair_toCanonicalPair4 (c : CanonicalParam4 F) :
    IsIndecomposablePair (toCanonicalPair4 c) := by
  cases c with
  | form11 l m n =>
    rw [toCanonicalPair4_form11]
    exact isIndecomposablePair_canonicalPair11 l m n
  | form21 l m =>
    rw [toCanonicalPair4_form21]
    exact isIndecomposablePair_canonicalPair21 l m
  | form22 l =>
    rw [toCanonicalPair4_form22]
    exact isIndecomposablePair_canonicalPair22 l
  | form31 l m =>
    rw [toCanonicalPair4_form31]
    exact isIndecomposablePair_canonicalPair31 l m
  | form32 l =>
    rw [toCanonicalPair4_form32]
    exact isIndecomposablePair_canonicalPair32 l
  | form41 l =>
    rw [toCanonicalPair4_form41]
    exact isIndecomposablePair_canonicalPair41 l
  | form42 =>
    rw [toCanonicalPair4_form42]
    exact isIndecomposablePair_canonicalPair42
  | form43 =>
    rw [toCanonicalPair4_form43]
    exact isIndecomposablePair_canonicalPair43
  | form51 =>
    rw [toCanonicalPair4_form51]
    exact isIndecomposablePair_canonicalPair51

/-- Over any field, every matrix pair in `canonicalForms4 F` is a commuting nilpotent pair. -/
theorem isCommNilpotentPair_of_mem_canonicalForms4
    {Q : Matrix (Fin 4) (Fin 4) F × Matrix (Fin 4) (Fin 4) F}
    (hQ : Q ∈ canonicalForms4 F) : IsCommNilpotentPair Q := by
  rw [← range_toCanonicalPair4] at hQ
  rcases hQ with ⟨c, rfl⟩
  exact isCommNilpotentPair_toCanonicalPair4 c

/-- Over any field, every matrix pair in `canonicalForms4 F` is indecomposable. -/
theorem isIndecomposablePair_of_mem_canonicalForms4
    {Q : Matrix (Fin 4) (Fin 4) F × Matrix (Fin 4) (Fin 4) F}
    (hQ : Q ∈ canonicalForms4 F) : IsIndecomposablePair Q := by
  rw [← range_toCanonicalPair4] at hQ
  rcases hQ with ⟨c, rfl⟩
  exact isIndecomposablePair_toCanonicalPair4 c

end Soundness

/-! ### 2. Kernel-dimension invariants and global uniqueness across all nine canonical forms -/

section GlobalUniqueness

variable {F : Type*} [Field F]

/-- Over a field, `jordanFourOne` has kernel-dimension pair `(1, 2)`. -/
theorem finrank_ker_toLin'_pair_jordanFourOne :
    (Module.finrank F (LinearMap.ker (toLin' (jordanFourOne (R := F)))),
      Module.finrank F (LinearMap.ker (toLin' ((jordanFourOne (R := F)) ^ 2)))) =
      (1, 2) := by
  rw [jordanFourOne_def]
  exact finrank_ker_toLin'_pair_single_zero_one_add_one_two_add_two_three

/-- Over a field, `jordanFourTwo` has kernel-dimension pair `(2, 3)`. -/
theorem finrank_ker_toLin'_pair_jordanFourTwo :
    (Module.finrank F (LinearMap.ker (toLin' (jordanFourTwo (R := F)))),
      Module.finrank F (LinearMap.ker (toLin' ((jordanFourTwo (R := F)) ^ 2)))) =
      (2, 3) := by
  rw [jordanFourTwo_def]
  exact finrank_ker_toLin'_pair_single_zero_one_add_one_two_fin_four

/-- Over a field, `jordanFourThree` has kernel-dimension pair `(2, 4)`. -/
theorem finrank_ker_toLin'_pair_jordanFourThree :
    (Module.finrank F (LinearMap.ker (toLin' (jordanFourThree (R := F)))),
      Module.finrank F (LinearMap.ker (toLin' ((jordanFourThree (R := F)) ^ 2)))) =
      (2, 4) := by
  rw [jordanFourThree_def]
  exact finrank_ker_toLin'_pair_single_zero_one_add_two_three_fin_four

/-- Over a field, `jordanFourFour` has kernel-dimension pair `(3, 4)`. -/
theorem finrank_ker_toLin'_pair_jordanFourFour :
    (Module.finrank F (LinearMap.ker (toLin' (jordanFourFour (R := F)))),
      Module.finrank F (LinearMap.ker (toLin' ((jordanFourFour (R := F)) ^ 2)))) =
      (3, 4) := by
  rw [jordanFourFour_def]
  exact finrank_ker_toLin'_pair_single_zero_one_fin_four

/-- Over a field, `jordanFourFive` has kernel-dimension pair `(4, 4)`. -/
theorem finrank_ker_toLin'_pair_jordanFourFive :
    (Module.finrank F (LinearMap.ker (toLin' (jordanFourFive (R := F)))),
      Module.finrank F (LinearMap.ker (toLin' ((jordanFourFive (R := F)) ^ 2)))) =
      (4, 4) := by
  rw [jordanFourFive_def]
  exact finrank_ker_toLin'_pair_zero_fin_four

private noncomputable def kerDimPair4 (A : Matrix (Fin 4) (Fin 4) F) : ℕ × ℕ :=
  (Module.finrank F (LinearMap.ker (toLin' A)),
   Module.finrank F (LinearMap.ker (toLin' (A ^ 2))))

private lemma kerDimPair4_eq_of_isSimSimilarPair
    {P Q : Matrix (Fin 4) (Fin 4) F × Matrix (Fin 4) (Fin 4) F}
    (h : IsSimSimilarPair P Q) : kerDimPair4 P.1 = kerDimPair4 Q.1 := by
  obtain ⟨X, hX⟩ := h.exists_conj_fst
  rw [kerDimPair4, kerDimPair4, ← hX, finrank_ker_toLin'_pair_conj]

private lemma kerDimPair4_toCanonicalPair4_fst (c : CanonicalParam4 F) :
    kerDimPair4 (toCanonicalPair4 c).1 =
      match c with
      | .form11 _ _ _ => (1, 2)
      | .form21 _ _ | .form22 _ => (2, 3)
      | .form31 _ _ | .form32 _ => (2, 4)
      | .form41 _ | .form42 | .form43 => (3, 4)
      | .form51 => (4, 4) := by
  cases c with
  | form11 _ _ _ =>
    rw [toCanonicalPair4_form11, canonicalPair11_fst]
    exact finrank_ker_toLin'_pair_jordanFourOne
  | form21 _ _ =>
    rw [toCanonicalPair4_form21, canonicalPair21_fst]
    exact finrank_ker_toLin'_pair_jordanFourTwo
  | form22 _ =>
    rw [toCanonicalPair4_form22, canonicalPair22_fst]
    exact finrank_ker_toLin'_pair_jordanFourTwo
  | form31 _ _ =>
    rw [toCanonicalPair4_form31, canonicalPair31_fst]
    exact finrank_ker_toLin'_pair_jordanFourThree
  | form32 _ =>
    rw [toCanonicalPair4_form32, canonicalPair32_fst]
    exact finrank_ker_toLin'_pair_jordanFourThree
  | form41 _ =>
    rw [toCanonicalPair4_form41, canonicalPair41_fst]
    exact finrank_ker_toLin'_pair_jordanFourFour
  | form42 =>
    rw [toCanonicalPair4_form42, canonicalPair42_fst]
    exact finrank_ker_toLin'_pair_jordanFourFour
  | form43 =>
    rw [toCanonicalPair4_form43, canonicalPair43_fst]
    exact finrank_ker_toLin'_pair_jordanFourFour
  | form51 =>
    rw [toCanonicalPair4_form51, canonicalPair51_fst]
    exact finrank_ker_toLin'_pair_jordanFourFive

/-- Over any field, two canonical pairs `toCanonicalPair4 c₁` and `toCanonicalPair4 c₂` are
simultaneously similar if and only if their parameters `c₁` and `c₂` are equal. -/
@[simp, grind =]
theorem isSimSimilarPair_toCanonicalPair4_iff {c₁ c₂ : CanonicalParam4 F} :
    IsSimSimilarPair (toCanonicalPair4 c₁) (toCanonicalPair4 c₂) ↔ c₁ = c₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ isSimSimilarPair_refl _⟩
  have hker := kerDimPair4_eq_of_isSimSimilarPair h
  rw [kerDimPair4_toCanonicalPair4_fst, kerDimPair4_toCanonicalPair4_fst] at hker
  cases c₁ <;> cases c₂ <;> try (exfalso; simp at hker; done)
  · rw [toCanonicalPair4_form11, toCanonicalPair4_form11, isSimSimilarPair_canonicalPair11_iff] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    rfl
  · rw [toCanonicalPair4_form21, toCanonicalPair4_form21, isSimSimilarPair_canonicalPair21_iff] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  · rw [toCanonicalPair4_form21, toCanonicalPair4_form22] at h
    exact (not_isSimSimilarPair_canonicalPair21_canonicalPair22 _ _ _ h).elim
  · rw [toCanonicalPair4_form22, toCanonicalPair4_form21] at h
    exact (not_isSimSimilarPair_canonicalPair21_canonicalPair22 _ _ _ h.symm).elim
  · rw [toCanonicalPair4_form22, toCanonicalPair4_form22, isSimSimilarPair_canonicalPair22_iff] at h
    exact congrArg CanonicalParam4.form22 h
  · rw [toCanonicalPair4_form31, toCanonicalPair4_form31, isSimSimilarPair_canonicalPair31_iff] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  · rw [toCanonicalPair4_form31, toCanonicalPair4_form32] at h
    exact (not_isSimSimilarPair_canonicalPair31_canonicalPair32 _ _ _ h).elim
  · rw [toCanonicalPair4_form32, toCanonicalPair4_form31] at h
    exact (not_isSimSimilarPair_canonicalPair31_canonicalPair32 _ _ _ h.symm).elim
  · rw [toCanonicalPair4_form32, toCanonicalPair4_form32, isSimSimilarPair_canonicalPair32_iff] at h
    exact congrArg CanonicalParam4.form32 h
  · rw [toCanonicalPair4_form41, toCanonicalPair4_form41, isSimSimilarPair_canonicalPair41_iff] at h
    exact congrArg CanonicalParam4.form41 h
  · rw [toCanonicalPair4_form41, toCanonicalPair4_form42] at h
    exact (not_isSimSimilarPair_canonicalPair41_canonicalPair42 _ h).elim
  · rw [toCanonicalPair4_form41, toCanonicalPair4_form43] at h
    exact (not_isSimSimilarPair_canonicalPair41_canonicalPair43 _ h).elim
  · rw [toCanonicalPair4_form42, toCanonicalPair4_form41] at h
    exact (not_isSimSimilarPair_canonicalPair41_canonicalPair42 _ h.symm).elim
  · rfl
  · rw [toCanonicalPair4_form42, toCanonicalPair4_form43] at h
    exact (not_isSimSimilarPair_canonicalPair42_canonicalPair43 h).elim
  · rw [toCanonicalPair4_form43, toCanonicalPair4_form41] at h
    exact (not_isSimSimilarPair_canonicalPair41_canonicalPair43 _ h.symm).elim
  · rw [toCanonicalPair4_form43, toCanonicalPair4_form42] at h
    exact (not_isSimSimilarPair_canonicalPair42_canonicalPair43 h.symm).elim
  · rfl
  · rfl

/-- Over any field, simultaneously similar pairs belonging to `canonicalForms4 F` are equal. -/
theorem eq_of_mem_canonicalForms4_of_isSimSimilarPair
    {Q₁ Q₂ : Matrix (Fin 4) (Fin 4) F × Matrix (Fin 4) (Fin 4) F}
    (h₁ : Q₁ ∈ canonicalForms4 F) (h₂ : Q₂ ∈ canonicalForms4 F)
    (hsim : IsSimSimilarPair Q₁ Q₂) : Q₁ = Q₂ := by
  rw [← range_toCanonicalPair4] at h₁ h₂
  rcases h₁ with ⟨c₁, rfl⟩
  rcases h₂ with ⟨c₂, rfl⟩
  rw [isSimSimilarPair_toCanonicalPair4_iff.mp hsim]

end GlobalUniqueness

/-! ### 3. Main classification theorem and canonical parameter selector -/

section MainClassification

/-- Over an algebraically closed field, every indecomposable pair of commuting nilpotent `4 × 4`
matrices is simultaneously similar to `toCanonicalPair4 c` for some `c : CanonicalParam4 F`. -/
theorem exists_canonicalParam4 {F : Type*} [Field F] [IsAlgClosed F]
    (P : Matrix (Fin 4) (Fin 4) F × Matrix (Fin 4) (Fin 4) F)
    (hcomm : IsCommNilpotentPair P) (hindec : IsIndecomposablePair P) :
    ∃ c : CanonicalParam4 F, IsSimSimilarPair P (toCanonicalPair4 c) := by
  rcases P with ⟨A, B⟩
  obtain ⟨hA4, -, -⟩ := isCommNilpotentPair_mk_iff.mp hcomm
  obtain ⟨X, hX⟩ := exists_conj_fin_four_of_pow_four_eq_zero A hA4
  let B' : Matrix (Fin 4) (Fin 4) F :=
    ((X⁻¹ : GL (Fin 4) F) : Matrix (Fin 4) (Fin 4) F) * B * (X : Matrix (Fin 4) (Fin 4) F)
  have hsim₀ :
      IsSimSimilarPair (A, B)
        (((X⁻¹ : GL (Fin 4) F) : Matrix (Fin 4) (Fin 4) F) * A * (X : Matrix (Fin 4) (Fin 4) F),
          B') :=
    (isSimSimilarPair_def _ _).mpr ⟨X, rfl, rfl⟩
  have hcomm' := hsim₀.isCommNilpotentPair_iff.mp hcomm
  have hindec' := hsim₀.isIndecomposablePair_iff.mp hindec
  rcases hX with h1 | h2 | h3 | h4 | h5
  · rw [← jordanFourOne_def] at h1
    rw [h1] at hsim₀ hcomm'
    obtain ⟨l, m, n, -, hsim₁⟩ := exists_canonicalPair_of_jordanFourOne hcomm'
    exact ⟨.form11 l m n, by rw [toCanonicalPair4_form11]; exact hsim₀.trans hsim₁⟩
  · rw [← jordanFourTwo_def] at h2
    rw [h2] at hsim₀ hcomm' hindec'
    rcases exists_canonicalPair_of_jordanFourTwo hcomm' hindec' with
      ⟨l, m, hsim₁⟩ | ⟨l, hsim₁⟩
    · exact ⟨.form21 l m, by rw [toCanonicalPair4_form21]; exact hsim₀.trans hsim₁⟩
    · exact ⟨.form22 l, by rw [toCanonicalPair4_form22]; exact hsim₀.trans hsim₁⟩
  · rw [← jordanFourThree_def] at h3
    rw [h3] at hsim₀ hcomm' hindec'
    rcases exists_canonicalPair_of_jordanFourThree hcomm' hindec' with
      ⟨l, m, hsim₁⟩ | ⟨l, hsim₁⟩
    · exact ⟨.form31 l m, by rw [toCanonicalPair4_form31]; exact hsim₀.trans hsim₁⟩
    · exact ⟨.form32 l, by rw [toCanonicalPair4_form32]; exact hsim₀.trans hsim₁⟩
  · rw [← jordanFourFour_def] at h4
    rw [h4] at hsim₀ hcomm' hindec'
    rcases exists_canonicalPair_of_jordanFourFour hcomm' hindec' with
      ⟨l, hsim₁⟩ | hsim₁ | hsim₁
    · exact ⟨.form41 l, by rw [toCanonicalPair4_form41]; exact hsim₀.trans hsim₁⟩
    · exact ⟨.form42, by rw [toCanonicalPair4_form42]; exact hsim₀.trans hsim₁⟩
    · exact ⟨.form43, by rw [toCanonicalPair4_form43]; exact hsim₀.trans hsim₁⟩
  · rw [← jordanFourFive_def] at h5
    rw [h5] at hsim₀ hcomm' hindec'
    exact ⟨.form51, by
      rw [toCanonicalPair4_form51]
      exact hsim₀.trans (exists_canonicalPair_of_jordanFourFive hcomm' hindec')⟩

/-- Over an algebraically closed field, every indecomposable pair of commuting nilpotent `4 × 4`
matrices is simultaneously similar to `toCanonicalPair4 c` for a unique canonical parameter
`c : CanonicalParam4 F`. -/
theorem existsUnique_canonicalParam4 {F : Type*} [Field F] [IsAlgClosed F]
    (P : Matrix (Fin 4) (Fin 4) F × Matrix (Fin 4) (Fin 4) F)
    (hcomm : IsCommNilpotentPair P) (hindec : IsIndecomposablePair P) :
    ∃! c : CanonicalParam4 F, IsSimSimilarPair P (toCanonicalPair4 c) := by
  obtain ⟨c, hc⟩ := exists_canonicalParam4 P hcomm hindec
  exact ⟨c, hc, fun c' hc' ↦ isSimSimilarPair_toCanonicalPair4_iff.mp (hc'.symm.trans hc)⟩

/-- Over an algebraically closed field, every indecomposable pair of commuting nilpotent `4 × 4`
matrices is simultaneously similar to a unique canonical pair in `canonicalForms4 F`. -/
theorem existsUnique_canonicalForms4 {F : Type*} [Field F] [IsAlgClosed F]
    (P : Matrix (Fin 4) (Fin 4) F × Matrix (Fin 4) (Fin 4) F)
    (hcomm : IsCommNilpotentPair P) (hindec : IsIndecomposablePair P) :
    ∃! Q, Q ∈ canonicalForms4 F ∧ IsSimSimilarPair P Q := by
  obtain ⟨c, hc, huniq⟩ := existsUnique_canonicalParam4 P hcomm hindec
  refine ⟨toCanonicalPair4 c, ⟨?_, hc⟩, ?_⟩
  · rw [← range_toCanonicalPair4]
    exact ⟨c, rfl⟩
  · rintro Q ⟨hQ, hPQ⟩
    rw [← range_toCanonicalPair4] at hQ
    rcases hQ with ⟨c', rfl⟩
    rw [huniq c' hPQ]

/-- Over an algebraically closed field, every indecomposable pair `(A, B)` of commuting nilpotent
`4 × 4` matrices (`IsNilpotent A`, `IsNilpotent B`, `A * B = B * A`) is simultaneously similar to a
unique canonical pair in `canonicalForms4 F`. -/
theorem existsUnique_canonicalForms4_of_isNilpotent {F : Type*} [Field F] [IsAlgClosed F]
    (A B : Matrix (Fin 4) (Fin 4) F) (hA : IsNilpotent A) (hB : IsNilpotent B)
    (hAB : A * B = B * A) (hindec : IsIndecomposablePair (A, B)) :
    ∃! Q, Q ∈ canonicalForms4 F ∧ IsSimSimilarPair (A, B) Q :=
  existsUnique_canonicalForms4 (A, B)
    (isCommNilpotentPair_mk_iff.mpr
      ⟨isNilpotent_matrix_fin_iff_pow_eq_zero.mp hA,
       isNilpotent_matrix_fin_iff_pow_eq_zero.mp hB, hAB⟩) hindec

/-- The unique canonical parameter in `CanonicalParam4 F` classifying an indecomposable commuting
nilpotent `4 × 4` matrix pair `P` over an algebraically closed field `F`. -/
noncomputable def canonicalParamOf4 {F : Type*} [Field F] [IsAlgClosed F]
    (P : Matrix (Fin 4) (Fin 4) F × Matrix (Fin 4) (Fin 4) F)
    (hcomm : IsCommNilpotentPair P) (hindec : IsIndecomposablePair P) :
    CanonicalParam4 F :=
  (existsUnique_canonicalParam4 P hcomm hindec).choose

/-- Definitional unfolding of `Matrix.canonicalParamOf4`. -/
theorem canonicalParamOf4_def {F : Type*} [Field F] [IsAlgClosed F]
    (P : Matrix (Fin 4) (Fin 4) F × Matrix (Fin 4) (Fin 4) F)
    (hcomm : IsCommNilpotentPair P) (hindec : IsIndecomposablePair P) :
    canonicalParamOf4 P hcomm hindec =
      (existsUnique_canonicalParam4 P hcomm hindec).choose := by rfl

/-- Every indecomposable commuting nilpotent `4 × 4` pair `P` over an algebraically closed field is
simultaneously similar to `toCanonicalPair4 (canonicalParamOf4 P hcomm hindec)`. -/
theorem isSimSimilarPair_canonicalParamOf4 {F : Type*} [Field F] [IsAlgClosed F]
    (P : Matrix (Fin 4) (Fin 4) F × Matrix (Fin 4) (Fin 4) F)
    (hcomm : IsCommNilpotentPair P) (hindec : IsIndecomposablePair P) :
    IsSimSimilarPair P (toCanonicalPair4 (canonicalParamOf4 P hcomm hindec)) :=
  (existsUnique_canonicalParam4 P hcomm hindec).choose_spec.1

/-- Characterization of `canonicalParamOf4`: `canonicalParamOf4 P hcomm hindec = c` if and only if
`P` is simultaneously similar to `toCanonicalPair4 c`. -/
theorem canonicalParamOf4_eq_iff {F : Type*} [Field F] [IsAlgClosed F]
    {P : Matrix (Fin 4) (Fin 4) F × Matrix (Fin 4) (Fin 4) F}
    (hcomm : IsCommNilpotentPair P) (hindec : IsIndecomposablePair P)
    {c : CanonicalParam4 F} :
    canonicalParamOf4 P hcomm hindec = c ↔ IsSimSimilarPair P (toCanonicalPair4 c) := by
  constructor
  · rintro rfl
    exact isSimSimilarPair_canonicalParamOf4 P hcomm hindec
  · intro hc
    exact ((existsUnique_canonicalParam4 P hcomm hindec).choose_spec.2 c hc).symm

/-- Simultaneous similarity of indecomposable commuting nilpotent `4 × 4` pairs preserves
`canonicalParamOf4`. -/
theorem canonicalParamOf4_eq_of_isSimSimilarPair {F : Type*} [Field F] [IsAlgClosed F]
    {P Q : Matrix (Fin 4) (Fin 4) F × Matrix (Fin 4) (Fin 4) F}
    (hcommP : IsCommNilpotentPair P) (hindecP : IsIndecomposablePair P)
    (hcommQ : IsCommNilpotentPair Q) (hindecQ : IsIndecomposablePair Q)
    (hsim : IsSimSimilarPair P Q) :
    canonicalParamOf4 P hcommP hindecP = canonicalParamOf4 Q hcommQ hindecQ :=
  (canonicalParamOf4_eq_iff hcommP hindecP).mpr
    (hsim.trans (isSimSimilarPair_canonicalParamOf4 Q hcommQ hindecQ))

@[simp, grind =]
theorem canonicalParamOf4_toCanonicalPair4 {F : Type*} [Field F] [IsAlgClosed F]
    (c : CanonicalParam4 F)
    (hcomm : IsCommNilpotentPair (toCanonicalPair4 c))
    (hindec : IsIndecomposablePair (toCanonicalPair4 c)) :
    canonicalParamOf4 (toCanonicalPair4 c) hcomm hindec = c :=
  (canonicalParamOf4_eq_iff hcomm hindec).mpr (isSimSimilarPair_refl _)

end MainClassification

/-! ### 4. Affine cell decomposition of indecomposable orbits -/

section CellDecomposition

/-- Simultaneous similarity restricted as a setoid to the subtype of indecomposable commuting
nilpotent `4 × 4` matrix pairs over `F`. -/
def indecSimSimilarSetoid4 (F : Type*) [CommRing F] :
    Setoid {P : Matrix (Fin 4) (Fin 4) F × Matrix (Fin 4) (Fin 4) F //
      IsCommNilpotentPair P ∧ IsIndecomposablePair P} :=
  Setoid.comap Subtype.val (simSimilarPairSetoid (Fin 4) F)

/-- Definitional unfolding of `Matrix.indecSimSimilarSetoid4`. -/
theorem indecSimSimilarSetoid4_def (F : Type*) [CommRing F] :
    indecSimSimilarSetoid4 F =
      Setoid.comap Subtype.val (simSimilarPairSetoid (Fin 4) F) := by rfl

@[simp, grind =]
theorem indecSimSimilarSetoid4_r {F : Type*} [CommRing F]
    (P Q : {P : Matrix (Fin 4) (Fin 4) F × Matrix (Fin 4) (Fin 4) F //
      IsCommNilpotentPair P ∧ IsIndecomposablePair P}) :
    (indecSimSimilarSetoid4 F).r P Q ↔ IsSimSimilarPair P.1 Q.1 := by
  rw [indecSimSimilarSetoid4_def, Setoid.comap_rel, simSimilarPairSetoid_r]

/-- Bijection between simultaneous-similarity orbits of indecomposable commuting nilpotent `4 × 4`
matrix pairs over an algebraically closed field `F` and the canonical parameter space
`CanonicalParam4 F`. -/
noncomputable def indecomposableOrbitEquivCanonicalParam4
    (F : Type*) [Field F] [IsAlgClosed F] :
    Quotient (indecSimSimilarSetoid4 F) ≃ CanonicalParam4 F where
  toFun := Quotient.lift (s := indecSimSimilarSetoid4 F)
    (fun P ↦ canonicalParamOf4 P.1 P.2.1 P.2.2)
    (fun P Q hPQ ↦
      canonicalParamOf4_eq_of_isSimSimilarPair P.2.1 P.2.2 Q.2.1 Q.2.2
        ((indecSimSimilarSetoid4_r P Q).mp hPQ))
  invFun c := Quotient.mk (indecSimSimilarSetoid4 F)
    ⟨toCanonicalPair4 c, isCommNilpotentPair_toCanonicalPair4 c,
      isIndecomposablePair_toCanonicalPair4 c⟩
  left_inv := Quotient.ind fun P ↦ Quotient.sound <|
    (indecSimSimilarSetoid4_r _ _).mpr (isSimSimilarPair_canonicalParamOf4 P.1 P.2.1 P.2.2).symm
  right_inv c := canonicalParamOf4_toCanonicalPair4 c
    (isCommNilpotentPair_toCanonicalPair4 c) (isIndecomposablePair_toCanonicalPair4 c)

/-- Definitional unfolding of the forward map of
`Matrix.indecomposableOrbitEquivCanonicalParam4`. -/
theorem indecomposableOrbitEquivCanonicalParam4_def (F : Type*) [Field F] [IsAlgClosed F] :
    (indecomposableOrbitEquivCanonicalParam4 F).toFun =
      Quotient.lift (s := indecSimSimilarSetoid4 F)
        (fun P ↦ canonicalParamOf4 P.1 P.2.1 P.2.2)
        (fun P Q hPQ ↦
          canonicalParamOf4_eq_of_isSimSimilarPair P.2.1 P.2.2 Q.2.1 Q.2.2
            ((indecSimSimilarSetoid4_r P Q).mp hPQ)) := by rfl

@[simp, grind =]
theorem indecomposableOrbitEquivCanonicalParam4_mk {F : Type*} [Field F] [IsAlgClosed F]
    (P : {P : Matrix (Fin 4) (Fin 4) F × Matrix (Fin 4) (Fin 4) F //
      IsCommNilpotentPair P ∧ IsIndecomposablePair P}) :
    indecomposableOrbitEquivCanonicalParam4 F (Quotient.mk (indecSimSimilarSetoid4 F) P) =
      canonicalParamOf4 P.1 P.2.1 P.2.2 := by rfl

@[simp, grind =]
theorem indecomposableOrbitEquivCanonicalParam4_symm_apply
    {F : Type*} [Field F] [IsAlgClosed F] (c : CanonicalParam4 F) :
    (indecomposableOrbitEquivCanonicalParam4 F).symm c =
      Quotient.mk (indecSimSimilarSetoid4 F)
        ⟨toCanonicalPair4 c, isCommNilpotentPair_toCanonicalPair4 c,
          isIndecomposablePair_toCanonicalPair4 c⟩ := by rfl

/-- Decomposition of the set of simultaneous-similarity orbits of indecomposable commuting nilpotent
`4 × 4` matrix pairs over an algebraically closed field `F` into nine affine cells
`F³ ⊔ F² ⊔ F ⊔ F² ⊔ F ⊔ F ⊔ F⁰ ⊔ F⁰ ⊔ F⁰`. -/
noncomputable def indecomposableOrbitEquivCells (F : Type*) [Field F] [IsAlgClosed F] :
    Quotient (indecSimSimilarSetoid4 F) ≃
      (F × F × F) ⊕ (F × F) ⊕ F ⊕ (F × F) ⊕ F ⊕ F ⊕ Unit ⊕ Unit ⊕ Unit :=
  (indecomposableOrbitEquivCanonicalParam4 F).trans (canonicalParam4EquivCells F)

/-- Definitional unfolding of `Matrix.indecomposableOrbitEquivCells`. -/
theorem indecomposableOrbitEquivCells_def (F : Type*) [Field F] [IsAlgClosed F] :
    indecomposableOrbitEquivCells F =
      (indecomposableOrbitEquivCanonicalParam4 F).trans (canonicalParam4EquivCells F) := by rfl

@[simp, grind =]
theorem indecomposableOrbitEquivCells_apply {F : Type*} [Field F] [IsAlgClosed F]
    (q : Quotient (indecSimSimilarSetoid4 F)) :
    indecomposableOrbitEquivCells F q =
      canonicalParam4EquivCells F (indecomposableOrbitEquivCanonicalParam4 F q) := by rfl

@[simp, grind =]
theorem indecomposableOrbitEquivCells_symm_apply {F : Type*} [Field F] [IsAlgClosed F]
    (x : (F × F × F) ⊕ (F × F) ⊕ F ⊕ (F × F) ⊕ F ⊕ F ⊕ Unit ⊕ Unit ⊕ Unit) :
    (indecomposableOrbitEquivCells F).symm x =
      (indecomposableOrbitEquivCanonicalParam4 F).symm
        ((canonicalParam4EquivCells F).symm x) := by rfl

end CellDecomposition

/-! ### 5. Intended-domain non-vacuity and non-canonical benchmark over `ℂ` -/

section ComplexBenchmark

/-- Concrete non-canonical pair of commuting nilpotent `4 × 4` complex matrices obtained by
conjugating `canonicalPair31 Complex.I 2` by `swapTwoThreeGL`, so that its first matrix is
`jordanFourThreePrime` rather than one of the five canonical Jordan representatives. -/
noncomputable def complexNonCanonicalBenchmark :
    Matrix (Fin 4) (Fin 4) ℂ × Matrix (Fin 4) (Fin 4) ℂ :=
  ((((swapTwoThreeGL (R := ℂ))⁻¹ : GL (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ) *
      (canonicalPair31 Complex.I 2).1 *
      (swapTwoThreeGL (R := ℂ) : Matrix (Fin 4) (Fin 4) ℂ),
   (((swapTwoThreeGL (R := ℂ))⁻¹ : GL (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ) *
      (canonicalPair31 Complex.I 2).2 *
      (swapTwoThreeGL (R := ℂ) : Matrix (Fin 4) (Fin 4) ℂ))

/-- Definitional unfolding of `Matrix.complexNonCanonicalBenchmark`. -/
theorem complexNonCanonicalBenchmark_def :
    complexNonCanonicalBenchmark =
      ((((swapTwoThreeGL (R := ℂ))⁻¹ : GL (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ) *
          (canonicalPair31 Complex.I 2).1 *
          (swapTwoThreeGL (R := ℂ) : Matrix (Fin 4) (Fin 4) ℂ),
       (((swapTwoThreeGL (R := ℂ))⁻¹ : GL (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ) *
          (canonicalPair31 Complex.I 2).2 *
          (swapTwoThreeGL (R := ℂ) : Matrix (Fin 4) (Fin 4) ℂ)) := by rfl

@[simp, grind =]
theorem complexNonCanonicalBenchmark_fst :
    complexNonCanonicalBenchmark.1 = jordanFourThreePrime := by
  rw [complexNonCanonicalBenchmark_def, canonicalPair31_fst]
  exact swapTwoThreeGL_conj_jordanFourThree

/-- The benchmark pair `complexNonCanonicalBenchmark` is simultaneously similar over `ℂ` to
`canonicalPair31 Complex.I 2`. -/
theorem isSimSimilarPair_complexNonCanonicalBenchmark :
    IsSimSimilarPair complexNonCanonicalBenchmark (canonicalPair31 Complex.I 2) := by
  apply IsSimSimilarPair.symm
  rw [isSimSimilarPair_def, complexNonCanonicalBenchmark_def]
  exact ⟨swapTwoThreeGL, rfl, rfl⟩

/-- The non-canonical complex benchmark pair `complexNonCanonicalBenchmark` is a commuting
nilpotent pair. -/
theorem isCommNilpotentPair_complexNonCanonicalBenchmark :
    IsCommNilpotentPair complexNonCanonicalBenchmark :=
  isSimSimilarPair_complexNonCanonicalBenchmark.isCommNilpotentPair_iff.mpr
    (isCommNilpotentPair_canonicalPair31 Complex.I 2)

/-- The non-canonical complex benchmark pair `complexNonCanonicalBenchmark` is indecomposable. -/
theorem isIndecomposablePair_complexNonCanonicalBenchmark :
    IsIndecomposablePair complexNonCanonicalBenchmark :=
  isSimSimilarPair_complexNonCanonicalBenchmark.isIndecomposablePair_iff.mpr
    (isIndecomposablePair_canonicalPair31 Complex.I 2)

/-- The non-canonical complex benchmark pair `complexNonCanonicalBenchmark` does not belong to the
set `canonicalForms4 ℂ` of canonical representatives. -/
theorem complexNonCanonicalBenchmark_notMem_canonicalForms4 :
    complexNonCanonicalBenchmark ∉ canonicalForms4 ℂ := by
  rw [← range_toCanonicalPair4]
  rintro ⟨c, hc⟩
  have h02 := congr_fun (congr_fun (congr_arg Prod.fst hc) 0) 2
  rw [complexNonCanonicalBenchmark_fst] at h02
  cases c <;> simp at h02

/-- Evaluating `canonicalParamOf4` on `complexNonCanonicalBenchmark` recovers the exact canonical
parameter `CanonicalParam4.form31 Complex.I 2`. -/
theorem canonicalParamOf4_complexNonCanonicalBenchmark :
    canonicalParamOf4 complexNonCanonicalBenchmark
      isCommNilpotentPair_complexNonCanonicalBenchmark
      isIndecomposablePair_complexNonCanonicalBenchmark =
      CanonicalParam4.form31 Complex.I 2 := by
  rw [canonicalParamOf4_eq_iff, toCanonicalPair4_form31]
  exact isSimSimilarPair_complexNonCanonicalBenchmark

end ComplexBenchmark

end Papers.arxiv_2303_15862
