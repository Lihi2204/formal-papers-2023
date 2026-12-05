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

public import Papers.arxiv_2303_15862.CanonicalForms
public import Papers.arxiv_2303_15862.Defs

import Papers.arxiv_2303_15862.CaseFourStab
import Papers.arxiv_2303_15862.Decomposability
import Papers.arxiv_2303_15862.JordanNormalForm

/-!
# Classification of Indecomposable Commuting Nilpotent `4 × 4` Pairs in Case 4

This module formalizes Case 4 of the classification of indecomposable pairs of commuting nilpotent
`4 × 4` matrices up to simultaneous similarity from Jiuzhao Hua, *Canonical forms for pairs of
commuting nilpotent $4 \times 4$ matrices under simultaneous similarity* (`arXiv:2303.15862v1`),
corresponding to first matrix `jordanFourFour = single 0 1 1` (Jordan partition `[2, 1, 1]`).
All results in this module hold over an arbitrary field `F`.

## Main declarations

- **Soundness of the canonical pairs**:
  - `Papers.arxiv_2303_15862.isCommNilpotentPair_canonicalPair41`,
    `Papers.arxiv_2303_15862.isCommNilpotentPair_canonicalPair42`,
    `Papers.arxiv_2303_15862.isCommNilpotentPair_canonicalPair43`.
  - `Papers.arxiv_2303_15862.isIndecomposablePair_canonicalPair41`,
    `Papers.arxiv_2303_15862.isIndecomposablePair_canonicalPair42`,
    `Papers.arxiv_2303_15862.isIndecomposablePair_canonicalPair43`.
- **Existence and uniqueness within Case 4**:
  - `Papers.arxiv_2303_15862.exists_canonicalPair_of_jordanFourFour`: every indecomposable
    commuting nilpotent pair `(jordanFourFour, B)` over a field `F` is simultaneously similar to
    `canonicalPair41 l` for some `l : F`, `canonicalPair42`, or `canonicalPair43`.
  - `Papers.arxiv_2303_15862.not_isSimSimilarPair_canonicalPair41_canonicalPair42`,
    `Papers.arxiv_2303_15862.not_isSimSimilarPair_canonicalPair41_canonicalPair43`,
    `Papers.arxiv_2303_15862.not_isSimSimilarPair_canonicalPair42_canonicalPair43`,
    `Papers.arxiv_2303_15862.isSimSimilarPair_canonicalPair41_iff`: complete pairwise
    non-similarity and parameter uniqueness among the Case 4 canonical forms.

See `Papers.arxiv_2303_15862.CaseFourStab` for the explicit block parametrizations and
characterizations of `matrixStab jordanFourFour` and `nilC jordanFourFour`, as well as the
stabilizer conjugation formulas used in the reduction below.

## Source correspondence

- **Section 2, Case 4** (`arXiv:2303.15862v1`, lines 195–263 and 897–1543): description of
  $\mathrm{Stab}(A)$ and $\mathrm{NilC}(A)$ for $A = E_{12}$ (lines 897–952; formalized in
  `Papers.arxiv_2303_15862.CaseFourStab`), block reduction of the bottom-right $2 \times 2$
  nilpotent block (lines 954–1042), Subcase 4a yielding canonical forms `(4.1)` and `(4.2)`
  (lines 1044–1139), Subcase 4b yielding canonical form `(4.3)` and ruling out remaining
  decomposable branches (lines 1141–1543), and verification of the reader exercises asserting
  indecomposability of `(4.1)`, `(4.2)`, and `(4.3)` (lines 1139 and 1498).

## Formalization Notes

- In `arXiv:2303.15862v1`, page 9, line 1075, the displayed formula for $X^{-1}$ (when $x = 1$ and
  the bottom-right block is $\begin{bsmallmatrix} z & u \\ 0 & z \end{bsmallmatrix}$) prints `0` in
  the `(2, 2)` position (`1`-indexed; `(1, 1)` in `0`-indexed `Fin 4`), whereas the inverse of the
  top-left block $\begin{bsmallmatrix} 1 & y \\ 0 & 1 \end{bsmallmatrix}$ has `(2, 2)` entry equal
  to `1` (as displayed on page 10, line 1174, and used in computing $X^{-1} B X$ on lines
  1085–1096). See `Papers.arxiv_2303_15862.inv_caseFourStabMatrix_one_apply_one_one` and
  `Papers.arxiv_2303_15862.conj_caseFourNilCMatrix_single_eq` in
  `Papers.arxiv_2303_15862.CaseFourStab`.
-/

public section

namespace Papers.arxiv_2303_15862

open Matrix

private abbrev stabTopRight {R : Type*} [Semiring R] (s t : R) : Matrix (Fin 2) (Fin 2) R :=
  single 0 0 s + single 0 1 t

private abbrev stabBotLeft {R : Type*} [Semiring R] (p q : R) : Matrix (Fin 2) (Fin 2) R :=
  single 0 1 p + single 1 1 q

/-! ### 1. Soundness: commuting nilpotency and indecomposability of the canonical pairs -/

section Soundness

private lemma jordanFourFour_pow_four {R : Type*} [Semiring R] :
    (jordanFourFour (R := R)) ^ 4 = 0 := by
  have hsq : (jordanFourFour (R := R)) ^ 2 = 0 := by
    rw [jordanFourFour_def, sq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]
  change (jordanFourFour (R := R)) ^ (2 + 2) = 0
  rw [pow_add, hsq, zero_mul]

private lemma canonicalB41_eq_caseFourNilCMatrix {R : Type*} [Semiring R] (l : R) :
    canonicalB41 l = caseFourNilCMatrix 0 l 0 0 1 (single 0 1 1) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma canonicalB42_eq_caseFourNilCMatrix {R : Type*} [Semiring R] :
    canonicalB42 (R := R) = caseFourNilCMatrix 0 1 0 0 0 (single 0 1 1) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma canonicalB43_eq_caseFourNilCMatrix {R : Type*} [Semiring R] :
    canonicalB43 (R := R) = caseFourNilCMatrix 0 1 0 0 1 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma canonicalB41_sq {R : Type*} [Semiring R] (l : R) :
    (canonicalB41 l) ^ 2 = single 0 3 l + single 2 1 1 := by
  rw [canonicalB41_def, sq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

private lemma canonicalB41_pow_three {R : Type*} [Semiring R] (l : R) :
    (canonicalB41 l) ^ 3 = l • jordanFourFour := by
  rw [pow_succ, canonicalB41_sq, canonicalB41_def, jordanFourFour_def]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

private lemma canonicalB42_sq {R : Type*} [Semiring R] :
    (canonicalB42 (R := R)) ^ 2 = single 0 3 1 := by
  rw [canonicalB42_def, sq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

private lemma canonicalB42_pow_three {R : Type*} [Semiring R] :
    (canonicalB42 (R := R)) ^ 3 = 0 := by
  rw [pow_succ, canonicalB42_sq, canonicalB42_def]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

private lemma canonicalB43_sq {R : Type*} [Semiring R] :
    (canonicalB43 (R := R)) ^ 2 = 0 := by
  rw [canonicalB43_def, sq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

/-- Over any field `F`, `canonicalPair41 l` is a commuting nilpotent pair. -/
theorem isCommNilpotentPair_canonicalPair41 {F : Type*} [Field F] (l : F) :
    IsCommNilpotentPair (canonicalPair41 l) := by
  rw [canonicalPair41_def, isCommNilpotentPair_iff_mem_nilC]
  refine ⟨jordanFourFour_pow_four, mem_nilC_jordanFourFour_iff.mpr ?_⟩
  exact ⟨0, l, 0, 0, 1, single 0 1 1, single01_sq 1, canonicalB41_eq_caseFourNilCMatrix l⟩

/-- Over any field `F`, `canonicalPair42` is a commuting nilpotent pair. -/
theorem isCommNilpotentPair_canonicalPair42 {F : Type*} [Field F] :
    IsCommNilpotentPair (canonicalPair42 (R := F)) := by
  rw [canonicalPair42_def, isCommNilpotentPair_iff_mem_nilC]
  refine ⟨jordanFourFour_pow_four, mem_nilC_jordanFourFour_iff.mpr ?_⟩
  exact ⟨0, 1, 0, 0, 0, single 0 1 1, single01_sq 1, canonicalB42_eq_caseFourNilCMatrix⟩

/-- Over any field `F`, `canonicalPair43` is a commuting nilpotent pair. -/
theorem isCommNilpotentPair_canonicalPair43 {F : Type*} [Field F] :
    IsCommNilpotentPair (canonicalPair43 (R := F)) := by
  rw [canonicalPair43_def, isCommNilpotentPair_iff_mem_nilC]
  refine ⟨jordanFourFour_pow_four, mem_nilC_jordanFourFour_iff.mpr ?_⟩
  exact ⟨0, 1, 0, 0, 1, 0, zero_pow two_ne_zero, canonicalB43_eq_caseFourNilCMatrix⟩

/-- Over any field `F` and for every `l : F`, `canonicalPair41 l` is indecomposable. -/
theorem isIndecomposablePair_canonicalPair41 {F : Type*} [Field F] (l : F) :
    IsIndecomposablePair (canonicalPair41 l) := by
  have hcomm := isCommNilpotentPair_canonicalPair41 l
  rw [canonicalPair41_def] at hcomm ⊢
  rw [isCommNilpotentPair_mk_iff] at hcomm
  rcases hcomm with ⟨hA4, hB4, -⟩
  by_cases hl : l ≠ 0
  · refine isIndecomposablePair_of_pow_three_ne_zero_right hB4 ?_
    rw [canonicalB41_pow_three]
    intro h0
    exact hl (by simpa using congr_fun (congr_fun h0 0) 1)
  · push Not at hl
    subst hl
    rw [isIndecomposablePair_iff]
    intro hdec
    have hB3 : (canonicalB41 (0 : F)) ^ 3 = 0 := by
      rw [canonicalB41_pow_three, zero_smul]
    have hB2 : (canonicalB41 (0 : F)) ^ 2 ≠ 0 := by
      intro h0
      have h21 := congr_fun (congr_fun h0 2) 1
      rw [canonicalB41_sq] at h21
      simp at h21
    rcases exists_compl_three_one_of_isDecomposablePair_of_sq_ne_zero hA4 hB4 (Or.inr rfl)
        hB3 hB2 hdec with
      ⟨V₁, w, -, -, hrangeA, hrangeB, -, hAw, hBw, hwV₁⟩
    have he0 : (Pi.single 0 1 : Fin 4 → F) ∈ V₁ := by
      apply hrangeA
      refine ⟨Pi.single 1 1, ?_⟩
      ext i
      fin_cases i <;> simp [toLin'_apply, mulVec, dotProduct, Fin.sum_univ_four]
    have he2 : (Pi.single 2 1 : Fin 4 → F) ∈ V₁ := by
      apply hrangeB
      refine ⟨Pi.single 3 1, ?_⟩
      ext i
      fin_cases i <;> simp [toLin'_apply, mulVec, dotProduct, Fin.sum_univ_four]
    have hw1 : w 1 = 0 := by
      have h := congr_fun hAw 0
      simpa [mulVec, dotProduct, Fin.sum_univ_four] using h
    have hw3 : w 3 = 0 := by
      have h := congr_fun hBw 2
      simpa [mulVec, dotProduct, Fin.sum_univ_four] using h
    have hw_eq : w = w 0 • Pi.single 0 (1 : F) + w 2 • Pi.single 2 (1 : F) := by
      ext i
      fin_cases i <;> simp [hw1, hw3]
    exact hwV₁ (hw_eq ▸ V₁.add_mem (V₁.smul_mem (w 0) he0) (V₁.smul_mem (w 2) he2))

/-- Over any field `F`, `canonicalPair42` is indecomposable. -/
theorem isIndecomposablePair_canonicalPair42 {F : Type*} [Field F] :
    IsIndecomposablePair (canonicalPair42 (R := F)) := by
  have hcomm := isCommNilpotentPair_canonicalPair42 (F := F)
  rw [canonicalPair42_def] at hcomm ⊢
  rw [isCommNilpotentPair_mk_iff] at hcomm
  rcases hcomm with ⟨hA4, hB4, -⟩
  rw [isIndecomposablePair_iff]
  intro hdec
  have hB2 : (canonicalB42 (R := F)) ^ 2 ≠ 0 := by
    intro h0
    have h03 := congr_fun (congr_fun h0 0) 3
    rw [canonicalB42_sq] at h03
    simp at h03
  rcases exists_compl_three_one_of_isDecomposablePair_of_sq_ne_zero hA4 hB4 (Or.inr rfl)
      canonicalB42_pow_three hB2 hdec with
    ⟨V₁, w, -, -, hrangeA, -, -, hAw, hBw, hwV₁⟩
  have he0 : (Pi.single 0 1 : Fin 4 → F) ∈ V₁ := by
    apply hrangeA
    refine ⟨Pi.single 1 1, ?_⟩
    ext i
    fin_cases i <;> simp [toLin'_apply, mulVec, dotProduct, Fin.sum_univ_four]
  have hw1 : w 1 = 0 := by
    have h := congr_fun hAw 0
    simpa [mulVec, dotProduct, Fin.sum_univ_four] using h
  have hw2 : w 2 = 0 := by
    have h := congr_fun hBw 0
    simpa [mulVec, dotProduct, Fin.sum_univ_four] using h
  have hw3 : w 3 = 0 := by
    have h := congr_fun hBw 2
    simpa [mulVec, dotProduct, Fin.sum_univ_four] using h
  have hw_eq : w = w 0 • Pi.single 0 (1 : F) := by
    ext i
    fin_cases i <;> simp [hw1, hw2, hw3]
  exact hwV₁ (hw_eq ▸ V₁.smul_mem (w 0) he0)

private lemma canonicalPair43_compl_branch_false {F : Type*} [Field F]
    {U₁ U₂ : Submodule F (Fin 4 → F)} (hCompl : IsCompl U₁ U₂)
    (hInv₁ : ∀ v ∈ U₁,
      jordanFourFour (R := F) *ᵥ v ∈ U₁ ∧ canonicalB43 (R := F) *ᵥ v ∈ U₁)
    {u : Fin 4 → F} (huU₁ : u ∈ U₁) (hu1 : u 1 ≠ 0)
    {w : Fin 4 → F} (hwU₂ : w ∈ U₂) (hw0 : w ≠ 0)
    (hAw : jordanFourFour (R := F) *ᵥ w = 0)
    (hBw : canonicalB43 (R := F) *ᵥ w = 0) : False := by
  let u' : Fin 4 → F := (u 1)⁻¹ • u
  have hu'U₁ : u' ∈ U₁ := U₁.smul_mem (u 1)⁻¹ huU₁
  have hu'1 : u' 1 = 1 := by simp [u', inv_mul_cancel₀ hu1]
  have he0_eq : jordanFourFour (R := F) *ᵥ u' = Pi.single 0 1 := by
    ext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_four, hu'1]
  have he0 : (Pi.single 0 1 : Fin 4 → F) ∈ U₁ := he0_eq ▸ (hInv₁ u' hu'U₁).1
  have hBu' : canonicalB43 (R := F) *ᵥ u' =
      u' 2 • Pi.single 0 (1 : F) + Pi.single 3 (1 : F) := by
    ext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_four, hu'1]
  have he3 : (Pi.single 3 1 : Fin 4 → F) ∈ U₁ := by
    have hBu'U₁ : canonicalB43 (R := F) *ᵥ u' ∈ U₁ := (hInv₁ u' hu'U₁).2
    rw [hBu'] at hBu'U₁
    simpa using U₁.sub_mem hBu'U₁ (U₁.smul_mem (u' 2) he0)
  have hw1 : w 1 = 0 := by
    have h := congr_fun hAw 0
    simpa [mulVec, dotProduct, Fin.sum_univ_four] using h
  have hw2 : w 2 = 0 := by
    have h := congr_fun hBw 0
    simpa [mulVec, dotProduct, Fin.sum_univ_four] using h
  have hw_eq : w = w 0 • Pi.single 0 (1 : F) + w 3 • Pi.single 3 (1 : F) := by
    ext i
    fin_cases i <;> simp [hw1, hw2]
  have hwU₁ : w ∈ U₁ := hw_eq ▸ U₁.add_mem (U₁.smul_mem (w 0) he0) (U₁.smul_mem (w 3) he3)
  have hbot : w ∈ U₁ ⊓ U₂ := ⟨hwU₁, hwU₂⟩
  rw [hCompl.inf_eq_bot, Submodule.mem_bot] at hbot
  exact hw0 hbot

/-- Over any field `F`, `canonicalPair43` is indecomposable. -/
theorem isIndecomposablePair_canonicalPair43 {F : Type*} [Field F] :
    IsIndecomposablePair (canonicalPair43 (R := F)) := by
  have hcomm := isCommNilpotentPair_canonicalPair43 (F := F)
  rw [canonicalPair43_def] at hcomm ⊢
  rw [isCommNilpotentPair_mk_iff] at hcomm
  rcases hcomm with ⟨hA4, hB4, hAB⟩
  rw [isIndecomposablePair_iff]
  intro hdec
  rcases exists_common_ker_of_isDecomposablePair hA4 hB4 hAB hdec with
    ⟨V₁, V₂, -, -, hCompl, hInv₁, hInv₂,
      ⟨w₁, hw₁V₁, hw₁0, hAw₁, hBw₁⟩, ⟨w₂, hw₂V₂, hw₂0, hAw₂, hBw₂⟩⟩
  have he1 : (Pi.single 1 1 : Fin 4 → F) ∈ V₁ ⊔ V₂ := by
    rw [hCompl.sup_eq_top]
    trivial
  rcases Submodule.mem_sup.mp he1 with ⟨u₁, hu₁V₁, u₂, hu₂V₂, hu_sum⟩
  have h1_sum : u₁ 1 + u₂ 1 = 1 := by
    have h := congr_fun hu_sum 1
    simpa using h
  by_cases hu₁1 : u₁ 1 ≠ 0
  · exact canonicalPair43_compl_branch_false hCompl hInv₁ hu₁V₁ hu₁1 hw₂V₂ hw₂0 hAw₂ hBw₂
  · push Not at hu₁1
    have hu₂1 : u₂ 1 ≠ 0 := by
      rw [hu₁1, zero_add] at h1_sum
      rw [h1_sum]
      exact one_ne_zero
    exact canonicalPair43_compl_branch_false hCompl.symm hInv₂ hu₂V₂ hu₂1 hw₁V₁ hw₁0 hAw₁ hBw₁

end Soundness

/-! ### 2. Existence reduction for Case 4 -/

section Reduction

private lemma isSimSimilarPair_of_caseFourStabGL {F : Type*} [Field F]
    {B B' : Matrix (Fin 4) (Fin 4) F} (x y s t p q : F) (G : GL (Fin 2) F) (hx : x ≠ 0)
    (hB : (((caseFourStabGL x y s t p q G hx)⁻¹ : GL (Fin 4) F) : Matrix (Fin 4) (Fin 4) F) *
        B * ((caseFourStabGL x y s t p q G hx : GL (Fin 4) F) : Matrix (Fin 4) (Fin 4) F) = B') :
    IsSimSimilarPair (jordanFourFour, B) (jordanFourFour, B') :=
  isSimSimilarPair_same_fst_iff.mpr
    ⟨caseFourStabGL x y s t p q G hx, caseFourStabGL_mem_matrixStab x y s t p q G hx, hB⟩

private lemma isDecomposablePair_jordanFourFour_of_row_col_three_zero {F : Type*} [Field F]
    {B : Matrix (Fin 4) (Fin 4) F}
    (hB : ∀ k : Fin 4, B 3 k = 0 ∧ B k 3 = 0) :
    IsDecomposablePair (jordanFourFour, B) := by
  have hB1 : ∀ k : Fin 4, B 3 k = 0 := fun k ↦ (hB k).1
  have hB2 : ∀ k : Fin 4, B k 3 = 0 := fun k ↦ (hB k).2
  refine isDecomposablePair_of_finset_partition ({0, 1, 2} : Finset (Fin 4)) ⟨0, by simp⟩
    ⟨3, by decide⟩ fun i j hij ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [hB1, hB2] at hij ⊢

/-- Reduction of Subcase 4a (`M = single 0 1 1`). -/
private lemma exists_canonicalPair_subcase_four_a {F : Type*} [Field F]
    (a sig tau l mu : F)
    (hindec : IsIndecomposablePair
      (jordanFourFour, caseFourNilCMatrix a sig tau l mu (single 0 1 1))) :
    (∃ l' : F, IsSimSimilarPair
        (jordanFourFour, caseFourNilCMatrix a sig tau l mu (single 0 1 1))
        (canonicalPair41 l')) ∨
      IsSimSimilarPair
        (jordanFourFour, caseFourNilCMatrix a sig tau l mu (single 0 1 1))
        canonicalPair42 := by
  by_cases hmu : mu ≠ 0
  · refine Or.inl ⟨sig * mu, ?_⟩
    rw [canonicalPair41_def]
    let X : GL (Fin 4) F :=
      caseFourStabGL 1 0 (tau * mu) (a - tau * l) 0 (-l) (upperTriGL2 mu 0 hmu) one_ne_zero
    refine isSimSimilarPair_same_fst_iff.mpr
      ⟨X, caseFourStabGL_mem_matrixStab _ _ _ _ _ _ _ _, ?_⟩
    have hX : (X : Matrix (Fin 4) (Fin 4) F) =
        caseFourStabMatrix 1 0 (tau * mu) (a - tau * l) 0 (-l) (mu • 1 + single 0 1 0) := by
      rw [caseFourStabGL_coe, upperTriGL2_coe]
    rw [conj_caseFourNilCMatrix_single_eq a sig tau l mu 0 (tau * mu) (a - tau * l) 0 (-l)
      mu 0 hmu hX]
    rw [canonicalB41_eq_caseFourNilCMatrix]
    congr 1
    · calc
        a - tau * mu * mu⁻¹ * l + (tau * mu * mu⁻¹ ^ 2 * 0 - (a - tau * l) * mu⁻¹) * mu +
            sig * 0 + (tau - tau * mu * mu⁻¹) * (-l)
            = a - tau * (mu * mu⁻¹) * l - (a - tau * l) * (mu⁻¹ * mu) -
                (tau - tau * (mu * mu⁻¹)) * l := by ring
        _ = a - tau * 1 * l - (a - tau * l) * 1 - (tau - tau * 1) * l := by
              rw [mul_inv_cancel₀ hmu, inv_mul_cancel₀ hmu]
        _ = 0 := by ring
    · ring
    · ring
    · exact inv_mul_cancel₀ hmu
  · push Not at hmu
    subst hmu
    by_cases hsig : sig ≠ 0
    · refine Or.inr ?_
      rw [canonicalPair42_def]
      have hsig_inv : sig⁻¹ ≠ 0 := inv_ne_zero hsig
      let X : GL (Fin 4) F :=
        caseFourStabGL 1 0 (tau * sig⁻¹) 0 (-(sig⁻¹ * (a - tau * l))) (-l)
          (upperTriGL2 sig⁻¹ 0 hsig_inv) one_ne_zero
      refine isSimSimilarPair_same_fst_iff.mpr
        ⟨X, caseFourStabGL_mem_matrixStab _ _ _ _ _ _ _ _, ?_⟩
      have hX : (X : Matrix (Fin 4) (Fin 4) F) =
          caseFourStabMatrix 1 0 (tau * sig⁻¹) 0 (-(sig⁻¹ * (a - tau * l))) (-l)
            (sig⁻¹ • 1 + single 0 1 0) := by
        rw [caseFourStabGL_coe, upperTriGL2_coe]
      rw [conj_caseFourNilCMatrix_single_eq a sig tau l 0 0 (tau * sig⁻¹) 0
        (-(sig⁻¹ * (a - tau * l))) (-l) sig⁻¹ 0 hsig_inv hX]
      rw [canonicalB42_eq_caseFourNilCMatrix]
      congr 1
      · calc
          a - tau * sig⁻¹ * sig⁻¹⁻¹ * l +
              (tau * sig⁻¹ * (sig⁻¹⁻¹) ^ 2 * 0 - 0 * sig⁻¹⁻¹) * 0 +
              sig * -(sig⁻¹ * (a - tau * l)) + (tau - tau * sig⁻¹ * sig⁻¹⁻¹) * (-l)
              = a - tau * (sig⁻¹ * sig) * l - (sig * sig⁻¹) * (a - tau * l) -
                  (tau - tau * (sig⁻¹ * sig)) * l := by rw [inv_inv]; ring
          _ = a - tau * 1 * l - 1 * (a - tau * l) - (tau - tau * 1) * l := by
                rw [inv_mul_cancel₀ hsig, mul_inv_cancel₀ hsig]
          _ = 0 := by ring
      · exact mul_inv_cancel₀ hsig
      · ring
      · ring
      · ring
    · push Not at hsig
      subst hsig
      exfalso
      let a' : F := a - tau * 1⁻¹ * l + (tau * 1⁻¹ ^ 2 * 0 - 0 * 1⁻¹) * 0 +
        0 * 0 + (tau - tau * 1⁻¹) * (-l)
      let X : GL (Fin 4) F :=
        caseFourStabGL 1 0 tau 0 0 (-l) (upperTriGL2 1 0 one_ne_zero) one_ne_zero
      have hsim : IsSimSimilarPair
          (jordanFourFour, caseFourNilCMatrix a 0 tau l 0 (single 0 1 1))
          (jordanFourFour, caseFourNilCMatrix a' 0 0 0 0 (single 0 1 1)) := by
        refine isSimSimilarPair_same_fst_iff.mpr
          ⟨X, caseFourStabGL_mem_matrixStab _ _ _ _ _ _ _ _, ?_⟩
        have hX : (X : Matrix (Fin 4) (Fin 4) F) =
            caseFourStabMatrix 1 0 tau 0 0 (-l) ((1 : F) • 1 + single 0 1 0) := by
          rw [caseFourStabGL_coe, upperTriGL2_coe]
        simpa [a'] using conj_caseFourNilCMatrix_single_eq a 0 tau l 0 0 tau 0 0 (-l)
          1 0 one_ne_zero hX
      have hdec : IsDecomposablePair
          (jordanFourFour, caseFourNilCMatrix a' 0 0 0 0 (single 0 1 1)) := by
        refine isDecomposablePair_of_finset_partition ({0, 1} : Finset (Fin 4)) ⟨0, by simp⟩
          ⟨2, by decide⟩ fun i j hij ↦ ?_
        fin_cases i <;> fin_cases j <;> simp at hij ⊢
      exact isIndecomposablePair_iff.mp (hsim.isIndecomposablePair_iff.mp hindec) hdec

/-- Lower-triangular `2 × 2` element `single 0 0 1 + single 1 0 v + single 1 1 w` of
`GL (Fin 2) F` for `w ≠ 0`. -/
private noncomputable def lowerTriGL2 {F : Type*} [Field F] (v w : F) (hw : w ≠ 0) :
    GL (Fin 2) F :=
  ⟨single 0 0 1 + single 1 0 v + single 1 1 w,
    single 0 0 1 + single 1 0 (-(w⁻¹ * v)) + single 1 1 w⁻¹,
    by
      have h10 : v + -(w * (w⁻¹ * v)) = 0 := by
        calc
          v + -(w * (w⁻¹ * v)) = v - (w * w⁻¹) * v := by ring
          _ = v - 1 * v := by rw [mul_inv_cancel₀ hw]
          _ = 0 := by ring
      ext i j
      fin_cases i <;> fin_cases j
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
      · simp [Matrix.mul_apply, Fin.sum_univ_two, h10]
      · simp [Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ hw],
    by
      ext i j
      fin_cases i <;> fin_cases j
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
      · simp [Matrix.mul_apply, Fin.sum_univ_two, inv_mul_cancel₀ hw]⟩

private lemma lowerTriGL2_coe {F : Type*} [Field F] (v w : F) (hw : w ≠ 0) :
    ((lowerTriGL2 v w hw : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
      single 0 0 1 + single 1 0 v + single 1 1 w := rfl

private lemma lowerTriGL2_inv_coe {F : Type*} [Field F] (v w : F) (hw : w ≠ 0) :
    (((lowerTriGL2 v w hw)⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
      single 0 0 1 + single 1 0 (-(w⁻¹ * v)) + single 1 1 w⁻¹ := rfl

/-- Reduction of Subcase 4b (`M = 0`). -/
private lemma exists_canonicalPair_subcase_four_b {F : Type*} [Field F]
    (a sig tau l mu : F)
    (hindec : IsIndecomposablePair (jordanFourFour, caseFourNilCMatrix a sig tau l mu 0)) :
    IsSimSimilarPair (jordanFourFour, caseFourNilCMatrix a sig tau l mu 0) canonicalPair43 := by
  by_cases hst : sig ≠ 0 ∨ tau ≠ 0
  · obtain ⟨G₁, hG₁⟩ := exists_gl_fin_two_row_mul_eq hst
    let C₁ : Matrix (Fin 2) (Fin 2) F :=
      ((G₁⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) * stabBotLeft l mu
    let l₁ : F := C₁ 0 1
    let mu₁ : F := C₁ 1 1
    have hsim₁ : IsSimSimilarPair
        (jordanFourFour, caseFourNilCMatrix a sig tau l mu 0)
        (jordanFourFour, caseFourNilCMatrix a 1 0 l₁ mu₁ 0) := by
      refine isSimSimilarPair_of_caseFourStabGL 1 0 0 0 0 0 G₁ one_ne_zero ?_
      rw [conj_caseFourNilCMatrix_zero_eq]
      have hR : stabTopRight sig tau * (G₁ : Matrix (Fin 2) (Fin 2) F) = single 0 0 1 := hG₁
      simp [hR, C₁, l₁, mu₁]
    have hindec₁ : IsIndecomposablePair (jordanFourFour, caseFourNilCMatrix a 1 0 l₁ mu₁ 0) :=
      hsim₁.isIndecomposablePair_iff.mp hindec
    have hl₁_zero : l₁ = 0 := by
      by_contra hl₁
      let G₂ : GL (Fin 2) F := lowerTriGL2 (mu₁ * l₁⁻¹) 1 one_ne_zero
      have hG₂_inv : ((G₂⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
          single 0 0 1 + single 1 0 (-(1⁻¹ * (mu₁ * l₁⁻¹))) + single 1 1 1⁻¹ :=
        lowerTriGL2_inv_coe (mu₁ * l₁⁻¹) 1 one_ne_zero
      have hsim₂ : IsSimSimilarPair
          (jordanFourFour, caseFourNilCMatrix a 1 0 l₁ mu₁ 0)
          (jordanFourFour, caseFourNilCMatrix 0 1 0 l₁ 0 0) := by
        refine isSimSimilarPair_of_caseFourStabGL 1 0 0 0 (-a) 0 G₂ one_ne_zero ?_
        rw [conj_caseFourNilCMatrix_zero_eq]
        have hval : -(mu₁ * l₁⁻¹ * l₁) + mu₁ = 0 := by
          calc
            -(mu₁ * l₁⁻¹ * l₁) + mu₁ = -mu₁ * (l₁⁻¹ * l₁) + mu₁ := by ring
            _ = -mu₁ * 1 + mu₁ := by rw [inv_mul_cancel₀ hl₁]
            _ = 0 := by ring
        have hC11 : (((G₂⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *
            stabBotLeft l₁ mu₁) 1 1 = 0 := by
          rw [hG₂_inv]
          simp [stabBotLeft, Matrix.mul_apply, Fin.sum_univ_two, hval]
        have hC01 : (((G₂⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *
            stabBotLeft l₁ mu₁) 0 1 = l₁ := by
          rw [hG₂_inv]
          simp [stabBotLeft, Matrix.mul_apply, Fin.sum_univ_two]
        have hR00 : (stabTopRight (1 : F) 0 * (G₂ : Matrix (Fin 2) (Fin 2) F)) 0 0 = 1 := by
          simp [G₂, lowerTriGL2_coe, stabTopRight, Matrix.mul_apply, Fin.sum_univ_two]
        have hR01 : (stabTopRight (1 : F) 0 * (G₂ : Matrix (Fin 2) (Fin 2) F)) 0 1 = 0 := by
          simp [G₂, lowerTriGL2_coe, stabTopRight, Matrix.mul_apply, Fin.sum_univ_two]
        have ha' : a + 1 * (-a) + 0 * 0 -
            (stabTopRight (0 : F) 0 *
              (((G₂⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) * stabBotLeft l₁ mu₁)) 0 1 =
            0 := by
          simp [stabTopRight, Matrix.mul_apply]
        rw [ha', hR00, hR01, hC01, hC11]
      have hdec₂ : IsDecomposablePair (jordanFourFour, caseFourNilCMatrix 0 1 0 l₁ 0 0) :=
        isDecomposablePair_jordanFourFour_of_row_col_three_zero fun k ↦ by
          fin_cases k <;> simp
      exact isIndecomposablePair_iff.mp (hsim₂.isIndecomposablePair_iff.mp hindec₁) hdec₂
    rw [hl₁_zero] at hsim₁ hindec₁
    have hmu₁_ne : mu₁ ≠ 0 := by
      intro hmu₁
      rw [hmu₁] at hindec₁
      have hsim₂ : IsSimSimilarPair
          (jordanFourFour, caseFourNilCMatrix a 1 0 0 0 0)
          (jordanFourFour, caseFourNilCMatrix (0 : F) 1 0 0 0 0) := by
        refine isSimSimilarPair_of_caseFourStabGL 1 0 0 0 (-a) 0 1 one_ne_zero ?_
        rw [conj_caseFourNilCMatrix_zero_eq]
        simp
      have hdec₂ : IsDecomposablePair (jordanFourFour, caseFourNilCMatrix (0 : F) 1 0 0 0 0) :=
        isDecomposablePair_jordanFourFour_of_row_col_three_zero fun k ↦ by
          fin_cases k <;> simp
      exact isIndecomposablePair_iff.mp (hsim₂.isIndecomposablePair_iff.mp hindec₁) hdec₂
    let G₂ : GL (Fin 2) F := lowerTriGL2 0 mu₁ hmu₁_ne
    have hG₂_inv : ((G₂⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
        single 0 0 1 + single 1 0 (-(mu₁⁻¹ * 0)) + single 1 1 mu₁⁻¹ :=
      lowerTriGL2_inv_coe 0 mu₁ hmu₁_ne
    have hsim₂ : IsSimSimilarPair
        (jordanFourFour, caseFourNilCMatrix a 1 0 0 mu₁ 0)
        canonicalPair43 := by
      rw [canonicalPair43_def, canonicalB43_eq_caseFourNilCMatrix]
      refine isSimSimilarPair_of_caseFourStabGL 1 0 0 0 (-a) 0 G₂ one_ne_zero ?_
      rw [conj_caseFourNilCMatrix_zero_eq]
      have hC11 : (((G₂⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *
          stabBotLeft 0 mu₁) 1 1 = 1 := by
        rw [hG₂_inv]
        simp [stabBotLeft, Matrix.mul_apply, Fin.sum_univ_two, inv_mul_cancel₀ hmu₁_ne]
      have hC01 : (((G₂⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *
          stabBotLeft 0 mu₁) 0 1 = 0 := by
        rw [hG₂_inv]
        simp [stabBotLeft, Matrix.mul_apply]
      have hR00 : (stabTopRight (1 : F) 0 * (G₂ : Matrix (Fin 2) (Fin 2) F)) 0 0 = 1 := by
        simp [G₂, lowerTriGL2_coe, stabTopRight, Matrix.mul_apply, Fin.sum_univ_two]
      have hR01 : (stabTopRight (1 : F) 0 * (G₂ : Matrix (Fin 2) (Fin 2) F)) 0 1 = 0 := by
        simp [G₂, lowerTriGL2_coe, stabTopRight, Matrix.mul_apply, Fin.sum_univ_two]
      have ha' : a + 1 * (-a) + 0 * 0 -
          (stabTopRight (0 : F) 0 *
            (((G₂⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) * stabBotLeft 0 mu₁)) 0 1 =
          0 := by
        simp [stabTopRight, Matrix.mul_apply]
      rw [ha', hR00, hR01, hC01, hC11]
    exact hsim₁.trans hsim₂
  · push Not at hst
    rcases hst with ⟨rfl, rfl⟩
    exfalso
    by_cases hlm : l ≠ 0 ∨ mu ≠ 0
    · obtain ⟨G₁, hG₁⟩ := exists_gl_fin_two_inv_mul_col_eq hlm
      have hsim : IsSimSimilarPair
          (jordanFourFour, caseFourNilCMatrix a 0 0 l mu 0)
          (jordanFourFour, caseFourNilCMatrix (0 : F) 0 0 1 0 0) := by
        refine isSimSimilarPair_of_caseFourStabGL 1 0 a 0 0 0 G₁ one_ne_zero ?_
        rw [conj_caseFourNilCMatrix_zero_eq]
        have hC : ((G₁⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) * stabBotLeft l mu =
            single 0 1 1 := hG₁
        rw [hC]
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      have hdec : IsDecomposablePair (jordanFourFour, caseFourNilCMatrix (0 : F) 0 0 1 0 0) :=
        isDecomposablePair_jordanFourFour_of_row_col_three_zero fun k ↦ by
          fin_cases k <;> simp
      exact isIndecomposablePair_iff.mp (hsim.isIndecomposablePair_iff.mp hindec) hdec
    · push Not at hlm
      rcases hlm with ⟨rfl, rfl⟩
      have hdec : IsDecomposablePair (jordanFourFour, caseFourNilCMatrix a 0 0 0 0 0) :=
        isDecomposablePair_jordanFourFour_of_row_col_three_zero fun k ↦ by
          fin_cases k <;> simp
      exact isIndecomposablePair_iff.mp hindec hdec

/-- Over any field `F`, every indecomposable commuting nilpotent pair `(jordanFourFour, B)` is
simultaneously similar to `canonicalPair41 l` (for some `l : F`), `canonicalPair42`, or
`canonicalPair43`. -/
theorem exists_canonicalPair_of_jordanFourFour {F : Type*} [Field F]
    {B : Matrix (Fin 4) (Fin 4) F}
    (hcomm : IsCommNilpotentPair (jordanFourFour, B))
    (hindec : IsIndecomposablePair (jordanFourFour, B)) :
    (∃ l : F, IsSimSimilarPair (jordanFourFour, B) (canonicalPair41 l)) ∨
      IsSimSimilarPair (jordanFourFour, B) canonicalPair42 ∨
      IsSimSimilarPair (jordanFourFour, B) canonicalPair43 := by
  rw [isCommNilpotentPair_iff_mem_nilC] at hcomm
  obtain ⟨a, sig, tau, l, m, M, hM2, rfl⟩ := mem_nilC_jordanFourFour_iff.mp hcomm.2
  let R' := fun G : GL (Fin 2) F ↦ stabTopRight sig tau * (G : Matrix (Fin 2) (Fin 2) F)
  let C' := fun G : GL (Fin 2) F ↦
    ((G⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) * stabBotLeft l m
  have hconj0 : ∀ G : GL (Fin 2) F,
      IsSimSimilarPair
        (jordanFourFour, caseFourNilCMatrix a sig tau l m M)
        (jordanFourFour,
          caseFourNilCMatrix a (R' G 0 0) (R' G 0 1) (C' G 0 1) (C' G 1 1)
            (((G⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) * M *
              (G : Matrix (Fin 2) (Fin 2) F))) := by
    intro G
    refine isSimSimilarPair_of_caseFourStabGL 1 0 0 0 0 0 G one_ne_zero ?_
    have htop0 : stabTopRight (0 : F) 0 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp
    have hbot0 : stabBotLeft (0 : F) 0 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp
    simpa [R', C', htop0, hbot0] using conj_caseFourNilCMatrix_eq a sig tau l m 0 0 0 0 0 M G
  obtain ⟨G, hMG | hMG⟩ := exists_conj_fin_two_of_sq_eq_zero hM2
  · have hsim₀ := hconj0 G
    rw [hMG] at hsim₀
    have hindec₀ := hsim₀.isIndecomposablePair_iff.mp hindec
    rcases exists_canonicalPair_subcase_four_a a (R' G 0 0) (R' G 0 1) (C' G 0 1) (C' G 1 1)
        hindec₀ with ⟨l', hl'⟩ | h42
    · exact Or.inl ⟨l', hsim₀.trans hl'⟩
    · exact Or.inr (Or.inl (hsim₀.trans h42))
  · have hsim₀ := hconj0 G
    rw [hMG] at hsim₀
    have hindec₀ := hsim₀.isIndecomposablePair_iff.mp hindec
    exact Or.inr (Or.inr (hsim₀.trans
      (exists_canonicalPair_subcase_four_b a (R' G 0 0) (R' G 0 1) (C' G 0 1) (C' G 1 1) hindec₀)))

end Reduction

/-! ### 3. Complete uniqueness within Case 4 -/

section Uniqueness

private lemma conj_sq_eq_zero {F : Type*} [Field F] {B₁ B₂ : Matrix (Fin 4) (Fin 4) F}
    {X : GL (Fin 4) F}
    (hB : ((X⁻¹ : GL (Fin 4) F) : Matrix (Fin 4) (Fin 4) F) * B₁ *
      (X : Matrix (Fin 4) (Fin 4) F) = B₂)
    (hB₂ : B₂ ^ 2 = 0) : B₁ ^ 2 = 0 := by
  have hsq : ((X⁻¹ : GL (Fin 4) F) : Matrix (Fin 4) (Fin 4) F) * (B₁ ^ 2) *
      (X : Matrix (Fin 4) (Fin 4) F) = 0 := by
    calc
      ((X⁻¹ : GL (Fin 4) F) : Matrix (Fin 4) (Fin 4) F) * (B₁ ^ 2) *
          (X : Matrix (Fin 4) (Fin 4) F)
          = (((X⁻¹ : GL (Fin 4) F) : Matrix (Fin 4) (Fin 4) F) * B₁ *
              (X : Matrix (Fin 4) (Fin 4) F)) ^ 2 := by
            rw [sq, sq]
            simp [Matrix.mul_assoc]
      _ = B₂ ^ 2 := by rw [hB]
      _ = 0 := hB₂
  calc
    B₁ ^ 2 = (X : Matrix (Fin 4) (Fin 4) F) *
        (((X⁻¹ : GL (Fin 4) F) : Matrix (Fin 4) (Fin 4) F) * (B₁ ^ 2) *
          (X : Matrix (Fin 4) (Fin 4) F)) *
        ((X⁻¹ : GL (Fin 4) F) : Matrix (Fin 4) (Fin 4) F) := by
      simp [Matrix.mul_assoc]
    _ = 0 := by rw [hsq, Matrix.mul_zero, Matrix.zero_mul]

/-- Over any field `F` and for every `l : F`, `canonicalPair41 l` is not simultaneously similar to
`canonicalPair42`. -/
theorem not_isSimSimilarPair_canonicalPair41_canonicalPair42 {F : Type*} [Field F] (l : F) :
    ¬ IsSimSimilarPair (canonicalPair41 l) canonicalPair42 := by
  intro hsim
  rw [canonicalPair41_def, canonicalPair42_def, isSimSimilarPair_same_fst_iff] at hsim
  rcases hsim with ⟨X, hXstab, hB⟩
  rcases mem_matrixStab_jordanFourFour_iff.mp hXstab with ⟨x, y, s, t, p, q, G, hx, hX⟩
  have hmul : canonicalB41 l * (X : Matrix (Fin 4) (Fin 4) F) =
      (X : Matrix (Fin 4) (Fin 4) F) * canonicalB42 := by
    calc
      canonicalB41 l * (X : Matrix (Fin 4) (Fin 4) F)
          = (X : Matrix (Fin 4) (Fin 4) F) *
              (((X⁻¹ : GL (Fin 4) F) : Matrix (Fin 4) (Fin 4) F) * canonicalB41 l *
                (X : Matrix (Fin 4) (Fin 4) F)) := by simp [← Matrix.mul_assoc]
      _ = (X : Matrix (Fin 4) (Fin 4) F) * canonicalB42 := by rw [hB]
  have h31 : x = 0 := by
    simpa [hX, Matrix.mul_apply, Fin.sum_univ_four] using congr_fun (congr_fun hmul 3) 1
  exact hx h31

/-- Over any field `F` and for every `l : F`, `canonicalPair41 l` is not simultaneously similar to
`canonicalPair43`. -/
theorem not_isSimSimilarPair_canonicalPair41_canonicalPair43 {F : Type*} [Field F] (l : F) :
    ¬ IsSimSimilarPair (canonicalPair41 l) canonicalPair43 := by
  intro hsim
  rw [canonicalPair41_def, canonicalPair43_def, isSimSimilarPair_def] at hsim
  rcases hsim with ⟨X, -, hB⟩
  have hsq := conj_sq_eq_zero hB canonicalB43_sq
  have h21 := congr_fun (congr_fun hsq 2) 1
  rw [canonicalB41_sq] at h21
  simp at h21

/-- Over any field `F`, `canonicalPair42` is not simultaneously similar to `canonicalPair43`. -/
theorem not_isSimSimilarPair_canonicalPair42_canonicalPair43 {F : Type*} [Field F] :
    ¬ IsSimSimilarPair (canonicalPair42 (R := F)) canonicalPair43 := by
  intro hsim
  rw [canonicalPair42_def, canonicalPair43_def, isSimSimilarPair_def] at hsim
  rcases hsim with ⟨X, -, hB⟩
  have hsq := conj_sq_eq_zero hB canonicalB43_sq
  have h03 := congr_fun (congr_fun hsq 0) 3
  rw [canonicalB42_sq] at h03
  simp at h03

/-- Over any field `F`, two canonical pairs `canonicalPair41 l` and `canonicalPair41 l'` are
simultaneously similar if and only if `l = l'`. -/
theorem isSimSimilarPair_canonicalPair41_iff {F : Type*} [Field F] {l l' : F} :
    IsSimSimilarPair (canonicalPair41 l) (canonicalPair41 l') ↔ l = l' := by
  constructor
  · intro hsim
    rw [canonicalPair41_def, canonicalPair41_def, isSimSimilarPair_def] at hsim
    rcases hsim with ⟨X, hA, hB⟩
    have hcube : ((X⁻¹ : GL (Fin 4) F) : Matrix (Fin 4) (Fin 4) F) * ((canonicalB41 l) ^ 3) *
        (X : Matrix (Fin 4) (Fin 4) F) = (canonicalB41 l') ^ 3 := by
      calc
        ((X⁻¹ : GL (Fin 4) F) : Matrix (Fin 4) (Fin 4) F) * ((canonicalB41 l) ^ 3) *
            (X : Matrix (Fin 4) (Fin 4) F)
            = (((X⁻¹ : GL (Fin 4) F) : Matrix (Fin 4) (Fin 4) F) * canonicalB41 l *
                (X : Matrix (Fin 4) (Fin 4) F)) ^ 3 := by
              rw [pow_succ, sq, pow_succ, sq]
              simp [Matrix.mul_assoc]
        _ = (canonicalB41 l') ^ 3 := by rw [hB]
    rw [canonicalB41_pow_three, canonicalB41_pow_three, Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc, hA] at hcube
    have h01 := congr_fun (congr_fun hcube 0) 1
    simpa using h01
  · rintro rfl
    exact isSimSimilarPair_refl _

end Uniqueness

end Papers.arxiv_2303_15862
