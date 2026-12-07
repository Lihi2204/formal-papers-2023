module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sara Botelho-Andrade, Peter G. Casazza,
   Desai Cheng, Tin Tran, Janet Tremain, "Real matrices whose columns have equal modulus
   coordinates", arXiv:2303.12713 (v1), https://arxiv.org/abs/2303.12713v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_12713.ColumnRepresentation
public import PaperLib.LinearAlgebra.Matrix.ApproximateRankBounds
public import PaperLib.LinearAlgebra.Matrix.HadamardMatrix.Conjecture
public import Mathlib.Data.List.TFAE
public import Mathlib.LinearAlgebra.Span.Basic

import Papers.arxiv_2303_12713.TruthTable
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TFAE

/-!
# Orthogonality, Hadamard, and Partial Hadamard Classifications (`arXiv:2303.12713v1`)

This module formalizes the row-orthogonality characterization, Hadamard matrix classification,
Hadamard Conjecture reformulation, non-square $\{0, 1\}$-representation example, partial Hadamard
characterizations, and equal row-dot-product criterion from Section 1 and Subsection 2.2 of Sara
Botelho-Andrade, Peter G. Casazza, Desai Cheng, Tin Tran, and Janet Tremain, *Real matrices whose
columns have equal modulus coordinates* (`arXiv:2303.12713v1`), under standard Lean axioms.

## Main declarations

- `pairwise_orthogonal_rows_iff_mem_span_ctComplementRows`: an $m$-Hadamardesque matrix has
  pairwise orthogonal rows if and only if its Column Representation Vector belongs to
  $\mathrm{span}_{\mathbb{R}}(RC_m)$.
- `isHadamard_row_zero_tfae`, `isHadamard_row_zero_iff_pm_one_mem_span`,
  `isHadamardesque_pm_one_mem_span_iff_hasZeroOneCount`,
  `isHadamard_row_zero_iff_hasZeroOneCount_mem_span`,
  `isHadamard_iff_exists_colSigns_hasZeroOneCount_mem_span`: three-way classification of
  first-row-normalized $m \times m$ Hadamard matrices and column-sign characterization of general
  $m \times m$ Hadamard matrices via $m$-Hadamardesque structure,
  $\mathrm{span}_{\mathbb{R}}(RC_m)$, and `HasZeroOneCount m`.
- `negSylvesterTwo_isHadamard_and_not_isHadamardesque`,
  `not_isHadamard_iff_isHadamardesque_unnormalized`: counterexample $-H_2$ showing that omitting
  first-row sign normalization breaks $m$-Hadamardesque membership and the unnormalized Theorem 2.19
  equivalence.
- `existsHadamard_iff_exists_zeroOne_mem_span_ctComplementRows`,
  `hadamardConjecture_iff_forall_exists_zeroOne_mem_span_ctComplementRows`: equivalence between
  `PaperLib.Matrix.ExistsHadamard m` (and `PaperLib.Matrix.HadamardConjecture`) and existence of a
  $\{0, 1\}$-vector of weight $m$ in $\mathrm{span}_{\mathbb{R}}(RC_m)$.
- `remarkMatrix4x5`: explicit $4 \times 5$ $4$-Hadamardesque matrix with entries outside $\{\pm 1\}$
  whose Column Representation Vector $(1, 0, 0, 1, 0, 1, 1, 0)$ has $4$ ones and lies in
  $\mathrm{span}_{\mathbb{R}}(RC_4)$.
- `isPartialHadamard_row_zero_iff`, `isPartialHadamard_row_zero_injective_cols_iff`,
  `negTruthTableThree_isPartialHadamard_and_not_isHadamardesque`,
  `doubledSylvesterFour_counterexample`, `doubledPartialSixSixteen_counterexample`: general and
  distinct-column partial Hadamard classifications together with unnormalized and repeated-column
  counterexamples.
- `rowPairwiseDotProduct_eq_iff_sub_mem_span_ctComplementRows`: two $m$-Hadamardesque matrices
  share the same pairwise row dot products if and only if the difference of their Column
  Representation Vectors lies in $\mathrm{span}_{\mathbb{R}}(RC_m)$.

## Source correspondence

- `main.tex` (Theorem 2.18, L524–L533):
  `pairwise_orthogonal_rows_iff_mem_span_ctComplementRows`.
- `main.tex` (Abstract L84, Section 1 L187–L190, Theorem 2.19,
  L537–L554): `isHadamard_row_zero_tfae`,
  `isHadamard_iff_exists_colSigns_hasZeroOneCount_mem_span`,
  `existsHadamard_iff_exists_zeroOne_mem_span_ctComplementRows`,
  `hadamardConjecture_iff_forall_exists_zeroOne_mem_span_ctComplementRows`.
- `main.tex` (Remark 2.20, L555–L567):
  `remarkMatrix4x5` and its structural properties.
- `main.tex` (Corollary 2.21, L572–L575):
  `isPartialHadamard_row_zero_iff`, `isPartialHadamard_row_zero_injective_cols_iff`.
- `main.tex` (Corollary 2.22, L577–L581):
  `rowPairwiseDotProduct_eq_iff_sub_mem_span_ctComplementRows`.

## Formalization Notes

1. **First-row sign normalization in Theorem 2.19 (`L537–L554`) and Corollary 2.21 (`L572–L575`)**:
   by Definition 2.14, every column of an $m$-Hadamardesque matrix is a *strictly
   positive* scalar multiple of a column of $T_m$, so any $m$-Hadamardesque matrix with $\{\pm 1\}$
   entries necessarily has initial row equal to $(1, \ldots, 1)$ (compare Remark 2.3, L239–L242).
   Without normalizing the initial row to $+1$, $-H_2 = -\mathrm{sylvesterMatrix}\,1$ is a $2 \times
   2$ Hadamard matrix that is not $2$-Hadamardesque
   (`negSylvesterTwo_isHadamard_and_not_isHadamardesque`,
   `not_isHadamard_iff_isHadamardesque_unnormalized`), and $-T_3$ is a $3 \times 4$ distinct-column
   partial Hadamard matrix that is not $3$-Hadamardesque
   (`negTruthTableThree_isPartialHadamard_and_not_isHadamardesque`). Including first-row
   normalization yields the exact matrix-level equivalences, while column sign normalization yields
   `isHadamard_iff_exists_colSigns_hasZeroOneCount_mem_span` and the unconditional existence
   equivalences `existsHadamard_iff_exists_zeroOne_mem_span_ctComplementRows` and
   `hadamardConjecture_iff_forall_exists_zeroOne_mem_span_ctComplementRows`.
2. **Matrix dimensions and repeated-column multiplicities in Corollary 2.21 (`L572–L575`)**:
   L572 writes "$m \times m$" while L573–L574 refers to "$n$ ones and $2^{m-1} - n$ zeros" for a
   partial Hadamard matrix (an $m \times n$ matrix). Moreover, for non-square $m \times n$ partial
   Hadamard matrices with $\{\pm 1\}$ entries and top row all $1$'s, repeated columns produce
   coordinates $\ge 2$ in `colRepVec M` even when $n \le 2^{m-1}$ (`doubledSylvesterFour`, $4 \times
   8$, $8 \le 2^3$) or $n < 2^{m-1}$ (`doubledPartialSixSixteen`, $6 \times 16$, $16 < 2^5$). Both
   sharp characterizations are established: `isPartialHadamard_row_zero_iff` (for arbitrary column
   multiplicities) and `isPartialHadamard_row_zero_injective_cols_iff` (for distinct columns).
-/

public section

namespace Papers.arxiv_2303_12713

open scoped Matrix

/-! ### 1. Row Orthogonality via the Span of $RC_m$ -/

/-- An $m$-Hadamardesque matrix has pairwise orthogonal rows if and only if its Column
Representation Vector belongs to $\mathrm{span}_{\mathbb{R}}(RC_m)$. -/
theorem pairwise_orthogonal_rows_iff_mem_span_ctComplementRows {m n : ℕ}
    {M : Matrix (Fin m) (Fin n) ℝ} (hM : IsHadamardesque M) :
    (Pairwise fun i₁ i₂ : Fin m ↦ dotProduct (M i₁) (M i₂) = 0) ↔
      colRepVec M ∈ Submodule.span ℝ (ctComplementRows m) := by
  rw [mem_span_ctComplementRows_iff]
  constructor
  · intro hortho q
    obtain ⟨⟨⟨i, j⟩, hij⟩, rfl⟩ := (upperTriangularEquiv m).surjective q
    change i < j at hij
    rw [upperTriangularEquiv_apply,
      ← dotProduct_row_eq_dotProduct_colRepVec (Nat.zero_lt_of_lt i.isLt) hM hij]
    exact hortho (ne_of_lt hij)
  · intro hspan i₁ i₂ hne
    have hm : 0 < m := Nat.zero_lt_of_lt i₁.isLt
    rcases lt_or_gt_of_ne hne with hij | hji
    · rw [dotProduct_row_eq_dotProduct_colRepVec hm hM hij]
      exact hspan (pairIdx i₁ i₂ hij)
    · rw [dotProduct_comm, dotProduct_row_eq_dotProduct_colRepVec hm hM hji]
      exact hspan (pairIdx i₂ i₁ hji)

/-! ### 2. Classification of Hadamard Matrices and Reformulation of the Hadamard Conjecture -/

/-- First-row-normalized $m \times m$ Hadamard matrices ($m \ge 1$) coincide with square
$m$-Hadamardesque $\{\pm 1\}$-matrices whose Column Representation Vector lies in
$\mathrm{span}_{\mathbb{R}}(RC_m)$. -/
theorem isHadamard_row_zero_iff_pm_one_mem_span {m : ℕ} (hm : 0 < m)
    {M : Matrix (Fin m) (Fin m) ℝ} :
    (M.IsHadamard ∧ ∀ j : Fin m, M ⟨0, hm⟩ j = 1) ↔
      (IsHadamardesque M ∧ (∀ i j : Fin m, M i j = 1 ∨ M i j = -1) ∧
        colRepVec M ∈ Submodule.span ℝ (ctComplementRows m)) := by
  constructor
  · rintro ⟨hH, hrow0⟩
    rw [isHadamard_iff_entries_and_pairwise_row_ortho] at hH
    rcases hH with ⟨hpm, hortho⟩
    have hM : IsHadamardesque M := (isHadamardesque_of_pm_one_iff hm hpm).mpr hrow0
    exact ⟨hM, hpm, (pairwise_orthogonal_rows_iff_mem_span_ctComplementRows hM).mp hortho⟩
  · rintro ⟨hM, hpm, hspan⟩
    refine ⟨isHadamard_iff_entries_and_pairwise_row_ortho.mpr
      ⟨hpm, (pairwise_orthogonal_rows_iff_mem_span_ctComplementRows hM).mpr hspan⟩,
      (isHadamardesque_of_pm_one_iff hm hpm).mp hM⟩

/-- For a square $m \times m$ matrix, being $m$-Hadamardesque with $\{\pm 1\}$ entries and Column
Representation Vector in $\mathrm{span}_{\mathbb{R}}(RC_m)$ is equivalent to being
$m$-Hadamardesque with `HasZeroOneCount m (colRepVec M)` and Column Representation Vector in
$\mathrm{span}_{\mathbb{R}}(RC_m)$. -/
theorem isHadamardesque_pm_one_mem_span_iff_hasZeroOneCount {m : ℕ}
    {M : Matrix (Fin m) (Fin m) ℝ} :
    (IsHadamardesque M ∧ (∀ i j : Fin m, M i j = 1 ∨ M i j = -1) ∧
        colRepVec M ∈ Submodule.span ℝ (ctComplementRows m)) ↔
      (IsHadamardesque M ∧ HasZeroOneCount m (colRepVec M) ∧
        colRepVec M ∈ Submodule.span ℝ (ctComplementRows m)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · constructor
    · rintro ⟨hM, -, hspan⟩
      have hzero : colRepVec M = 0 := by
        ext x
        simp [colRepVec_def]
      refine ⟨hM, ?_, hspan⟩
      rw [hzero]
      exact hasZeroOneCount_of_ncard_one (fun _ ↦ Or.inr rfl) (by simp)
    · rintro ⟨hM, -, hspan⟩
      exact ⟨hM, fun i ↦ Fin.elim0 i, hspan⟩
  · constructor
    · rintro ⟨hM, hpm, hspan⟩
      have hH : M.IsHadamard :=
        isHadamard_iff_entries_and_pairwise_row_ortho.mpr
          ⟨hpm, (pairwise_orthogonal_rows_iff_mem_span_ctComplementRows hM).mpr hspan⟩
      have hinj : Function.Injective fun j : Fin m ↦ fun i : Fin m ↦ M i j := by
        intro j₁ j₂ heq
        dsimp only at heq
        by_contra hne
        have h0 := congrFun (congrFun hH.conjTranspose_mul j₁) j₂
        have h1 := congrFun (congrFun hH.conjTranspose_mul j₁) j₁
        have heq_sum : (Mᴴ * M) j₁ j₂ = (Mᴴ * M) j₁ j₁ := by
          simp only [Matrix.mul_apply]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [← congrFun heq i]
        rw [heq_sum, h1] at h0
        simp [hne, Nat.ne_of_gt hm] at h0
      exact ⟨hM, (hasZeroOneCount_colRepVec_iff_injective_cols hm hM hpm).mpr hinj, hspan⟩
    · rintro ⟨hM, hv, hspan⟩
      exact ⟨hM, entries_pm_one_of_square_hasZeroOneCount hm hM hv, hspan⟩

/-- First-row-normalized $m \times m$ Hadamard matrices ($m \ge 1$) coincide with square
$m$-Hadamardesque matrices whose Column Representation Vector satisfies `HasZeroOneCount m` and
belongs to $\mathrm{span}_{\mathbb{R}}(RC_m)$. -/
theorem isHadamard_row_zero_iff_hasZeroOneCount_mem_span {m : ℕ} (hm : 0 < m)
    {M : Matrix (Fin m) (Fin m) ℝ} :
    (M.IsHadamard ∧ ∀ j : Fin m, M ⟨0, hm⟩ j = 1) ↔
      (IsHadamardesque M ∧ HasZeroOneCount m (colRepVec M) ∧
        colRepVec M ∈ Submodule.span ℝ (ctComplementRows m)) :=
  (isHadamard_row_zero_iff_pm_one_mem_span hm).trans
    isHadamardesque_pm_one_mem_span_iff_hasZeroOneCount

/-- Three-way `List.TFAE` equivalence classifying first-row-normalized $m \times m$ Hadamard
matrices ($m \ge 1$) via $m$-Hadamardesque structure and $\mathrm{span}_{\mathbb{R}}(RC_m)$. -/
theorem isHadamard_row_zero_tfae {m : ℕ} (hm : 0 < m) (M : Matrix (Fin m) (Fin m) ℝ) :
    [M.IsHadamard ∧ ∀ j : Fin m, M ⟨0, hm⟩ j = 1,
     IsHadamardesque M ∧ (∀ i j : Fin m, M i j = 1 ∨ M i j = -1) ∧
       colRepVec M ∈ Submodule.span ℝ (ctComplementRows m),
     IsHadamardesque M ∧ HasZeroOneCount m (colRepVec M) ∧
       colRepVec M ∈ Submodule.span ℝ (ctComplementRows m)].TFAE := by
  tfae_have 1 ↔ 2 := isHadamard_row_zero_iff_pm_one_mem_span hm
  tfae_have 2 ↔ 3 := isHadamardesque_pm_one_mem_span_iff_hasZeroOneCount
  tfae_finish

/-- Specialization of `isHadamard_row_zero_tfae` to orders $m \ge 2$. -/
theorem isHadamard_row_zero_tfae_of_two_le {m : ℕ} (hm : 2 ≤ m) (M : Matrix (Fin m) (Fin m) ℝ) :
    [M.IsHadamard ∧ ∀ j : Fin m, M ⟨0, Nat.zero_lt_of_lt hm⟩ j = 1,
     IsHadamardesque M ∧ (∀ i j : Fin m, M i j = 1 ∨ M i j = -1) ∧
       colRepVec M ∈ Submodule.span ℝ (ctComplementRows m),
     IsHadamardesque M ∧ HasZeroOneCount m (colRepVec M) ∧
       colRepVec M ∈ Submodule.span ℝ (ctComplementRows m)].TFAE :=
  isHadamard_row_zero_tfae (Nat.zero_lt_of_lt hm) M

/-- The negated $2 \times 2$ Sylvester matrix $-H_2$ is Hadamard, yet is not $2$-Hadamardesque
because its top-row entries equal $-1 < 0$. -/
theorem negSylvesterTwo_isHadamard_and_not_isHadamardesque :
    (-Matrix.sylvesterMatrix 1).IsHadamard ∧
      ¬ IsHadamardesque (-Matrix.sylvesterMatrix 1) := by
  refine ⟨?_, ?_⟩
  · have heq : -Matrix.sylvesterMatrix 1 =
        Matrix.of fun i j ↦ (-1 : ℝ) * Matrix.sylvesterMatrix 1 i j := by
      ext i j
      simp
    rw [heq]
    exact isHadamard_mul_row_signs (Matrix.isHadamard_sylvesterMatrix 1) fun _ ↦ Or.inr rfl
  · intro hM
    have hpos : 0 < (-Matrix.sylvesterMatrix 1) 0 0 :=
      isHadamardesque_top_pos (by decide : 0 < 2) hM 0
    have hval : (-Matrix.sylvesterMatrix 1) 0 0 = -1 := by
      simp [sylvesterMatrix_zero_row_apply]
    linarith

/-- Literal unnormalized `(1) ↔ (2)` and `(1) ↔ (3)` fail already at order $m = 2$, witnessed by
$-H_2$. -/
theorem not_isHadamard_iff_isHadamardesque_unnormalized :
    (¬ ∀ M : Matrix (Fin 2) (Fin 2) ℝ,
      M.IsHadamard ↔
        (IsHadamardesque M ∧ (∀ i j : Fin 2, M i j = 1 ∨ M i j = -1) ∧
          colRepVec M ∈ Submodule.span ℝ (ctComplementRows 2))) ∧
    (¬ ∀ M : Matrix (Fin 2) (Fin 2) ℝ,
      M.IsHadamard ↔
        (IsHadamardesque M ∧ HasZeroOneCount 2 (colRepVec M) ∧
          colRepVec M ∈ Submodule.span ℝ (ctComplementRows 2))) := by
  obtain ⟨hH, hnot⟩ := negSylvesterTwo_isHadamard_and_not_isHadamardesque
  exact ⟨fun h ↦ hnot ((h _).mp hH).1, fun h ↦ hnot ((h _).mp hH).1⟩

/-- Every Hadamard matrix of positive order $m$ can be column-sign-normalized to a Hadamard matrix
of order $m$ whose initial row consists entirely of $1$'s. -/
theorem exists_isHadamard_row_zero_eq_one_of_isHadamard {m : ℕ} (hm : 0 < m)
    {H : Matrix (Fin m) (Fin m) ℝ} (hH : H.IsHadamard) :
    ∃ H' : Matrix (Fin m) (Fin m) ℝ, H'.IsHadamard ∧ ∀ j : Fin m, H' ⟨0, hm⟩ j = 1 := by
  have hent := (isHadamard_iff_entries_and_pairwise_row_ortho.mp hH).1
  refine ⟨Matrix.of fun i j ↦ H ⟨0, hm⟩ j * H i j,
    isHadamard_mul_col_signs hH (fun j ↦ hent ⟨0, hm⟩ j), fun j ↦ ?_⟩
  rcases hent ⟨0, hm⟩ j with hj | hj <;> simp [Matrix.of_apply, hj]

/-- Column-sign characterization of general $m \times m$ Hadamard matrices ($m \ge 1$) without
assuming first-row normalization on $M$: $M$ is Hadamard if and only if multiplying each column
$j$ by some sign $s_j \in \{1, -1\}$ produces an $m$-Hadamardesque matrix whose Column
Representation Vector satisfies `HasZeroOneCount m` and lies in $\mathrm{span}_{\mathbb{R}}(RC_m)$.
-/
theorem isHadamard_iff_exists_colSigns_hasZeroOneCount_mem_span {m : ℕ} (hm : 0 < m)
    {M : Matrix (Fin m) (Fin m) ℝ} :
    M.IsHadamard ↔
      ∃ s : Fin m → ℝ, (∀ j, s j = 1 ∨ s j = -1) ∧
        let M' : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦ s j * M i j
        IsHadamardesque M' ∧ HasZeroOneCount m (colRepVec M') ∧
          colRepVec M' ∈ Submodule.span ℝ (ctComplementRows m) := by
  constructor
  · intro hH
    have hent := (isHadamard_iff_entries_and_pairwise_row_ortho.mp hH).1
    refine ⟨fun j ↦ M ⟨0, hm⟩ j, fun j ↦ hent ⟨0, hm⟩ j, ?_⟩
    have hH' : (Matrix.of fun i j ↦ M ⟨0, hm⟩ j * M i j).IsHadamard :=
      isHadamard_mul_col_signs hH (fun j ↦ hent ⟨0, hm⟩ j)
    have hrow0 : ∀ j : Fin m, (Matrix.of fun i j ↦ M ⟨0, hm⟩ j * M i j) ⟨0, hm⟩ j = 1 := fun j ↦ by
      rcases hent ⟨0, hm⟩ j with hj | hj <;> simp [Matrix.of_apply, hj]
    exact (isHadamard_row_zero_iff_hasZeroOneCount_mem_span hm).mp ⟨hH', hrow0⟩
  · rintro ⟨s, hs, hM', hv, hspan⟩
    have hH' : (Matrix.of fun i j ↦ s j * M i j).IsHadamard :=
      ((isHadamard_row_zero_iff_hasZeroOneCount_mem_span hm).mpr ⟨hM', hv, hspan⟩).1
    have hmul := isHadamard_mul_col_signs hH' hs
    have heq : (Matrix.of fun i j ↦ s j * (Matrix.of fun i j ↦ s j * M i j) i j) = M := by
      ext i j
      rcases hs j with hj | hj <;> simp [hj]
    rwa [heq] at hmul

/-- For $m \ge 1$, a Hadamard matrix of order $m$ exists if and only if $\mathrm{span}_{\mathbb{R}}
(RC_m)$ contains a $\{0, 1\}$-vector with $m$ ones and $2^{m-1} - m$ zeros. -/
theorem existsHadamard_iff_exists_zeroOne_mem_span_ctComplementRows {m : ℕ} (hm : 0 < m) :
    PaperLib.Matrix.ExistsHadamard m ↔
      ∃ v : Fin (2 ^ (m - 1)) → ℝ,
        HasZeroOneCount m v ∧ v ∈ Submodule.span ℝ (ctComplementRows m) := by
  rw [PaperLib.Matrix.existsHadamard_iff]
  constructor
  · rintro ⟨H, hH⟩
    obtain ⟨H', hH', hrow0⟩ := exists_isHadamard_row_zero_eq_one_of_isHadamard hm hH
    obtain ⟨-, hv, hspan⟩ :=
      (isHadamard_row_zero_iff_hasZeroOneCount_mem_span hm).mp ⟨hH', hrow0⟩
    exact ⟨colRepVec H', hv, hspan⟩
  · rintro ⟨v, hv, hspan⟩
    obtain ⟨M, hM, hpm, rfl⟩ := exists_zeroOne_isHadamardesque hm hv
    exact ⟨M, ((isHadamard_row_zero_iff_pm_one_mem_span hm).mpr ⟨hM, hpm, hspan⟩).1⟩

/-- Specialization of `existsHadamard_iff_exists_zeroOne_mem_span_ctComplementRows` to $m \ge 2$. -/
theorem existsHadamard_iff_exists_zeroOne_mem_span_ctComplementRows_of_two_le {m : ℕ}
    (hm : 2 ≤ m) :
    PaperLib.Matrix.ExistsHadamard m ↔
      ∃ v : Fin (2 ^ (m - 1)) → ℝ,
        HasZeroOneCount m v ∧ v ∈ Submodule.span ℝ (ctComplementRows m) :=
  existsHadamard_iff_exists_zeroOne_mem_span_ctComplementRows (Nat.zero_lt_of_lt hm)

/-- Combinatorial lattice-point reformulation of `PaperLib.Matrix.HadamardConjecture`: the Hadamard
Conjecture holds if and only if for every $n \ge 1$, $\mathrm{span}_{\mathbb{R}}(RC_{4n})$ contains
a $\{0, 1\}$-vector in $\mathbb{R}^{2^{4n - 1}}$ with $4n$ ones and $2^{4n - 1} - 4n$ zeros. -/
theorem hadamardConjecture_iff_forall_exists_zeroOne_mem_span_ctComplementRows :
    PaperLib.Matrix.HadamardConjecture ↔
      ∀ n : ℕ, 0 < n →
        ∃ v : Fin (2 ^ (4 * n - 1)) → ℝ,
          HasZeroOneCount (4 * n) v ∧ v ∈ Submodule.span ℝ (ctComplementRows (4 * n)) := by
  rw [PaperLib.Matrix.hadamardConjecture_iff]
  refine forall_congr' fun n ↦ imp_congr_right fun hn ↦ ?_
  exact existsHadamard_iff_exists_zeroOne_mem_span_ctComplementRows (by omega)

/-! ### 3. Explicit Non-Square $4 \times 5$ Matrix with `{0, 1}` Representation in $RC_4$ -/

/-- The explicit $4 \times 5$ $4$-Hadamardesque matrix whose first two columns scale column $0$ of
$T_4$ by $1 / \sqrt{2}$ and whose remaining three columns are columns $5, 6, 3$ of $T_4$. -/
noncomputable def remarkMatrix4x5 : Matrix (Fin 4) (Fin 5) ℝ :=
  !![1 / Real.sqrt 2, 1 / Real.sqrt 2, 1, 1, 1;
     1 / Real.sqrt 2, 1 / Real.sqrt 2, -1, 1, -1;
     1 / Real.sqrt 2, 1 / Real.sqrt 2, 1, -1, -1;
     1 / Real.sqrt 2, 1 / Real.sqrt 2, -1, -1, 1]

lemma remarkMatrix4x5_def :
    remarkMatrix4x5 =
      !![1 / Real.sqrt 2, 1 / Real.sqrt 2, 1, 1, 1;
         1 / Real.sqrt 2, 1 / Real.sqrt 2, -1, 1, -1;
         1 / Real.sqrt 2, 1 / Real.sqrt 2, 1, -1, -1;
         1 / Real.sqrt 2, 1 / Real.sqrt 2, -1, -1, 1] := by
  rfl

private def remarkColIdx : Fin 5 → Fin (2 ^ (4 - 1)) :=
  ![0, 0, 5, 6, 3]

private noncomputable def remarkColScale : Fin 5 → ℝ :=
  ![1 / Real.sqrt 2, 1 / Real.sqrt 2, 1, 1, 1]

private lemma remarkColScale_pos (j : Fin 5) : 0 < remarkColScale j := by
  fin_cases j <;> simp [remarkColScale]

private lemma remarkMatrix4x5_eq_scale_mul_truthTable (i : Fin 4) (j : Fin 5) :
    remarkMatrix4x5 i j = remarkColScale j * truthTable 4 i (remarkColIdx j) := by
  fin_cases i <;> fin_cases j <;>
    simp [remarkMatrix4x5, remarkColScale, remarkColIdx, truthTable_apply, Nat.testBit_succ]

/-- The $4 \times 5$ matrix `remarkMatrix4x5` is $4$-Hadamardesque. -/
theorem isHadamardesque_remarkMatrix4x5 : IsHadamardesque remarkMatrix4x5 := by
  rw [isHadamardesque_iff]
  intro j
  refine ⟨remarkColIdx j, remarkColScale j, remarkColScale_pos j, ?_⟩
  ext i
  exact remarkMatrix4x5_eq_scale_mul_truthTable i j

/-- The Column Representation Vector of `remarkMatrix4x5` is `(1, 0, 0, 1, 0, 1, 1, 0)`. -/
theorem colRepVec_remarkMatrix4x5 :
    colRepVec remarkMatrix4x5 = ![1, 0, 0, 1, 0, 1, 1, 0] := by
  have hsq : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]
  ext x
  rw [colRepVec_eq_sum_filter_sq (by decide : 0 < 4) remarkColScale_pos
    remarkMatrix4x5_eq_scale_mul_truthTable x, Finset.sum_filter]
  simp_rw [Fin.ext_iff]
  fin_cases x <;> norm_num [Fin.sum_univ_five, remarkColIdx, remarkColScale, hsq]

/-- The Column Representation Vector of `remarkMatrix4x5` has $4$ ones and $4$ zeros. -/
theorem hasZeroOneCount_colRepVec_remarkMatrix4x5 :
    HasZeroOneCount 4 (colRepVec remarkMatrix4x5) := by
  rw [colRepVec_remarkMatrix4x5]
  refine hasZeroOneCount_of_ncard_one (fun x ↦ by fin_cases x <;> simp) ?_
  rw [Set.ncard_eq_toFinset_card']
  have hfin :
      ({ x : Fin (2 ^ (4 - 1)) |
          (![1, 0, 0, 1, 0, 1, 1, 0] : Fin (2 ^ (4 - 1)) → ℝ) x = 1 }).toFinset =
        ({0, 3, 5, 6} : Finset (Fin 8)) := by
    ext x
    fin_cases x <;> simp
  rw [hfin]
  decide

/-- The Column Representation Vector of `remarkMatrix4x5` belongs to $\mathrm{span}_{\mathbb{R}}
(RC_4)$. -/
theorem colRepVec_remarkMatrix4x5_mem_span_ctComplementRows :
    colRepVec remarkMatrix4x5 ∈ Submodule.span ℝ (ctComplementRows 4) := by
  rw [mem_span_ctComplementRows_iff, colRepVec_remarkMatrix4x5, colPairwiseTruthTable_four_eq]
  intro q
  fin_cases q <;> simp [dotProduct, Fin.sum_univ_eight]

/-- The rows of `remarkMatrix4x5` are pairwise orthogonal. -/
theorem pairwise_orthogonal_rows_remarkMatrix4x5 :
    Pairwise fun i₁ i₂ : Fin 4 ↦ dotProduct (remarkMatrix4x5 i₁) (remarkMatrix4x5 i₂) = 0 :=
  (pairwise_orthogonal_rows_iff_mem_span_ctComplementRows isHadamardesque_remarkMatrix4x5).mpr
    colRepVec_remarkMatrix4x5_mem_span_ctComplementRows

/-- Not all entries of `remarkMatrix4x5` belong to $\{1, -1\}$. -/
theorem not_entries_pm_one_remarkMatrix4x5 :
    ¬ ∀ i j, remarkMatrix4x5 i j = 1 ∨ remarkMatrix4x5 i j = -1 := by
  intro hpm
  have hsq : (remarkMatrix4x5 0 0) ^ 2 = (1 / 2 : ℝ) := by
    change (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ)
    rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]
  rcases hpm 0 0 with h1 | hneg1
  · rw [h1] at hsq; norm_num at hsq
  · rw [hneg1] at hsq; norm_num at hsq

/-! ### 4. Partial Hadamard Characterizations and Repeated-Column Counterexamples -/

/-- General partial Hadamard characterization ($m \ge 1$): an $m \times n$ matrix $M$ with entries
in $\{1, -1\}$ is partial Hadamard with initial row all $1$'s if and only if $M$ is
$m$-Hadamardesque and `colRepVec M` belongs to $\mathrm{span}_{\mathbb{R}}(RC_m)$. -/
theorem isPartialHadamard_row_zero_iff {m n : ℕ} (hm : 0 < m)
    {M : Matrix (Fin m) (Fin n) ℝ} (hpm : ∀ i j, M i j = 1 ∨ M i j = -1) :
    (IsPartialHadamard M ∧ ∀ j : Fin n, M ⟨0, hm⟩ j = 1) ↔
      (IsHadamardesque M ∧ colRepVec M ∈ Submodule.span ℝ (ctComplementRows m)) := by
  constructor
  · rintro ⟨hpart, hrow0⟩
    have hM : IsHadamardesque M := (isHadamardesque_of_pm_one_iff hm hpm).mpr hrow0
    exact ⟨hM,
      (pairwise_orthogonal_rows_iff_mem_span_ctComplementRows hM).mp
        (isPartialHadamard_iff.mp hpart).2⟩
  · rintro ⟨hM, hspan⟩
    exact ⟨isPartialHadamard_iff.mpr
      ⟨hpm, (pairwise_orthogonal_rows_iff_mem_span_ctComplementRows hM).mpr hspan⟩,
      (isHadamardesque_of_pm_one_iff hm hpm).mp hM⟩

/-- Specialization of `isPartialHadamard_row_zero_iff` to $m \ge 2$. -/
theorem isPartialHadamard_row_zero_iff_of_two_le {m n : ℕ} (hm : 2 ≤ m)
    {M : Matrix (Fin m) (Fin n) ℝ} (hpm : ∀ i j, M i j = 1 ∨ M i j = -1) :
    (IsPartialHadamard M ∧ ∀ j : Fin n, M ⟨0, Nat.zero_lt_of_lt hm⟩ j = 1) ↔
      (IsHadamardesque M ∧ colRepVec M ∈ Submodule.span ℝ (ctComplementRows m)) :=
  isPartialHadamard_row_zero_iff (Nat.zero_lt_of_lt hm) hpm

/-- Distinct-column partial Hadamard characterization ($m \ge 1$): an $m \times n$ matrix $M$ with
entries in $\{1, -1\}$ is partial Hadamard with initial row all $1$'s and pairwise distinct columns
if and only if $M$ is $m$-Hadamardesque, `HasZeroOneCount n (colRepVec M)` holds, and `colRepVec M`
belongs to $\mathrm{span}_{\mathbb{R}}(RC_m)$. -/
theorem isPartialHadamard_row_zero_injective_cols_iff {m n : ℕ} (hm : 0 < m)
    {M : Matrix (Fin m) (Fin n) ℝ} (hpm : ∀ i j, M i j = 1 ∨ M i j = -1) :
    (IsPartialHadamard M ∧ (∀ j : Fin n, M ⟨0, hm⟩ j = 1) ∧
        Function.Injective (fun j i ↦ M i j)) ↔
      (IsHadamardesque M ∧ HasZeroOneCount n (colRepVec M) ∧
        colRepVec M ∈ Submodule.span ℝ (ctComplementRows m)) := by
  constructor
  · rintro ⟨hpart, hrow0, hinj⟩
    obtain ⟨hM, hspan⟩ := (isPartialHadamard_row_zero_iff hm hpm).mp ⟨hpart, hrow0⟩
    exact ⟨hM, (hasZeroOneCount_colRepVec_iff_injective_cols hm hM hpm).mpr hinj, hspan⟩
  · rintro ⟨hM, hv, hspan⟩
    obtain ⟨hpart, hrow0⟩ := (isPartialHadamard_row_zero_iff hm hpm).mpr ⟨hM, hspan⟩
    exact ⟨hpart, hrow0, (hasZeroOneCount_colRepVec_iff_injective_cols hm hM hpm).mp hv⟩

/-- Specialization of `isPartialHadamard_row_zero_injective_cols_iff` to $m \ge 2$. -/
theorem isPartialHadamard_row_zero_injective_cols_iff_of_two_le {m n : ℕ} (hm : 2 ≤ m)
    {M : Matrix (Fin m) (Fin n) ℝ} (hpm : ∀ i j, M i j = 1 ∨ M i j = -1) :
    (IsPartialHadamard M ∧ (∀ j : Fin n, M ⟨0, Nat.zero_lt_of_lt hm⟩ j = 1) ∧
        Function.Injective (fun j i ↦ M i j)) ↔
      (IsHadamardesque M ∧ HasZeroOneCount n (colRepVec M) ∧
        colRepVec M ∈ Submodule.span ℝ (ctComplementRows m)) :=
  isPartialHadamard_row_zero_injective_cols_iff (Nat.zero_lt_of_lt hm) hpm

/-- Rectangular ($3 \times 4$, distinct-column) counterexample for omitted first-row $+1$
normalization in Corollary 2.21: `-truthTable 3` has $\{\pm 1\}$ entries, pairwise distinct
columns, and is partial Hadamard, yet is not $3$-Hadamardesque because its top-row entries equal
$-1$. -/
theorem negTruthTableThree_isPartialHadamard_and_not_isHadamardesque :
    (∀ i j, (-truthTable 3) i j = 1 ∨ (-truthTable 3) i j = -1) ∧
      IsPartialHadamard (-truthTable 3) ∧
      Function.Injective (fun j : Fin 4 ↦ fun i : Fin 3 ↦ (-truthTable 3) i j) ∧
      ¬ IsHadamardesque (-truthTable 3) := by
  have hpm : ∀ i j, (-truthTable 3) i j = 1 ∨ (-truthTable 3) i j = -1 := by
    intro i j
    rcases truthTable_entry_eq_one_or_neg_one 3 i j with h | h <;> simp [h]
  have hortho : Pairwise fun i₁ i₂ : Fin 3 ↦
      dotProduct ((-truthTable 3) i₁) ((-truthTable 3) i₂) = 0 := by
    intro i₁ i₂ hne
    have hdot := pairwise_orthogonal_rows_truthTable 3 hne
    simpa [dotProduct] using hdot
  have hinj : Function.Injective (fun j : Fin 4 ↦ fun i : Fin 3 ↦ (-truthTable 3) i j) := by
    intro j₁ j₂ heq
    apply truthTable_col_injective 3
    ext i
    have hi := congrFun heq i
    simpa using neg_inj.mp hi
  refine ⟨hpm, isPartialHadamard_iff.mpr ⟨hpm, hortho⟩, hinj, fun hM ↦ ?_⟩
  have hpos : 0 < (-truthTable 3) 0 0 :=
    isHadamardesque_top_pos (by decide : 0 < 3) hM 0
  have hval : (-truthTable 3) 0 0 = -1 := by
    rw [Matrix.neg_apply, truthTable_row_zero rfl 0]
  linarith

private def doubledSylvesterPrefix (k m : ℕ) (hm_le : m ≤ 2 ^ k) :
    Matrix (Fin m) (Fin (2 * 2 ^ k)) ℝ :=
  Matrix.of fun i j ↦
    Matrix.sylvesterMatrix k ⟨i.val, lt_of_lt_of_le i.isLt hm_le⟩
      ⟨j.val % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩

private lemma doubledSylvesterPrefix_entries_pm_one {k m : ℕ} (hm_le : m ≤ 2 ^ k)
    (i : Fin m) (j : Fin (2 * 2 ^ k)) :
    doubledSylvesterPrefix k m hm_le i j = 1 ∨ doubledSylvesterPrefix k m hm_le i j = -1 :=
  Matrix.sylvesterMatrix_entry_eq_one_or_neg_one k _ _

private lemma doubledSylvesterPrefix_row_zero {k m : ℕ} (hm_pos : 0 < m) (hm_le : m ≤ 2 ^ k)
    (j : Fin (2 * 2 ^ k)) :
    doubledSylvesterPrefix k m hm_le ⟨0, hm_pos⟩ j = 1 :=
  sylvesterMatrix_zero_row_apply k _

private lemma doubledSylvesterPrefix_pairwise_ortho {k m : ℕ} (hm_le : m ≤ 2 ^ k) :
    Pairwise fun i₁ i₂ : Fin m ↦
      dotProduct (doubledSylvesterPrefix k m hm_le i₁)
        (doubledSylvesterPrefix k m hm_le i₂) = 0 := by
  intro i₁ i₂ hne
  let r₁ : Fin (2 ^ k) := ⟨i₁.val, lt_of_lt_of_le i₁.isLt hm_le⟩
  let r₂ : Fin (2 ^ k) := ⟨i₂.val, lt_of_lt_of_le i₂.isLt hm_le⟩
  have hrne : r₁ ≠ r₂ := fun h ↦ hne (Fin.ext (by simpa [r₁, r₂] using congrArg Fin.val h))
  change (∑ j : Fin (2 * 2 ^ k),
    Matrix.sylvesterMatrix k r₁ ⟨j.val % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩ *
      Matrix.sylvesterMatrix k r₂ ⟨j.val % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩) = 0
  rw [← Equiv.sum_comp (finProdFinEquiv : Fin 2 × Fin (2 ^ k) ≃ Fin (2 * 2 ^ k)),
    Fintype.sum_prod_type]
  have hmod : ∀ (b : Fin 2) (c : Fin (2 ^ k)),
      (⟨(finProdFinEquiv (b, c)).val % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩ :
        Fin (2 ^ k)) = c := by
    intro b c
    ext
    dsimp [finProdFinEquiv]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt c.isLt]
  simp_rw [hmod]
  have hrow :
      (∑ c : Fin (2 ^ k), Matrix.sylvesterMatrix k r₁ c * Matrix.sylvesterMatrix k r₂ c) = 0 := by
    simpa [dotProduct, hrne] using dotProduct_sylvesterMatrix_row k r₁ r₂
  simp [hrow]

private lemma doubledSylvesterPrefix_colRepVec_zero {k m : ℕ}
    (hm_gt : 2 ^ (k - 1) < m) (hm_le : m ≤ 2 ^ k) :
    colRepVec (doubledSylvesterPrefix k m hm_le) ⟨0, Nat.two_pow_pos (m - 1)⟩ = 2 := by
  classical
  have hm_pos : 0 < m := lt_trans (Nat.two_pow_pos _) hm_gt
  let M : Matrix (Fin m) (Fin (2 * 2 ^ k)) ℝ := doubledSylvesterPrefix k m hm_le
  have hpm : ∀ i j, M i j = 1 ∨ M i j = -1 := doubledSylvesterPrefix_entries_pm_one hm_le
  have hrow0 : ∀ j, M ⟨0, hm_pos⟩ j = 1 := doubledSylvesterPrefix_row_zero hm_pos hm_le
  have hM : IsHadamardesque M := (isHadamardesque_of_pm_one_iff hm_pos hpm).mpr hrow0
  let z0 : Fin (2 ^ (m - 1)) := ⟨0, Nat.two_pow_pos (m - 1)⟩
  rw [colRepVec_apply_of_isHadamardesque_pm_one hm_pos hM hpm z0]
  let j₀ : Fin (2 * 2 ^ k) := ⟨0, by positivity⟩
  let j₁ : Fin (2 * 2 ^ k) := ⟨2 ^ k, by linarith [Nat.two_pow_pos k]⟩
  have hfilter :
      Finset.univ.filter (fun j : Fin (2 * 2 ^ k) ↦ hadamardesqueColIdx hm_pos hM j = z0) =
        {j₀, j₁} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hidx
      by_contra hnot
      push Not at hnot
      have hj_lt : j.val < 2 * 2 ^ k := j.isLt
      have hc_ne : j.val % 2 ^ k ≠ 0 := fun hmod0 ↦ by
        have hdiv := Nat.div_add_mod j.val (2 ^ k)
        have hq_lt : j.val / 2 ^ k < 2 := Nat.div_lt_of_lt_mul (by linarith)
        match hq : j.val / 2 ^ k with
        | 0 => exact hnot.1 (Fin.ext (by simpa [j₀, hq, hmod0] using hdiv.symm))
        | 1 => exact hnot.2 (Fin.ext (by simpa [j₁, hq, hmod0] using hdiv.symm))
        | n + 2 => rw [hq] at hq_lt; omega
      have hc_lt : j.val % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
      have hex_bit : ∃ r < k, (j.val % 2 ^ k).testBit r = true := by
        by_contra hall
        push Not at hall
        refine hc_ne (Nat.eq_of_testBit_eq fun r ↦ ?_)
        rw [Nat.zero_testBit]
        by_cases hr : r < k
        · exact Bool.eq_false_iff.mpr (hall r hr)
        · exact Nat.testBit_lt_two_pow
            (lt_of_lt_of_le hc_lt (Nat.pow_le_pow_right (by omega) (by omega)))
      obtain ⟨r, hr_lt, hbit⟩ := hex_bit
      let ir : Fin m := ⟨2 ^ r, lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by omega)) hm_gt⟩
      have heq1 : M ir j = 1 := by
        rw [hadamardesqueColIdx_spec hm_pos hM ir j, hidx, hrow0 j, one_mul]
        simp [z0, truthTable_apply]
      have heq_neg1 : M ir j = -1 := by
        change Matrix.sylvesterMatrix k ⟨2 ^ r, lt_of_lt_of_le ir.isLt hm_le⟩
          ⟨j.val % 2 ^ k, hc_lt⟩ = -1
        have hidx_tr : truthTableRowIndex (k + 1) ⟨r + 1, by omega⟩ =
            ⟨2 ^ r, lt_of_lt_of_le ir.isLt hm_le⟩ := Fin.ext (by simp [val_truthTableRowIndex])
        have htr := congrFun (truthTable_row_eq_sylvesterMatrix_row (k + 1) ⟨r + 1, by omega⟩)
          ⟨j.val % 2 ^ k, hc_lt⟩
        rw [← hidx_tr]
        change Matrix.sylvesterMatrix (k + 1 - 1) (truthTableRowIndex (k + 1) ⟨r + 1, _⟩)
          ⟨j.val % 2 ^ k, hc_lt⟩ = -1
        rw [← htr, truthTable_apply]
        simp [hbit]
      linarith
    · rintro (rfl | rfl) <;> refine hadamardesqueColIdx_unique hm_pos hM _ (p := 1) fun i ↦ ?_
      · simp [M, doubledSylvesterPrefix, j₀, z0, truthTable_apply, sylvesterMatrix_apply_testBit]
      · have hj₁_mod : (⟨j₁.val % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩ : Fin (2 ^ k)) =
            ⟨0, Nat.two_pow_pos k⟩ := Fin.ext (Nat.mod_self (2 ^ k))
        change Matrix.sylvesterMatrix k _ ⟨j₁.val % 2 ^ k, _⟩ = 1 * truthTable m i z0
        rw [hj₁_mod]
        simp [z0, truthTable_apply, sylvesterMatrix_apply_testBit]
  have hne_j : j₀ ≠ j₁ := fun h ↦ absurd (congrArg Fin.val h) (ne_of_lt (Nat.two_pow_pos k))
  rw [hfilter, Finset.card_pair hne_j]
  norm_num

/-- Horizontal concatenation $[H_4 \mid H_4]$ of two copies of `Matrix.sylvesterMatrix 2`: a
$4 \times 8$ partial Hadamard matrix ($8 \le 2^{4 - 1}$) with repeated columns. -/
def doubledSylvesterFour : Matrix (Fin 4) (Fin 8) ℝ :=
  Matrix.of fun i j ↦ Matrix.sylvesterMatrix 2 i ⟨j.val % 4, Nat.mod_lt _ (by decide)⟩

lemma doubledSylvesterFour_def :
    doubledSylvesterFour =
      Matrix.of fun i j ↦ Matrix.sylvesterMatrix 2 i ⟨j.val % 4, Nat.mod_lt _ (by decide)⟩ := by
  rfl

/-- Entry formula for `doubledSylvesterFour`. -/
@[simp, grind =]
theorem doubledSylvesterFour_apply (i : Fin 4) (j : Fin 8) :
    doubledSylvesterFour i j =
      Matrix.sylvesterMatrix 2 i ⟨j.val % 4, Nat.mod_lt _ (by decide)⟩ := by
  rfl

/-- Left $4 \times 4$ block of `doubledSylvesterFour`. -/
theorem doubledSylvesterFour_left (i j : Fin 4) :
    doubledSylvesterFour i ⟨j.val, by omega⟩ = Matrix.sylvesterMatrix 2 i j := by
  simp [Nat.mod_eq_of_lt j.isLt]

/-- Right $4 \times 4$ block of `doubledSylvesterFour`. -/
theorem doubledSylvesterFour_right (i j : Fin 4) :
    doubledSylvesterFour i ⟨4 + j.val, by omega⟩ = Matrix.sylvesterMatrix 2 i j := by
  have hmod : (4 + j.val) % 4 = j.val := by omega
  simp [hmod]

/-- The initial coordinate of `colRepVec doubledSylvesterFour` equals $2$. -/
theorem colRepVec_doubledSylvesterFour_zero :
    colRepVec doubledSylvesterFour 0 = 2 :=
  doubledSylvesterPrefix_colRepVec_zero (k := 2) (m := 4) (by decide) (by decide)

/-- Counterexample for $m = 4, n = 8 \le 2^{4-1}$: `doubledSylvesterFour` has $\{\pm 1\}$ entries,
top row all $1$'s, is both partial Hadamard and $4$-Hadamardesque, and satisfies
`colRepVec doubledSylvesterFour ∈ Submodule.span ℝ (ctComplementRows 4)`, yet fails
`HasZeroOneCount 8 (colRepVec doubledSylvesterFour)`. -/
theorem doubledSylvesterFour_counterexample :
    8 ≤ 2 ^ (4 - 1) ∧
      (∀ i j, doubledSylvesterFour i j = 1 ∨ doubledSylvesterFour i j = -1) ∧
      (∀ j, doubledSylvesterFour 0 j = 1) ∧
      IsPartialHadamard doubledSylvesterFour ∧
      IsHadamardesque doubledSylvesterFour ∧
      colRepVec doubledSylvesterFour ∈ Submodule.span ℝ (ctComplementRows 4) ∧
      ¬ HasZeroOneCount 8 (colRepVec doubledSylvesterFour) := by
  have hpm := doubledSylvesterPrefix_entries_pm_one (k := 2) (m := 4) (by decide)
  have hrow0 := doubledSylvesterPrefix_row_zero (k := 2) (m := 4) (by decide) (by decide)
  have hortho := doubledSylvesterPrefix_pairwise_ortho (k := 2) (m := 4) (by decide)
  have hpart : IsPartialHadamard doubledSylvesterFour := isPartialHadamard_iff.mpr ⟨hpm, hortho⟩
  have hM : IsHadamardesque doubledSylvesterFour :=
    (isHadamardesque_of_pm_one_iff (by decide : 0 < 4) hpm).mpr hrow0
  refine ⟨by decide, hpm, hrow0, hpart, hM,
    (pairwise_orthogonal_rows_iff_mem_span_ctComplementRows hM).mp hortho, fun hv ↦ ?_⟩
  have h2 := colRepVec_doubledSylvesterFour_zero
  rcases (hasZeroOneCount_iff.mp hv).1 0 with h1 | h0 <;> linarith

/-- First $6$ rows of the horizontal concatenation $[H_8 \mid H_8]$ of two copies of
`Matrix.sylvesterMatrix 3`: a $6 \times 16$ partial Hadamard matrix with $16 < 2^{6 - 1} = 32$ and
repeated columns. -/
def doubledPartialSixSixteen : Matrix (Fin 6) (Fin 16) ℝ :=
  Matrix.of fun i j ↦
    Matrix.sylvesterMatrix 3 ⟨i.val, by omega⟩ ⟨j.val % 8, Nat.mod_lt _ (by decide)⟩

lemma doubledPartialSixSixteen_def :
    doubledPartialSixSixteen =
      Matrix.of fun i j ↦
        Matrix.sylvesterMatrix 3 ⟨i.val, by omega⟩ ⟨j.val % 8, Nat.mod_lt _ (by decide)⟩ := by
  rfl

/-- Entry formula for `doubledPartialSixSixteen`. -/
@[simp, grind =]
theorem doubledPartialSixSixteen_apply (i : Fin 6) (j : Fin 16) :
    doubledPartialSixSixteen i j =
      Matrix.sylvesterMatrix 3 ⟨i.val, by omega⟩ ⟨j.val % 8, Nat.mod_lt _ (by decide)⟩ := by
  rfl

/-- Left $6 \times 8$ block of `doubledPartialSixSixteen`. -/
theorem doubledPartialSixSixteen_left (i : Fin 6) (j : Fin 8) :
    doubledPartialSixSixteen i ⟨j.val, by omega⟩ =
      Matrix.sylvesterMatrix 3 ⟨i.val, by omega⟩ j := by
  simp [Nat.mod_eq_of_lt j.isLt]

/-- Right $6 \times 8$ block of `doubledPartialSixSixteen`. -/
theorem doubledPartialSixSixteen_right (i : Fin 6) (j : Fin 8) :
    doubledPartialSixSixteen i ⟨8 + j.val, by omega⟩ =
      Matrix.sylvesterMatrix 3 ⟨i.val, by omega⟩ j := by
  have hmod : (8 + j.val) % 8 = j.val := by omega
  simp [hmod]

/-- The initial coordinate of `colRepVec doubledPartialSixSixteen` equals $2$. -/
theorem colRepVec_doubledPartialSixSixteen_zero :
    colRepVec doubledPartialSixSixteen 0 = 2 :=
  doubledSylvesterPrefix_colRepVec_zero (k := 3) (m := 6) (by decide) (by decide)

/-- Counterexample in the strict regime $m = 6, n = 16 < 2^{6-1} = 32$:
`doubledPartialSixSixteen` has $\{\pm 1\}$ entries, top row all $1$'s, is both partial Hadamard and
$6$-Hadamardesque, and satisfies
`colRepVec doubledPartialSixSixteen ∈ Submodule.span ℝ (ctComplementRows 6)`, yet fails
`HasZeroOneCount 16 (colRepVec doubledPartialSixSixteen)`. -/
theorem doubledPartialSixSixteen_counterexample :
    16 < 2 ^ (6 - 1) ∧
      (∀ i j, doubledPartialSixSixteen i j = 1 ∨ doubledPartialSixSixteen i j = -1) ∧
      (∀ j, doubledPartialSixSixteen 0 j = 1) ∧
      IsPartialHadamard doubledPartialSixSixteen ∧
      IsHadamardesque doubledPartialSixSixteen ∧
      colRepVec doubledPartialSixSixteen ∈ Submodule.span ℝ (ctComplementRows 6) ∧
      ¬ HasZeroOneCount 16 (colRepVec doubledPartialSixSixteen) := by
  have hpm := doubledSylvesterPrefix_entries_pm_one (k := 3) (m := 6) (by decide)
  have hrow0 := doubledSylvesterPrefix_row_zero (k := 3) (m := 6) (by decide) (by decide)
  have hortho := doubledSylvesterPrefix_pairwise_ortho (k := 3) (m := 6) (by decide)
  have hpart : IsPartialHadamard doubledPartialSixSixteen :=
    isPartialHadamard_iff.mpr ⟨hpm, hortho⟩
  have hM : IsHadamardesque doubledPartialSixSixteen :=
    (isHadamardesque_of_pm_one_iff (by decide : 0 < 6) hpm).mpr hrow0
  refine ⟨by decide, hpm, hrow0, hpart, hM,
    (pairwise_orthogonal_rows_iff_mem_span_ctComplementRows hM).mp hortho, fun hv ↦ ?_⟩
  have h2 := colRepVec_doubledPartialSixSixteen_zero
  rcases (hasZeroOneCount_iff.mp hv).1 0 with h1 | h0 <;> linarith

/-! ### 5. Equality of Pairwise Row Dot Products -/

/-- Two $m$-Hadamardesque matrices $M$ and $M'$ (possibly with different numbers of columns) have
the same strict upper-triangular pairwise row dot products if and only if
`colRepVec M - colRepVec M'` belongs to $\mathrm{span}_{\mathbb{R}}(RC_m)$. -/
theorem rowPairwiseDotProduct_eq_iff_sub_mem_span_ctComplementRows {m n n' : ℕ}
    {M : Matrix (Fin m) (Fin n) ℝ} {M' : Matrix (Fin m) (Fin n') ℝ}
    (hM : IsHadamardesque M) (hM' : IsHadamardesque M') :
    rowPairwiseDotProduct M = rowPairwiseDotProduct M' ↔
      colRepVec M - colRepVec M' ∈ Submodule.span ℝ (ctComplementRows m) := by
  rw [rowPairwiseDotProduct_eq_mulVec_colRepVec hM,
    rowPairwiseDotProduct_eq_mulVec_colRepVec hM',
    mem_span_ctComplementRows_iff, funext_iff]
  refine forall_congr' fun q ↦ ?_
  change dotProduct (colPairwiseTruthTable m q) (colRepVec M) =
      dotProduct (colPairwiseTruthTable m q) (colRepVec M') ↔
    dotProduct (colRepVec M - colRepVec M') (colPairwiseTruthTable m q) = 0
  rw [sub_dotProduct, dotProduct_comm (colPairwiseTruthTable m q),
    dotProduct_comm (colPairwiseTruthTable m q), sub_eq_zero]

/-! ### 6. Non-Degenerate Positive Witnesses -/

/-- Non-degenerate $4 \times 4$ witness (`Matrix.sylvesterMatrix 2`) satisfying all three equivalent
conditions of `isHadamard_row_zero_tfae_of_two_le`. -/
theorem sylvesterMatrix_two_hadamard_witness :
    (Matrix.sylvesterMatrix 2).IsHadamard ∧
      (∀ j : Fin 4, Matrix.sylvesterMatrix 2 0 j = 1) ∧
      IsHadamardesque (Matrix.sylvesterMatrix 2) ∧
      (∀ i j : Fin 4, Matrix.sylvesterMatrix 2 i j = 1 ∨ Matrix.sylvesterMatrix 2 i j = -1) ∧
      HasZeroOneCount 4 (colRepVec (Matrix.sylvesterMatrix 2)) ∧
      colRepVec (Matrix.sylvesterMatrix 2) ∈ Submodule.span ℝ (ctComplementRows 4) := by
  have h1 : (Matrix.sylvesterMatrix 2).IsHadamard ∧
      ∀ j : Fin 4, Matrix.sylvesterMatrix 2 ⟨0, by decide⟩ j = 1 :=
    ⟨Matrix.isHadamard_sylvesterMatrix 2, fun j ↦ sylvesterMatrix_zero_row_apply 2 j⟩
  obtain ⟨hH, hpm, hspan⟩ := (isHadamard_row_zero_iff_pm_one_mem_span (by decide : 0 < 4)).mp h1
  obtain ⟨-, h01, -⟩ := (isHadamard_row_zero_iff_hasZeroOneCount_mem_span (by decide : 0 < 4)).mp h1
  exact ⟨h1.1, h1.2, hH, hpm, h01, hspan⟩

/-- Non-degenerate non-square $4 \times 8$ witness (`truthTable 4`) satisfying both sides of the
distinct-column partial Hadamard equivalence `isPartialHadamard_row_zero_injective_cols_iff`. -/
theorem truthTable_four_partialHadamard_witness :
    (∀ i j, truthTable 4 i j = 1 ∨ truthTable 4 i j = -1) ∧
      IsPartialHadamard (truthTable 4) ∧
      (∀ j : Fin 8, truthTable 4 0 j = 1) ∧
      Function.Injective (fun j : Fin 8 ↦ fun i : Fin 4 ↦ truthTable 4 i j) ∧
      IsHadamardesque (truthTable 4) ∧
      HasZeroOneCount 8 (colRepVec (truthTable 4)) ∧
      colRepVec (truthTable 4) ∈ Submodule.span ℝ (ctComplementRows 4) := by
  have hpm : ∀ i j, truthTable 4 i j = 1 ∨ truthTable 4 i j = -1 :=
    truthTable_entry_eq_one_or_neg_one 4
  have hpart : IsPartialHadamard (truthTable 4) := isPartialHadamard_truthTable 4
  have hrow0 : ∀ j : Fin 8, truthTable 4 ⟨0, by decide⟩ j = 1 :=
    truthTable_zero_apply (by decide : 0 < 4)
  have hinj : Function.Injective (fun j : Fin 8 ↦ fun i : Fin 4 ↦ truthTable 4 i j) :=
    truthTable_col_injective 4
  obtain ⟨hH, h01, hspan⟩ :=
    (isPartialHadamard_row_zero_injective_cols_iff_of_two_le (by decide : 2 ≤ 4) hpm).mp
      ⟨hpart, hrow0, hinj⟩
  exact ⟨hpm, hpart, hrow0, hinj, hH, h01, hspan⟩

end Papers.arxiv_2303_12713

end
