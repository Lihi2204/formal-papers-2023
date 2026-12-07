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

public import Papers.arxiv_2303_12713.Defs
public import PaperLib.LinearAlgebra.Matrix.ApproximateRankBounds
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Span.Basic

import Mathlib.LinearAlgebra.Matrix.RowCol
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sylvester Hadamard Matrices, Column Pairwise Products, and Truth-Table Rows (`arXiv:2303.12713v1`)

This module formalizes the Section 1 Hadamard, Kronecker, and Sylvester matrix foundations together
with all results of Subsection 2.1 (*Analysis of the Column Pairwise Product*) of Sara
Botelho-Andrade, Peter G. Casazza, Desai Cheng, Tin Tran, and Janet Tremain, *Real matrices whose
columns have equal modulus coordinates* (`arXiv:2303.12713v1`), under standard Lean axioms.

## Main results

- **Section 1 (`main.tex` L93–L170)**:
  - `isHadamard_iff_entries_and_pairwise_row_ortho`, `isPartialHadamard_square_iff_isHadamard`:
    characterization of real Hadamard matrices via $\{\pm 1\}$ entries and pairwise orthogonal rows.
  - `isHadamard_mul_col_signs`, `isHadamard_mul_row_signs`, `isHadamard_neg_col`,
    `isHadamard_neg_row`: invariance of `Matrix.IsHadamard` under column/row sign changes.
  - `sylvesterMatrix_apply_testBit`, `sylvesterMatrix_succ_eq_fromBlocks`,
    `sylvesterMatrix_succ_eq_left_kronecker`, `isHadamard_sylvesterMatrix_pos`: Walsh bitwise
    formula, $2 \times 2$ block recursion, left Kronecker recursion
    $H_{2^{k+1}} = H_2 \otimes H_{2^k}$, and Proposition 1.4 (`L148–L152`).
- **Subsection 2.1 (`main.tex` L204–L455)**:
  - `rowPairwiseDotProduct_eq_sum_colPairwiseProduct`, `transpose_sum_col_colPairwiseMatrix`:
    Proposition 2.2 (`prop4`, `L233–L237`).
  - `colPairwiseProduct_neg`: Remark 2.3 (`L239–L242`).
  - `truthTable_succ_castSucc_left`, `truthTable_succ_castSucc_right`, `truthTable_succ_last_left`,
    `truthTable_succ_last_right`, `truthTable_succ_eq_fromBlocks`, `range_truthTable_col`,
    `pairwise_orthogonal_rows_truthTable`: Lemma 2.4 (`prop1`, `L273–L287`).
  - `truthTable_two_eq_sylvesterMatrix_one`, `colPairwiseTruthTable_two_apply`,
    `colPairwiseTruthTable_two_eq`, `truthTable_three_eq`, `colPairwiseTruthTable_three_eq`,
    `colPairwiseTruthTable_four_eq`: Examples 2.5 (`ex-1`, `L296–L313`) and 2.6 (`L316–L344`).
  - `truthTableRowIndex`, `truthTableRowIndex_injective`, `truthTable_row_eq_sylvesterMatrix_row`:
    Proposition 2.7 (`prop2`, `L349–L365`).
  - `colPairwiseTruthTable_top_left`, `colPairwiseTruthTable_top_right`,
    `colPairwiseTruthTable_bot_left`, `colPairwiseTruthTable_bot_right`,
    `colPairwiseTruthTable_eq_fromBlocks`: Proposition 2.8 (`prop3`, `L369–L407`).
  - `colPairwiseTruthTable_row_pairIdx`: Lemma 2.9 (`lem1`, `L411–L416`).
  - `ctRowIndex`, `ctRowIndex_pos`, `ctRowIndex_injective`,
    `colPairwiseTruthTable_row_eq_sylvesterMatrix_row`, `ctRows_subset_sylvesterRows`:
    Proposition 2.10 (`L424–L439`).
  - `colPairwiseMatrix_submatrix_cols`, `truthTable_submatrix_perm_row`,
    `colPairwiseMatrix_truthTable_submatrix_perm_row`: Remark 2.11 (`L441–L444`).
  - `ctRows_union_ctComplementRows`, `disjoint_ctRows_ctComplementRows`,
    `dotProduct_eq_zero_of_mem_ctRows_of_mem_ctComplementRows`, `ones_mem_ctComplementRows`,
    `dotProduct_ones_colPairwiseTruthTable`, `dotProduct_colPairwiseTruthTable_row`,
    `span_sylvesterRows_eq_top`, `mem_span_ctComplementRows_iff`:
    Definition 2.12, Remark 2.13 (`L446–L455`), and orthogonal-complement span characterization.
-/

public section

namespace Papers.arxiv_2303_12713

open scoped Matrix Kronecker

/-! ### 1. Real Hadamard Matrices, Sign Operations, and Sylvester Block/Kronecker Structure -/

private lemma mem_unitary_real_iff {x : ℝ} : x ∈ unitary ℝ ↔ x = 1 ∨ x = -1 := by
  rw [Unitary.mem_iff]
  simp only [star_trivial, and_self]
  exact mul_self_eq_one_iff

/-- A real $m \times m$ matrix is Hadamard if and only if every entry is $1$ or $-1$ and distinct
rows have dot product $0$. -/
theorem isHadamard_iff_entries_and_pairwise_row_ortho {m : ℕ} {H : Matrix (Fin m) (Fin m) ℝ} :
    H.IsHadamard ↔
      (∀ i j, H i j = 1 ∨ H i j = -1) ∧
        Pairwise fun i₁ i₂ : Fin m ↦ dotProduct (H i₁) (H i₂) = 0 := by
  constructor
  · intro hH
    refine ⟨fun i j ↦ mem_unitary_real_iff.mp (hH.apply_mem i j), fun i₁ i₂ hne ↦ ?_⟩
    have hmul := congrFun (congrFun hH.mul_conjTranspose i₁) i₂
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_apply, dotProduct,
      Matrix.one_apply, hne] using hmul
  · rintro ⟨hent, hortho⟩
    by_cases hm : m = 0
    · subst hm
      exact ⟨fun i ↦ Fin.elim0 i, Matrix.ext fun i ↦ Fin.elim0 i, Matrix.ext fun i ↦ Fin.elim0 i⟩
    · refine Matrix.IsHadamard.of_mul_conjTranspose
        (fun i j ↦ mem_unitary_real_iff.mpr (hent i j)) ?_ ?_
      · ext i₁ i₂
        rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_apply]
        simp only [Matrix.transpose_apply, Matrix.smul_apply, Fintype.card_fin, Matrix.one_apply,
          smul_eq_mul]
        by_cases h : i₁ = i₂
        · subst h
          have hsq : ∀ j : Fin m, H i₁ j * H i₁ j = 1 := fun j ↦ by
            rcases hent i₁ j with hj | hj <;> simp [hj]
          simp [hsq]
        · simpa [dotProduct, h] using hortho h
      · rw [Fintype.card_fin, isRegular_iff_ne_zero]
        exact Nat.cast_ne_zero.mpr hm

/-- A square real matrix is partial Hadamard if and only if it is Hadamard. -/
theorem isPartialHadamard_square_iff_isHadamard {m : ℕ} {H : Matrix (Fin m) (Fin m) ℝ} :
    IsPartialHadamard H ↔ H.IsHadamard := by
  rw [isPartialHadamard_iff, isHadamard_iff_entries_and_pairwise_row_ortho]

/-- Multiplying each column $j$ of a real Hadamard matrix by a sign $s_j \in \{1, -1\}$ preserves
the Hadamard property. -/
theorem isHadamard_mul_col_signs {m : ℕ} {H : Matrix (Fin m) (Fin m) ℝ} (hH : H.IsHadamard)
    {s : Fin m → ℝ} (hs : ∀ j, s j = 1 ∨ s j = -1) :
    (Matrix.of fun i j ↦ s j * H i j).IsHadamard := by
  rw [isHadamard_iff_entries_and_pairwise_row_ortho] at hH ⊢
  rcases hH with ⟨hent, hortho⟩
  refine ⟨fun i j ↦ ?_, fun i₁ i₂ hne ↦ ?_⟩
  · rcases hs j with hj | hj <;> rcases hent i j with hij | hij <;> simp [hj, hij]
  · have hterm : ∀ j : Fin m, s j * H i₁ j * (s j * H i₂ j) = H i₁ j * H i₂ j := fun j ↦ by
      have hsq : s j * s j = 1 := by rcases hs j with hj | hj <;> simp [hj]
      calc
        s j * H i₁ j * (s j * H i₂ j) = (s j * s j) * (H i₁ j * H i₂ j) := by ring
        _ = H i₁ j * H i₂ j := by rw [hsq, one_mul]
    simpa [dotProduct, hterm] using hortho hne

/-- Multiplying each row $i$ of a real Hadamard matrix by a sign $s_i \in \{1, -1\}$ preserves the
Hadamard property. -/
theorem isHadamard_mul_row_signs {m : ℕ} {H : Matrix (Fin m) (Fin m) ℝ} (hH : H.IsHadamard)
    {s : Fin m → ℝ} (hs : ∀ i, s i = 1 ∨ s i = -1) :
    (Matrix.of fun i j ↦ s i * H i j).IsHadamard := by
  rw [isHadamard_iff_entries_and_pairwise_row_ortho] at hH ⊢
  rcases hH with ⟨hent, hortho⟩
  refine ⟨fun i j ↦ ?_, fun i₁ i₂ hne ↦ ?_⟩
  · rcases hs i with hi | hi <;> rcases hent i j with hij | hij <;> simp [hi, hij]
  · calc
      dotProduct (Matrix.of (fun i j ↦ s i * H i j) i₁)
          (Matrix.of (fun i j ↦ s i * H i j) i₂)
        = (s i₁ * s i₂) * dotProduct (H i₁) (H i₂) := by
          simp only [dotProduct, Matrix.of_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = 0 := by rw [hortho hne, mul_zero]

/-- Negating a single column of a real Hadamard matrix preserves the Hadamard property. -/
theorem isHadamard_neg_col {m : ℕ} {H : Matrix (Fin m) (Fin m) ℝ} (hH : H.IsHadamard)
    (j₀ : Fin m) :
    (Matrix.of fun i j ↦ if j = j₀ then -H i j else H i j).IsHadamard := by
  have heq : (Matrix.of fun i j ↦ if j = j₀ then -H i j else H i j) =
      Matrix.of fun i j ↦ (if j = j₀ then (-1 : ℝ) else 1) * H i j := by
    ext i j; simp only [Matrix.of_apply]; split_ifs <;> ring
  rw [heq]
  exact isHadamard_mul_col_signs hH fun j ↦ by split_ifs <;> simp

/-- Negating a single row of a real Hadamard matrix preserves the Hadamard property. -/
theorem isHadamard_neg_row {m : ℕ} {H : Matrix (Fin m) (Fin m) ℝ} (hH : H.IsHadamard)
    (i₀ : Fin m) :
    (Matrix.of fun i j ↦ if i = i₀ then -H i j else H i j).IsHadamard := by
  have heq : (Matrix.of fun i j ↦ if i = i₀ then -H i j else H i j) =
      Matrix.of fun i j ↦ (if i = i₀ then (-1 : ℝ) else 1) * H i j := by
    ext i j; simp only [Matrix.of_apply]; split_ifs <;> ring
  rw [heq]
  exact isHadamard_mul_row_signs hH fun i ↦ by split_ifs <;> simp

private lemma testBit_two_pow_add {n a : ℕ} (ha : a < 2 ^ n) (r : ℕ) :
    (2 ^ n + a).testBit r = if r = n then true else a.testBit r := by
  induction n generalizing a r with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0
    cases r with
    | zero => rfl
    | succ s => rw [Nat.add_zero, pow_zero, Nat.testBit_succ]; simp
  | succ n ih =>
    have hdiv : (2 ^ (n + 1) + a) / 2 = 2 ^ n + a / 2 := by
      have hmul : 2 ^ (n + 1) + a = a + 2 * 2 ^ n := by ring
      rw [hmul, Nat.add_mul_div_left _ _ (by omega : 0 < 2), Nat.add_comm]
    cases r with
    | zero =>
      simp only [Nat.testBit_zero, Nat.zero_ne_add_one, ↓reduceIte]
      have hmul : 2 ^ (n + 1) + a = a + 2 * 2 ^ n := by ring
      rw [hmul, Nat.add_mul_mod_self_left]
    | succ s =>
      rw [Nat.testBit_succ, Nat.testBit_succ, hdiv, ih (by omega : a / 2 < 2 ^ n) s]
      simp

private lemma testBit_two_pow_eq (n r : ℕ) : (2 ^ n).testBit r = decide (r = n) := by
  simpa using testBit_two_pow_add (Nat.two_pow_pos n) r

/-- Bitwise Walsh--Hadamard entry formula for `Matrix.sylvesterMatrix`. -/
theorem sylvesterMatrix_apply_testBit (k : ℕ) (i j : Fin (2 ^ k)) :
    Matrix.sylvesterMatrix k i j =
      ∏ r ∈ Finset.range k, if i.val.testBit r ∧ j.val.testBit r then (-1 : ℝ) else 1 := by
  induction k with
  | zero => simp [Matrix.sylvesterMatrix_zero_apply]
  | succ k ih =>
    rw [Matrix.sylvesterMatrix_succ_apply, Finset.prod_range_succ']
    have hi1 : ((@finProdFinEquiv (2 ^ k) 2).symm i).1.val = i.val / 2 := rfl
    have hj1 : ((@finProdFinEquiv (2 ^ k) 2).symm j).1.val = j.val / 2 := rfl
    have hi2 : ((@finProdFinEquiv (2 ^ k) 2).symm i).2 = 1 ↔ i.val.testBit 0 = true := by
      rw [Fin.ext_iff]; change i.val % 2 = 1 ↔ i.val.testBit 0 = true; simp [Nat.testBit_zero]
    have hj2 : ((@finProdFinEquiv (2 ^ k) 2).symm j).2 = 1 ↔ j.val.testBit 0 = true := by
      rw [Fin.ext_iff]; change j.val % 2 = 1 ↔ j.val.testBit 0 = true; simp [Nat.testBit_zero]
    rw [ih]
    congr 1
    · refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [Nat.testBit_succ, Nat.testBit_succ, hi1, hj1]
    · simp only [hi2, hj2]

private lemma sylvesterMatrix_succ_left_left (k : ℕ) (a b : Fin (2 ^ k)) :
    Matrix.sylvesterMatrix (k + 1) ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ =
      Matrix.sylvesterMatrix k a b := by
  rw [sylvesterMatrix_apply_testBit, sylvesterMatrix_apply_testBit, Finset.prod_range_succ]
  simp [Nat.testBit_lt_two_pow a.isLt]

private lemma sylvesterMatrix_succ_left_right (k : ℕ) (a b : Fin (2 ^ k)) :
    Matrix.sylvesterMatrix (k + 1) ⟨a.val, by omega⟩ ⟨2 ^ k + b.val, by omega⟩ =
      Matrix.sylvesterMatrix k a b := by
  rw [sylvesterMatrix_apply_testBit, sylvesterMatrix_apply_testBit, Finset.prod_range_succ]
  have hk : (if a.val.testBit k = true ∧ (2 ^ k + b.val).testBit k = true
      then (-1 : ℝ) else 1) = 1 := by
    simp [Nat.testBit_lt_two_pow a.isLt]
  dsimp only
  rw [hk, mul_one]
  refine Finset.prod_congr rfl fun r hr ↦ ?_
  have hne : r ≠ k := Nat.ne_of_lt (Finset.mem_range.mp hr)
  simp [testBit_two_pow_add b.isLt r, hne]

private lemma sylvesterMatrix_succ_right_left (k : ℕ) (a b : Fin (2 ^ k)) :
    Matrix.sylvesterMatrix (k + 1) ⟨2 ^ k + a.val, by omega⟩ ⟨b.val, by omega⟩ =
      Matrix.sylvesterMatrix k a b := by
  rw [sylvesterMatrix_apply_testBit, sylvesterMatrix_apply_testBit, Finset.prod_range_succ]
  have hk : (if (2 ^ k + a.val).testBit k = true ∧ b.val.testBit k = true
      then (-1 : ℝ) else 1) = 1 := by
    simp [Nat.testBit_lt_two_pow b.isLt]
  dsimp only
  rw [hk, mul_one]
  refine Finset.prod_congr rfl fun r hr ↦ ?_
  have hne : r ≠ k := Nat.ne_of_lt (Finset.mem_range.mp hr)
  simp [testBit_two_pow_add a.isLt r, hne]

private lemma sylvesterMatrix_succ_right_right (k : ℕ) (a b : Fin (2 ^ k)) :
    Matrix.sylvesterMatrix (k + 1) ⟨2 ^ k + a.val, by omega⟩ ⟨2 ^ k + b.val, by omega⟩ =
      -Matrix.sylvesterMatrix k a b := by
  rw [sylvesterMatrix_apply_testBit, sylvesterMatrix_apply_testBit, Finset.prod_range_succ]
  dsimp only
  rw [testBit_two_pow_add a.isLt k, testBit_two_pow_add b.isLt k]
  simp only [↓reduceIte, and_self, mul_neg, mul_one]
  congr 1
  refine Finset.prod_congr rfl fun r hr ↦ ?_
  have hne : r ≠ k := Nat.ne_of_lt (Finset.mem_range.mp hr)
  simp [testBit_two_pow_add a.isLt r, testBit_two_pow_add b.isLt r, hne]

/-- Block-matrix recursion $H_{2^{k+1}} = \begin{bmatrix} H_{2^k} & H_{2^k} \\ H_{2^k} & -H_{2^k}
\end{bmatrix}$ for Sylvester Hadamard matrices. -/
theorem sylvesterMatrix_succ_eq_fromBlocks (k : ℕ) :
    Matrix.sylvesterMatrix (k + 1) =
      Matrix.reindex
        (finSumFinEquiv.trans (finCongr (by ring : 2 ^ k + 2 ^ k = 2 ^ (k + 1))))
        (finSumFinEquiv.trans (finCongr (by ring : 2 ^ k + 2 ^ k = 2 ^ (k + 1))))
        (Matrix.fromBlocks (Matrix.sylvesterMatrix k) (Matrix.sylvesterMatrix k)
          (Matrix.sylvesterMatrix k) (-Matrix.sylvesterMatrix k)) := by
  let e := finSumFinEquiv.trans (finCongr (by ring : 2 ^ k + 2 ^ k = 2 ^ (k + 1)))
  have hl : ∀ a : Fin (2 ^ k), e (Sum.inl a) = ⟨a.val, by omega⟩ :=
    fun a ↦ Fin.ext (by simp [e, finSumFinEquiv_apply_left])
  have hr : ∀ a : Fin (2 ^ k), e (Sum.inr a) = ⟨2 ^ k + a.val, by omega⟩ :=
    fun a ↦ Fin.ext (by simp [e, finSumFinEquiv_apply_right, Nat.add_comm])
  ext i j
  obtain ⟨s₁, rfl⟩ := e.surjective i
  obtain ⟨s₂, rfl⟩ := e.surjective j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, e.symm_apply_apply, e.symm_apply_apply]
  rcases s₁ with a | a <;> rcases s₂ with b | b
  · rw [hl, hl]; exact sylvesterMatrix_succ_left_left k a b
  · rw [hl, hr]; exact sylvesterMatrix_succ_left_right k a b
  · rw [hr, hl]; exact sylvesterMatrix_succ_right_left k a b
  · rw [hr, hr]; simpa using sylvesterMatrix_succ_right_right k a b

/-- Left Kronecker product identity $H_{2^{k+1}} = H_2 \otimes H_{2^k}$ for Sylvester Hadamard
matrices. -/
theorem sylvesterMatrix_succ_eq_left_kronecker (k : ℕ) :
    Matrix.sylvesterMatrix (k + 1) =
      Matrix.reindex
        (finProdFinEquiv.trans (finCongr (by ring : 2 * 2 ^ k = 2 ^ (k + 1))))
        (finProdFinEquiv.trans (finCongr (by ring : 2 * 2 ^ k = 2 ^ (k + 1))))
        (Matrix.sylvesterMatrix 1 ⊗ₖ Matrix.sylvesterMatrix k) := by
  let e := finProdFinEquiv.trans (finCongr (by ring : 2 * 2 ^ k = 2 ^ (k + 1)))
  have h0 : ∀ a : Fin (2 ^ k), e (0, a) = ⟨a.val, by omega⟩ :=
    fun a ↦ Fin.ext (by simp [e])
  have h1 : ∀ a : Fin (2 ^ k), e (1, a) = ⟨2 ^ k + a.val, by omega⟩ :=
    fun a ↦ Fin.ext (by simp [e, Nat.add_comm])
  ext i j
  obtain ⟨⟨p₁, a⟩, rfl⟩ := e.surjective i
  obtain ⟨⟨p₂, b⟩, rfl⟩ := e.surjective j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, e.symm_apply_apply, e.symm_apply_apply,
    Matrix.kroneckerMap_apply, Matrix.sylvesterMatrix_one_apply]
  fin_cases p₁ <;> fin_cases p₂ <;> simp only [Fin.zero_eta, Fin.mk_one]
  · rw [h0, h0]; simpa using sylvesterMatrix_succ_left_left k a b
  · rw [h0, h1]; simpa using sylvesterMatrix_succ_left_right k a b
  · rw [h1, h0]; simpa using sylvesterMatrix_succ_right_left k a b
  · rw [h1, h1]; simpa using sylvesterMatrix_succ_right_right k a b

/-- Explicit $2 \times 2$ matrix form of $H_2 = \mathrm{sylvesterMatrix}\,1$. -/
theorem sylvesterMatrix_one_eq :
    Matrix.sylvesterMatrix 1 = !![(1 : ℝ), 1; 1, -1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.sylvesterMatrix_one_apply]

private lemma testBit_eq_div_mod (n r : ℕ) : n.testBit r = decide (n / 2 ^ r % 2 = 1) := by
  induction r generalizing n with
  | zero => simp [Nat.testBit_zero]
  | succ r ih =>
    rw [Nat.testBit_succ, ih, Nat.div_div_eq_div_mul, ← Nat.pow_succ']

/-- Explicit $4 \times 4$ matrix form of $H_4 = \mathrm{sylvesterMatrix}\,2$. -/
theorem sylvesterMatrix_two_eq :
    Matrix.sylvesterMatrix 2 =
      !![(1 : ℝ), 1, 1, 1; 1, -1, 1, -1; 1, 1, -1, -1; 1, -1, -1, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [sylvesterMatrix_apply_testBit, Finset.prod_range_succ, testBit_eq_div_mod]

/-- For every positive integer $m$, the Sylvester matrix $H_{2^m}$ is a real Hadamard matrix
obtained inductively via left Kronecker products with $H_2$. -/
theorem isHadamard_sylvesterMatrix_pos {m : ℕ} (hm : 0 < m) :
    (Matrix.sylvesterMatrix m).IsHadamard := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm)
  clear hm
  induction k with
  | zero => exact Matrix.isHadamard_sylvesterMatrix 1
  | succ k ih =>
    rw [sylvesterMatrix_succ_eq_left_kronecker (k + 1)]
    exact ((Matrix.isHadamard_sylvesterMatrix 1).kronecker ih).reindex _ _

/-- Dot product of two rows of `Matrix.sylvesterMatrix k`: equal to $2^k$ on the diagonal and $0$
off the diagonal. -/
theorem dotProduct_sylvesterMatrix_row (k : ℕ) (i₁ i₂ : Fin (2 ^ k)) :
    dotProduct (Matrix.sylvesterMatrix k i₁) (Matrix.sylvesterMatrix k i₂) =
      if i₁ = i₂ then (2 ^ k : ℝ) else 0 := by
  have hmul := congrFun (congrFun (Matrix.sylvesterMatrix_mul_transpose k) i₁) i₂
  simpa [Matrix.mul_apply, dotProduct, Matrix.one_apply] using hmul

/-- Distinct row indices of `Matrix.sylvesterMatrix k` yield distinct row vectors. -/
theorem sylvesterMatrix_row_injective (k : ℕ) :
    Function.Injective (Matrix.sylvesterMatrix k) := by
  intro i₁ i₂ heq
  by_contra hne
  have hdot := dotProduct_sylvesterMatrix_row k i₁ i₂
  rw [heq, dotProduct_sylvesterMatrix_row k i₂ i₂] at hdot
  simp only [↓reduceIte, hne] at hdot
  exact absurd hdot (by positivity)

/-- Every entry in the initial row of `Matrix.sylvesterMatrix k` equals $1$. -/
@[scoped simp]
theorem sylvesterMatrix_zero_row_apply (k : ℕ) (j : Fin (2 ^ k)) :
    Matrix.sylvesterMatrix k 0 j = 1 := by
  simp [sylvesterMatrix_apply_testBit]

/-- The initial row of `Matrix.sylvesterMatrix k` is the all-ones vector. -/
theorem sylvesterMatrix_zero_row (k : ℕ) :
    Matrix.sylvesterMatrix k 0 = fun _ ↦ (1 : ℝ) := by
  ext j; exact sylvesterMatrix_zero_row_apply k j

/-! ### 2. Column Pairwise Product and Row Pairwise Dot Product -/

/-- The strict upper-triangular row pairwise dot product vector of $A$ equals the sum of the
Column Pairwise Products of the columns of $A$. -/
theorem rowPairwiseDotProduct_eq_sum_colPairwiseProduct {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    rowPairwiseDotProduct A = ∑ k : Fin n, colPairwiseProduct (fun i ↦ A i k) := by
  apply ext_pairIdx
  intro i j hij
  simp [dotProduct, Finset.sum_apply]

/-- Matrix-transpose form of the row pairwise dot product identity: the transpose of the sum of the
column vectors of `colPairwiseMatrix A` equals the row vector `rowPairwiseDotProduct A`. -/
theorem transpose_sum_col_colPairwiseMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (∑ k : Fin n, Matrix.replicateCol Unit (fun q ↦ colPairwiseMatrix A q k))ᵀ =
      Matrix.replicateRow Unit (rowPairwiseDotProduct A) := by
  ext ⟨⟩ q
  rw [rowPairwiseDotProduct_eq_sum_colPairwiseProduct]
  simp [Matrix.sum_apply, Finset.sum_apply]

/-- Negating a vector leaves its Column Pairwise Product unchanged. -/
@[simp]
theorem colPairwiseProduct_neg {m : ℕ} (v : Fin m → ℝ) :
    colPairwiseProduct (-v) = colPairwiseProduct v := by
  apply ext_pairIdx
  intro i j hij
  simp

/-! ### 3. Recursive Structure, Sylvester Embedding, and Orthogonality of $T_m$ -/

private lemma tri_pred_add_pred {m : ℕ} (hm : 1 ≤ m) :
    (m - 1) * (m - 2) / 2 + (m - 1) = m * (m - 1) / 2 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm)
  cases n with
  | zero => rfl
  | succ k =>
    have hmul : (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
    change (k + 1) * k / 2 + (k + 1) = (k + 2) * (k + 1) / 2
    rw [hmul, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]

private lemma two_pow_pred_add_self {m : ℕ} (hm : 0 < m) :
    2 ^ (m - 1) + 2 ^ (m - 1) = 2 ^ m := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm)
  simp [Nat.pow_succ]; ring

/-- Left-half recursion for the first $m$ rows of `truthTable (m + 1)` ($m \ge 1$). -/
theorem truthTable_succ_castSucc_left {m : ℕ} (hm : 0 < m) (i : Fin m)
    (k : Fin (2 ^ (m - 1))) :
    truthTable (m + 1) i.castSucc
      ⟨k.val, lt_of_lt_of_le k.isLt (Nat.pow_le_pow_right (by omega) (by omega))⟩ =
      truthTable m i k := by
  simp [truthTable_apply]

/-- Right-half recursion for the first $m$ rows of `truthTable (m + 1)` ($m \ge 1$). -/
theorem truthTable_succ_castSucc_right {m : ℕ} (hm : 0 < m) (i : Fin m)
    (k : Fin (2 ^ (m - 1))) :
    truthTable (m + 1) i.castSucc
      ⟨2 ^ (m - 1) + k.val, by
        obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm)
        have : k.val < 2 ^ n := k.isLt
        change 2 ^ n + k.val < 2 ^ (n + 1)
        rw [Nat.pow_succ]; omega⟩ =
      truthTable m i k := by
  rw [truthTable_apply, truthTable_apply]
  simp only [Fin.val_castSucc]
  by_cases hi : i.val = 0
  · simp [hi]
  · have hne : i.val - 1 ≠ m - 1 := by omega
    simp [hi, testBit_two_pow_add k.isLt (i.val - 1), hne]

/-- Left-half evaluation of the last row of `truthTable (m + 1)` ($m \ge 1$): all $1$'s. -/
theorem truthTable_succ_last_left {m : ℕ} (hm : 0 < m) (k : Fin (2 ^ (m - 1))) :
    truthTable (m + 1) (Fin.last m)
      ⟨k.val, lt_of_lt_of_le k.isLt (Nat.pow_le_pow_right (by omega) (by omega))⟩ = 1 := by
  rw [truthTable_apply]
  simp [Fin.val_last, Nat.ne_of_gt hm, Nat.testBit_lt_two_pow k.isLt]

/-- Right-half evaluation of the last row of `truthTable (m + 1)` ($m \ge 1$): all $-1$'s. -/
theorem truthTable_succ_last_right {m : ℕ} (hm : 0 < m) (k : Fin (2 ^ (m - 1))) :
    truthTable (m + 1) (Fin.last m)
      ⟨2 ^ (m - 1) + k.val, by
        obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm)
        have : k.val < 2 ^ n := k.isLt
        change 2 ^ n + k.val < 2 ^ (n + 1)
        rw [Nat.pow_succ]; omega⟩ = -1 := by
  rw [truthTable_apply]
  simp [Fin.val_last, Nat.ne_of_gt hm, testBit_two_pow_add k.isLt (m - 1)]

/-- Block-matrix recursion for `truthTable (m + 1)` ($m \ge 1$). -/
theorem truthTable_succ_eq_fromBlocks {m : ℕ} (hm : 0 < m) :
    truthTable (m + 1) =
      Matrix.reindex (finSumFinEquiv.trans (finCongr rfl))
        (finSumFinEquiv.trans (finCongr (by
          obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm)
          simp [Nat.pow_succ]; ring)))
        (Matrix.fromBlocks (truthTable m) (truthTable m)
          (Matrix.of fun (_ : Fin 1) (_ : Fin (2 ^ (m - 1))) ↦ (1 : ℝ))
          (Matrix.of fun (_ : Fin 1) (_ : Fin (2 ^ (m - 1))) ↦ (-1 : ℝ))) := by
  let er := finSumFinEquiv.trans (finCongr (rfl : m + 1 = m + 1))
  let ec := finSumFinEquiv.trans (finCongr (two_pow_pred_add_self hm))
  have hri : ∀ i : Fin m, er (Sum.inl i) = i.castSucc :=
    fun i ↦ Fin.ext (by simp [er, finSumFinEquiv_apply_left])
  have hrl : ∀ i₀ : Fin 1, er (Sum.inr i₀) = Fin.last m :=
    fun i₀ ↦ Fin.ext (by simp [er, finSumFinEquiv_apply_right])
  have hcl : ∀ k : Fin (2 ^ (m - 1)),
      ec (Sum.inl k) = ⟨k.val, by have := two_pow_pred_add_self hm; omega⟩ :=
    fun k ↦ Fin.ext (by simp [ec, finSumFinEquiv_apply_left])
  have hcr : ∀ k : Fin (2 ^ (m - 1)),
      ec (Sum.inr k) = ⟨2 ^ (m - 1) + k.val, by have := two_pow_pred_add_self hm; omega⟩ :=
    fun k ↦ Fin.ext (by simp [ec, finSumFinEquiv_apply_right, Nat.add_comm])
  ext r c
  obtain ⟨sr, rfl⟩ := er.surjective r
  obtain ⟨sc, rfl⟩ := ec.surjective c
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, er.symm_apply_apply, ec.symm_apply_apply]
  rcases sr with i | i₀ <;> rcases sc with k | k
  · rw [hri, hcl]; exact truthTable_succ_castSucc_left hm i k
  · rw [hri, hcr]; exact truthTable_succ_castSucc_right hm i k
  · rw [hrl, hcl]; simpa using truthTable_succ_last_left hm k
  · rw [hrl, hcr]; simpa using truthTable_succ_last_right hm k

/-- For $m \ge 1$, the columns of `truthTable m` enumerate precisely all vectors in $\mathbb{R}^m$
with initial coordinate $1$ and all coordinates in $\{1, -1\}$. -/
theorem range_truthTable_col {m : ℕ} (hm : 0 < m) :
    Set.range (fun k : Fin (2 ^ (m - 1)) ↦ fun i : Fin m ↦ truthTable m i k) =
      { v : Fin m → ℝ | v ⟨0, hm⟩ = 1 ∧ ∀ i, v i = 1 ∨ v i = -1 } := by
  ext v
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨truthTable_zero_apply hm k, fun i ↦ truthTable_entry_eq_one_or_neg_one m i k⟩
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm)
    induction n with
    | zero =>
      rintro ⟨hv0, _⟩
      refine ⟨0, ?_⟩
      ext i; fin_cases i; simpa [truthTable_apply] using hv0.symm
    | succ n ih =>
      rintro ⟨hv0, hpm⟩
      have hn : 0 < n + 1 := Nat.succ_pos n
      obtain ⟨k₀, hk₀⟩ := ih hn (v := fun i : Fin (n + 1) ↦ v i.castSucc)
        ⟨hv0, fun i ↦ hpm i.castSucc⟩
      have hk₀_lt : k₀.val < 2 ^ n := k₀.isLt
      have hpow : 2 ^ n + 2 ^ n = 2 ^ (n + 1) := two_pow_pred_add_self hn
      rcases hpm (Fin.last (n + 1)) with hlast | hlast
      · refine ⟨⟨k₀.val, by change k₀.val < 2 ^ (n + 1); omega⟩, ?_⟩
        ext i; dsimp only
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · exact (truthTable_succ_last_left hn k₀).trans hlast.symm
        · exact (truthTable_succ_castSucc_left hn j k₀).trans (congrFun hk₀ j)
      · refine ⟨⟨2 ^ n + k₀.val, by change 2 ^ n + k₀.val < 2 ^ (n + 1); omega⟩, ?_⟩
        ext i; dsimp only
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · exact (truthTable_succ_last_right hn k₀).trans hlast.symm
        · exact (truthTable_succ_castSucc_right hn j k₀).trans (congrFun hk₀ j)

/-- Row index in `Fin (2 ^ (m - 1))` embedding the $i$-th row of `truthTable m` into
`Matrix.sylvesterMatrix (m - 1)`: $0$ for $i = 0$ and $2^{i - 1}$ for $i \ge 1$ (corresponding
$1$-indexed to $\{1, 2^0 + 1, 2^1 + 1, \ldots, 2^{m - 2} + 1\}$). -/
def truthTableRowIndex (m : ℕ) (i : Fin m) : Fin (2 ^ (m - 1)) :=
  if hi : i.val = 0 then
    ⟨0, Nat.two_pow_pos (m - 1)⟩
  else
    ⟨2 ^ (i.val - 1), Nat.pow_lt_pow_right (by omega) (by omega)⟩

lemma truthTableRowIndex_def (m : ℕ) (i : Fin m) :
    truthTableRowIndex m i =
      if hi : i.val = 0 then
        ⟨0, Nat.two_pow_pos (m - 1)⟩
      else
        ⟨2 ^ (i.val - 1), Nat.pow_lt_pow_right (by omega) (by omega)⟩ := by
  rfl

@[simp, grind =]
theorem val_truthTableRowIndex (m : ℕ) (i : Fin m) :
    (truthTableRowIndex m i).val = if i.val = 0 then 0 else 2 ^ (i.val - 1) := by
  rw [truthTableRowIndex]; split_ifs <;> rfl

/-- One-indexed compatibility formula for `truthTableRowIndex`. -/
theorem truthTableRowIndex_one_indexed (m : ℕ) (i : Fin m) :
    (truthTableRowIndex m i).val + 1 = if i.val = 0 then 1 else 2 ^ (i.val - 1) + 1 := by
  rw [val_truthTableRowIndex]; split_ifs <;> rfl

/-- The row-index map `truthTableRowIndex m` is injective. -/
theorem truthTableRowIndex_injective (m : ℕ) : Function.Injective (truthTableRowIndex m) := by
  intro i₁ i₂ heq
  have hval := congrArg Fin.val heq
  simp only [val_truthTableRowIndex] at hval
  by_cases h₁ : i₁.val = 0 <;> by_cases h₂ : i₂.val = 0
  · exact Fin.ext (h₁.trans h₂.symm)
  · simp only [h₁, h₂, ↓reduceIte] at hval
    exact absurd hval.symm (Nat.ne_of_gt (Nat.two_pow_pos _))
  · simp only [h₁, h₂, ↓reduceIte] at hval
    exact absurd hval (Nat.ne_of_gt (Nat.two_pow_pos _))
  · simp only [h₁, h₂, ↓reduceIte] at hval
    have hexp := Nat.pow_right_injective (by omega : 2 ≤ 2) hval
    exact Fin.ext (by omega)

/-- Every row of `truthTable m` coincides with the corresponding `truthTableRowIndex m i` row of
`Matrix.sylvesterMatrix (m - 1)`. -/
theorem truthTable_row_eq_sylvesterMatrix_row (m : ℕ) (i : Fin m) :
    truthTable m i = Matrix.sylvesterMatrix (m - 1) (truthTableRowIndex m i) := by
  ext k
  rw [truthTable_apply, sylvesterMatrix_apply_testBit]
  by_cases hi : i.val = 0
  · simp [hi]
  · simp only [hi, ↓reduceIte]
    have hlt : i.val - 1 < m - 1 := by omega
    symm
    rw [Finset.prod_eq_single (i.val - 1)]
    · simp [val_truthTableRowIndex, hi]
    · intro r _ hrne
      simp [val_truthTableRowIndex, hi, testBit_two_pow_eq, hrne]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hlt) hnot

/-- Distinct rows of `truthTable m` are orthogonal with respect to `dotProduct`. -/
theorem pairwise_orthogonal_rows_truthTable (m : ℕ) :
    Pairwise fun i₁ i₂ : Fin m ↦ dotProduct (truthTable m i₁) (truthTable m i₂) = 0 := by
  intro i₁ i₂ hne
  rw [truthTable_row_eq_sylvesterMatrix_row, truthTable_row_eq_sylvesterMatrix_row,
    dotProduct_sylvesterMatrix_row]
  exact ite_eq_right_iff.mpr fun h ↦ absurd (truthTableRowIndex_injective m h) hne

/-- Every truth-table matrix `truthTable m` is a partial Hadamard matrix. -/
theorem isPartialHadamard_truthTable (m : ℕ) : IsPartialHadamard (truthTable m) :=
  isPartialHadamard_iff.mpr
    ⟨truthTable_entry_eq_one_or_neg_one m, pairwise_orthogonal_rows_truthTable m⟩

/-! ### 4. Small-Dimension Examples ($m = 1, 2, 3, 4$) -/

/-- Explicit evaluation of $T_1$. -/
theorem truthTable_one_eq : truthTable 1 = !![(1 : ℝ)] := by
  ext i k; fin_cases i; fin_cases k; simp [truthTable_apply]

/-- The $2 \times 2$ truth-table matrix $T_2$ coincides with the Sylvester matrix $H_2$. -/
theorem truthTable_two_eq_sylvesterMatrix_one :
    truthTable 2 = Matrix.sylvesterMatrix 1 := by
  ext i k; fin_cases i <;> fin_cases k <;> simp [truthTable_apply, Matrix.sylvesterMatrix_one_apply]

/-- Explicit $2 \times 2$ matrix form of $T_2$. -/
theorem truthTable_two_eq : truthTable 2 = !![(1 : ℝ), 1; 1, -1] := by
  rw [truthTable_two_eq_sylvesterMatrix_one, sylvesterMatrix_one_eq]

/-- The single row of $CT_2$ coincides with the second row of $H_2$. -/
theorem colPairwiseTruthTable_two_apply (k : Fin 2) :
    colPairwiseTruthTable 2 0 k = Matrix.sylvesterMatrix 1 1 k := by
  have h0 : (0 : Fin 1) = pairIdx (0 : Fin 2) 1 (by decide) := Fin.ext (by simp)
  rw [h0, colPairwiseTruthTable_pairIdx]
  fin_cases k <;> simp [truthTable_apply, Matrix.sylvesterMatrix_one_apply]

/-- Explicit $1 \times 2$ matrix form of $CT_2$. -/
theorem colPairwiseTruthTable_two_eq :
    colPairwiseTruthTable 2 = !![(1 : ℝ), -1] := by
  ext q k
  have hq : q = 0 := Fin.ext (by omega)
  subst hq
  rw [colPairwiseTruthTable_two_apply]
  fin_cases k <;> simp [Matrix.sylvesterMatrix_one_apply]

/-- Explicit $3 \times 4$ matrix form of $T_3$. -/
theorem truthTable_three_eq :
    truthTable 3 = !![(1 : ℝ), 1, 1, 1; 1, -1, 1, -1; 1, 1, -1, -1] := by
  ext i k; fin_cases i <;> fin_cases k <;> norm_num [truthTable_apply, testBit_eq_div_mod]

/-- Explicit $3 \times 4$ matrix form of $CT_3$. -/
theorem colPairwiseTruthTable_three_eq :
    colPairwiseTruthTable 3 =
      !![(1 : ℝ), -1, 1, -1; 1, 1, -1, -1; 1, -1, -1, 1] := by
  have h0 : (0 : Fin 3) = pairIdx (0 : Fin 3) 1 (by decide) := Fin.ext (by simp)
  have h1 : (1 : Fin 3) = pairIdx (0 : Fin 3) 2 (by decide) := Fin.ext (by simp)
  have h2 : (2 : Fin 3) = pairIdx (1 : Fin 3) 2 (by decide) := Fin.ext (by simp)
  ext q k
  fin_cases q
  · change colPairwiseTruthTable 3 0 k = _
    rw [h0, colPairwiseTruthTable_pairIdx]
    fin_cases k <;> norm_num [truthTable_apply, testBit_eq_div_mod]
  · change colPairwiseTruthTable 3 1 k = _
    rw [h1, colPairwiseTruthTable_pairIdx]
    fin_cases k <;> norm_num [truthTable_apply, testBit_eq_div_mod]
  · change colPairwiseTruthTable 3 2 k = _
    rw [h2, colPairwiseTruthTable_pairIdx]
    fin_cases k <;> norm_num [truthTable_apply, testBit_eq_div_mod]

/-- Explicit $4 \times 8$ matrix form of $T_4$. -/
theorem truthTable_four_eq :
    truthTable 4 =
      !![(1 : ℝ), 1, 1, 1, 1, 1, 1, 1;
         1, -1, 1, -1, 1, -1, 1, -1;
         1, 1, -1, -1, 1, 1, -1, -1;
         1, 1, 1, 1, -1, -1, -1, -1] := by
  ext i k; fin_cases i <;> fin_cases k <;> norm_num [truthTable_apply, testBit_eq_div_mod]

/-- Explicit $6 \times 8$ matrix form of $CT_4$. -/
theorem colPairwiseTruthTable_four_eq :
    colPairwiseTruthTable 4 =
      !![(1 : ℝ), -1, 1, -1, 1, -1, 1, -1;
         1, 1, -1, -1, 1, 1, -1, -1;
         1, -1, -1, 1, 1, -1, -1, 1;
         1, 1, 1, 1, -1, -1, -1, -1;
         1, -1, 1, -1, -1, 1, -1, 1;
         1, 1, -1, -1, -1, -1, 1, 1] := by
  have h0 : (0 : Fin 6) = pairIdx (0 : Fin 4) 1 (by decide) := Fin.ext (by simp)
  have h1 : (1 : Fin 6) = pairIdx (0 : Fin 4) 2 (by decide) := Fin.ext (by simp)
  have h2 : (2 : Fin 6) = pairIdx (1 : Fin 4) 2 (by decide) := Fin.ext (by simp)
  have h3 : (3 : Fin 6) = pairIdx (0 : Fin 4) 3 (by decide) := Fin.ext (by simp)
  have h4 : (4 : Fin 6) = pairIdx (1 : Fin 4) 3 (by decide) := Fin.ext (by simp)
  have h5 : (5 : Fin 6) = pairIdx (2 : Fin 4) 3 (by decide) := Fin.ext (by simp)
  ext q k
  fin_cases q
  · change colPairwiseTruthTable 4 0 k = _
    rw [h0, colPairwiseTruthTable_pairIdx]
    fin_cases k <;> norm_num [truthTable_apply, testBit_eq_div_mod]
  · change colPairwiseTruthTable 4 1 k = _
    rw [h1, colPairwiseTruthTable_pairIdx]
    fin_cases k <;> norm_num [truthTable_apply, testBit_eq_div_mod]
  · change colPairwiseTruthTable 4 2 k = _
    rw [h2, colPairwiseTruthTable_pairIdx]
    fin_cases k <;> norm_num [truthTable_apply, testBit_eq_div_mod]
  · change colPairwiseTruthTable 4 3 k = _
    rw [h3, colPairwiseTruthTable_pairIdx]
    fin_cases k <;> norm_num [truthTable_apply, testBit_eq_div_mod]
  · change colPairwiseTruthTable 4 4 k = _
    rw [h4, colPairwiseTruthTable_pairIdx]
    fin_cases k <;> norm_num [truthTable_apply, testBit_eq_div_mod]
  · change colPairwiseTruthTable 4 5 k = _
    rw [h5, colPairwiseTruthTable_pairIdx]
    fin_cases k <;> norm_num [truthTable_apply, testBit_eq_div_mod]

/-! ### 5. Row Formula, Block Recursion, and Sylvester Embedding of $CT_m$ -/

/-- Row `pairIdx i j hij` of `colPairwiseTruthTable m` is the coordinatewise product of rows `i`
and `j` of `truthTable m`. -/
theorem colPairwiseTruthTable_row_pairIdx (m : ℕ) {i j : Fin m} (hij : i < j) :
    colPairwiseTruthTable m (pairIdx i j hij) =
      fun k ↦ truthTable m i k * truthTable m j k := by
  ext k; exact colPairwiseTruthTable_pairIdx m hij k

/-- Every entry of `colPairwiseTruthTable m` is $1$ or $-1$. -/
theorem colPairwiseTruthTable_entry_eq_one_or_neg_one (m : ℕ)
    (q : Fin (m * (m - 1) / 2)) (k : Fin (2 ^ (m - 1))) :
    colPairwiseTruthTable m q k = 1 ∨ colPairwiseTruthTable m q k = -1 := by
  obtain ⟨⟨⟨i, j⟩, hij⟩, rfl⟩ := (upperTriangularEquiv m).surjective q
  rw [upperTriangularEquiv_apply, colPairwiseTruthTable_pairIdx]
  rcases truthTable_entry_eq_one_or_neg_one m i k with hi | hi <;>
    rcases truthTable_entry_eq_one_or_neg_one m j k with hj | hj <;>
    simp [hi, hj]

private lemma two_pow_sub_two_add_self {m : ℕ} (hm : 2 ≤ m) :
    2 ^ (m - 2) + 2 ^ (m - 2) = 2 ^ (m - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  exact two_pow_pred_add_self (Nat.succ_pos n)

/-- Top-left block of `colPairwiseTruthTable m` ($m \ge 2$): the first $(m - 1)(m - 2)/2$ rows on
the left half of columns equal `colPairwiseTruthTable (m - 1)`. -/
theorem colPairwiseTruthTable_top_left {m : ℕ} (hm : 2 ≤ m)
    (q : Fin ((m - 1) * (m - 2) / 2)) (k : Fin (2 ^ (m - 2))) :
    colPairwiseTruthTable m
      ⟨q.val, lt_of_lt_of_le q.isLt
        (Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega)))⟩
      ⟨k.val, lt_of_lt_of_le k.isLt (Nat.pow_le_pow_right (by omega) (by omega))⟩ =
      colPairwiseTruthTable (m - 1) q k := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  have hn1 : 0 < n + 1 := Nat.succ_pos n
  obtain ⟨⟨⟨i, j⟩, hij⟩, rfl⟩ := (upperTriangularEquiv (n + 1)).surjective q
  have hij' : i < j := hij
  have hcard : (n + 1) * n / 2 + (n + 1) = (n + 2) * (n + 1) / 2 :=
    tri_pred_add_pred (m := n + 2) (by omega)
  have hq_lt : (upperTriangularEquiv (n + 1) ⟨(i, j), hij⟩).val < (n + 1) * n / 2 :=
    (upperTriangularEquiv (n + 1) ⟨(i, j), hij⟩).isLt
  have hp : (⟨(upperTriangularEquiv (n + 1) ⟨(i, j), hij⟩).val, by omega⟩ :
      Fin ((n + 2) * (n + 1) / 2)) =
      pairIdx i.castSucc j.castSucc hij' :=
    Fin.ext (by dsimp only; rw [upperTriangularEquiv_apply i j hij']; simp)
  change colPairwiseTruthTable ((n + 1) + 1)
      ⟨(upperTriangularEquiv (n + 1) ⟨(i, j), hij⟩).val, _⟩ ⟨k.val, _⟩ =
      colPairwiseTruthTable (n + 1) (upperTriangularEquiv (n + 1) ⟨(i, j), hij⟩) k
  rw [hp, colPairwiseTruthTable_pairIdx, upperTriangularEquiv_apply, colPairwiseTruthTable_pairIdx,
    truthTable_succ_castSucc_left hn1 i k, truthTable_succ_castSucc_left hn1 j k]

/-- Top-right block of `colPairwiseTruthTable m` ($m \ge 2$): the first $(m - 1)(m - 2)/2$ rows on
the right half of columns also equal `colPairwiseTruthTable (m - 1)`. -/
theorem colPairwiseTruthTable_top_right {m : ℕ} (hm : 2 ≤ m)
    (q : Fin ((m - 1) * (m - 2) / 2)) (k : Fin (2 ^ (m - 2))) :
    colPairwiseTruthTable m
      ⟨q.val, lt_of_lt_of_le q.isLt
        (Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega)))⟩
      ⟨2 ^ (m - 2) + k.val, by
        obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
        have : k.val < 2 ^ n := k.isLt
        change 2 ^ n + k.val < 2 ^ (n + 1); rw [Nat.pow_succ]; omega⟩ =
      colPairwiseTruthTable (m - 1) q k := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  have hn1 : 0 < n + 1 := Nat.succ_pos n
  obtain ⟨⟨⟨i, j⟩, hij⟩, rfl⟩ := (upperTriangularEquiv (n + 1)).surjective q
  have hij' : i < j := hij
  have hcard : (n + 1) * n / 2 + (n + 1) = (n + 2) * (n + 1) / 2 :=
    tri_pred_add_pred (m := n + 2) (by omega)
  have hq_lt : (upperTriangularEquiv (n + 1) ⟨(i, j), hij⟩).val < (n + 1) * n / 2 :=
    (upperTriangularEquiv (n + 1) ⟨(i, j), hij⟩).isLt
  have hp : (⟨(upperTriangularEquiv (n + 1) ⟨(i, j), hij⟩).val, by omega⟩ :
      Fin ((n + 2) * (n + 1) / 2)) =
      pairIdx i.castSucc j.castSucc hij' :=
    Fin.ext (by dsimp only; rw [upperTriangularEquiv_apply i j hij']; simp)
  change colPairwiseTruthTable ((n + 1) + 1)
      ⟨(upperTriangularEquiv (n + 1) ⟨(i, j), hij⟩).val, _⟩ ⟨2 ^ ((n + 1) - 1) + k.val, _⟩ =
      colPairwiseTruthTable (n + 1) (upperTriangularEquiv (n + 1) ⟨(i, j), hij⟩) k
  rw [hp, colPairwiseTruthTable_pairIdx, upperTriangularEquiv_apply, colPairwiseTruthTable_pairIdx,
    truthTable_succ_castSucc_right hn1 i k, truthTable_succ_castSucc_right hn1 j k]

/-- Bottom-left block of `colPairwiseTruthTable m` ($m \ge 2$): the last $m - 1$ rows on the left
half of columns equal `truthTable (m - 1)`. -/
theorem colPairwiseTruthTable_bot_left {m : ℕ} (hm : 2 ≤ m)
    (i : Fin (m - 1)) (k : Fin (2 ^ (m - 2))) :
    colPairwiseTruthTable m
      ⟨(m - 1) * (m - 2) / 2 + i.val, by
        obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
        have : i.val < n + 1 := i.isLt
        change (n + 1) * n / 2 + i.val < (n + 2) * (n + 1) / 2
        rw [show (n + 2) * (n + 1) = (n + 1) * n + 2 * (n + 1) by ring,
          Nat.add_mul_div_left _ _ (by omega : 0 < 2)]; omega⟩
      ⟨k.val, lt_of_lt_of_le k.isLt (Nat.pow_le_pow_right (by omega) (by omega))⟩ =
      truthTable (m - 1) i k := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  have hn1 : 0 < n + 1 := Nat.succ_pos n
  have hcard : (n + 1) * n / 2 + (n + 1) = (n + 2) * (n + 1) / 2 :=
    tri_pred_add_pred (m := n + 2) (by omega)
  have hi_lt : i.val < n + 1 := i.isLt
  have hp : (⟨(n + 1) * n / 2 + i.val, by omega⟩ : Fin ((n + 2) * (n + 1) / 2)) =
      pairIdx i.castSucc (Fin.last (n + 1)) (Fin.castSucc_lt_last i) := Fin.ext (by simp)
  change colPairwiseTruthTable ((n + 1) + 1) ⟨(n + 1) * n / 2 + i.val, _⟩ ⟨k.val, _⟩ =
      truthTable (n + 1) i k
  rw [hp, colPairwiseTruthTable_pairIdx, truthTable_succ_castSucc_left hn1 i k,
    truthTable_succ_last_left hn1 k, mul_one]

/-- Bottom-right block of `colPairwiseTruthTable m` ($m \ge 2$): the last $m - 1$ rows on the right
half of columns equal `-truthTable (m - 1)`. -/
theorem colPairwiseTruthTable_bot_right {m : ℕ} (hm : 2 ≤ m)
    (i : Fin (m - 1)) (k : Fin (2 ^ (m - 2))) :
    colPairwiseTruthTable m
      ⟨(m - 1) * (m - 2) / 2 + i.val, by
        obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
        have : i.val < n + 1 := i.isLt
        change (n + 1) * n / 2 + i.val < (n + 2) * (n + 1) / 2
        rw [show (n + 2) * (n + 1) = (n + 1) * n + 2 * (n + 1) by ring,
          Nat.add_mul_div_left _ _ (by omega : 0 < 2)]; omega⟩
      ⟨2 ^ (m - 2) + k.val, by
        obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
        have : k.val < 2 ^ n := k.isLt
        change 2 ^ n + k.val < 2 ^ (n + 1); rw [Nat.pow_succ]; omega⟩ =
      -truthTable (m - 1) i k := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  have hn1 : 0 < n + 1 := Nat.succ_pos n
  have hcard : (n + 1) * n / 2 + (n + 1) = (n + 2) * (n + 1) / 2 :=
    tri_pred_add_pred (m := n + 2) (by omega)
  have hi_lt : i.val < n + 1 := i.isLt
  have hp : (⟨(n + 1) * n / 2 + i.val, by omega⟩ : Fin ((n + 2) * (n + 1) / 2)) =
      pairIdx i.castSucc (Fin.last (n + 1)) (Fin.castSucc_lt_last i) := Fin.ext (by simp)
  change colPairwiseTruthTable ((n + 1) + 1)
      ⟨(n + 1) * n / 2 + i.val, _⟩ ⟨2 ^ ((n + 1) - 1) + k.val, _⟩ =
      -truthTable (n + 1) i k
  rw [hp, colPairwiseTruthTable_pairIdx, truthTable_succ_castSucc_right hn1 i k,
    truthTable_succ_last_right hn1 k, mul_neg_one]

private lemma two_pow_pred_pred_add_self {m : ℕ} (hm : 2 ≤ m) :
    2 ^ (m - 1 - 1) + 2 ^ (m - 1 - 1) = 2 ^ (m - 1) :=
  two_pow_pred_add_self (by omega : 0 < m - 1)

/-- Full $2 \times 2$ block-matrix recursion for `colPairwiseTruthTable m` ($m \ge 2$, covering in
particular $m > 2$): the top rows are $(r_q, r_q)$ for rows $r_q$ of $CT_{m-1}$ and the bottom rows
are $(r'_i, -r'_i)$ for rows $r'_i$ of $T_{m-1}$. -/
theorem colPairwiseTruthTable_eq_fromBlocks {m : ℕ} (hm : 2 ≤ m) :
    colPairwiseTruthTable m =
      Matrix.reindex
        (finSumFinEquiv.trans (finCongr (by
          obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
          change (n + 1) * n / 2 + (n + 1) = (n + 2) * (n + 1) / 2
          rw [show (n + 2) * (n + 1) = (n + 1) * n + 2 * (n + 1) by ring,
            Nat.add_mul_div_left _ _ (by omega : 0 < 2)])))
        (finSumFinEquiv.trans (finCongr (by
          obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
          change 2 ^ n + 2 ^ n = 2 ^ (n + 1); simp [Nat.pow_succ]; ring)))
        (Matrix.fromBlocks
          (colPairwiseTruthTable (m - 1)) (colPairwiseTruthTable (m - 1))
          (truthTable (m - 1)) (-truthTable (m - 1))) := by
  let er := finSumFinEquiv.trans (finCongr (tri_pred_add_pred (by omega : 1 ≤ m)))
  let ec := finSumFinEquiv.trans (finCongr (two_pow_pred_pred_add_self hm))
  have hsub : 2 ^ (m - 1 - 1) = 2 ^ (m - 2) := congrArg (2 ^ ·) (by omega)
  have hrl : ∀ q : Fin ((m - 1) * (m - 2) / 2),
      er (Sum.inl q) = ⟨q.val, by have := tri_pred_add_pred (by omega : 1 ≤ m); omega⟩ :=
    fun q ↦ Fin.ext (by simp [er, finSumFinEquiv_apply_left])
  have hrr : ∀ i : Fin (m - 1),
      er (Sum.inr i) =
        ⟨(m - 1) * (m - 2) / 2 + i.val,
          by have := tri_pred_add_pred (by omega : 1 ≤ m); omega⟩ :=
    fun i ↦ Fin.ext (by simp [er, finSumFinEquiv_apply_right])
  have hcl : ∀ k : Fin (2 ^ (m - 1 - 1)),
      ec (Sum.inl k) = ⟨k.val, by have := two_pow_sub_two_add_self hm; omega⟩ :=
    fun k ↦ Fin.ext (by simp [ec, finSumFinEquiv_apply_left])
  have hcr : ∀ k : Fin (2 ^ (m - 1 - 1)),
      ec (Sum.inr k) = ⟨2 ^ (m - 2) + k.val, by have := two_pow_sub_two_add_self hm; omega⟩ :=
    fun k ↦ Fin.ext (by simp [ec, finSumFinEquiv_apply_right, hsub, Nat.add_comm])
  ext r c
  obtain ⟨sr, rfl⟩ := er.surjective r
  obtain ⟨sc, rfl⟩ := ec.surjective c
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, er.symm_apply_apply, ec.symm_apply_apply]
  rcases sr with q | i <;> rcases sc with k | k
  · rw [hrl, hcl]; exact colPairwiseTruthTable_top_left hm q k
  · rw [hrl, hcr]; exact colPairwiseTruthTable_top_right hm q k
  · rw [hrr, hcl]; exact colPairwiseTruthTable_bot_left hm i k
  · rw [hrr, hcr]; simpa using colPairwiseTruthTable_bot_right hm i k

/-- Block-matrix recursion for `colPairwiseTruthTable m` in the strict regime $m > 2$ where both
the top `colPairwiseTruthTable (m - 1)` block and bottom `truthTable (m - 1)` block are
non-empty. -/
theorem colPairwiseTruthTable_eq_fromBlocks_of_gt_two {m : ℕ} (hm : 2 < m) :
    colPairwiseTruthTable m =
      Matrix.reindex
        (finSumFinEquiv.trans (finCongr (by
          obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
          change (n + 1) * n / 2 + (n + 1) = (n + 2) * (n + 1) / 2
          rw [show (n + 2) * (n + 1) = (n + 1) * n + 2 * (n + 1) by ring,
            Nat.add_mul_div_left _ _ (by omega : 0 < 2)])))
        (finSumFinEquiv.trans (finCongr (by
          obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
          change 2 ^ n + 2 ^ n = 2 ^ (n + 1); simp [Nat.pow_succ]; ring)))
        (Matrix.fromBlocks
          (colPairwiseTruthTable (m - 1)) (colPairwiseTruthTable (m - 1))
          (truthTable (m - 1)) (-truthTable (m - 1))) :=
  colPairwiseTruthTable_eq_fromBlocks (Nat.le_of_lt hm)

/-- Row index in `Fin (2 ^ (m - 1))` embedding row `q` of `colPairwiseTruthTable m` into
`Matrix.sylvesterMatrix (m - 1)`: for `q = pairIdx i j hij`, equal to
`(truthTableRowIndex m i).val + (truthTableRowIndex m j).val` (namely $2^{j - 1}$ when $i = 0$
and $2^{i - 1} + 2^{j - 1}$ when $0 < i < j$). -/
noncomputable def ctRowIndex (m : ℕ) (q : Fin (m * (m - 1) / 2)) : Fin (2 ^ (m - 1)) :=
  let p := (upperTriangularEquiv m).symm q
  ⟨(truthTableRowIndex m p.1.1).val + (truthTableRowIndex m p.1.2).val, by
    have hij : p.1.1 < p.1.2 := p.2
    have hj_pos : p.1.2.val ≠ 0 := by omega
    have hj_lt : p.1.2.val ≤ m - 1 := by omega
    have hi_bound : (truthTableRowIndex m p.1.1).val < 2 ^ (p.1.2.val - 1) := by
      rw [val_truthTableRowIndex]
      split_ifs
      · exact Nat.two_pow_pos _
      · exact Nat.pow_lt_pow_right (by omega) (by omega)
    have hj_val : (truthTableRowIndex m p.1.2).val = 2 ^ (p.1.2.val - 1) := by
      simp [val_truthTableRowIndex, hj_pos]
    have hdouble : 2 ^ (p.1.2.val - 1) + 2 ^ (p.1.2.val - 1) = 2 ^ p.1.2.val :=
      two_pow_pred_add_self (by omega)
    have hpow_le : 2 ^ p.1.2.val ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by omega) hj_lt
    omega⟩

lemma ctRowIndex_def (m : ℕ) (q : Fin (m * (m - 1) / 2)) :
    (ctRowIndex m q).val =
      (truthTableRowIndex m ((upperTriangularEquiv m).symm q).1.1).val +
        (truthTableRowIndex m ((upperTriangularEquiv m).symm q).1.2).val := by
  rfl

@[simp, grind =]
theorem val_ctRowIndex_pairIdx {m : ℕ} (i j : Fin m) (hij : i < j) :
    (ctRowIndex m (pairIdx i j hij)).val =
      (if i.val = 0 then 0 else 2 ^ (i.val - 1)) + 2 ^ (j.val - 1) := by
  have hj_ne : j.val ≠ 0 := by omega
  simp [ctRowIndex_def, hj_ne]

/-- Every row index in `ctRowIndex m` is strictly positive, so the initial all-ones row of
`Matrix.sylvesterMatrix (m - 1)` never appears in `colPairwiseTruthTable m`. -/
theorem ctRowIndex_pos {m : ℕ} (q : Fin (m * (m - 1) / 2)) : 0 < (ctRowIndex m q).val := by
  obtain ⟨⟨⟨i, j⟩, hij⟩, rfl⟩ := (upperTriangularEquiv m).surjective q
  change i < j at hij
  rw [upperTriangularEquiv_apply, val_ctRowIndex_pairIdx]
  have : 0 < 2 ^ (j.val - 1) := Nat.two_pow_pos _
  omega

/-- Distinct row indices of `colPairwiseTruthTable m` map to distinct Sylvester row indices. -/
theorem ctRowIndex_injective (m : ℕ) : Function.Injective (ctRowIndex m) := by
  intro q₁ q₂ heq
  obtain ⟨⟨⟨i₁, j₁⟩, h₁⟩, rfl⟩ := (upperTriangularEquiv m).surjective q₁
  obtain ⟨⟨⟨i₂, j₂⟩, h₂⟩, rfl⟩ := (upperTriangularEquiv m).surjective q₂
  change i₁ < j₁ at h₁
  change i₂ < j₂ at h₂
  simp only [upperTriangularEquiv_apply] at heq ⊢
  have hval := congrArg Fin.val heq
  have hbound : ∀ {i j : Fin m}, i < j →
      (if i.val = 0 then 0 else 2 ^ (i.val - 1)) < 2 ^ (j.val - 1) := by
    intro i j hij
    split_ifs
    · exact Nat.two_pow_pos _
    · exact Nat.pow_lt_pow_right (by omega) (by omega)
  have hj_eq : j₁ = j₂ := by
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · exfalso
      have hb₁ := hbound h₁
      have hd : 2 ^ (j₁.val - 1) + 2 ^ (j₁.val - 1) = 2 ^ j₁.val :=
        two_pow_pred_add_self (by omega)
      have hle : 2 ^ j₁.val ≤ 2 ^ (j₂.val - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      rw [val_ctRowIndex_pairIdx, val_ctRowIndex_pairIdx] at hval
      omega
    · rfl
    · exfalso
      have hb₂ := hbound h₂
      have hd : 2 ^ (j₂.val - 1) + 2 ^ (j₂.val - 1) = 2 ^ j₂.val :=
        two_pow_pred_add_self (by omega)
      have hle : 2 ^ j₂.val ≤ 2 ^ (j₁.val - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      rw [val_ctRowIndex_pairIdx, val_ctRowIndex_pairIdx] at hval
      omega
  subst hj_eq
  rw [val_ctRowIndex_pairIdx, val_ctRowIndex_pairIdx] at hval
  have hi_val : (truthTableRowIndex m i₁).val = (truthTableRowIndex m i₂).val := by
    rw [val_truthTableRowIndex, val_truthTableRowIndex]
    exact Nat.add_right_cancel hval
  have hi_eq : i₁ = i₂ := truthTableRowIndex_injective m (Fin.ext hi_val)
  subst hi_eq
  rfl

/-- Every row of `colPairwiseTruthTable m` equals row `ctRowIndex m q` of
`Matrix.sylvesterMatrix (m - 1)`. -/
theorem colPairwiseTruthTable_row_eq_sylvesterMatrix_row (m : ℕ)
    (q : Fin (m * (m - 1) / 2)) :
    colPairwiseTruthTable m q = Matrix.sylvesterMatrix (m - 1) (ctRowIndex m q) := by
  obtain ⟨⟨⟨i, j⟩, hij⟩, rfl⟩ := (upperTriangularEquiv m).surjective q
  change i < j at hij
  rw [upperTriangularEquiv_apply, colPairwiseTruthTable_row_pairIdx]
  ext k
  rw [congrFun (truthTable_row_eq_sylvesterMatrix_row m i) k,
    congrFun (truthTable_row_eq_sylvesterMatrix_row m j) k,
    sylvesterMatrix_apply_testBit, sylvesterMatrix_apply_testBit, sylvesterMatrix_apply_testBit,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  have ha_lt : (truthTableRowIndex m i).val < 2 ^ (j.val - 1) := by
    rw [val_truthTableRowIndex]
    split_ifs
    · exact Nat.two_pow_pos _
    · exact Nat.pow_lt_pow_right (by omega) (by omega)
  have hct_eq : (ctRowIndex m (pairIdx i j hij)).val =
      2 ^ (j.val - 1) + (truthTableRowIndex m i).val := by
    rw [val_ctRowIndex_pairIdx, val_truthTableRowIndex, Nat.add_comm]
  have hj_val : (truthTableRowIndex m j).val = 2 ^ (j.val - 1) := by
    have : j.val ≠ 0 := by omega
    simp [val_truthTableRowIndex, this]
  rw [hct_eq, hj_val, testBit_two_pow_add ha_lt r, testBit_two_pow_eq (j.val - 1) r]
  by_cases hr : r = j.val - 1
  · subst hr
    have hbit : (truthTableRowIndex m i).val.testBit (j.val - 1) = false :=
      Nat.testBit_lt_two_pow ha_lt
    rw [hbit]
    simp
  · simp [hr]

/-- The set $R_m$ of rows of $CT_m$ is contained in the row set of $H_{2^{m-1}}$. -/
theorem ctRows_subset_sylvesterRows (m : ℕ) : ctRows m ⊆ sylvesterRows (m - 1) := by
  intro r hr
  rw [mem_ctRows_iff] at hr
  obtain ⟨q, rfl⟩ := hr
  rw [mem_sylvesterRows_iff]
  exact ⟨ctRowIndex m q, (colPairwiseTruthTable_row_eq_sylvesterMatrix_row m q).symm⟩

/-! ### 6. Column-Permutation Equivariance -/

/-- Reindexing columns of a matrix commutes with `colPairwiseMatrix`. -/
theorem colPairwiseMatrix_submatrix_cols {m n n' : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (σ : Fin n' → Fin n) :
    colPairwiseMatrix (A.submatrix id σ) = (colPairwiseMatrix A).submatrix id σ := by
  ext q k
  simp [colPairwiseMatrix_apply]

/-- Permuting the columns of `truthTable m` by $\sigma$ permutes the corresponding rows of
`Matrix.sylvesterMatrix (m - 1)` in the exact same manner. -/
theorem truthTable_submatrix_perm_row (m : ℕ) (σ : Equiv.Perm (Fin (2 ^ (m - 1)))) (i : Fin m) :
    ((truthTable m).submatrix id σ) i =
      ((Matrix.sylvesterMatrix (m - 1)).submatrix id σ) (truthTableRowIndex m i) := by
  ext k
  simpa using congrFun (truthTable_row_eq_sylvesterMatrix_row m i) (σ k)

/-- Permuting the columns of `truthTable m` by $\sigma$ permutes the Column Pairwise Product rows in
`Matrix.sylvesterMatrix (m - 1)` by $\sigma$ in the exact same manner. -/
theorem colPairwiseMatrix_truthTable_submatrix_perm_row (m : ℕ)
    (σ : Equiv.Perm (Fin (2 ^ (m - 1)))) (q : Fin (m * (m - 1) / 2)) :
    colPairwiseMatrix ((truthTable m).submatrix id σ) q =
      ((Matrix.sylvesterMatrix (m - 1)).submatrix id σ) (ctRowIndex m q) := by
  rw [colPairwiseMatrix_submatrix_cols]
  ext k
  simpa [colPairwiseTruthTable_def] using
    congrFun (colPairwiseTruthTable_row_eq_sylvesterMatrix_row m q) (σ k)

/-! ### 7. Orthogonal Decomposition $R_m \sqcup RC_m$ and Span of $RC_m$ -/

/-- The partition $R_m \cup RC_m$ recovers all rows of $H_{2^{m-1}}$. -/
theorem ctRows_union_ctComplementRows (m : ℕ) :
    ctRows m ∪ ctComplementRows m = sylvesterRows (m - 1) := by
  rw [ctComplementRows_def]
  exact Set.union_sdiff_cancel (ctRows_subset_sylvesterRows m)

/-- The sets $R_m$ and $RC_m$ are disjoint. -/
theorem disjoint_ctRows_ctComplementRows (m : ℕ) :
    Disjoint (ctRows m) (ctComplementRows m) := by
  rw [ctComplementRows_def]
  exact disjoint_sdiff_self_right

/-- Every row in $R_m$ is orthogonal to every row in $RC_m$. -/
theorem dotProduct_eq_zero_of_mem_ctRows_of_mem_ctComplementRows {m : ℕ}
    {r c : Fin (2 ^ (m - 1)) → ℝ} (hr : r ∈ ctRows m) (hc : c ∈ ctComplementRows m) :
    dotProduct r c = 0 := by
  have hrs := ctRows_subset_sylvesterRows m hr
  rw [mem_sylvesterRows_iff] at hrs
  obtain ⟨i₁, rfl⟩ := hrs
  rw [mem_ctComplementRows_iff, mem_sylvesterRows_iff] at hc
  obtain ⟨⟨i₂, rfl⟩, hnot⟩ := hc
  have hne : i₁ ≠ i₂ := fun h ↦ hnot (h ▸ hr)
  simp [dotProduct_sylvesterMatrix_row, hne]

/-- The all-ones vector in $\mathbb{R}^{2^{m-1}}$ belongs to $RC_m$. -/
theorem ones_mem_ctComplementRows (m : ℕ) :
    (fun _ : Fin (2 ^ (m - 1)) ↦ (1 : ℝ)) ∈ ctComplementRows m := by
  rw [mem_ctComplementRows_iff, mem_sylvesterRows_iff, mem_ctRows_iff]
  refine ⟨⟨0, sylvesterMatrix_zero_row (m - 1)⟩, ?_⟩
  rintro ⟨q, hq⟩
  rw [colPairwiseTruthTable_row_eq_sylvesterMatrix_row m q,
    ← sylvesterMatrix_zero_row (m - 1)] at hq
  have heq := sylvesterMatrix_row_injective (m - 1) hq
  exact Nat.ne_of_gt (ctRowIndex_pos q) (congrArg Fin.val heq)

/-- The all-ones vector is orthogonal to every row of `colPairwiseTruthTable m`. -/
theorem dotProduct_ones_colPairwiseTruthTable (m : ℕ) (q : Fin (m * (m - 1) / 2)) :
    dotProduct (fun _ ↦ (1 : ℝ)) (colPairwiseTruthTable m q) = 0 := by
  rw [dotProduct_comm]
  exact dotProduct_eq_zero_of_mem_ctRows_of_mem_ctComplementRows (mem_ctRows_iff.mpr ⟨q, rfl⟩)
    (ones_mem_ctComplementRows m)

/-- Inner products among rows of `colPairwiseTruthTable m`: equal to $2^{m-1}$ on the diagonal and
$0$ off the diagonal. -/
theorem dotProduct_colPairwiseTruthTable_row (m : ℕ) (p q : Fin (m * (m - 1) / 2)) :
    dotProduct (colPairwiseTruthTable m p) (colPairwiseTruthTable m q) =
      if p = q then (2 ^ (m - 1) : ℝ) else 0 := by
  rw [colPairwiseTruthTable_row_eq_sylvesterMatrix_row,
    colPairwiseTruthTable_row_eq_sylvesterMatrix_row, dotProduct_sylvesterMatrix_row]
  simp [(ctRowIndex_injective m).eq_iff]

/-- Walsh--Hadamard orthogonal expansion of any vector $v \in \mathbb{R}^{2^k}$ along the rows of
`Matrix.sylvesterMatrix k`. -/
theorem eq_sum_sylvesterMatrix_row (k : ℕ) (v : Fin (2 ^ k) → ℝ) :
    v = ∑ idx : Fin (2 ^ k),
      (dotProduct v (Matrix.sylvesterMatrix k idx) / (2 ^ k : ℝ)) •
        Matrix.sylvesterMatrix k idx := by
  let H : Fin (2 ^ k) → Fin (2 ^ k) → ℝ := fun idx l ↦ Matrix.sylvesterMatrix k idx l
  ext j
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, dotProduct]
  change v j = ∑ idx : Fin (2 ^ k), ((∑ l : Fin (2 ^ k), v l * H idx l) / (2 ^ k : ℝ)) * H idx j
  have hsum :
      (∑ idx : Fin (2 ^ k), (∑ l : Fin (2 ^ k), v l * H idx l) * H idx j) =
      ∑ l : Fin (2 ^ k), v l * (∑ idx : Fin (2 ^ k), H l idx * H idx j) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun idx _ ↦ ?_
    have hsymm : H idx l = H l idx := by
      simpa [H, Matrix.transpose_apply] using
        (congrFun (congrFun (Matrix.isSymm_sylvesterMatrix k) idx) l).symm
    rw [hsymm]
    ring
  have hdiv :
      (∑ idx : Fin (2 ^ k), ((∑ l : Fin (2 ^ k), v l * H idx l) / (2 ^ k : ℝ)) * H idx j) =
      (∑ idx : Fin (2 ^ k), (∑ l : Fin (2 ^ k), v l * H idx l) * H idx j) / (2 ^ k : ℝ) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ ↦ div_mul_eq_mul_div _ _ _
  rw [hdiv, hsum]
  have hmul : ∀ l : Fin (2 ^ k),
      (∑ idx : Fin (2 ^ k), H l idx * H idx j) = if l = j then (2 ^ k : ℝ) else 0 := by
    intro l
    have h := congrFun (congrFun (Matrix.sylvesterMatrix_mul_self k) l) j
    simpa [H, Matrix.mul_apply, Matrix.one_apply] using h
  simp only [hmul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hne : (2 : ℝ) ^ k ≠ 0 := by positivity
  exact (mul_div_cancel_right₀ (v j) hne).symm

/-- The rows of `Matrix.sylvesterMatrix k` are linearly independent over $\mathbb{R}$. -/
theorem linearIndependent_sylvesterMatrix_row (k : ℕ) :
    LinearIndependent ℝ (fun i ↦ Matrix.sylvesterMatrix k i) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc idx
  have hdot : dotProduct (∑ i : Fin (2 ^ k), c i • Matrix.sylvesterMatrix k i)
      (Matrix.sylvesterMatrix k idx) = 0 := by
    rw [hc, zero_dotProduct]
  simp only [sum_dotProduct, smul_dotProduct, dotProduct_sylvesterMatrix_row, smul_eq_mul,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hdot
  exact (mul_eq_zero.mp hdot).resolve_right (by positivity)

/-- The rows of `Matrix.sylvesterMatrix k` span $\mathbb{R}^{2^k}$. -/
theorem span_sylvesterRows_eq_top (k : ℕ) : Submodule.span ℝ (sylvesterRows k) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  rw [eq_sum_sylvesterMatrix_row k v]
  refine Submodule.sum_mem _ fun idx _ ↦ Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span (mem_sylvesterRows_iff.mpr ⟨idx, rfl⟩)

/-- The union $R_m \cup RC_m$ spans $\mathbb{R}^{2^{m-1}}$. -/
theorem span_ctRows_union_ctComplementRows_eq_top (m : ℕ) :
    Submodule.span ℝ (ctRows m ∪ ctComplementRows m) = ⊤ := by
  rw [ctRows_union_ctComplementRows, span_sylvesterRows_eq_top]

/-- Orthogonal-complement characterization of $\mathrm{span}_{\mathbb{R}}(RC_m)$: a vector
$v \in \mathbb{R}^{2^{m-1}}$ lies in the span of $RC_m$ if and only if $v$ is orthogonal to every
row of `colPairwiseTruthTable m`. -/
theorem mem_span_ctComplementRows_iff {m : ℕ} {v : Fin (2 ^ (m - 1)) → ℝ} :
    v ∈ Submodule.span ℝ (ctComplementRows m) ↔
      ∀ q : Fin (m * (m - 1) / 2), dotProduct v (colPairwiseTruthTable m q) = 0 := by
  constructor
  · intro hv q
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · intro c hc
      rw [dotProduct_comm]
      exact dotProduct_eq_zero_of_mem_ctRows_of_mem_ctComplementRows (mem_ctRows_iff.mpr ⟨q, rfl⟩)
        hc
    · simp
    · intro x y _ _ hx hy
      rw [add_dotProduct, hx, hy, add_zero]
    · intro a x _ hx
      rw [smul_dotProduct, smul_eq_mul, hx, mul_zero]
  · intro hortho
    rw [eq_sum_sylvesterMatrix_row (m - 1) v]
    refine Submodule.sum_mem _ fun idx _ ↦ ?_
    by_cases hct : Matrix.sylvesterMatrix (m - 1) idx ∈ ctRows m
    · rw [mem_ctRows_iff] at hct
      obtain ⟨q, hq⟩ := hct
      rw [← hq, hortho q, zero_div, zero_smul]
      exact Submodule.zero_mem _
    · refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact mem_ctComplementRows_iff.mpr ⟨mem_sylvesterRows_iff.mpr ⟨idx, rfl⟩, hct⟩

end Papers.arxiv_2303_12713

end
