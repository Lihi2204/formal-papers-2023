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

public import PaperLib.LinearAlgebra.Matrix.ApproximateRankBounds
public import PaperLib.LinearAlgebra.Matrix.HadamardMatrix.Conjecture

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Definitions for Equal-Modulus-Column Real Matrices (`arXiv:2303.12713v1`)

This module introduces the foundational index bijections, matrix operations, truth-table matrices,
Sylvester row partitions, partial Hadamard matrices, $m$-Hadamardesque matrices, and Column
Representation Vectors studied in Sara Botelho-Andrade, Peter G. Casazza, Desai Cheng, Tin Tran,
and Janet Tremain, *Real matrices whose columns have equal modulus coordinates*
(`arXiv:2303.12713v1`), built on canonical `Matrix.IsHadamard`, `Matrix.kronecker`,
`Matrix.sylvesterMatrix`, `PaperLib.Matrix.ExistsHadamard`, and `PaperLib.Matrix.HadamardConjecture`
carriers.

## Main declarations

- `Papers.arxiv_2303_12713.existsHadamard_iff`,
  `Papers.arxiv_2303_12713.hadamardConjecture_iff`: unfolding equivalences for
  `PaperLib.Matrix.ExistsHadamard` and `PaperLib.Matrix.HadamardConjecture`.
- `Papers.arxiv_2303_12713.IsPartialHadamard`: $m \times n$ matrices with entries in $\{\pm 1\}$
  and pairwise orthogonal rows.
- `Papers.arxiv_2303_12713.pairIdx`, `Papers.arxiv_2303_12713.upperTriangularEquiv`:
  co-lexicographic bijection between strict upper-triangular row pairs $(i, j)$ with $i < j$ in
  `Fin m` and `Fin (m * (m - 1) / 2)` via $(i, j) \mapsto j(j - 1)/2 + i$ (corresponding to
  $1$-indexed $(r_j - 1)(r_j - 2)/2 + r_i$).
- `Papers.arxiv_2303_12713.colPairwiseProduct`, `Papers.arxiv_2303_12713.colPairwiseMatrix`,
  `Papers.arxiv_2303_12713.rowPairwiseDotProduct`: the Column Pairwise Product vector in
  $\mathbb{R}^{m(m-1)/2}$, the matrix of Column Pairwise Products of columns, and the vector of
  strict upper-triangular row dot products.
- `Papers.arxiv_2303_12713.truthTable`, `Papers.arxiv_2303_12713.colPairwiseTruthTable`:
  the $m \times 2^{m-1}$ truth-table matrix $T_m$ of $(1, \pm 1, \ldots, \pm 1)^{\top}$ columns and
  its $\frac{m(m-1)}{2} \times 2^{m-1}$ Column Pairwise Product matrix $CT_m$.
- `Papers.arxiv_2303_12713.sylvesterRows`, `Papers.arxiv_2303_12713.ctRows`,
  `Papers.arxiv_2303_12713.ctComplementRows`: the row sets of $H_{2^{m-1}}$, $R_m$ (rows of
  $CT_m$), and $RC_m$ (rows of $H_{2^{m-1}}$ not in $R_m$).
- `Papers.arxiv_2303_12713.IsHadamardesque`, `Papers.arxiv_2303_12713.colRepVec`:
  $m$-Hadamardesque matrices whose columns are positive scalar multiples of columns of $T_m$, and
  their Column Representation Vector in $\mathbb{R}^{2^{m-1}}$.

## Source correspondence

- `main.tex` (L93–L96, L104–L106, L135–L143, L170):
  canonical `Matrix.IsHadamard`, `PaperLib.Matrix.HadamardConjecture`, `Matrix.kronecker`, and
  `IsPartialHadamard`.
- `main.tex` (L206–L231):
  `pairIdx`, `upperTriangularEquiv`, `colPairwiseProduct`, `colPairwiseMatrix`,
  `rowPairwiseDotProduct`.
- `main.tex` (L244–L295, L446–L450):
  `truthTable`, `colPairwiseTruthTable`, `sylvesterRows`, `ctRows`, `ctComplementRows`.
- `main.tex` (Definition 2.14 at L466–L469, Definition 2.15 at L479–L483):
  `IsHadamardesque`, `colRepVec`.

## Formalization Notes

None in this module (see `Classification.lean` and `README.md#formalization-notes` for first-row
normalization and repeated-column notes on Section 2.2).
-/

public section

namespace Papers.arxiv_2303_12713

/-- Unfolding characterization of `PaperLib.Matrix.ExistsHadamard`. -/
theorem existsHadamard_iff {n : ℕ} :
    PaperLib.Matrix.ExistsHadamard n ↔ ∃ H : Matrix (Fin n) (Fin n) ℝ, H.IsHadamard :=
  PaperLib.Matrix.existsHadamard_iff n

/-- Unfolding characterization of `PaperLib.Matrix.HadamardConjecture`. -/
theorem hadamardConjecture_iff :
    PaperLib.Matrix.HadamardConjecture ↔
      ∀ n : ℕ, 0 < n → PaperLib.Matrix.ExistsHadamard (4 * n) :=
  PaperLib.Matrix.hadamardConjecture_iff

/-! ### 1. Partial Hadamard Matrices -/

/-- An $m \times n$ real matrix is a **partial Hadamard matrix** if all of its entries belong to
$\{1, -1\}$ and its rows are pairwise orthogonal with respect to the standard dot product. -/
def IsPartialHadamard {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  (∀ i j, M i j = 1 ∨ M i j = -1) ∧
    Pairwise fun i₁ i₂ : Fin m ↦ dotProduct (M i₁) (M i₂) = 0

lemma isPartialHadamard_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    IsPartialHadamard M =
      ((∀ i j, M i j = 1 ∨ M i j = -1) ∧
        Pairwise fun i₁ i₂ : Fin m ↦ dotProduct (M i₁) (M i₂) = 0) := by
  rfl

@[grind =]
theorem isPartialHadamard_iff {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} :
    IsPartialHadamard M ↔
      (∀ i j, M i j = 1 ∨ M i j = -1) ∧
        Pairwise fun i₁ i₂ : Fin m ↦ dotProduct (M i₁) (M i₂) = 0 :=
  Iff.rfl

/-! ### 2. Co-Lexicographic Upper-Triangular Pair Indexing -/

private lemma tri_succ (k : ℕ) : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
  induction k with
  | zero => rfl
  | succ n ih =>
    have hmul : (n + 2) * (n + 1) = (n + 1) * n + 2 * (n + 1) := by ring
    simp only [Nat.add_sub_cancel]
    rw [hmul, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]

private lemma tri_mono {a b : ℕ} (hab : a ≤ b) : a * (a - 1) / 2 ≤ b * (b - 1) / 2 := by
  induction hab with
  | refl => exact le_rfl
  | @step k hle ih =>
    calc
      a * (a - 1) / 2 ≤ k * (k - 1) / 2 := ih
      _ ≤ k * (k - 1) / 2 + k := Nat.le_add_right _ _
      _ = (k + 1) * k / 2 := (tri_succ k).symm

private lemma tri_add_lt {i j m : ℕ} (hij : i < j) (hjm : j < m) :
    j * (j - 1) / 2 + i < m * (m - 1) / 2 := by
  calc
    j * (j - 1) / 2 + i < j * (j - 1) / 2 + j := Nat.add_lt_add_left hij _
    _ = (j + 1) * j / 2 := (tri_succ j).symm
    _ ≤ m * (m - 1) / 2 := by
      have hle : j + 1 ≤ m := hjm
      simpa using tri_mono hle

private lemma sum_fin_val (m : ℕ) : ∑ j : Fin m, j.val = m * (m - 1) / 2 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel]
    rw [ih, tri_succ k]

private lemma card_upperTriangular (m : ℕ) :
    Fintype.card { p : Fin m × Fin m // p.1 < p.2 } = m * (m - 1) / 2 := by
  rw [← sum_fin_val m]
  have heq :
      Fintype.card { p : Fin m × Fin m // p.1 < p.2 } =
        Fintype.card ((j : Fin m) × { i : Fin m // i < j }) := by
    refine Fintype.card_congr ?_
    exact
      { toFun := fun ⟨⟨i, j⟩, hij⟩ ↦ ⟨j, ⟨i, hij⟩⟩
        invFun := fun ⟨j, ⟨i, hij⟩⟩ ↦ ⟨⟨i, j⟩, hij⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
  rw [heq, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfin : Fintype.card { i : Fin m // i < j } = Fintype.card (Fin j.val) := by
    refine Fintype.card_congr ?_
    exact
      { toFun := fun ⟨i, hij⟩ ↦ ⟨i.val, hij⟩
        invFun := fun ⟨k, hk⟩ ↦ ⟨⟨k, Nat.lt_trans hk j.isLt⟩, hk⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [hfin, Fintype.card_fin]

/-- The $0$-indexed co-lexicographic index $j(j - 1)/2 + i \in \mathrm{Fin}(m(m - 1)/2)$ attached to
a strict pair $i < j$ in $\mathrm{Fin}\,m$, matching the $1$-indexed formula
$\frac{(r_j - 1)(r_j - 2)}{2} + r_i$ for $r_i = i + 1$ and $r_j = j + 1$. -/
def pairIdx {m : ℕ} (i j : Fin m) (hij : i < j) : Fin (m * (m - 1) / 2) :=
  ⟨j.val * (j.val - 1) / 2 + i.val, tri_add_lt hij j.isLt⟩

lemma pairIdx_def {m : ℕ} (i j : Fin m) (hij : i < j)
    (h : j.val * (j.val - 1) / 2 + i.val < m * (m - 1) / 2) :
    pairIdx i j hij = ⟨j.val * (j.val - 1) / 2 + i.val, h⟩ := by
  rfl

@[simp, grind =]
theorem val_pairIdx {m : ℕ} (i j : Fin m) (hij : i < j) :
    (pairIdx i j hij).val = j.val * (j.val - 1) / 2 + i.val := by
  rfl

/-- One-indexed compatibility formula for `pairIdx`: writing $r_i = i + 1$ and $r_j = j + 1$,
the $1$-based position `(pairIdx i j hij).val + 1` equals $(r_j - 1)(r_j - 2)/2 + r_i$. -/
theorem pairIdx_one_indexed {m : ℕ} (i j : Fin m) (hij : i < j) :
    (pairIdx i j hij).val + 1 =
      ((j.val + 1 - 1) * (j.val + 1 - 2)) / 2 + (i.val + 1) := by
  have hj : 1 ≤ j.val := Nat.one_le_of_lt hij
  have hsub : j.val + 1 - 2 = j.val - 1 := by omega
  simp [val_pairIdx, hsub, Nat.add_assoc]

private lemma pairIdx_injective (m : ℕ) :
    Function.Injective fun p : { p : Fin m × Fin m // p.1 < p.2 } ↦
      pairIdx p.1.1 p.1.2 p.2 := by
  rintro ⟨⟨i₁, j₁⟩, h₁⟩ ⟨⟨i₂, j₂⟩, h₂⟩ heq
  have hval : j₁.val * (j₁.val - 1) / 2 + i₁.val = j₂.val * (j₂.val - 1) / 2 + i₂.val :=
    congrArg Fin.val heq
  have hj_eq : j₁ = j₂ := by
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · exfalso
      have hbound : j₁.val * (j₁.val - 1) / 2 + i₁.val < j₂.val * (j₂.val - 1) / 2 := by
        calc
          j₁.val * (j₁.val - 1) / 2 + i₁.val < j₁.val * (j₁.val - 1) / 2 + j₁.val :=
            Nat.add_lt_add_left h₁ _
          _ = (j₁.val + 1) * j₁.val / 2 := (tri_succ j₁.val).symm
          _ ≤ j₂.val * (j₂.val - 1) / 2 := by
            have hle : j₁.val + 1 ≤ j₂.val := hlt
            simpa using tri_mono hle
      omega
    · rfl
    · exfalso
      have hbound : j₂.val * (j₂.val - 1) / 2 + i₂.val < j₁.val * (j₁.val - 1) / 2 := by
        calc
          j₂.val * (j₂.val - 1) / 2 + i₂.val < j₂.val * (j₂.val - 1) / 2 + j₂.val :=
            Nat.add_lt_add_left h₂ _
          _ = (j₂.val + 1) * j₂.val / 2 := (tri_succ j₂.val).symm
          _ ≤ j₁.val * (j₁.val - 1) / 2 := by
            have hle : j₂.val + 1 ≤ j₁.val := hgt
            simpa using tri_mono hle
      omega
  subst hj_eq
  have hi_eq : i₁ = i₂ := Fin.ext (Nat.add_left_cancel hval)
  subst hi_eq
  rfl

/-- Canonical equivalence between strict upper-triangular pairs `{ p : Fin m × Fin m // p.1 < p.2 }`
and `Fin (m * (m - 1) / 2)` given in the forward direction by `pairIdx`. -/
noncomputable def upperTriangularEquiv (m : ℕ) :
    { p : Fin m × Fin m // p.1 < p.2 } ≃ Fin (m * (m - 1) / 2) :=
  Equiv.ofBijective (fun p ↦ pairIdx p.1.1 p.1.2 p.2)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨pairIdx_injective m, by rw [card_upperTriangular, Fintype.card_fin]⟩)

@[simp, grind =]
theorem upperTriangularEquiv_apply {m : ℕ} (i j : Fin m) (hij : i < j) :
    upperTriangularEquiv m ⟨(i, j), hij⟩ = pairIdx i j hij := by
  rfl

@[simp, grind =]
theorem upperTriangularEquiv_symm_pairIdx {m : ℕ} (i j : Fin m) (hij : i < j) :
    (upperTriangularEquiv m).symm (pairIdx i j hij) = ⟨(i, j), hij⟩ := by
  exact (upperTriangularEquiv m).symm_apply_apply ⟨(i, j), hij⟩

/-- Extensionality for vectors indexed by `Fin (m * (m - 1) / 2)` via strict pairs `i < j`. -/
theorem ext_pairIdx {m : ℕ} {x y : Fin (m * (m - 1) / 2) → ℝ}
    (h : ∀ (i j : Fin m) (hij : i < j), x (pairIdx i j hij) = y (pairIdx i j hij)) :
    x = y := by
  ext q
  obtain ⟨⟨⟨i, j⟩, hij⟩, rfl⟩ := (upperTriangularEquiv m).surjective q
  exact h i j hij

/-- Extensionality for rational vectors indexed by `Fin (m * (m - 1) / 2)` via strict pairs
`i < j`. -/
theorem ext_pairIdx_rat {m : ℕ} {x y : Fin (m * (m - 1) / 2) → ℚ}
    (h : ∀ (i j : Fin m) (hij : i < j), x (pairIdx i j hij) = y (pairIdx i j hij)) :
    x = y := by
  ext q
  obtain ⟨⟨⟨i, j⟩, hij⟩, rfl⟩ := (upperTriangularEquiv m).surjective q
  exact h i j hij

/-! ### 3. Column Pairwise Product and Row Pairwise Dot Product -/

/-- The **Column Pairwise Product** of $v \in \mathbb{R}^m$: the vector
$(v_1 v_2, v_1 v_3, v_2 v_3, \ldots, v_{m-1} v_m) \in \mathbb{R}^{m(m-1)/2}$ sending
`pairIdx i j hij` to `v i * v j`. -/
noncomputable def colPairwiseProduct {m : ℕ} (v : Fin m → ℝ) : Fin (m * (m - 1) / 2) → ℝ :=
  fun q ↦
    let p := (upperTriangularEquiv m).symm q
    v p.1.1 * v p.1.2

lemma colPairwiseProduct_def {m : ℕ} (v : Fin m → ℝ) :
    colPairwiseProduct v = fun q ↦
      let p := (upperTriangularEquiv m).symm q
      v p.1.1 * v p.1.2 := by
  rfl

@[simp, grind =]
theorem colPairwiseProduct_pairIdx {m : ℕ} (v : Fin m → ℝ) {i j : Fin m} (hij : i < j) :
    colPairwiseProduct v (pairIdx i j hij) = v i * v j := by
  simp [colPairwiseProduct]

/-- The $\frac{m(m-1)}{2} \times n$ matrix whose $k$-th column is the Column Pairwise Product of
the $k$-th column of $A$. -/
noncomputable def colPairwiseMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin (m * (m - 1) / 2)) (Fin n) ℝ :=
  Matrix.of fun q k ↦ colPairwiseProduct (fun i ↦ A i k) q

lemma colPairwiseMatrix_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    colPairwiseMatrix A = Matrix.of fun q k ↦ colPairwiseProduct (fun i ↦ A i k) q := by
  rfl

@[simp, grind =]
theorem colPairwiseMatrix_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (q : Fin (m * (m - 1) / 2)) (k : Fin n) :
    colPairwiseMatrix A q k = colPairwiseProduct (fun i ↦ A i k) q := by
  rfl

/-- Entry of `colPairwiseMatrix A` at `pairIdx i j hij` and column `k`. -/
theorem colPairwiseMatrix_pairIdx {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {i j : Fin m} (hij : i < j) (k : Fin n) :
    colPairwiseMatrix A (pairIdx i j hij) k = A i k * A j k := by
  simp [colPairwiseMatrix]

/-- The strict upper-triangular **pairwise row dot product** vector of an $m \times n$ real matrix
$A$, sending `pairIdx i j hij` to `dotProduct (A i) (A j)`. -/
noncomputable def rowPairwiseDotProduct {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Fin (m * (m - 1) / 2) → ℝ :=
  fun q ↦
    let p := (upperTriangularEquiv m).symm q
    dotProduct (A p.1.1) (A p.1.2)

lemma rowPairwiseDotProduct_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    rowPairwiseDotProduct A = fun q ↦
      let p := (upperTriangularEquiv m).symm q
      dotProduct (A p.1.1) (A p.1.2) := by
  rfl

@[simp, grind =]
theorem rowPairwiseDotProduct_pairIdx {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {i j : Fin m} (hij : i < j) :
    rowPairwiseDotProduct A (pairIdx i j hij) = dotProduct (A i) (A j) := by
  simp [rowPairwiseDotProduct]

/-! ### 4. Truth-Table Matrix $T_m$, $CT_m$, $R_m$, and $RC_m$ -/

/-- The $m \times 2^{m-1}$ **truth-table matrix** $T_m$, whose columns enumerate all vectors of the
form $(1, \pm 1, \ldots, \pm 1)^{\top} \in \mathbb{R}^m$ in binary sign order: row $0$ is all $1$'s,
and row $r + 1$ ($0 \le r < m - 1$) has entry $(-1)^{\mathrm{bit}_r(k)}$ at column $k$. -/
def truthTable (m : ℕ) : Matrix (Fin m) (Fin (2 ^ (m - 1))) ℝ :=
  Matrix.of fun i k ↦
    if i.val = 0 then 1
    else if k.val.testBit (i.val - 1) then -1 else 1

lemma truthTable_def (m : ℕ) :
    truthTable m = Matrix.of fun i k ↦
      if i.val = 0 then (1 : ℝ)
      else if k.val.testBit (i.val - 1) then -1 else 1 := by
  rfl

/-- Explicit entry formula for `truthTable m` at row `i` and column `k`. -/
theorem truthTable_apply (m : ℕ) (i : Fin m) (k : Fin (2 ^ (m - 1))) :
    truthTable m i k =
      if i.val = 0 then 1
      else if k.val.testBit (i.val - 1) then -1 else 1 := by
  rfl

/-- Every entry in the first row (`i.val = 0`) of `truthTable m` equals $1$. -/
theorem truthTable_row_zero {m : ℕ} {i : Fin m} (hi : i.val = 0) (k : Fin (2 ^ (m - 1))) :
    truthTable m i k = 1 := by
  simp [truthTable_apply, hi]

@[simp, grind =]
theorem truthTable_zero_apply {m : ℕ} (hm : 0 < m) (k : Fin (2 ^ (m - 1))) :
    truthTable m ⟨0, hm⟩ k = 1 :=
  truthTable_row_zero rfl k

/-- Every entry of `truthTable m` is $1$ or $-1$. -/
theorem truthTable_entry_eq_one_or_neg_one (m : ℕ) (i : Fin m) (k : Fin (2 ^ (m - 1))) :
    truthTable m i k = 1 ∨ truthTable m i k = -1 := by
  rw [truthTable_apply]
  split_ifs <;> simp

@[simp, grind =]
theorem truthTable_sq_entry (m : ℕ) (i : Fin m) (k : Fin (2 ^ (m - 1))) :
    truthTable m i k ^ 2 = 1 := by
  rcases truthTable_entry_eq_one_or_neg_one m i k with h | h <;> rw [h] <;> norm_num

@[simp]
theorem truthTable_mul_self (m : ℕ) (i : Fin m) (k : Fin (2 ^ (m - 1))) :
    truthTable m i k * truthTable m i k = 1 := by
  simpa only [sq] using truthTable_sq_entry m i k

/-- Distinct column indices of `truthTable m` yield distinct column vectors in $\mathbb{R}^m$. -/
theorem truthTable_col_injective (m : ℕ) :
    Function.Injective fun k : Fin (2 ^ (m - 1)) ↦ fun i : Fin m ↦ truthTable m i k := by
  intro k₁ k₂ heq
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro r
  by_cases hr : r < m - 1
  · have hrow := congrFun heq ⟨r + 1, by omega⟩
    simp only [truthTable_apply, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel] at hrow
    cases h₁ : k₁.val.testBit r <;> cases h₂ : k₂.val.testBit r
    · rfl
    · simp [h₁, h₂] at hrow
      linarith
    · simp [h₁, h₂] at hrow
      linarith
    · rfl
  · have hlt₁ : k₁.val < 2 ^ r :=
      lt_of_lt_of_le k₁.isLt (Nat.pow_le_pow_right (by omega) (by omega))
    have hlt₂ : k₂.val < 2 ^ r :=
      lt_of_lt_of_le k₂.isLt (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.testBit_lt_two_pow hlt₁, Nat.testBit_lt_two_pow hlt₂]

/-- The $\frac{m(m-1)}{2} \times 2^{m-1}$ matrix $CT_m$ whose $k$-th column is the Column Pairwise
Product of the $k$-th column of $T_m$. -/
noncomputable def colPairwiseTruthTable (m : ℕ) :
    Matrix (Fin (m * (m - 1) / 2)) (Fin (2 ^ (m - 1))) ℝ :=
  colPairwiseMatrix (truthTable m)

lemma colPairwiseTruthTable_def (m : ℕ) :
    colPairwiseTruthTable m = colPairwiseMatrix (truthTable m) := by
  rfl

@[simp, grind =]
theorem colPairwiseTruthTable_apply (m : ℕ) (q : Fin (m * (m - 1) / 2))
    (k : Fin (2 ^ (m - 1))) :
    colPairwiseTruthTable m q k = colPairwiseProduct (fun i ↦ truthTable m i k) q := by
  rfl

/-- Entry of `colPairwiseTruthTable m` at `pairIdx i j hij` and column `k`. -/
theorem colPairwiseTruthTable_pairIdx (m : ℕ) {i j : Fin m} (hij : i < j)
    (k : Fin (2 ^ (m - 1))) :
    colPairwiseTruthTable m (pairIdx i j hij) k = truthTable m i k * truthTable m j k := by
  simp [colPairwiseTruthTable]

/-- The set of all row vectors of the Sylvester Hadamard matrix $H_{2^k}$
(`Matrix.sylvesterMatrix k`) in $\mathbb{R}^{2^k}$. -/
def sylvesterRows (k : ℕ) : Set (Fin (2 ^ k) → ℝ) :=
  Set.range (Matrix.sylvesterMatrix k)

lemma sylvesterRows_def (k : ℕ) :
    sylvesterRows k = Set.range (Matrix.sylvesterMatrix k) := by
  rfl

@[grind =]
theorem mem_sylvesterRows_iff {k : ℕ} {r : Fin (2 ^ k) → ℝ} :
    r ∈ sylvesterRows k ↔ ∃ i : Fin (2 ^ k), Matrix.sylvesterMatrix k i = r :=
  Iff.rfl

/-- The set $R_m$ of rows of $CT_m$ (`colPairwiseTruthTable m`) in $\mathbb{R}^{2^{m-1}}$. -/
noncomputable def ctRows (m : ℕ) : Set (Fin (2 ^ (m - 1)) → ℝ) :=
  Set.range (colPairwiseTruthTable m)

lemma ctRows_def (m : ℕ) :
    ctRows m = Set.range (colPairwiseTruthTable m) := by
  rfl

@[grind =]
theorem mem_ctRows_iff {m : ℕ} {r : Fin (2 ^ (m - 1)) → ℝ} :
    r ∈ ctRows m ↔ ∃ q : Fin (m * (m - 1) / 2), colPairwiseTruthTable m q = r :=
  Iff.rfl

/-- The set $RC_m$ of rows of the Sylvester Hadamard matrix $H_{2^{m-1}}$ that do not belong to
$R_m$. -/
noncomputable def ctComplementRows (m : ℕ) : Set (Fin (2 ^ (m - 1)) → ℝ) :=
  sylvesterRows (m - 1) \ ctRows m

lemma ctComplementRows_def (m : ℕ) :
    ctComplementRows m = sylvesterRows (m - 1) \ ctRows m := by
  rfl

@[grind =]
theorem mem_ctComplementRows_iff {m : ℕ} {r : Fin (2 ^ (m - 1)) → ℝ} :
    r ∈ ctComplementRows m ↔ r ∈ sylvesterRows (m - 1) ∧ r ∉ ctRows m :=
  Iff.rfl

/-! ### 5. $m$-Hadamardesque Matrices and the Column Representation Vector -/

/-- An $m \times n$ real matrix $M$ is **$m$-Hadamardesque** if every column of $M$ is a strictly
positive scalar multiple $p \cdot c'$ ($p > 0$) of some column $c'$ of the truth-table matrix
$T_m$. -/
def IsHadamardesque {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ j : Fin n, ∃ (k : Fin (2 ^ (m - 1))) (p : ℝ),
    0 < p ∧ (fun i ↦ M i j) = p • (fun i ↦ truthTable m i k)

lemma isHadamardesque_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    IsHadamardesque M =
      ∀ j : Fin n, ∃ (k : Fin (2 ^ (m - 1))) (p : ℝ),
        0 < p ∧ (fun i ↦ M i j) = p • (fun i ↦ truthTable m i k) := by
  rfl

@[grind =]
theorem isHadamardesque_iff {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} :
    IsHadamardesque M ↔
      ∀ j : Fin n, ∃ (k : Fin (2 ^ (m - 1))) (p : ℝ),
        0 < p ∧ (fun i ↦ M i j) = p • (fun i ↦ truthTable m i k) :=
  Iff.rfl

/-- The **Column Representation Vector** of an $m \times n$ matrix $M$: the vector
$v \in \mathbb{R}^{2^{m-1}}$ whose $k$-th coordinate sums $p_j^2$ over all columns $j$ of $M$ equal
to $p_j c_k$ ($p_j > 0$, where $c_k$ is the $k$-th column of $T_m$), and is $0$ when no such column
occurs. -/
noncomputable def colRepVec {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    Fin (2 ^ (m - 1)) → ℝ :=
  fun k ↦ ∑ j : Fin n,
    @dite ℝ (∃ p : ℝ, 0 < p ∧ (fun i ↦ M i j) = p • (fun i ↦ truthTable m i k))
      (Classical.dec _) (fun h ↦ h.choose ^ 2) (fun _ ↦ 0)

lemma colRepVec_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    colRepVec M = fun k ↦ ∑ j : Fin n,
      @dite ℝ (∃ p : ℝ, 0 < p ∧ (fun i ↦ M i j) = p • (fun i ↦ truthTable m i k))
        (Classical.dec _) (fun h ↦ h.choose ^ 2) (fun _ ↦ 0) := by
  rfl

/-- Every coordinate of `colRepVec M` is non-negative. -/
theorem colRepVec_nonneg {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (k : Fin (2 ^ (m - 1))) :
    0 ≤ colRepVec M k := by
  rw [colRepVec_def]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl

/-- When $m \ge 1$, any positive scalar $p > 0$ expressing column $j$ of $M$ as $p \cdot c_k$ equals
the top entry `M ⟨0, hm⟩ j`, yielding an explicit choice-free evaluation formula for every summand
of `colRepVec`. -/
theorem colRepVec_summand_eq_of_col {m n : ℕ} (hm : 0 < m) (M : Matrix (Fin m) (Fin n) ℝ)
    (j : Fin n) (k : Fin (2 ^ (m - 1))) {p : ℝ} (hp : 0 < p)
    (hcol : (fun i ↦ M i j) = p • (fun i ↦ truthTable m i k)) :
    @dite ℝ (∃ q : ℝ, 0 < q ∧ (fun i ↦ M i j) = q • (fun i ↦ truthTable m i k))
      (Classical.dec _) (fun h ↦ h.choose ^ 2) (fun _ ↦ 0) = p ^ 2 := by
  have hex : ∃ q : ℝ, 0 < q ∧ (fun i ↦ M i j) = q • (fun i ↦ truthTable m i k) :=
    ⟨p, hp, hcol⟩
  simp only [hex, ↓reduceDIte]
  have hzero : truthTable m ⟨0, hm⟩ k = 1 := truthTable_row_zero (i := ⟨0, hm⟩) rfl k
  have h1 := congrFun hex.choose_spec.2 ⟨0, hm⟩
  have h2 := congrFun hcol ⟨0, hm⟩
  simp only [Pi.smul_apply, smul_eq_mul, hzero, mul_one] at h1 h2
  rw [← h1, h2]

/-- If column $j$ of $M$ is not of the form $p \cdot c_k$ with $p > 0$, its contribution to
`colRepVec M k` is $0$. -/
theorem colRepVec_summand_eq_zero {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (j : Fin n) (k : Fin (2 ^ (m - 1)))
    (hnot : ¬ ∃ q : ℝ, 0 < q ∧ (fun i ↦ M i j) = q • (fun i ↦ truthTable m i k)) :
    @dite ℝ (∃ q : ℝ, 0 < q ∧ (fun i ↦ M i j) = q • (fun i ↦ truthTable m i k))
      (Classical.dec _) (fun h ↦ h.choose ^ 2) (fun _ ↦ 0) = 0 := by
  simp only [hnot, ↓reduceDIte]

/-- If column $j$ of $M$ is $p_j \cdot c_{k(j)}$ with $p_j > 0$ for each $j$ ($m \ge 1$), then
`colRepVec M x` equals $\sum_{j : k(j) = x} p_j^2$. -/
theorem colRepVec_eq_sum_filter_sq {m n : ℕ} (hm : 0 < m) {M : Matrix (Fin m) (Fin n) ℝ}
    {k : Fin n → Fin (2 ^ (m - 1))} {p : Fin n → ℝ}
    (hp : ∀ j, 0 < p j) (hM : ∀ i j, M i j = p j * truthTable m i (k j))
    (x : Fin (2 ^ (m - 1))) :
    colRepVec M x = ∑ j ∈ Finset.univ.filter (fun j ↦ k j = x), p j ^ 2 := by
  rw [colRepVec_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hkx : k j = x
  · simp only [hkx, ↓reduceIte]
    refine colRepVec_summand_eq_of_col hm M j x (hp j) ?_
    ext i
    simp [hM i j, hkx]
  · simp only [hkx, ↓reduceIte]
    refine colRepVec_summand_eq_zero M j x ?_
    rintro ⟨q, _, hcol⟩
    have hzero : truthTable m ⟨0, hm⟩ x = 1 := truthTable_row_zero (i := ⟨0, hm⟩) rfl x
    have hzero_k : truthTable m ⟨0, hm⟩ (k j) = 1 := truthTable_row_zero (i := ⟨0, hm⟩) rfl (k j)
    have h0 := congrFun hcol ⟨0, hm⟩
    simp only [hM ⟨0, hm⟩ j, hzero_k, Pi.smul_apply, smul_eq_mul, hzero, mul_one] at h0
    have hfun : (fun i ↦ truthTable m i (k j)) = (fun i ↦ truthTable m i x) := by
      ext i
      have hi := congrFun hcol i
      simp only [hM i j, ← h0, Pi.smul_apply, smul_eq_mul] at hi
      exact mul_left_cancel₀ (ne_of_gt (hp j)) hi
    exact hkx (truthTable_col_injective m hfun)

end Papers.arxiv_2303_12713

end
