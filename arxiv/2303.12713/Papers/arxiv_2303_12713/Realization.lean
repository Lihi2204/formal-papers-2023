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

public import Papers.arxiv_2303_12713.TruthTable
public import Papers.arxiv_2303_12713.ColumnRepresentation

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prescribed Row Dot-Product Realizations for $m$-Hadamardesque Matrices (`arXiv:2303.12713v1`)

This module formalizes the prescribed pairwise row dot-product realization theorems, non-uniqueness
phenomena, rational/irrational constant-modulus constructions, and mixed rational/irrational
obstructions at the conclusion of Subsection 2.2 of Sara Botelho-Andrade, Peter G. Casazza,
Desai Cheng, Tin Tran, and Janet Tremain, *Real matrices whose columns have equal modulus
coordinates* (`arXiv:2303.12713v1`), under standard Lean axioms.

## Main results

- **Real prescribed row dot-product realization (`\label{thm1}`, `main.tex` L584–L597)**:
  - `rowPairwiseDotProduct_truthTable`: zero-target realization by $T_m$.
  - `dotProduct_walshShift_colPairwiseTruthTable`: exact Walsh--Hadamard linear combination
    $v' = \frac{1}{2^{m-1}} \sum_p a_p R_p$ shifted by $s\mathbf{1} \in RC_m$.
  - `exists_two_pow_isHadamardesque_rowPairwiseDotProduct`,
    `exists_isHadamardesque_rowPairwiseDotProduct_of_pos`,
    `exists_isHadamardesque_rowPairwiseDotProduct`: existence of an $m$-Hadamardesque matrix
    realizing any prescribed strict upper-triangular row dot-product vector
    $a \in \mathbb{R}^{m(m-1)/2}$.
- **Non-uniqueness of realizing $m$-Hadamardesque matrices (Remark 2.24, `main.tex` L598–L600)**:
  - `exists_distinct_same_shape_isHadamardesque_rowPairwiseDotProduct`: two distinct matrices of
    the same shape $m \times n$ sharing the same `colRepVec` and realizing $a$.
  - `exists_distinct_isHadamardesque_rowPairwiseDotProduct`: two matrices of distinct positive
    column counts sharing the same `colRepVec` and realizing $a$.
  - `exists_ne_colRepVec_isHadamardesque_rowPairwiseDotProduct`: two matrices of the same shape
    having distinct `colRepVec` vectors (differing by $\mathbf{1} \in RC_m$) and realizing $a$.
- **Rational and constant-rational-modulus realization (`\label{thm2}`, `main.tex` L602–L615)**:
  - `exists_rat_entries_isHadamardesque_rowPairwiseDotProduct`,
    `exists_rat_entries_isHadamardesque_of_rat_coords`: intermediate rational-entry realization.
  - `exists_rat_const_modulus_isHadamardesque`,
    `exists_rat_const_modulus_isHadamardesque_of_rat_coords`: realization by an $m$-Hadamardesque
    matrix whose entries all belong to $\{\pm r\}$ for some $r \in \mathbb{Q}_{> 0}$.
- **Constant-irrational-modulus realization (`\label{cor1}`, `main.tex` L618–L627)**:
  - `exists_irrational_const_modulus_isHadamardesque`,
    `exists_irrational_const_modulus_isHadamardesque_of_rat_coords`: column-doubling and
    $1/\sqrt{2}$ scaling yielding entries in $\{\pm r\}$ with $r > 0$ irrational.
- **Mixed rational/irrational obstruction (Remark 2.27, `main.tex` L629–L631)**:
  - `not_exists_const_modulus_of_rat_and_irrational`: no $\pm r$ matrix ($r \in \mathbb{R}$
    rational or irrational) can realize a target $a$ having both a nonzero rational coordinate and
    an irrational coordinate.
  - `exists_unrealizable_const_modulus_target`: explicit $m \ge 3$ target vector $a$ (realizable by
    an $m$-Hadamardesque matrix over $\mathbb{R}$, with $a \notin \mathbb{Q}^{m(m-1)/2}$) admitting
    no $\pm r$ realization for any $r \in \mathbb{R}$.

## Source correspondence

- `main.tex` (`thm1`, Theorem 2.23, L584–L597).
- `main.tex` (Remark 2.24, L598–L600).
- `main.tex` (`thm2`, Theorem 2.25, L602–L615).
- `main.tex` (`cor1`, Corollary 2.26, L618–L627).
- `main.tex` (Remark 2.27, L629–L631).
-/

public section

namespace Papers.arxiv_2303_12713

open scoped Matrix

/-! ### 1. Real Prescribed Row Dot-Product Realization -/

/-- The truth-table matrix $T_m$ realizes the zero strict upper-triangular row dot-product
vector. -/
@[simp, grind =]
theorem rowPairwiseDotProduct_truthTable (m : ℕ) :
    rowPairwiseDotProduct (truthTable m) = 0 := by
  refine ext_pairIdx fun i j hij ↦ ?_
  rw [rowPairwiseDotProduct_pairIdx, Pi.zero_apply]
  exact pairwise_orthogonal_rows_truthTable m (ne_of_lt hij)

private noncomputable def unshiftedColRepVec {m : ℕ} (a : Fin (m * (m - 1) / 2) → ℝ) :
    Fin (2 ^ (m - 1)) → ℝ :=
  (1 / (2 ^ (m - 1) : ℝ)) • ∑ p : Fin (m * (m - 1) / 2), a p • colPairwiseTruthTable m p

private lemma dotProduct_unshiftedColRepVec {m : ℕ} (a : Fin (m * (m - 1) / 2) → ℝ)
    (q : Fin (m * (m - 1) / 2)) :
    dotProduct (unshiftedColRepVec a) (colPairwiseTruthTable m q) = a q := by
  dsimp only [unshiftedColRepVec]
  rw [smul_dotProduct, sum_dotProduct]
  simp only [smul_dotProduct, dotProduct_colPairwiseTruthTable_row, smul_eq_mul,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hpow : (2 : ℝ) ^ (m - 1) ≠ 0 := by positivity
  field_simp

/-- Walsh--Hadamard orthogonality identity for prescribed row dot products: for any
$a \in \mathbb{R}^{m(m-1)/2}$, real shift $s \in \mathbb{R}$, and row index $q$, the shifted
combination $\frac{1}{2^{m-1}} \sum_p a_p R_p + s\mathbf{1}$ has dot product $a_q$ with row $R_q$
of `colPairwiseTruthTable m`. -/
theorem dotProduct_walshShift_colPairwiseTruthTable {m : ℕ}
    (a : Fin (m * (m - 1) / 2) → ℝ) (s : ℝ) (q : Fin (m * (m - 1) / 2)) :
    dotProduct
      ((1 / (2 ^ (m - 1) : ℝ)) •
          (∑ p : Fin (m * (m - 1) / 2), a p • colPairwiseTruthTable m p) +
        s • fun _ ↦ (1 : ℝ))
      (colPairwiseTruthTable m q) = a q := by
  change dotProduct (unshiftedColRepVec a + s • fun _ ↦ (1 : ℝ))
    (colPairwiseTruthTable m q) = a q
  rw [add_dotProduct, dotProduct_unshiftedColRepVec a q, smul_dotProduct,
    dotProduct_ones_colPairwiseTruthTable, smul_zero, add_zero]

private noncomputable def shiftedColRepVec {m : ℕ} (a : Fin (m * (m - 1) / 2) → ℝ) :
    Fin (2 ^ (m - 1)) → ℝ :=
  unshiftedColRepVec a +
    (1 + ∑ l : Fin (2 ^ (m - 1)), |unshiftedColRepVec a l|) • fun _ ↦ (1 : ℝ)

private lemma shiftedColRepVec_pos {m : ℕ} (a : Fin (m * (m - 1) / 2) → ℝ)
    (k : Fin (2 ^ (m - 1))) :
    0 < shiftedColRepVec a k := by
  dsimp only [shiftedColRepVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hle : |unshiftedColRepVec a k| ≤ ∑ l : Fin (2 ^ (m - 1)), |unshiftedColRepVec a l| :=
    Finset.single_le_sum (f := fun l ↦ |unshiftedColRepVec a l|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k)
  have hneg : -|unshiftedColRepVec a k| ≤ unshiftedColRepVec a k := neg_abs_le _
  linarith

private lemma dotProduct_shiftedColRepVec {m : ℕ} (a : Fin (m * (m - 1) / 2) → ℝ)
    (q : Fin (m * (m - 1) / 2)) :
    dotProduct (shiftedColRepVec a) (colPairwiseTruthTable m q) = a q :=
  dotProduct_walshShift_colPairwiseTruthTable a _ q

private lemma rowPairwiseDotProduct_eq_of_colRepVec {m n : ℕ}
    {M : Matrix (Fin m) (Fin n) ℝ} (hM : IsHadamardesque M)
    (a : Fin (m * (m - 1) / 2) → ℝ)
    (hdot : ∀ q, dotProduct (colRepVec M) (colPairwiseTruthTable m q) = a q) :
    rowPairwiseDotProduct M = a ∧
      ∀ (i j : Fin m) (hij : i < j), dotProduct (M i) (M j) = a (pairIdx i j hij) := by
  have hrow : rowPairwiseDotProduct M = a := by
    rw [rowPairwiseDotProduct_eq_mulVec_colRepVec hM]
    ext q
    change dotProduct (colPairwiseTruthTable m q) (colRepVec M) = a q
    rw [dotProduct_comm, hdot q]
  refine ⟨hrow, fun i j hij ↦ ?_⟩
  rw [← rowPairwiseDotProduct_pairIdx M hij, hrow]

/-- Fixed-width realization ($m \ge 1$): every target vector $a \in \mathbb{R}^{m(m-1)/2}$ is
realized as the strict upper-triangular row dot-product vector of an $m \times 2^{m-1}$
$m$-Hadamardesque matrix. -/
theorem exists_two_pow_isHadamardesque_rowPairwiseDotProduct {m : ℕ} (hm : 0 < m)
    (a : Fin (m * (m - 1) / 2) → ℝ) :
    ∃ M : Matrix (Fin m) (Fin (2 ^ (m - 1))) ℝ,
      IsHadamardesque M ∧ rowPairwiseDotProduct M = a ∧
        ∀ (i j : Fin m) (hij : i < j), dotProduct (M i) (M j) = a (pairIdx i j hij) := by
  obtain ⟨M, hM, hv⟩ := exists_isHadamardesque_of_pos_vec hm (shiftedColRepVec_pos a)
  obtain ⟨hrow, hpair⟩ := rowPairwiseDotProduct_eq_of_colRepVec hM a fun q ↦ by
    rw [hv]
    exact dotProduct_shiftedColRepVec a q
  exact ⟨M, hM, hrow, hpair⟩

/-- Prescribed row dot-product realization for all positive row counts ($m \ge 1$): for every
$a \in \mathbb{R}^{m(m-1)/2}$, there exist $n > 0$ and an $m \times n$ $m$-Hadamardesque matrix $M$
whose strict upper-triangular row dot products equal $a$. -/
theorem exists_isHadamardesque_rowPairwiseDotProduct_of_pos {m : ℕ} (hm : 0 < m)
    (a : Fin (m * (m - 1) / 2) → ℝ) :
    ∃ (n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ),
      0 < n ∧ IsHadamardesque M ∧ rowPairwiseDotProduct M = a ∧
        ∀ (i j : Fin m) (hij : i < j), dotProduct (M i) (M j) = a (pairIdx i j hij) := by
  obtain ⟨M, hM, hrow, hpair⟩ := exists_two_pow_isHadamardesque_rowPairwiseDotProduct hm a
  exact ⟨2 ^ (m - 1), M, Nat.two_pow_pos (m - 1), hM, hrow, hpair⟩

/-- Prescribed row dot-product realization ($m \ge 2$): for every
$a \in \mathbb{R}^{m(m-1)/2}$, there exist $n > 0$ and an $m \times n$ $m$-Hadamardesque matrix $M$
such that $\langle r_i, r_j \rangle = a_{\mathrm{pairIdx}(i, j)}$ for all $i < j$. -/
theorem exists_isHadamardesque_rowPairwiseDotProduct {m : ℕ} (hm : 2 ≤ m)
    (a : Fin (m * (m - 1) / 2) → ℝ) :
    ∃ (n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ),
      0 < n ∧ IsHadamardesque M ∧ rowPairwiseDotProduct M = a ∧
        ∀ (i j : Fin m) (hij : i < j), dotProduct (M i) (M j) = a (pairIdx i j hij) :=
  exists_isHadamardesque_rowPairwiseDotProduct_of_pos (by omega : 0 < m) a

/-! ### 2. Non-Uniqueness of Realizing $m$-Hadamardesque Matrices -/

/-- Same-shape, same-`colRepVec` non-uniqueness ($m \ge 2$): for every
$a \in \mathbb{R}^{m(m-1)/2}$, there exist $n > 0$ and two distinct $m \times n$ $m$-Hadamardesque
matrices $M_1 \neq M_2$ having the exact same Column Representation Vector and both realizing
`rowPairwiseDotProduct = a`. -/
theorem exists_distinct_same_shape_isHadamardesque_rowPairwiseDotProduct {m : ℕ} (hm : 2 ≤ m)
    (a : Fin (m * (m - 1) / 2) → ℝ) :
    ∃ (n : ℕ) (M₁ M₂ : Matrix (Fin m) (Fin n) ℝ),
      0 < n ∧ M₁ ≠ M₂ ∧ IsHadamardesque M₁ ∧ IsHadamardesque M₂ ∧
        colRepVec M₁ = colRepVec M₂ ∧
        rowPairwiseDotProduct M₁ = a ∧ rowPairwiseDotProduct M₂ = a := by
  have hm_pos : 0 < m := by omega
  have htwo : 2 ≤ 2 ^ (m - 1) :=
    (pow_one 2).symm.le.trans (Nat.pow_le_pow_right (by omega) (by omega))
  let v := shiftedColRepVec a
  have hv : ∀ k, 0 < v k := shiftedColRepVec_pos a
  have hsqrt : ∀ k, 0 < Real.sqrt (v k) := fun k ↦ Real.sqrt_pos.mpr (hv k)
  let M₁ : Matrix (Fin m) (Fin (2 ^ (m - 1))) ℝ :=
    Matrix.of fun i k ↦ Real.sqrt (v k) * truthTable m i k
  let k₀ : Fin (2 ^ (m - 1)) := ⟨0, by omega⟩
  let k₁ : Fin (2 ^ (m - 1)) := ⟨1, by omega⟩
  let σ : Equiv.Perm (Fin (2 ^ (m - 1))) := Equiv.swap k₀ k₁
  let M₂ : Matrix (Fin m) (Fin (2 ^ (m - 1))) ℝ := M₁.submatrix id σ
  have hM₁ : IsHadamardesque M₁ :=
    isHadamardesque_iff.mpr fun k ↦ ⟨k, Real.sqrt (v k), hsqrt k, rfl⟩
  have hM₂ : IsHadamardesque M₂ :=
    isHadamardesque_iff.mpr fun k ↦ ⟨σ k, Real.sqrt (v (σ k)), hsqrt (σ k), rfl⟩
  have hv₁ : colRepVec M₁ = v := by
    ext x
    rw [colRepVec_eq_sum_filter_sq hm_pos hsqrt (M := M₁) (k := id) (fun _ _ ↦ rfl) x]
    simp [Finset.filter_eq', Real.sq_sqrt (le_of_lt (hv x))]
  have hv₂ : colRepVec M₂ = v := by
    ext x
    rw [colRepVec_eq_sum_filter_sq hm_pos (fun k ↦ hsqrt (σ k)) (M := M₂) (k := σ)
      (fun _ _ ↦ rfl) x]
    have hfilt : Finset.univ.filter (fun k ↦ σ k = x) = {σ.symm x} := by
      ext k; simp [← σ.eq_symm_apply]
    rw [hfilt, Finset.sum_singleton, σ.apply_symm_apply, Real.sq_sqrt (le_of_lt (hv x))]
  have hne : M₁ ≠ M₂ := by
    intro heq
    let i₁ : Fin m := ⟨1, hm⟩
    have hent := congrFun (congrFun heq i₁) k₀
    have ht₀ : truthTable m i₁ k₀ = 1 := by simp [truthTable_apply, i₁, k₀]
    have ht₁ : truthTable m i₁ k₁ = -1 := by simp [truthTable_apply, i₁, k₁]
    have h₁_pos : 0 < M₁ i₁ k₀ := by simpa [M₁, ht₀] using hsqrt k₀
    have h₂_neg : M₂ i₁ k₀ < 0 := by
      have hswap : σ k₀ = k₁ := Equiv.swap_apply_left k₀ k₁
      have hval : M₂ i₁ k₀ = -Real.sqrt (v k₁) := by simp [M₂, M₁, hswap, ht₁]
      linarith [hsqrt k₁]
    linarith
  have hrow₁ := (rowPairwiseDotProduct_eq_of_colRepVec hM₁ a fun q ↦ by
    rw [hv₁]; exact dotProduct_shiftedColRepVec a q).1
  have hrow₂ := (rowPairwiseDotProduct_eq_of_colRepVec hM₂ a fun q ↦ by
    rw [hv₂]; exact dotProduct_shiftedColRepVec a q).1
  exact ⟨2 ^ (m - 1), M₁, M₂, Nat.two_pow_pos (m - 1), hne, hM₁, hM₂, hv₁.trans hv₂.symm,
    hrow₁, hrow₂⟩

/-- Distinct-column-count, same-`colRepVec` non-uniqueness ($m \ge 2$): for every
$a \in \mathbb{R}^{m(m-1)/2}$, there exist two $m$-Hadamardesque matrices of distinct positive
column counts $n_1 \neq n_2$ sharing the same `colRepVec` and both realizing
`rowPairwiseDotProduct = a`. -/
theorem exists_distinct_isHadamardesque_rowPairwiseDotProduct {m : ℕ} (hm : 2 ≤ m)
    (a : Fin (m * (m - 1) / 2) → ℝ) :
    ∃ (n₁ n₂ : ℕ) (M₁ : Matrix (Fin m) (Fin n₁) ℝ) (M₂ : Matrix (Fin m) (Fin n₂) ℝ),
      0 < n₁ ∧ 0 < n₂ ∧ n₁ ≠ n₂ ∧
        IsHadamardesque M₁ ∧ IsHadamardesque M₂ ∧
        colRepVec M₁ = colRepVec M₂ ∧
        rowPairwiseDotProduct M₁ = a ∧ rowPairwiseDotProduct M₂ = a := by
  obtain ⟨n₁, n₂, M₁, M₂, hn₁, hn₂, hne, hM₁, hM₂, hv₁, hv₂⟩ :=
    exists_ne_isHadamardesque_same_colRepVec (by omega : 0 < m) (shiftedColRepVec_pos a)
  have hrow₁ := (rowPairwiseDotProduct_eq_of_colRepVec hM₁ a fun q ↦ by
    rw [hv₁]; exact dotProduct_shiftedColRepVec a q).1
  have hrow₂ := (rowPairwiseDotProduct_eq_of_colRepVec hM₂ a fun q ↦ by
    rw [hv₂]; exact dotProduct_shiftedColRepVec a q).1
  exact ⟨n₁, n₂, M₁, M₂, hn₁, hn₂, hne, hM₁, hM₂, hv₁.trans hv₂.symm, hrow₁, hrow₂⟩

/-- Distinct-`colRepVec` non-uniqueness ($m \ge 2$): shifting the Column Representation Vector by
$\mathbf{1} \in RC_m$ yields two same-shape $m$-Hadamardesque matrices with distinct Column
Representation Vectors (`colRepVec M₁ ≠ colRepVec M₂`) that both realize
`rowPairwiseDotProduct = a`. -/
theorem exists_ne_colRepVec_isHadamardesque_rowPairwiseDotProduct {m : ℕ} (hm : 2 ≤ m)
    (a : Fin (m * (m - 1) / 2) → ℝ) :
    ∃ (n : ℕ) (M₁ M₂ : Matrix (Fin m) (Fin n) ℝ),
      0 < n ∧ M₁ ≠ M₂ ∧ IsHadamardesque M₁ ∧ IsHadamardesque M₂ ∧
        colRepVec M₁ ≠ colRepVec M₂ ∧
        rowPairwiseDotProduct M₁ = a ∧ rowPairwiseDotProduct M₂ = a := by
  have hm_pos : 0 < m := by omega
  let v₁ := shiftedColRepVec a
  let v₂ : Fin (2 ^ (m - 1)) → ℝ := v₁ + fun _ ↦ (1 : ℝ)
  have hv₁_pos : ∀ k, 0 < v₁ k := shiftedColRepVec_pos a
  have hv₂_pos : ∀ k, 0 < v₂ k := fun k ↦ by dsimp only [v₂, Pi.add_apply]; linarith [hv₁_pos k]
  obtain ⟨M₁, hM₁, hc₁⟩ := exists_isHadamardesque_of_pos_vec hm_pos hv₁_pos
  obtain ⟨M₂, hM₂, hc₂⟩ := exists_isHadamardesque_of_pos_vec hm_pos hv₂_pos
  have hv_ne : colRepVec M₁ ≠ colRepVec M₂ := by
    rw [hc₁, hc₂]; intro heq
    have h0 := congrFun heq ⟨0, Nat.two_pow_pos (m - 1)⟩
    dsimp only [v₂, Pi.add_apply] at h0; linarith
  have hM_ne : M₁ ≠ M₂ := fun h ↦ hv_ne (congrArg colRepVec h)
  have hrow₁ := (rowPairwiseDotProduct_eq_of_colRepVec hM₁ a fun q ↦ by
    rw [hc₁]; exact dotProduct_shiftedColRepVec a q).1
  have hrow₂ := (rowPairwiseDotProduct_eq_of_colRepVec hM₂ a fun q ↦ by
    rw [hc₂]; dsimp only [v₂]
    rw [add_dotProduct, dotProduct_shiftedColRepVec a q, dotProduct_ones_colPairwiseTruthTable,
      add_zero]).1
  exact ⟨2 ^ (m - 1), M₁, M₂, Nat.two_pow_pos (m - 1), hM_ne, hM₁, hM₂, hv_ne, hrow₁, hrow₂⟩

/-! ### 3. Rational and Constant-Rational-Modulus Realization -/

private noncomputable def colPairwiseTruthTableRat (m : ℕ) (q : Fin (m * (m - 1) / 2))
    (k : Fin (2 ^ (m - 1))) : ℚ :=
  if colPairwiseTruthTable m q k = 1 then 1 else -1

private lemma colPairwiseTruthTableRat_cast (m : ℕ) (q : Fin (m * (m - 1) / 2))
    (k : Fin (2 ^ (m - 1))) :
    (colPairwiseTruthTableRat m q k : ℝ) = colPairwiseTruthTable m q k := by
  dsimp only [colPairwiseTruthTableRat]
  rcases colPairwiseTruthTable_entry_eq_one_or_neg_one m q k with h | h
  · rw [h]; simp
  · rw [h]; norm_num

private noncomputable def unshiftedRatColRepVec {m : ℕ} (a : Fin (m * (m - 1) / 2) → ℚ) :
    Fin (2 ^ (m - 1)) → ℚ :=
  fun k ↦ (1 / (2 ^ (m - 1) : ℚ)) *
    ∑ q : Fin (m * (m - 1) / 2), a q * colPairwiseTruthTableRat m q k

private lemma unshiftedRatColRepVec_cast {m : ℕ} (a : Fin (m * (m - 1) / 2) → ℚ)
    (k : Fin (2 ^ (m - 1))) :
    (unshiftedRatColRepVec a k : ℝ) = unshiftedColRepVec (fun q ↦ (a q : ℝ)) k := by
  dsimp only [unshiftedRatColRepVec, unshiftedColRepVec]
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  push_cast
  simp_rw [colPairwiseTruthTableRat_cast]

private noncomputable def shiftedRatColRepVec {m : ℕ} (a : Fin (m * (m - 1) / 2) → ℚ) :
    Fin (2 ^ (m - 1)) → ℚ :=
  fun k ↦ unshiftedRatColRepVec a k + (1 + ∑ l : Fin (2 ^ (m - 1)), |unshiftedRatColRepVec a l|)

private lemma shiftedRatColRepVec_pos {m : ℕ} (a : Fin (m * (m - 1) / 2) → ℚ)
    (k : Fin (2 ^ (m - 1))) :
    0 < shiftedRatColRepVec a k := by
  dsimp only [shiftedRatColRepVec]
  have hle :
      |unshiftedRatColRepVec a k| ≤ ∑ l : Fin (2 ^ (m - 1)), |unshiftedRatColRepVec a l| :=
    Finset.single_le_sum (f := fun l ↦ |unshiftedRatColRepVec a l|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k)
  linarith [neg_abs_le (unshiftedRatColRepVec a k)]

private lemma dotProduct_shiftedRatColRepVec {m : ℕ} (a : Fin (m * (m - 1) / 2) → ℚ)
    (q : Fin (m * (m - 1) / 2)) :
    dotProduct (fun k ↦ (shiftedRatColRepVec a k : ℝ)) (colPairwiseTruthTable m q) =
      (a q : ℝ) := by
  let s : ℝ := ((1 + ∑ l : Fin (2 ^ (m - 1)), |unshiftedRatColRepVec a l| : ℚ) : ℝ)
  have hcast : (fun k ↦ (shiftedRatColRepVec a k : ℝ)) =
      unshiftedColRepVec (fun p ↦ (a p : ℝ)) + s • fun _ ↦ (1 : ℝ) := by
    ext k
    dsimp only [shiftedRatColRepVec, s, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Rat.cast_add, unshiftedRatColRepVec_cast, mul_one]
  rw [hcast]
  exact dotProduct_walshShift_colPairwiseTruthTable (fun p ↦ (a p : ℝ)) s q

/-- Rational-entry realization ($m \ge 2$): for every rational target vector
$a \in \mathbb{Q}^{m(m-1)/2}$, there exist $n > 0$ and an $m \times n$ $m$-Hadamardesque matrix $M$
with rational entries whose strict upper-triangular row dot products equal $a$. -/
theorem exists_rat_entries_isHadamardesque_rowPairwiseDotProduct {m : ℕ} (hm : 2 ≤ m)
    (a : Fin (m * (m - 1) / 2) → ℚ) :
    ∃ (n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ),
      0 < n ∧ IsHadamardesque M ∧ (∀ i j, ∃ q : ℚ, M i j = (q : ℝ)) ∧
        rowPairwiseDotProduct M = (fun q ↦ (a q : ℝ)) ∧
        ∀ (i j : Fin m) (hij : i < j), dotProduct (M i) (M j) = (a (pairIdx i j hij) : ℝ) := by
  obtain ⟨n, M, hn, hM, hrat, hv⟩ :=
    exists_rat_entries_isHadamardesque_of_pos_vec (by omega : 0 < m) (shiftedRatColRepVec_pos a)
  obtain ⟨hrow, hpair⟩ :=
    rowPairwiseDotProduct_eq_of_colRepVec hM (fun q ↦ (a q : ℝ)) fun q ↦ by
      rw [hv]; exact dotProduct_shiftedRatColRepVec a q
  exact ⟨n, M, hn, hM, hrat, hrow, hpair⟩

/-- Rational-entry realization for real target vectors with rational coordinates ($m \ge 2$). -/
theorem exists_rat_entries_isHadamardesque_of_rat_coords {m : ℕ} (hm : 2 ≤ m)
    {a : Fin (m * (m - 1) / 2) → ℝ} (ha : ∀ q, ∃ q₀ : ℚ, (q₀ : ℝ) = a q) :
    ∃ (n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ),
      0 < n ∧ IsHadamardesque M ∧ (∀ i j, ∃ q : ℚ, M i j = (q : ℝ)) ∧
        rowPairwiseDotProduct M = a ∧
        ∀ (i j : Fin m) (hij : i < j), dotProduct (M i) (M j) = a (pairIdx i j hij) := by
  choose a₀ ha₀ using ha
  obtain ⟨n, M, hn, hM, hrat, hrow, hpair⟩ :=
    exists_rat_entries_isHadamardesque_rowPairwiseDotProduct hm a₀
  rw [funext ha₀] at hrow
  exact ⟨n, M, hn, hM, hrat, hrow, fun i j hij ↦ by rw [hpair i j hij, ha₀]⟩

/-- Constant-rational-modulus realization ($m \ge 2$): for every rational vector
$a \in \mathbb{Q}^{m(m-1)/2}$, clearing denominators in the rational Column Representation Vector
realization yields $n > 0$, $r \in \mathbb{Q}$ with $r > 0$, and an $m \times n$
$m$-Hadamardesque matrix $M$ with entries in $\{\pm r\}$ realizing $a$. -/
theorem exists_rat_const_modulus_isHadamardesque {m : ℕ} (hm : 2 ≤ m)
    (a : Fin (m * (m - 1) / 2) → ℚ) :
    ∃ (n : ℕ) (r : ℚ) (M : Matrix (Fin m) (Fin n) ℝ),
      0 < n ∧ 0 < r ∧ IsHadamardesque M ∧
        (∀ i j, M i j = (r : ℝ) ∨ M i j = -(r : ℝ)) ∧
        rowPairwiseDotProduct M = (fun q ↦ (a q : ℝ)) ∧
        ∀ (i j : Fin m) (hij : i < j), dotProduct (M i) (M j) = (a (pairIdx i j hij) : ℝ) := by
  obtain ⟨n, r, M, hn, hr, hM, hent, hv⟩ :=
    exists_rat_const_modulus_isHadamardesque_of_pos_vec (by omega : 0 < m)
      (shiftedRatColRepVec_pos a)
  obtain ⟨hrow, hpair⟩ :=
    rowPairwiseDotProduct_eq_of_colRepVec hM (fun q ↦ (a q : ℝ)) fun q ↦ by
      rw [hv]; exact dotProduct_shiftedRatColRepVec a q
  exact ⟨n, r, M, hn, hr, hM, hent, hrow, hpair⟩

/-- Constant-rational-modulus realization ($m \ge 2$) for a real target vector
$a \in \mathbb{R}^{m(m-1)/2}$ whose coordinates all lie in $\mathbb{Q}$. -/
theorem exists_rat_const_modulus_isHadamardesque_of_rat_coords {m : ℕ} (hm : 2 ≤ m)
    {a : Fin (m * (m - 1) / 2) → ℝ} (ha : ∀ q, ∃ q₀ : ℚ, (q₀ : ℝ) = a q) :
    ∃ (n : ℕ) (r : ℚ) (M : Matrix (Fin m) (Fin n) ℝ),
      0 < n ∧ 0 < r ∧ IsHadamardesque M ∧
        (∀ i j, M i j = (r : ℝ) ∨ M i j = -(r : ℝ)) ∧
        rowPairwiseDotProduct M = a ∧
        ∀ (i j : Fin m) (hij : i < j), dotProduct (M i) (M j) = a (pairIdx i j hij) := by
  choose a₀ ha₀ using ha
  obtain ⟨n, r, M, hn, hr, hM, hent, hrow, hpair⟩ :=
    exists_rat_const_modulus_isHadamardesque hm a₀
  rw [funext ha₀] at hrow
  exact ⟨n, r, M, hn, hr, hM, hent, hrow, fun i j hij ↦ by rw [hpair i j hij, ha₀]⟩

/-! ### 4. Constant-Irrational-Modulus Realization -/

/-- Constant-irrational-modulus realization ($m \ge 2$): duplicating each column of the rational
constant-modulus realization and dividing by $\sqrt{2}$ yields $n > 0$, an irrational $r > 0$, and
an $m \times n$ $m$-Hadamardesque matrix $M$ with entries in $\{\pm r\}$ realizing $a$. -/
theorem exists_irrational_const_modulus_isHadamardesque {m : ℕ} (hm : 2 ≤ m)
    (a : Fin (m * (m - 1) / 2) → ℚ) :
    ∃ (n : ℕ) (r : ℝ) (M : Matrix (Fin m) (Fin n) ℝ),
      0 < n ∧ 0 < r ∧ Irrational r ∧ IsHadamardesque M ∧
        (∀ i j, M i j = r ∨ M i j = -r) ∧
        rowPairwiseDotProduct M = (fun q ↦ (a q : ℝ)) ∧
        ∀ (i j : Fin m) (hij : i < j), dotProduct (M i) (M j) = (a (pairIdx i j hij) : ℝ) := by
  obtain ⟨n₀, r₀, M₀, hn₀, hr₀, hM₀, hent₀, hrow₀, _⟩ :=
    exists_rat_const_modulus_isHadamardesque hm a
  obtain ⟨r', M', -, hr'_pos, hirr, hM', hent', hv'⟩ :=
    exists_irrational_const_modulus_of_rat_const_modulus (by omega : 0 < m) hr₀ hM₀ hent₀
  have hrow' : rowPairwiseDotProduct M' = (fun q ↦ (a q : ℝ)) := by
    rw [rowPairwiseDotProduct_eq_mulVec_colRepVec hM', hv',
      ← rowPairwiseDotProduct_eq_mulVec_colRepVec hM₀, hrow₀]
  refine ⟨2 * n₀, r', M', by omega, hr'_pos, hirr, hM', hent', hrow', fun i j hij ↦ ?_⟩
  rw [← rowPairwiseDotProduct_pairIdx M' hij, hrow']

/-- Constant-irrational-modulus realization ($m \ge 2$) for a real target vector
$a \in \mathbb{R}^{m(m-1)/2}$ whose coordinates all lie in $\mathbb{Q}$. -/
theorem exists_irrational_const_modulus_isHadamardesque_of_rat_coords {m : ℕ} (hm : 2 ≤ m)
    {a : Fin (m * (m - 1) / 2) → ℝ} (ha : ∀ q, ∃ q₀ : ℚ, (q₀ : ℝ) = a q) :
    ∃ (n : ℕ) (r : ℝ) (M : Matrix (Fin m) (Fin n) ℝ),
      0 < n ∧ 0 < r ∧ Irrational r ∧ IsHadamardesque M ∧
        (∀ i j, M i j = r ∨ M i j = -r) ∧
        rowPairwiseDotProduct M = a ∧
        ∀ (i j : Fin m) (hij : i < j), dotProduct (M i) (M j) = a (pairIdx i j hij) := by
  choose a₀ ha₀ using ha
  obtain ⟨n, r, M, hn, hr, hirr, hM, hent, hrow, hpair⟩ :=
    exists_irrational_const_modulus_isHadamardesque hm a₀
  rw [funext ha₀] at hrow
  exact ⟨n, r, M, hn, hr, hirr, hM, hent, hrow, fun i j hij ↦ by rw [hpair i j hij, ha₀]⟩

/-! ### 5. Mixed Rational/Irrational Obstruction for Constant-Modulus Matrices -/

/-- Mixed rational/irrational obstruction: if $a \in \mathbb{R}^{m(m-1)/2}$ contains both a
nonzero rational coordinate $a_{q_1} = c \in \mathbb{Q} \setminus \{0\}$ and an irrational
coordinate $a_{q_2} \in \mathbb{R} \setminus \mathbb{Q}$, then no real matrix $M$ with entries in
$\{r, -r\}$ (for any $r \in \mathbb{R}$, rational or irrational) can satisfy
`rowPairwiseDotProduct M = a`. -/
theorem not_exists_const_modulus_of_rat_and_irrational {m : ℕ}
    {a : Fin (m * (m - 1) / 2) → ℝ} {q₁ q₂ : Fin (m * (m - 1) / 2)} {c : ℚ}
    (hc : c ≠ 0) (hq₁ : a q₁ = (c : ℝ)) (hq₂ : Irrational (a q₂)) :
    ¬ ∃ (n : ℕ) (r : ℝ) (M : Matrix (Fin m) (Fin n) ℝ),
      (∀ i j, M i j = r ∨ M i j = -r) ∧ rowPairwiseDotProduct M = a := by
  rintro ⟨n, r, M, hent, hrow⟩
  obtain ⟨⟨⟨i₁, j₁⟩, h₁⟩, rfl⟩ := (upperTriangularEquiv m).surjective q₁
  obtain ⟨⟨⟨i₂, j₂⟩, h₂⟩, rfl⟩ := (upperTriangularEquiv m).surjective q₂
  change i₁ < j₁ at h₁
  change i₂ < j₂ at h₂
  rw [upperTriangularEquiv_apply, ← hrow, rowPairwiseDotProduct_pairIdx] at hq₁
  rw [upperTriangularEquiv_apply, ← hrow, rowPairwiseDotProduct_pairIdx] at hq₂
  obtain ⟨s₁, hs₁⟩ := dotProduct_rows_eq_int_mul_sq_of_entries_pm hent i₁ j₁
  obtain ⟨s₂, hs₂⟩ := dotProduct_rows_eq_int_mul_sq_of_entries_pm hent i₂ j₂
  rw [hs₁] at hq₁; rw [hs₂] at hq₂
  have hc_real : (c : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hc
  have hs₁_ne : (s₁ : ℝ) ≠ 0 := fun h0 ↦ hc_real (by rw [← hq₁, h0, zero_mul])
  have hr2 : r ^ 2 = (c : ℝ) / (s₁ : ℝ) := eq_div_of_mul_eq hs₁_ne (by linarith)
  apply hq₂
  refine ⟨(s₂ : ℚ) * c / (s₁ : ℚ), ?_⟩
  push_cast; rw [hr2]; field_simp

/-- Sharpness witness for every $m \ge 3$: there exists an explicit target vector
$a \in \mathbb{R}^{m(m-1)/2} \setminus \mathbb{Q}^{m(m-1)/2}$ (taking value $1$ on rows $(0, 1)$,
$\sqrt{2}$ on rows $(0, 2)$, and $0$ elsewhere) that is realized by an $m$-Hadamardesque matrix
over $\mathbb{R}$, yet admits no $\pm r$ matrix realization for any $r \in \mathbb{R}$ (rational or
irrational). -/
theorem exists_unrealizable_const_modulus_target {m : ℕ} (hm : 3 ≤ m) :
    ∃ a : Fin (m * (m - 1) / 2) → ℝ,
      (¬ ∀ q, ∃ q₀ : ℚ, (q₀ : ℝ) = a q) ∧
      (∃ (n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ),
        0 < n ∧ IsHadamardesque M ∧ rowPairwiseDotProduct M = a) ∧
      ¬ ∃ (n : ℕ) (r : ℝ) (M : Matrix (Fin m) (Fin n) ℝ),
        (∀ i j, M i j = r ∨ M i j = -r) ∧ rowPairwiseDotProduct M = a := by
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  let i₂ : Fin m := ⟨2, by omega⟩
  let q₁ : Fin (m * (m - 1) / 2) := pairIdx i₀ i₁ (by simp [i₀, i₁])
  let q₂ : Fin (m * (m - 1) / 2) := pairIdx i₀ i₂ (by simp [i₀, i₂])
  have hne : q₂ ≠ q₁ := fun heq ↦ by
    have hval := congrArg Fin.val heq; simp [q₁, q₂, i₀, i₁, i₂] at hval
  let a : Fin (m * (m - 1) / 2) → ℝ :=
    fun q ↦ if q = q₁ then 1 else if q = q₂ then Real.sqrt 2 else 0
  have ha₁ : a q₁ = ((1 : ℚ) : ℝ) := by simp [a]
  have ha₂ : a q₂ = Real.sqrt 2 := by simp [a, hne]
  have hirr₂ : Irrational (a q₂) := ha₂ ▸ irrational_sqrt_two
  refine ⟨a, fun hall ↦ let ⟨q₀, hq₀⟩ := hall q₂; hirr₂ ⟨q₀, hq₀⟩, ?_,
    not_exists_const_modulus_of_rat_and_irrational one_ne_zero ha₁ hirr₂⟩
  obtain ⟨n, M, hn, hM, hrow, _⟩ :=
    exists_isHadamardesque_rowPairwiseDotProduct (by omega : 2 ≤ m) a
  exact ⟨n, M, hn, hM, hrow⟩

end Papers.arxiv_2303_12713

end
