module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Kazemian, Markus Helfert, "A
   lightweight Encryption Method For Privacy-Preserving in Process Mining", arXiv:2304.03579,
   https://arxiv.org/abs/2304.03579, DOI:
   https://doi.org/10.1109/DASC/PiCom/CBDCom/Cy59711.2023.10361442. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2304_03579.Haar
public import Papers.arxiv_2304_03579.Paillier
public import Papers.arxiv_2304_03579.WalshHadamard

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Computational Complexity Analysis of HTE, WHE, and PHE

This module formalizes Section 5.2 (Proof 1, Proof 2, Equations (11)–(13), Table 3, and Figure 2,
`main.tex:328-348`, `main.tex:358-383`) of Kazemian and Helfert (`arXiv:2304.03579`).

## Main definitions

* `Papers.arxiv_2304_03579.matrixZeroCount`, `Papers.arxiv_2304_03579.matrixNonzeroCount`,
  `Papers.arxiv_2304_03579.rowNonzeroCount`: exact zero and nonzero entry counts of a finite
  matrix.
* `Papers.arxiv_2304_03579.sparseMulCount` and `Papers.arxiv_2304_03579.sparseAddCount`:
  exact multiplication and addition counts for a sparse matrix-vector product skipping zero entries
  (Equations (12)–(13), `main.tex:371-374`).
* `Papers.arxiv_2304_03579.binPowMod` and `Papers.arxiv_2304_03579.binPowMulCount`:
  square-and-multiply modular exponentiation and its exact modular-multiplication count.
* `Papers.arxiv_2304_03579.naivePowMulCount`: repeated-multiplication exponentiation count
  `x - 1`.

## Main results

* `Papers.arxiv_2304_03579.unnormHaarMatrix_zeroCount_one` and
  `Papers.arxiv_2304_03579.unnormHaarMatrix_zeroCount_succ`: exact base case `z(H_2) = 0` and
  recurrence `z(H_{2^(l+1)}) = 2(2^(2l) - 2^l) + 2 z(H_{2^l})` (Equation (11), `main.tex:366`).
* `Papers.arxiv_2304_03579.scaledHaarMatrix_zeroCount_closed`: closed form
  `z(H̃_{2^l}) = (2 ^ l) ^ 2 - 2 ^ l * (l + 1)`.
* `Papers.arxiv_2304_03579.hte_mul_count` and `Papers.arxiv_2304_03579.hte_add_count`:
  Equations (12)–(13) (`Mul_{2^l} = (2^l)^2 - z(H_{2^l}) = 2^l (l + 1)` and
  `Add_{2^l} = (2^l)^2 - 2^l - z(H_{2^l}) = 2^l l`).
* `Papers.arxiv_2304_03579.hte_mul_isBigO_sq`,
  `Papers.arxiv_2304_03579.hte_total_ops_isBigO_sq`, and
  `Papers.arxiv_2304_03579.hte_mul_isLittleO_sq`: HTE is `O(N^2)` (Proof 2, `main.tex:360, 377`)
  and in fact strictly `o(N^2)`.
* `Papers.arxiv_2304_03579.hte_mul_lt_whe_mul`, `Papers.arxiv_2304_03579.hte_add_lt_whe_add`,
  and `Papers.arxiv_2304_03579.table3_hte_whe_counts`: strict superiority of HTE over WHE for
  all `l ≥ 2` (`N ≥ 4`, Figure 2, `main.tex:379`) and exact verification of Table 3 at `N = 8`.
* `Papers.arxiv_2304_03579.binPowMod_eq`, `Papers.arxiv_2304_03579.binPowMulCount_le`,
  `Papers.arxiv_2304_03579.phe_total_mul_le_paper_order`, and
  `Papers.arxiv_2304_03579.table3_phe_mul_overcount`: Proof 1 big-`O` upper bound
  `O(∑ g^{x_i})`, exact logarithmic binary-exponentiation bound, and Table 3 overcount
  counterexample (`main.tex:339-341, 362`).
-/

public section

namespace Papers.arxiv_2304_03579

open Matrix Filter
open scoped Asymptotics

/-! ### Exact zero counts and sparse matrix-vector operation counts -/

/-- Exact number of zero entries in a finite matrix `A` (`z(A)` in Equation (11)). -/
noncomputable def matrixZeroCount {m n R : Type*} [Fintype m] [Fintype n] [Zero R]
    (A : Matrix m n R) : ℕ := by
  classical
  exact (Finset.univ.filter fun p : m × n ↦ A p.1 p.2 = 0).card

/-- Exact number of nonzero entries in a finite matrix `A`. -/
noncomputable def matrixNonzeroCount {m n R : Type*} [Fintype m] [Fintype n] [Zero R]
    (A : Matrix m n R) : ℕ := by
  classical
  exact (Finset.univ.filter fun p : m × n ↦ A p.1 p.2 ≠ 0).card

/-- Exact number of nonzero entries in row `i` of a finite matrix `A`. -/
noncomputable def rowNonzeroCount {m n R : Type*} [Fintype n] [Zero R]
    (A : Matrix m n R) (i : m) : ℕ := by
  classical
  exact (Finset.univ.filter fun j : n ↦ A i j ≠ 0).card

/-- Number of multiplications required for the sparse matrix-vector product `A *ᵥ x` skipping zero
entries (`Mul_N` in Equation (12), `main.tex:371`). -/
noncomputable def sparseMulCount {m n R : Type*} [Fintype m] [Fintype n] [Zero R]
    (A : Matrix m n R) : ℕ :=
  matrixNonzeroCount A

/-- Number of additions required for the sparse matrix-vector product `A *ᵥ x` skipping zero
entries: each row `i` with `k_i` nonzero entries requires `k_i - 1` additions (`Add_N` in
Equation (13), `main.tex:374`). -/
noncomputable def sparseAddCount {m n R : Type*} [Fintype m] [Fintype n] [Zero R]
    (A : Matrix m n R) : ℕ :=
  ∑ i : m, (rowNonzeroCount A i - 1)

/-- Zero and nonzero counts partition all `card m * card n` entries of `A`. -/
theorem matrixZeroCount_add_nonzeroCount {m n R : Type*} [Fintype m] [Fintype n] [Zero R]
    (A : Matrix m n R) :
    matrixZeroCount A + matrixNonzeroCount A = Fintype.card m * Fintype.card n := by
  classical
  unfold matrixZeroCount matrixNonzeroCount
  simp only [Finset.card_filter, ← Finset.sum_add_distrib]
  have h1 : ∀ p : m × n, (if A p.1 p.2 = 0 then 1 else 0) +
      (if A p.1 p.2 ≠ 0 then 1 else 0) = 1 := fun p ↦ by
    by_cases h : A p.1 p.2 = 0 <;> simp [h]
  simp_rw [h1]
  simp [Fintype.card_prod]

/-- `sparseMulCount A = card m * card n - matrixZeroCount A`. -/
theorem sparseMulCount_eq_sub_zeroCount {m n R : Type*} [Fintype m] [Fintype n] [Zero R]
    (A : Matrix m n R) :
    sparseMulCount A = Fintype.card m * Fintype.card n - matrixZeroCount A := by
  have h := matrixZeroCount_add_nonzeroCount A
  unfold sparseMulCount
  omega

/-- Total nonzero count equals the sum of row nonzero counts. -/
theorem matrixNonzeroCount_eq_sum_rowNonzeroCount {m n R : Type*} [Fintype m] [Fintype n] [Zero R]
    (A : Matrix m n R) :
    matrixNonzeroCount A = ∑ i : m, rowNonzeroCount A i := by
  classical
  unfold matrixNonzeroCount rowNonzeroCount
  simp only [Finset.card_filter]
  rw [Fintype.sum_prod_type]

/-- Whenever every row of `A` has at least one nonzero entry,
`sparseAddCount A = card m * card n - card m - matrixZeroCount A`. -/
theorem sparseAddCount_eq_sub_zeroCount {m n R : Type*} [Fintype m] [Fintype n] [Zero R]
    (A : Matrix m n R) (hrow : ∀ i : m, 1 ≤ rowNonzeroCount A i) :
    sparseAddCount A = Fintype.card m * Fintype.card n - Fintype.card m - matrixZeroCount A := by
  have hcard : Fintype.card m = ∑ _i : m, 1 := by simp
  have hsum : sparseAddCount A + Fintype.card m = matrixNonzeroCount A := by
    rw [sparseAddCount, matrixNonzeroCount_eq_sum_rowNonzeroCount, hcard, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := hrow i
    omega
  have htot := matrixZeroCount_add_nonzeroCount A
  omega

/-- Matrices with identical zero patterns have identical zero counts, multiplication counts, and
addition counts. -/
theorem matrixZeroCount_congr_zero_iff {m n R S : Type*} [Fintype m] [Fintype n] [Zero R] [Zero S]
    {A : Matrix m n R} {B : Matrix m n S} (h : ∀ i j, A i j = 0 ↔ B i j = 0) :
    matrixZeroCount A = matrixZeroCount B ∧
      sparseMulCount A = sparseMulCount B ∧
      sparseAddCount A = sparseAddCount B := by
  classical
  have hz : matrixZeroCount A = matrixZeroCount B := by
    unfold matrixZeroCount
    simp only [Finset.card_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [h p.1 p.2]
  have hmul : sparseMulCount A = sparseMulCount B := by
    rw [sparseMulCount_eq_sub_zeroCount, sparseMulCount_eq_sub_zeroCount, hz]
  have hrow : ∀ i : m, rowNonzeroCount A i = rowNonzeroCount B i := fun i ↦ by
    unfold rowNonzeroCount
    simp only [Finset.card_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [not_iff_not.mpr (h i j)]
  have hadd : sparseAddCount A = sparseAddCount B := by
    unfold sparseAddCount
    refine Finset.sum_congr rfl fun i _ ↦ by rw [hrow i]
  exact ⟨hz, hmul, hadd⟩

/-! ### Proof 2: Haar matrix zero count and operation counts (Equations (11)–(13)) -/

/-- Zero count of `unnormHaarMatrix 0 = [1]` is `0`. -/
theorem unnormHaarMatrix_zeroCount_zero : matrixZeroCount (unnormHaarMatrix 0) = 0 := by
  classical
  unfold matrixZeroCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _
  rw [unnormHaarMatrix_zero_apply]
  norm_num

/-- **Equation (11) recurrence (`main.tex:366`)**:
`z(H_{2^(l+1)}) = 2 * (2 ^ (2 * l) - 2 ^ l) + 2 * z(H_{2^l})` for all `l : ℕ`. -/
theorem unnormHaarMatrix_zeroCount_succ (l : ℕ) :
    matrixZeroCount (unnormHaarMatrix (l + 1)) =
      2 * (2 ^ (2 * l) - 2 ^ l) + 2 * matrixZeroCount (unnormHaarMatrix l) := by
  classical
  unfold matrixZeroCount
  simp only [Finset.card_filter]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  -- Split rows of `H_{2^(l+1)}` into top half `< 2 ^ l` and bottom half `≥ 2 ^ l`.
  have hrow_split :
      (∑ i : Fin (2 ^ (l + 1)), ∑ j : Fin (2 ^ (l + 1)),
          if unnormHaarMatrix (l + 1) i j = 0 then 1 else 0) =
        (∑ i : Fin (2 ^ l), ∑ j : Fin (2 ^ (l + 1)),
            if unnormHaarMatrix (l + 1) ⟨i.val, by rw [pow_succ]; omega⟩ j = 0 then 1 else 0) +
        (∑ r : Fin (2 ^ l), ∑ j : Fin (2 ^ (l + 1)),
            if unnormHaarMatrix (l + 1) ⟨2 ^ l + r.val, by rw [pow_succ]; omega⟩ j = 0
            then 1 else 0) := by
    let e : Fin (2 ^ l) ⊕ Fin (2 ^ l) ≃ Fin (2 ^ (l + 1)) :=
      { toFun
          | Sum.inl i => ⟨i.val, by rw [pow_succ]; omega⟩
          | Sum.inr r => ⟨2 ^ l + r.val, by rw [pow_succ]; omega⟩
        invFun i :=
          if h : i.val < 2 ^ l then Sum.inl ⟨i.val, h⟩
          else Sum.inr ⟨i.val - 2 ^ l, by rw [pow_succ] at i; omega⟩
        left_inv x := by
          cases x with
          | inl i => simp [i.isLt]
          | inr r =>
            have h : ¬(2 ^ l + r.val < 2 ^ l) := by omega
            simp [h]
        right_inv i := by
          by_cases h : i.val < 2 ^ l
          · simp [h]
          · simp only [h, ↓reduceDIte]
            ext; dsimp; omega }
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    rfl
  rw [hrow_split]
  -- Top half: every zero in `H_{2^l}` doubles across pairs `(2*k, 2*k+1)`.
  have htop :
      (∑ i : Fin (2 ^ l), ∑ j : Fin (2 ^ (l + 1)),
          if unnormHaarMatrix (l + 1) ⟨i.val, by rw [pow_succ]; omega⟩ j = 0 then 1 else 0) =
        2 * ∑ i : Fin (2 ^ l), ∑ k : Fin (2 ^ l),
          if unnormHaarMatrix l i k = 0 then 1 else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Equiv.sum_comp (finPowTwoProdEquiv l), Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Fin.sum_univ_two]
    simp only [finPowTwoProdEquiv_apply, Fin.val_zero, add_zero, Fin.val_one]
    rw [unnormHaarMatrix_succ_of_lt i.isLt, unnormHaarMatrix_succ_of_lt i.isLt]
    have hi_id : (⟨(⟨i.val, by rw [pow_succ]; omega⟩ : Fin (2 ^ (l + 1))).val, i.isLt⟩ :
        Fin (2 ^ l)) = i := by ext; rfl
    have hk0 : (⟨2 * k.val / 2, by omega⟩ : Fin (2 ^ l)) = k := by ext; dsimp; omega
    have hk1 : (⟨(2 * k.val + 1) / 2, by omega⟩ : Fin (2 ^ l)) = k := by ext; dsimp; omega
    rw [hi_id, hk0, hk1]
    omega
  -- Bottom half: each row `2 ^ l + r` has `2 * (2 ^ l - 1)` zeros.
  have hbot :
      (∑ r : Fin (2 ^ l), ∑ j : Fin (2 ^ (l + 1)),
          if unnormHaarMatrix (l + 1) ⟨2 ^ l + r.val, by rw [pow_succ]; omega⟩ j = 0
          then 1 else 0) =
        2 * (2 ^ (2 * l) - 2 ^ l) := by
    have hrow_r : ∀ r : Fin (2 ^ l),
        (∑ j : Fin (2 ^ (l + 1)),
            if unnormHaarMatrix (l + 1) ⟨2 ^ l + r.val, by rw [pow_succ]; omega⟩ j = 0
            then 1 else 0) = 2 * (2 ^ l - 1) := fun r ↦ by
      rw [← Equiv.sum_comp (finPowTwoProdEquiv l), Fintype.sum_prod_type]
      have hpair : ∀ k : Fin (2 ^ l),
          (∑ b : Fin 2,
              if unnormHaarMatrix (l + 1) ⟨2 ^ l + r.val, by rw [pow_succ]; omega⟩
                (finPowTwoProdEquiv l (k, b)) = 0
              then 1 else 0) = if k = r then 0 else 2 := fun k ↦ by
        rw [Fin.sum_univ_two]
        simp only [finPowTwoProdEquiv_apply, Fin.val_zero, add_zero, Fin.val_one]
        rw [unnormHaarMatrix_succ_of_ge (Nat.le_add_right _ _),
          unnormHaarMatrix_succ_of_ge (Nat.le_add_right _ _)]
        have hd0 : 2 * k.val / 2 = k.val := by omega
        have hd1 : (2 * k.val + 1) / 2 = k.val := by omega
        have hm0 : 2 * k.val % 2 = 0 := by omega
        have hm1 : (2 * k.val + 1) % 2 ≠ 0 := by omega
        have hsub : 2 ^ l + r.val - 2 ^ l = r.val := Nat.add_sub_cancel_left _ _
        simp only [hd0, hd1, hm0, hm1, hsub, ↓reduceIte]
        by_cases hkr : k = r
        · subst hkr
          simp only [↓reduceIte]
          norm_num
        · have hv : k.val ≠ r.val := fun hv ↦ hkr (Fin.ext hv)
          simp only [hkr, hv, ↓reduceIte]
      simp_rw [hpair]
      have hconst : (∑ k : Fin (2 ^ l), if k = r then 0 else 2) + 2 = 2 ^ l * 2 := by
        have hadd : (∑ k : Fin (2 ^ l), if k = r then 0 else 2) +
            (∑ k : Fin (2 ^ l), if k = r then 2 else 0) =
            ∑ _k : Fin (2 ^ l), 2 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          split_ifs <;> omega
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hadd
        exact hadd
      have : 1 ≤ 2 ^ l := Nat.one_le_two_pow
      omega
    simp_rw [hrow_r]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hsq : 2 ^ (2 * l) = 2 ^ l * 2 ^ l := by rw [two_mul, pow_add]
    rw [hsq, Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
    ring_nf
  rw [htop, hbot, add_comm]

/-- **Equation (11) base case (`main.tex:366`)**: `z(H_2) = 0`. -/
theorem unnormHaarMatrix_zeroCount_one : matrixZeroCount (unnormHaarMatrix 1) = 0 := by
  rw [unnormHaarMatrix_zeroCount_succ 0, unnormHaarMatrix_zeroCount_zero]
  norm_num

/-- **Closed-form Haar zero count**: for all `l : ℕ`,
`z(H_{2^l}) = (2 ^ l) ^ 2 - 2 ^ l * (l + 1)`. -/
theorem unnormHaarMatrix_zeroCount_closed (l : ℕ) :
    matrixZeroCount (unnormHaarMatrix l) = (2 ^ l) ^ 2 - 2 ^ l * (l + 1) := by
  induction l with
  | zero =>
    rw [unnormHaarMatrix_zeroCount_zero]
    norm_num
  | succ l ih =>
    rw [unnormHaarMatrix_zeroCount_succ, ih]
    have hpow_le : 2 ^ l * (l + 1) ≤ (2 ^ l) ^ 2 := by
      have hlin : l + 1 ≤ 2 ^ l := Nat.succ_le_of_lt Nat.lt_two_pow_self
      calc 2 ^ l * (l + 1) ≤ 2 ^ l * 2 ^ l := Nat.mul_le_mul_left _ hlin
        _ = (2 ^ l) ^ 2 := (sq _).symm
    have hsq1 : 2 ^ (2 * l) = (2 ^ l) ^ 2 := by rw [two_mul, pow_add, sq]
    have hsq2 : (2 ^ (l + 1)) ^ 2 = 4 * (2 ^ l) ^ 2 := by rw [pow_succ]; ring
    have h1 : 2 ^ l ≤ (2 ^ l) ^ 2 := by
      have : 1 ≤ 2 ^ l := Nat.one_le_two_pow
      nlinarith
    have h2 : 2 ^ (l + 1) * (l + 1 + 1) = 2 * (2 ^ l * (l + 1)) + 2 * 2 ^ l := by
      rw [pow_succ]; ring
    rw [hsq1, hsq2, h2]
    omega

/-- All three Haar matrix normalizations have the exact same zero count. -/
theorem scaledHaarMatrix_zeroCount_eq (l : ℕ) :
    matrixZeroCount (scaledHaarMatrix l) = matrixZeroCount (unnormHaarMatrix l) :=
  (matrixZeroCount_congr_zero_iff (scaledHaarMatrix_eq_zero_iff_unnorm l)).1

/-- Normalized Haar matrix zero count equals un-normalized Haar matrix zero count. -/
theorem normHaarMatrix_zeroCount_eq (l : ℕ) :
    matrixZeroCount (normHaarMatrix l) = matrixZeroCount (unnormHaarMatrix l) :=
  (matrixZeroCount_congr_zero_iff (normHaarMatrix_eq_zero_iff_scaled l)).1.trans
    (scaledHaarMatrix_zeroCount_eq l)

/-- Closed-form zero count for `scaledHaarMatrix l`. -/
theorem scaledHaarMatrix_zeroCount_closed (l : ℕ) :
    matrixZeroCount (scaledHaarMatrix l) = (2 ^ l) ^ 2 - 2 ^ l * (l + 1) := by
  rw [scaledHaarMatrix_zeroCount_eq, unnormHaarMatrix_zeroCount_closed]

/-- Every row of `unnormHaarMatrix l` contains at least one nonzero entry. -/
theorem unnormHaarMatrix_rowNonzeroCount_pos (l : ℕ) (i : Fin (2 ^ l)) :
    1 ≤ rowNonzeroCount (unnormHaarMatrix l) i := by
  classical
  unfold rowNonzeroCount
  rw [Finset.one_le_card]
  induction l with
  | zero =>
    refine ⟨⟨0, by decide⟩, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, unnormHaarMatrix_zero_apply]
    norm_num
  | succ l ih =>
    by_cases hi : i.val < 2 ^ l
    · obtain ⟨k, hk⟩ := ih ⟨i.val, hi⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      refine ⟨⟨2 * k.val, by rw [pow_succ]; omega⟩, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [unnormHaarMatrix_succ_of_lt hi]
      have hdiv : (⟨2 * k.val / 2, by omega⟩ : Fin (2 ^ l)) = k := by ext; dsimp; omega
      rwa [hdiv]
    · have hige : 2 ^ l ≤ i.val := by omega
      let r : ℕ := i.val - 2 ^ l
      have hr : r < 2 ^ l := by rw [pow_succ] at i; omega
      refine ⟨⟨2 * r, by rw [pow_succ]; omega⟩, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [unnormHaarMatrix_succ_of_ge hige]
      have hd : 2 * r / 2 = i.val - 2 ^ l := by dsimp [r]; omega
      have hm : 2 * r % 2 = 0 := by omega
      simp only [hd, hm, ↓reduceIte]
      norm_num

/-- Every row of `scaledHaarMatrix l` contains at least one nonzero entry. -/
theorem scaledHaarMatrix_rowNonzeroCount_pos (l : ℕ) (i : Fin (2 ^ l)) :
    1 ≤ rowNonzeroCount (scaledHaarMatrix l) i := by
  classical
  have heq : rowNonzeroCount (scaledHaarMatrix l) i = rowNonzeroCount (unnormHaarMatrix l) i := by
    unfold rowNonzeroCount
    simp only [Finset.card_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [not_iff_not.mpr (scaledHaarMatrix_eq_zero_iff_unnorm l i j)]
  rw [heq]
  exact unnormHaarMatrix_rowNonzeroCount_pos l i

/-- **Equation (12) (`main.tex:371`)**: HTE multiplication count
`Mul_{2^l} = (2 ^ l) ^ 2 - z(H_{2^l}) = 2 ^ l * (l + 1)`. -/
theorem hte_mul_count (l : ℕ) :
    sparseMulCount (scaledHaarMatrix l) = (2 ^ l) ^ 2 - matrixZeroCount (scaledHaarMatrix l) ∧
      sparseMulCount (scaledHaarMatrix l) = 2 ^ l * (l + 1) := by
  have hsub : sparseMulCount (scaledHaarMatrix l) =
      (2 ^ l) ^ 2 - matrixZeroCount (scaledHaarMatrix l) := by
    rw [sparseMulCount_eq_sub_zeroCount, Fintype.card_fin, sq]
  refine ⟨hsub, ?_⟩
  rw [hsub, scaledHaarMatrix_zeroCount_closed]
  have hle : 2 ^ l * (l + 1) ≤ (2 ^ l) ^ 2 := by
    have hlin : l + 1 ≤ 2 ^ l := Nat.succ_le_of_lt Nat.lt_two_pow_self
    calc 2 ^ l * (l + 1) ≤ 2 ^ l * 2 ^ l := Nat.mul_le_mul_left _ hlin
      _ = (2 ^ l) ^ 2 := (sq _).symm
  omega

/-- **Equation (13) (`main.tex:374`)**: HTE addition count
`Add_{2^l} = (2 ^ l) ^ 2 - 2 ^ l - z(H_{2^l}) = 2 ^ l * l`. -/
theorem hte_add_count (l : ℕ) :
    sparseAddCount (scaledHaarMatrix l) =
        (2 ^ l) ^ 2 - 2 ^ l - matrixZeroCount (scaledHaarMatrix l) ∧
      sparseAddCount (scaledHaarMatrix l) = 2 ^ l * l := by
  have hsub : sparseAddCount (scaledHaarMatrix l) =
      (2 ^ l) ^ 2 - 2 ^ l - matrixZeroCount (scaledHaarMatrix l) := by
    rw [sparseAddCount_eq_sub_zeroCount _ (scaledHaarMatrix_rowNonzeroCount_pos l),
      Fintype.card_fin, sq]
  refine ⟨hsub, ?_⟩
  rw [hsub, scaledHaarMatrix_zeroCount_closed]
  have hle : 2 ^ l * (l + 1) ≤ (2 ^ l) ^ 2 := by
    have hlin : l + 1 ≤ 2 ^ l := Nat.succ_le_of_lt Nat.lt_two_pow_self
    calc 2 ^ l * (l + 1) ≤ 2 ^ l * 2 ^ l := Nat.mul_le_mul_left _ hlin
      _ = (2 ^ l) ^ 2 := (sq _).symm
  have hmul : 2 ^ l * (l + 1) = 2 ^ l * l + 2 ^ l := by ring
  omega

/-! ### Walsh-Hadamard operation counts, comparison (Figure 2, Table 3), and asymptotics -/

/-- The Walsh-Hadamard matrix `H̄_{2^l}` has zero count `0` (`main.tex:170`). -/
theorem whe_zeroCount (l : ℕ) : matrixZeroCount (walshHadamardMatrix l) = 0 := by
  classical
  unfold matrixZeroCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _
  exact walshHadamardMatrix_entry_ne_zero l p.1 p.2

/-- WHE multiplication count is `(2 ^ l) ^ 2` and addition count is `(2 ^ l) ^ 2 - 2 ^ l`. -/
theorem whe_mul_and_add_count (l : ℕ) :
    sparseMulCount (walshHadamardMatrix l) = (2 ^ l) ^ 2 ∧
      sparseAddCount (walshHadamardMatrix l) = (2 ^ l) ^ 2 - 2 ^ l := by
  have hmul : sparseMulCount (walshHadamardMatrix l) = (2 ^ l) ^ 2 := by
    rw [sparseMulCount_eq_sub_zeroCount, whe_zeroCount, Fintype.card_fin, sq, Nat.sub_zero]
  have hrow : ∀ i : Fin (2 ^ l), 1 ≤ rowNonzeroCount (walshHadamardMatrix l) i := fun i ↦ by
    classical
    unfold rowNonzeroCount
    rw [Finset.one_le_card]
    refine ⟨⟨0, Nat.two_pow_pos l⟩, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact walshHadamardMatrix_entry_ne_zero l i ⟨0, Nat.two_pow_pos l⟩
  have hadd : sparseAddCount (walshHadamardMatrix l) = (2 ^ l) ^ 2 - 2 ^ l := by
    rw [sparseAddCount_eq_sub_zeroCount _ hrow, whe_zeroCount, Fintype.card_fin, sq, Nat.sub_zero]
  exact ⟨hmul, hadd⟩

/-- **Strict superiority of HTE over WHE in multiplications (Figure 2, `main.tex:379`)**:
for every `l ≥ 2` (`N = 2 ^ l ≥ 4`), `Mul^{HTE}_{2^l} < Mul^{WHE}_{2^l}`. -/
theorem hte_mul_lt_whe_mul {l : ℕ} (hl : 2 ≤ l) :
    sparseMulCount (scaledHaarMatrix l) < sparseMulCount (walshHadamardMatrix l) := by
  rw [(hte_mul_count l).2, (whe_mul_and_add_count l).1, sq]
  have hstrict : l + 1 < 2 ^ l := by
    induction l, hl using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      rw [pow_succ]
      have : 4 ≤ 2 ^ k := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right two_pos hk
      omega
  exact Nat.mul_lt_mul_of_pos_left hstrict (Nat.two_pow_pos l)

/-- **Strict superiority of HTE over WHE in additions**:
for every `l ≥ 2`, `Add^{HTE}_{2^l} < Add^{WHE}_{2^l}`. -/
theorem hte_add_lt_whe_add {l : ℕ} (hl : 2 ≤ l) :
    sparseAddCount (scaledHaarMatrix l) < sparseAddCount (walshHadamardMatrix l) := by
  rw [(hte_add_count l).2, (whe_mul_and_add_count l).2]
  have hmul := hte_mul_lt_whe_mul hl
  rw [(hte_mul_count l).2, (whe_mul_and_add_count l).1] at hmul
  have h1 : 2 ^ l * (l + 1) = 2 ^ l * l + 2 ^ l := by ring
  omega

/-- **Table 3 HTE and WHE verification (`main.tex:339-341`)**: at `N = 2 ^ 3 = 8`,
HTE uses `32` multiplications and `24` additions while WHE uses `64` multiplications and
`56` additions. -/
theorem table3_hte_whe_counts :
    sparseMulCount (scaledHaarMatrix 3) = 32 ∧
      sparseAddCount (scaledHaarMatrix 3) = 24 ∧
      sparseMulCount (walshHadamardMatrix 3) = 64 ∧
      sparseAddCount (walshHadamardMatrix 3) = 56 := by
  rw [(hte_mul_count 3).2, (hte_add_count 3).2, (whe_mul_and_add_count 3).1,
    (whe_mul_and_add_count 3).2]
  norm_num

/-- **Asymptotic order of HTE multiplications (Proof 2, `main.tex:360, 377`)**:
`Mul_{2^l} = O((2 ^ l) ^ 2)` as `l → ∞`. -/
theorem hte_mul_isBigO_sq :
    (fun l : ℕ ↦ (sparseMulCount (scaledHaarMatrix l) : ℝ)) =O[atTop]
      (fun l : ℕ ↦ ((2 ^ l : ℝ) ^ 2)) := by
  refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun l ↦ ?_)
  rw [(hte_mul_count l).2, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity), one_mul]
  have hle : 2 ^ l * (l + 1) ≤ (2 ^ l) ^ 2 := by
    have hlin : l + 1 ≤ 2 ^ l := Nat.succ_le_of_lt Nat.lt_two_pow_self
    calc 2 ^ l * (l + 1) ≤ 2 ^ l * 2 ^ l := Nat.mul_le_mul_left _ hlin
      _ = (2 ^ l) ^ 2 := (sq _).symm
  exact_mod_cast hle

/-- **Asymptotic order of total HTE arithmetic operations (Proof 2, `main.tex:360, 377`)**:
`Mul_{2^l} + Add_{2^l} = O((2 ^ l) ^ 2)` as `l → ∞`. -/
theorem hte_total_ops_isBigO_sq :
    (fun l : ℕ ↦ ((sparseMulCount (scaledHaarMatrix l) +
        sparseAddCount (scaledHaarMatrix l) : ℕ) : ℝ)) =O[atTop]
      (fun l : ℕ ↦ ((2 ^ l : ℝ) ^ 2)) := by
  refine Asymptotics.IsBigO.of_bound 2 (Eventually.of_forall fun l ↦ ?_)
  rw [(hte_mul_count l).2, (hte_add_count l).2, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  have hle : 2 ^ l * (l + 1) + 2 ^ l * l ≤ 2 * (2 ^ l) ^ 2 := by
    have hlin : l + 1 ≤ 2 ^ l := Nat.succ_le_of_lt Nat.lt_two_pow_self
    have h1 : 2 ^ l * (l + 1) ≤ (2 ^ l) ^ 2 := by
      calc 2 ^ l * (l + 1) ≤ 2 ^ l * 2 ^ l := Nat.mul_le_mul_left _ hlin
        _ = (2 ^ l) ^ 2 := (sq _).symm
    have h2 : 2 ^ l * l ≤ (2 ^ l) ^ 2 := le_trans (Nat.mul_le_mul_left _ (Nat.le_succ l)) h1
    omega
  exact_mod_cast hle

/-- **Sharper asymptotic order of HTE**: `Mul_{2^l} = 2 ^ l * (l + 1)` is strictly `o((2 ^ l) ^ 2)`
as `l → ∞`. -/
theorem hte_mul_isLittleO_sq :
    (fun l : ℕ ↦ (sparseMulCount (scaledHaarMatrix l) : ℝ)) =o[atTop]
      (fun l : ℕ ↦ ((2 ^ l : ℝ) ^ 2)) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / c)
  refine Filter.eventually_atTop.mpr ⟨max K 4, fun l hl ↦ ?_⟩
  have hlK : K ≤ l := le_trans (le_max_left _ _) hl
  have hl4 : 4 ≤ l := le_trans (le_max_right _ _) hl
  rw [(hte_mul_count l).2, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  -- For `m ≥ 4`, `m * (m + 1) ≤ 2 * 2 ^ m`, hence `(l + 1) / 2 ^ l ≤ 2 / l ≤ 2 / K < c`.
  have hquad_all : ∀ m, 4 ≤ m → m * (m + 1) ≤ 2 * 2 ^ m := fun m hm ↦ by
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      rw [pow_succ]
      have : 2 * k + 2 ≤ k * (k + 1) := by nlinarith
      nlinarith
  have hquad : l * (l + 1) ≤ 2 * 2 ^ l := hquad_all l hl4
  have h2pos : (0 : ℝ) < (2 ^ l : ℝ) := by positivity
  have hlpos : (0 : ℝ) < (l : ℝ) := by
    have : 0 < l := by omega
    exact_mod_cast this
  have hKlt : 2 / c < (l : ℝ) := lt_of_lt_of_le hK (by exact_mod_cast hlK)
  have h2lc : (2 : ℝ) / (l : ℝ) < c := by
    rw [div_lt_iff₀ hlpos]
    have := (div_lt_iff₀ hc).mp hKlt
    linarith
  have hquadR : (l : ℝ) * ((l : ℝ) + 1) ≤ 2 * (2 ^ l : ℝ) := by exact_mod_cast hquad
  have hratio : ((l : ℝ) + 1) ≤ c * (2 ^ l : ℝ) := by
    have hstep1 : ((l : ℝ) + 1) ≤ (2 / (l : ℝ)) * (2 ^ l : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlpos]
      linarith
    have hstep2 : (2 / (l : ℝ)) * (2 ^ l : ℝ) ≤ c * (2 ^ l : ℝ) :=
      mul_le_mul_of_nonneg_right h2lc.le h2pos.le
    exact le_trans hstep1 hstep2
  have hcast : ((2 ^ l * (l + 1) : ℕ) : ℝ) = (2 ^ l : ℝ) * ((l : ℝ) + 1) := by push_cast; ring
  rw [hcast, sq]
  nlinarith

/-! ### Proof 1: PHE complexity, exponentiation bounds, and Table 3 analysis (`main.tex:359-362`) -/

/-- Exact `lcm`/`gcd` relation cited in Proof 1 (`main.tex:362`):
`lcm(j - 1, k - 1) = (j - 1) * (k - 1) / gcd(j - 1, k - 1)`. -/
theorem lcm_eq_mul_div_gcd (j k : ℕ) :
    Nat.lcm (j - 1) (k - 1) = (j - 1) * (k - 1) / Nat.gcd (j - 1) (k - 1) := by
  by_cases hg : Nat.gcd (j - 1) (k - 1) = 0
  · have hj : j - 1 = 0 := (Nat.gcd_eq_zero_iff.mp hg).1
    simp [hj]
  · rw [← Nat.gcd_mul_lcm (j - 1) (k - 1), Nat.mul_div_right _ (Nat.pos_of_ne_zero hg)]

/-- Concrete binary (square-and-multiply) modular exponentiation computing `g ^ x % m`. -/
def binPowMod (g x m : ℕ) : ℕ :=
  if x = 0 then 1 % m
  else
    let half := binPowMod g (x / 2) m
    let sq := half * half % m
    if x % 2 = 0 then sq else sq * g % m
termination_by x

/-- Exact modular multiplication count performed by `binPowMod g x m`. -/
def binPowMulCount (x : ℕ) : ℕ :=
  if x = 0 then 0
  else binPowMulCount (x / 2) + (if x % 2 = 0 then 1 else 2)
termination_by x

/-- Evaluation of `binPowMulCount` at `0`, `1`, and `2`. -/
theorem binPowMulCount_zero : binPowMulCount 0 = 0 := by
  unfold binPowMulCount; simp

/-- Evaluation of `binPowMulCount` at `1`. -/
theorem binPowMulCount_one : binPowMulCount 1 = 2 := by
  unfold binPowMulCount; simp [binPowMulCount_zero]

/-- Evaluation of `binPowMulCount` at `2`. -/
theorem binPowMulCount_two : binPowMulCount 2 = 3 := by
  unfold binPowMulCount; simp [binPowMulCount_one]

/-- Correctness of `binPowMod`: `binPowMod g x m = g ^ x % m` for all `g, x, m`. -/
theorem binPowMod_eq (g x m : ℕ) : binPowMod g x m = g ^ x % m := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    unfold binPowMod
    by_cases hx : x = 0
    · simp [hx]
    · simp only [hx, ↓reduceIte]
      have hlt : x / 2 < x := Nat.div_lt_self (Nat.pos_of_ne_zero hx) one_lt_two
      rw [ih (x / 2) hlt]
      by_cases hmod : x % 2 = 0
      · simp only [hmod, ↓reduceIte]
        have hx2 : x = x / 2 + x / 2 := by omega
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← pow_add, ← hx2]
      · simp only [hmod, ↓reduceIte]
        have hx2 : x = x / 2 + x / 2 + 1 := by omega
        have hsq : g ^ (x / 2) % m * (g ^ (x / 2) % m) % m = g ^ (x / 2 + x / 2) % m := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← pow_add]
        rw [hsq, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← pow_succ, ← hx2]

/-- Logarithmic upper bound on binary modular exponentiation multiplications:
`binPowMulCount x ≤ 2 * (Nat.log 2 x + 1)` for all `x : ℕ`. -/
theorem binPowMulCount_le (x : ℕ) : binPowMulCount x ≤ 2 * (Nat.log 2 x + 1) := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    unfold binPowMulCount
    by_cases hx : x = 0
    · simp [hx]
    · simp only [hx, ↓reduceIte]
      by_cases hx1 : x = 1
      · subst hx1
        simp [binPowMulCount]
      · have h2le : 2 ≤ x := by omega
        have hlt : x / 2 < x := Nat.div_lt_self (by omega) one_lt_two
        have hih := ih (x / 2) hlt
        have hlog : Nat.log 2 (x / 2) + 1 = Nat.log 2 x := by
          rw [Nat.log_div_base 2 x]
          have hpos : 1 ≤ Nat.log 2 x := Nat.log_pos one_lt_two h2le
          omega
        split_ifs <;> omega

/-- Multiplication count for naive repeated multiplication computing `g ^ x`: `x - 1`. -/
def naivePowMulCount (x : ℕ) : ℕ := x - 1

/-- For `g ≥ 2` and any `x : ℕ`, both `naivePowMulCount x` and `binPowMulCount x` are bounded by
`2 * g ^ x` (and `naivePowMulCount x ≤ g ^ x`). -/
theorem powMulCount_le_base_pow {g : ℕ} (hg : 2 ≤ g) (x : ℕ) :
    naivePowMulCount x ≤ g ^ x ∧ binPowMulCount x ≤ 2 * g ^ x := by
  have h2x : 2 ^ x ≤ g ^ x := Nat.pow_le_pow_left hg x
  have hlt : x < 2 ^ x := Nat.lt_two_pow_self
  have hnaive : naivePowMulCount x ≤ g ^ x := by
    unfold naivePowMulCount
    omega
  have hbin : binPowMulCount x ≤ 2 * g ^ x := by
    have hb := binPowMulCount_le x
    have hlog_le : Nat.log 2 x + 1 ≤ 2 ^ x := by
      have : Nat.log 2 x ≤ x := Nat.log_le_self 2 x
      omega
    omega
  exact ⟨hnaive, hbin⟩

/-- **Proof 1 big-`O` upper bound (`main.tex:360, 362`)**:
for `g ≥ 2` and any vector `x : Fin N → ℕ`, the total multiplications of both naive repeated
multiplication and binary modular exponentiation across all `N` entries are bounded by
`2 * ∑ i, g ^ (x i)`. -/
theorem phe_total_mul_le_paper_order {N g : ℕ} (hg : 2 ≤ g) (x : Fin N → ℕ) :
    (∑ i : Fin N, naivePowMulCount (x i)) ≤ ∑ i : Fin N, g ^ (x i) ∧
      (∑ i : Fin N, binPowMulCount (x i)) ≤ 2 * ∑ i : Fin N, g ^ (x i) := by
  refine ⟨Finset.sum_le_sum fun i _ ↦ (powMulCount_le_base_pow hg (x i)).1, ?_⟩
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ (powMulCount_le_base_pow hg (x i)).2

/-- **Strict gap between actual exponentiation multiplication count and `g ^ x - 1`**:
for every `g ≥ 2` and `x ≥ 1`, naive repeated multiplication uses `x - 1 < g ^ x - 1`
multiplications. -/
theorem naivePowMulCount_lt_base_pow_sub_one {g x : ℕ} (hg : 2 ≤ g) (hx : 1 ≤ x) :
    naivePowMulCount x < g ^ x - 1 := by
  have h2x : 2 ^ x ≤ g ^ x := Nat.pow_le_pow_left hg x
  have hlt : x < 2 ^ x := Nat.lt_two_pow_self
  unfold naivePowMulCount
  omega

/-- **Table 3 PHE multiplication-count discrepancy (`main.tex:341, 362`)**:
on Table 3's `Case ID` vector `x = ![1, 2, 1, 2, 1, 1, 2, 2]` with `g = 22`, Table 3's claimed
formula `(∑ i, 22 ^ (x i)) - 8` evaluates to `2016`, whereas naive repeated multiplication uses
only `4` multiplications and binary modular exponentiation uses only `20` multiplications. -/
theorem table3_phe_mul_overcount :
    let x : Fin 8 → ℕ := ![1, 2, 1, 2, 1, 1, 2, 2]
    ((∑ i : Fin 8, 22 ^ (x i)) - 8 = 2016) ∧
      (∑ i : Fin 8, naivePowMulCount (x i)) = 4 ∧
      (∑ i : Fin 8, binPowMulCount (x i)) = 20 := by
  intro x
  refine ⟨by decide, by decide, ?_⟩
  rw [Fin.sum_univ_eight]
  simp [x, binPowMulCount_one, binPowMulCount_two]

end Papers.arxiv_2304_03579
