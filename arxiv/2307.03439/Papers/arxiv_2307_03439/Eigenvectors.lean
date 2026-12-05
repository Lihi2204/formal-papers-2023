module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miloslav Znojil, "Zig-zag-matrix algebras
   and solvable quasi-Hermitian quantum models", arXiv:2307.03439 (v1),
   https://arxiv.org/abs/2307.03439, DOI: https://doi.org/10.1088/1751-8121/ace8d5. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03439.Defs
public import Papers.arxiv_2307_03439.ZigZagAlgebra
public import PaperLib.LinearAlgebra.Matrix.Diagonalizable
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Closed-Form Eigenvectors and Diagonalizability of Zig-Zag and Transposed Zig-Zag Matrices

This module builds on `Papers.arxiv_2307_03439.ZigZagAlgebra` to formalize Sections 2 and 3 of
Miloslav Znojil, *"Zig-zag-matrix algebras and solvable quasi-Hermitian quantum models"*
(`arXiv:2307.03439v1`), constructing closed-form eigenvector matrices and proving diagonalizability
for both zig-zag matrices $H^{(ZZM)}(\vec{a}, \vec{c})$ and transposed zig-zag matrices
$H^{(TZZM)}(\vec{a}, \vec{c}) = (H^{(ZZM)}(\vec{a}, \vec{c}))^T$:

1. **Unit-diagonal inverse identities and truncation helpers**: Entrywise `finsum` multiplication
   `infZigZagMatrix_mul_finsum`, zero-truncation embeddings `truncExtendDiag` and
   `truncExtendOffDiag`, and exact two-sided inverses `zigZagMatrix_one_mul_neg`,
   `transZigZagMatrix_one_mul_neg`, `infZigZagColFinite_one_mul_neg`, and
   `infTransZigZagColFinite_one_mul_neg` for unit-diagonal zig-zag and transposed zig-zag matrices
   (using the product formulas in `Papers.arxiv_2307_03439.ZigZagAlgebra`).
2. **Infinite-$M$ and truncated matrix of solutions**: `infEigenDiagX`, `infEigenOffDiagY`,
   `infSolutionMatrix`, `infSolutionRcfMatrix`, and `infSolutionColFinite` solving
   $H^{(ZZM)}(\vec{a}, \vec{c}) Q_{\mathrm{solution}} =
   Q_{\mathrm{solution}} \mathrm{diag}(\vec{a})$ with nonzero columns (entrywise and on
   `ℕ →₀ Kᵐᵒᵖ` via `Matrix.ColFinite.toEnd`), together with the finite-$M$ zero-truncation
   `truncExtendDiag`, `truncExtendOffDiag`, and `truncSolutionMatrix`.
3. **Unit-diagonal eigenvectors and diagonalizability of $H^{(ZZM)}$**: `zzEigenParam`,
   `infZzEigenParam`, `zzEigenMatrix`, `zzEigenMatrixInv`, `infZzEigenColFinite`, and
   `infZzEigenRcfMatrix`, proving invertibility, similarity diagonalization, column-wise
   Schrödinger equations, uniqueness of `zzEigenParam`, and `Matrix.IsDiagonalizable`.
4. **Unit-diagonal ketket eigenvectors and diagonalizability of $H^{(TZZM)}$**: `tzzEigenParam`,
   `infTzzEigenParam`, `tzzEigenMatrix`, `tzzEigenMatrixInv`, `infTzzEigenColFinite`, and
   `infTzzEigenRcfMatrix`, proving invertibility, similarity diagonalization, column-wise ketket
   Schrödinger equations, uniqueness of `tzzEigenParam`, and `Matrix.IsDiagonalizable`.

## Indexing convention

1-based indices $1, 2, \dots, M$ in `main.tex` correspond to 0-based
indices `0, 1, ..., M - 1` (`Fin M`) or `0, 1, 2, ...` (`ℕ`): 1-based odd $k$ corresponds to 0-based
`Even k`, and 1-based even $k$ corresponds to 0-based `Odd k`.

## Main declarations

* **Zig-zag algebra helpers & unit-diagonal inverses**: `zzMulDiag`, `zzMulOffDiag`,
  `infZzMulDiag`, `infZzMulOffDiag`, `infZigZagMatrix_mul_finsum`, `truncExtendDiag`,
  `truncExtendOffDiag`, `truncZigZagMatrix_eq`, `zigZagMatrix_one_mul_neg`,
  `zigZagMatrix_neg_mul_one`, `transZigZagMatrix_one_mul_neg`, `transZigZagMatrix_neg_mul_one`,
  `infZigZagColFinite_one_mul_neg`, `infZigZagColFinite_neg_mul_one`,
  `infTransZigZagColFinite_one_mul_neg`, `infTransZigZagColFinite_neg_mul_one`
  (building on `Papers.arxiv_2307_03439.ZigZagAlgebra`).
* **Matrix of solutions and truncation**: `infEigenDiagX`, `infEigenOffDiagY`,
  `infSolutionMatrix`, `infSolutionRcfMatrix`, `infSolutionColFinite`,
  `infZigZagColFinite_mul_infSolutionColFinite`, `infZigZagRcfMatrix_mul_infSolutionRcfMatrix`,
  `infSolutionMatrix_col_nonzero`, `infZigZagMatrix_mulVec_infSolutionMatrix_col`,
  `toEnd_infZigZagColFinite_colFinsupp`, `infSolutionColVec`, `infZigZag_finsupp_eigenvec`,
  `truncExtendDiag`, `truncExtendOffDiag`, `truncSolutionMatrix`,
  `zigZagMatrix_mul_truncSolutionMatrix`.
* **Unit-diagonal ZZM eigenvectors**: `zzEigenParam`, `infZzEigenParam`, `zzEigenMatrix`,
  `zzEigenMatrixInv`, `zzEigenMatrix_mul_inv`, `zzEigenMatrixInv_mul`, `isUnit_zzEigenMatrix`,
  `zzEigenMatrix_inv_eq`, `zigZagMatrix_mul_zzEigenMatrix`,
  `zzEigenMatrixInv_mul_zigZagMatrix_mul_zzEigenMatrix`, `zzEigenMatrix_col_ne_zero`,
  `zigZagMatrix_mulVec_zzEigenMatrix_col`, `isDiagonalizable_zigZagMatrix`,
  `zzEigenParam_eq_of_mul_diagonal`, `infZzEigenColFinite`,
  `infZigZagColFinite_mul_infZzEigenColFinite`.
* **Unit-diagonal TZZM eigenvectors**: `tzzEigenParam`, `infTzzEigenParam`, `tzzEigenMatrix`,
  `tzzEigenMatrixInv`, `tzzEigenMatrix_mul_inv`, `tzzEigenMatrixInv_mul`,
  `isUnit_tzzEigenMatrix`, `tzzEigenMatrix_inv_eq`, `transZigZagMatrix_mul_tzzEigenMatrix`,
  `tzzEigenMatrixInv_mul_transZigZagMatrix_mul_tzzEigenMatrix`, `tzzEigenMatrix_col_ne_zero`,
  `transZigZagMatrix_mulVec_tzzEigenMatrix_col`, `isDiagonalizable_transZigZagMatrix`,
  `tzzEigenParam_eq_of_mul_diagonal`, `infTzzEigenColFinite`,
  `infTransZigZagColFinite_mul_infTzzEigenColFinite`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2307.03439v1`), building on the
matrix-algebra product rules (Lemma 6, Eqs. (24)–(27)) in
`Papers.arxiv_2307_03439.ZigZagAlgebra`:
* Appendix A (Lemma 6 / Lemma 8 unit-diagonal inverse specializations): `zigZagMatrix_one_mul_neg`,
  `zigZagMatrix_neg_mul_one`, `transZigZagMatrix_one_mul_neg`, `transZigZagMatrix_neg_mul_one`,
  `infZigZagColFinite_one_mul_neg`, `infTransZigZagColFinite_one_mul_neg`.
* Section 2, Lemma 1 (`\label{lemmaacko}`, Eqs. (6)–(10)) and finite-$M$ truncation remark:
  `infEigenDiagX`, `infEigenOffDiagY`, `infSolutionMatrix`, `infSolutionRcfMatrix`,
  `infSolutionColFinite`, `infZigZagColFinite_mul_infSolutionColFinite`,
  `infSolutionMatrix_col_nonzero`, `infZigZagMatrix_mulVec_infSolutionMatrix_col`,
  `truncExtendDiag`, `truncExtendOffDiag`, `truncSolutionMatrix`,
  `zigZagMatrix_mul_truncSolutionMatrix`.
* Section 2, Lemma 2 (`\label{lemmaackobe}`, Eqs. (11)–(12)): `zzEigenParam`, `infZzEigenParam`,
  `zzEigenMatrix`, `zzEigenMatrixInv`, `zigZagMatrix_mul_zzEigenMatrix`,
  `zzEigenMatrixInv_mul_zigZagMatrix_mul_zzEigenMatrix`, `isDiagonalizable_zigZagMatrix`,
  `infZzEigenColFinite`, `infZigZagColFinite_mul_infZzEigenColFinite`.
* Section 3, Lemma 3 (`\label{lemmaTackobe}`, Eqs. (15)–(17) / `\label{defel}`): `tzzEigenParam`,
  `infTzzEigenParam`, `tzzEigenMatrix`, `tzzEigenMatrixInv`,
  `transZigZagMatrix_mul_tzzEigenMatrix`,
  `tzzEigenMatrixInv_mul_transZigZagMatrix_mul_tzzEigenMatrix`,
  `isDiagonalizable_transZigZagMatrix`, `infTzzEigenColFinite`,
  `infTransZigZagColFinite_mul_infTzzEigenColFinite`.

## Formalization Notes

* In `main.tex` (`arXiv:2307.03439v1`), Eq. (12) (in Lemma 2) and Eq. (17) (`\label{defel}`, in
  Lemma 3) write
  $q_k = -c_k / (a_k - a_{k+1})$ for all $k = 1, \dots, M-1$. In fact, the unit-diagonal
  eigenvalue equations $H^{(ZZM)}(\vec{a}, \vec{c}) H^{(ZZM)}(\vec{1}, \vec{q}) =
  H^{(ZZM)}(\vec{1}, \vec{q}) \mathrm{diag}(\vec{a})$ and $H^{(TZZM)}(\vec{a}, \vec{c})
  H^{(TZZM)}(\vec{1}, \vec{q}^{(T)}) = H^{(TZZM)}(\vec{1}, \vec{q}^{(T)}) \mathrm{diag}(\vec{a})$
  uniquely determine alternating signs (proved in `zzEigenParam_eq_of_mul_diagonal` and
  `tzzEigenParam_eq_of_mul_diagonal`): $q_k = (-1)^{k-1} c_k / (a_k - a_{k+1})$ (0-based
  `((-1) ^ k) * c k / (a k - a (k + 1))`) for $H^{(ZZM)}$ and $q_k^{(T)} = (-1)^k c_k /
  (a_k - a_{k+1})$ (0-based `((-1) ^ (k + 1)) * c k / (a k - a (k + 1))`) for $H^{(TZZM)}$.
* Lemma 1 (`\label{lemmaacko}`, Eqs. (7)–(10)) additionally requires $a_k \neq a_{k+1}$ for even
  1-based $k$ (`Odd k` in 0-based indexing), and Lemmas 2–3 require $a_k \neq a_{k+1}$ for all
  $k = 1, \dots, M-1$ (counterexamples in `Papers.arxiv_2307_03439.Errata`).
* In Section 2 (lines 517–523), formally setting $a_{M+1} = a_{M+2} = \dots = 0$ and
  $c_M = c_{M+1} = \dots = 0$ in Eqs. (9)–(10) produces nonzero eigenvector columns for all
  $n \in \{1, \dots, M\}$ when $M$ is even (`zigZagMatrix_mul_truncSolutionMatrix`,
  `truncSolutionMatrix_col_nonzero_of_even`), whereas for odd $M$ the $(M-1)$-st and $M$-th
  formulas divide by $c_M = 0$ (`errata_lemma1_odd_truncation_counterexample`, resolved by
  Lemma 2's unit-diagonal renormalization).
-/

@[expose] public section

namespace Papers.arxiv_2307_03439

open scoped Matrix

/-! ### 1. Algebra of zig-zag and transposed zig-zag matrices -/

section ZZMAlgebra

variable {M : ℕ} {R : Type*}

/-- Diagonal parameter vector `j ↦ a j * b j` for the product of two zig-zag matrices. -/
def zzMulDiag [Mul R] (a b : Fin M → R) : Fin M → R := fun j ↦ a j * b j

/-- Entrywise evaluation of `zzMulDiag`. -/
@[simp, grind =] theorem zzMulDiag_apply [Mul R] (a b : Fin M → R) (j : Fin M) :
    zzMulDiag a b j = a j * b j := rfl

/-- Off-diagonal parameter vector for the product of two $M \times M$ zig-zag matrices. -/
def zzMulOffDiag [Mul R] [Add R] (a b : Fin M → R) (c d : Fin (M - 1) → R) :
    Fin (M - 1) → R :=
  fun k ↦
    if Even k.val then c k * b ⟨k.val, by omega⟩ + a ⟨k.val + 1, by omega⟩ * d k
    else a ⟨k.val, by omega⟩ * d k + c k * b ⟨k.val + 1, by omega⟩

/-- Entrywise evaluation of `zzMulOffDiag`. -/
@[simp, grind =] theorem zzMulOffDiag_apply [Mul R] [Add R]
    (a b : Fin M → R) (c d : Fin (M - 1) → R) (k : Fin (M - 1)) :
    zzMulOffDiag a b c d k =
      if Even k.val then c k * b ⟨k.val, by omega⟩ + a ⟨k.val + 1, by omega⟩ * d k
      else a ⟨k.val, by omega⟩ * d k + c k * b ⟨k.val + 1, by omega⟩ := rfl

/-- Diagonal parameter sequence `j ↦ a j * b j` for infinite zig-zag matrix multiplication. -/
def infZzMulDiag [Mul R] (a b : ℕ → R) : ℕ → R := fun j ↦ a j * b j

/-- Entrywise evaluation of `infZzMulDiag`. -/
@[simp, grind =] theorem infZzMulDiag_apply [Mul R] (a b : ℕ → R) (j : ℕ) :
    infZzMulDiag a b j = a j * b j := rfl

/-- Off-diagonal parameter sequence for infinite zig-zag matrix multiplication. -/
def infZzMulOffDiag [Mul R] [Add R] (a b c d : ℕ → R) : ℕ → R :=
  fun k ↦
    if Even k then c k * b k + a (k + 1) * d k
    else a k * d k + c k * b (k + 1)

/-- Entrywise evaluation of `infZzMulOffDiag`. -/
@[simp, grind =] theorem infZzMulOffDiag_apply [Mul R] [Add R] (a b c d : ℕ → R) (k : ℕ) :
    infZzMulOffDiag a b c d k =
      if Even k then c k * b k + a (k + 1) * d k
      else a k * d k + c k * b (k + 1) := rfl

private lemma finsum_infZigZagMatrix_mul_of_odd [Semiring R]
    (a b c d : ℕ → R) {i : ℕ} (hi : Odd i) (j : ℕ) :
    (∑ᶠ k : ℕ, infZigZagMatrix a c i k * infZigZagMatrix b d k j) =
      c (i - 1) * infZigZagMatrix b d (i - 1) j +
        a i * infZigZagMatrix b d i j +
        c i * infZigZagMatrix b d (i + 1) j := by
  have hi_pos : 1 ≤ i := Odd.pos hi
  have h1 : i - 1 ≠ i := by omega
  have h2 : i - 1 ≠ i + 1 := by omega
  rw [finsum_eq_sum_of_support_subset _ (s := ({i - 1, i, i + 1} : Finset ℕ))]
  · rw [Finset.sum_insert (by simp [h1, h2]), Finset.sum_insert (by simp),
      Finset.sum_singleton, infZigZagMatrix_subdiag_of_odd a c hi (by omega),
      infZigZagMatrix_diag, infZigZagMatrix_supdiag_of_odd a c hi rfl, add_assoc]
  · intro k hk
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hk1, hk2, hk3⟩
    apply hk
    have hdist : infZigZagMatrix a c i k = 0 := infZigZagMatrix_of_one_lt_dist a c (by omega)
    change infZigZagMatrix a c i k * _ = 0
    rw [hdist, zero_mul]

/-- Entrywise `finsum` multiplication identity for infinite zig-zag matrices. -/
theorem infZigZagMatrix_mul_finsum [Semiring R] (a b c d : ℕ → R) (i j : ℕ) :
    (∑ᶠ k : ℕ, infZigZagMatrix a c i k * infZigZagMatrix b d k j) =
      infZigZagMatrix (infZzMulDiag a b) (infZzMulOffDiag a b c d) i j := by
  rcases Nat.even_or_odd i with hi | hi
  · rw [finsum_eq_single _ i]
    · rw [infZigZagMatrix_diag]
      by_cases hij : i = j
      · subst hij; simp
      · rw [infZigZagMatrix_of_even_row b d hi hij, mul_zero,
          infZigZagMatrix_of_even_row _ _ hi hij]
    · intro k hki
      rw [infZigZagMatrix_of_even_row a c hi (Ne.symm hki), zero_mul]
  · have hi_pos : 1 ≤ i := Odd.pos hi
    rw [finsum_infZigZagMatrix_mul_of_odd a b c d hi j]
    have hi0_even : Even (i - 1) := by grind
    have hi1_even : Even (i + 1) := hi.add_one
    by_cases hji : j = i
    · subst hji
      rw [infZigZagMatrix_of_even_row b d hi0_even (by omega), mul_zero, zero_add,
        infZigZagMatrix_diag, infZigZagMatrix_of_even_row b d hi1_even (by omega),
        mul_zero, add_zero, infZigZagMatrix_diag, infZzMulDiag_apply]
    · by_cases hsub : j + 1 = i
      · have hj_eq : i - 1 = j := by omega
        have hj_even : Even j := by grind
        rw [hj_eq, infZigZagMatrix_diag, infZigZagMatrix_subdiag_of_odd b d hi hsub,
          infZigZagMatrix_of_one_lt_dist b d (Or.inr (by omega)), mul_zero, add_zero,
          infZigZagMatrix_subdiag_of_odd _ _ hi hsub, infZzMulOffDiag_apply,
          ite_eq_left hj_even, hsub]
      · by_cases hsup : i + 1 = j
        · rw [infZigZagMatrix_of_one_lt_dist b d (Or.inl (by omega)), mul_zero, zero_add,
            infZigZagMatrix_supdiag_of_odd b d hi hsup, hsup, infZigZagMatrix_diag,
            infZigZagMatrix_supdiag_of_odd _ _ hi hsup, infZzMulOffDiag_apply,
            ite_eq_right (Nat.not_even_iff_odd.mpr hi), ← hsup, add_comm]
        · have h0 : infZigZagMatrix b d (i - 1) j = 0 := by
            by_cases h2 : j + 2 = i
            · exact infZigZagMatrix_of_even_row b d hi0_even (by omega)
            · exact infZigZagMatrix_of_one_lt_dist b d (by omega)
          rw [h0, mul_zero, infZigZagMatrix_eq_zero_of_not_adj b d (Ne.symm hji) hsub hsup,
            mul_zero, infZigZagMatrix_of_even_row b d hi1_even hsup, mul_zero,
            add_zero, add_zero, infZigZagMatrix_eq_zero_of_not_adj _ _ (Ne.symm hji) hsub hsup]

/-- Zero-extension of `a : Fin M → R` to `ℕ → R` (`a_{M+1} = \dots = 0`). -/
def truncExtendDiag [Zero R] (a : Fin M → R) (i : ℕ) : R := if h : i < M then a ⟨i, h⟩ else 0

/-- Defining equation for `truncExtendDiag`. -/
theorem truncExtendDiag_def [Zero R] (a : Fin M → R) :
    truncExtendDiag a = fun i ↦ if h : i < M then a ⟨i, h⟩ else 0 := rfl

/-- Entrywise evaluation of `truncExtendDiag`. -/
@[simp, grind =] theorem truncExtendDiag_apply [Zero R] (a : Fin M → R) (i : ℕ) :
    truncExtendDiag a i = if h : i < M then a ⟨i, h⟩ else 0 := rfl

/-- Evaluation of `truncExtendDiag` inside `< M`. -/
theorem truncExtendDiag_of_lt [Zero R] (a : Fin M → R) {i : ℕ} (hi : i < M) :
    truncExtendDiag a i = a ⟨i, hi⟩ := dite_eq_left hi

/-- Evaluation of `truncExtendDiag` outside `< M`. -/
theorem truncExtendDiag_of_ge [Zero R] (a : Fin M → R) {i : ℕ} (hi : M ≤ i) :
    truncExtendDiag a i = 0 := dite_eq_right (Nat.not_lt.mpr hi)

/-- Zero-extension of `c : Fin (M - 1) → R` to `ℕ → R` (`c_M = c_{M+1} = \dots = 0`). -/
def truncExtendOffDiag [Zero R] (c : Fin (M - 1) → R) (k : ℕ) : R :=
  if h : k < M - 1 then c ⟨k, h⟩ else 0

/-- Defining equation for `truncExtendOffDiag`. -/
theorem truncExtendOffDiag_def [Zero R] (c : Fin (M - 1) → R) :
    truncExtendOffDiag c = fun k ↦ if h : k < M - 1 then c ⟨k, h⟩ else 0 := rfl

/-- Entrywise evaluation of `truncExtendOffDiag`. -/
@[simp, grind =] theorem truncExtendOffDiag_apply [Zero R] (c : Fin (M - 1) → R) (k : ℕ) :
    truncExtendOffDiag c k = if h : k < M - 1 then c ⟨k, h⟩ else 0 := rfl

/-- Evaluation of `truncExtendOffDiag` inside `< M - 1`. -/
theorem truncExtendOffDiag_of_lt [Zero R] (c : Fin (M - 1) → R) {k : ℕ} (hk : k < M - 1) :
    truncExtendOffDiag c k = c ⟨k, hk⟩ := dite_eq_left hk

/-- Evaluation of `truncExtendOffDiag` outside `< M - 1`. -/
theorem truncExtendOffDiag_of_ge [Zero R] (c : Fin (M - 1) → R) {k : ℕ} (hk : M - 1 ≤ k) :
    truncExtendOffDiag c k = 0 := dite_eq_right (Nat.not_lt.mpr hk)

/-- The top-left $M \times M$ block of `infZigZagMatrix (truncExtendDiag a) (truncExtendOffDiag c)`
coincides with `zigZagMatrix a c`. -/
theorem truncZigZagMatrix_eq [Zero R] (a : Fin M → R) (c : Fin (M - 1) → R) :
    Matrix.of (fun i j : Fin M ↦
      infZigZagMatrix (truncExtendDiag a) (truncExtendOffDiag c) i.val j.val) =
      zigZagMatrix a c := by
  ext i j
  rw [Matrix.of_apply, infZigZagMatrix_apply, zigZagMatrix_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hval : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
    rw [ite_eq_right hval, ite_eq_right hij]
    by_cases hsub : Odd i.val ∧ j.val + 1 = i.val
    · rw [ite_eq_left hsub, dite_eq_left hsub, truncExtendOffDiag_of_lt c (by omega)]
    · rw [ite_eq_right hsub, dite_eq_right hsub]
      by_cases hsup : Odd i.val ∧ i.val + 1 = j.val
      · rw [ite_eq_left hsup, dite_eq_left hsup, truncExtendOffDiag_of_lt c (by omega)]
      · rw [ite_eq_right hsup, dite_eq_right hsup]

private lemma zzMulOffDiag_eq_zigZagMulOffDiag [Semiring R]
    (a b : Fin M → R) (c d : Fin (M - 1) → R) :
    zzMulOffDiag a b c d = zigZagMulOffDiag a b c d := rfl

private lemma infZzMulOffDiag_eq_infZigZagMulOffDiag [Semiring R] (a b c d : ℕ → R) :
    infZzMulOffDiag a b c d = infZigZagMulOffDiag a b c d := rfl

private lemma infTransZigZagMulOffDiag_eq_infZzMulOffDiag [CommSemiring R] (a b c d : ℕ → R) :
    infTransZigZagMulOffDiag a b c d = infZzMulOffDiag b a d c := by
  ext k
  rw [infTransZigZagMulOffDiag_apply, infZzMulOffDiag_apply]
  split_ifs <;> simp [mul_comm]

/-- Right inverse identity `zigZagMatrix 1 q * zigZagMatrix 1 (-q) = 1` over any ring. -/
theorem zigZagMatrix_one_mul_neg [Ring R] (q : Fin (M - 1) → R) :
    zigZagMatrix (1 : Fin M → R) q * zigZagMatrix 1 (-q) = 1 := by
  rw [zigZagMatrix_mul, ← zzMulOffDiag_eq_zigZagMulOffDiag]
  change zigZagMatrix (zzMulDiag (1 : Fin M → R) 1) (zzMulOffDiag 1 1 q (-q)) = 1
  have hd : zzMulDiag (1 : Fin M → R) 1 = 1 := funext fun j ↦ mul_one 1
  have ho : zzMulOffDiag (1 : Fin M → R) 1 q (-q) = 0 := by
    ext k; rw [zzMulOffDiag_apply]; split_ifs <;> simp
  rw [hd, ho, zigZagMatrix_one_zero]

/-- Left inverse identity `zigZagMatrix 1 (-q) * zigZagMatrix 1 q = 1` over any ring. -/
theorem zigZagMatrix_neg_mul_one [Ring R] (q : Fin (M - 1) → R) :
    zigZagMatrix (1 : Fin M → R) (-q) * zigZagMatrix 1 q = 1 := by
  simpa using zigZagMatrix_one_mul_neg (M := M) (-q)

/-- Right inverse identity `transZigZagMatrix 1 q * transZigZagMatrix 1 (-q) = 1`. -/
theorem transZigZagMatrix_one_mul_neg [CommRing R] (q : Fin (M - 1) → R) :
    transZigZagMatrix (1 : Fin M → R) q * transZigZagMatrix 1 (-q) = 1 := by
  rw [transZigZagMatrix_def, transZigZagMatrix_def,
    ← Matrix.transpose_mul (zigZagMatrix 1 (-q)) (zigZagMatrix 1 q),
    zigZagMatrix_neg_mul_one, Matrix.transpose_one]

/-- Left inverse identity `transZigZagMatrix 1 (-q) * transZigZagMatrix 1 q = 1`. -/
theorem transZigZagMatrix_neg_mul_one [CommRing R] (q : Fin (M - 1) → R) :
    transZigZagMatrix (1 : Fin M → R) (-q) * transZigZagMatrix 1 q = 1 := by
  simpa using transZigZagMatrix_one_mul_neg (M := M) (-q)

/-- Right inverse identity `infZigZagColFinite 1 q * infZigZagColFinite 1 (-q) = 1`. -/
theorem infZigZagColFinite_one_mul_neg [Ring R] (q : ℕ → R) :
    infZigZagColFinite (1 : ℕ → R) q * infZigZagColFinite 1 (-q) = 1 := by
  rw [infZigZagColFinite_mul, ← infZzMulOffDiag_eq_infZigZagMulOffDiag]
  change infZigZagColFinite (infZzMulDiag (1 : ℕ → R) 1) (infZzMulOffDiag 1 1 q (-q)) = 1
  have hd : infZzMulDiag (1 : ℕ → R) 1 = 1 := funext fun j ↦ mul_one 1
  have ho : infZzMulOffDiag (1 : ℕ → R) 1 q (-q) = 0 := by
    ext k; rw [infZzMulOffDiag_apply]; split_ifs <;> simp
  rw [hd, ho, infZigZagColFinite_one_zero]

/-- Left inverse identity `infZigZagColFinite 1 (-q) * infZigZagColFinite 1 q = 1`. -/
theorem infZigZagColFinite_neg_mul_one [Ring R] (q : ℕ → R) :
    infZigZagColFinite (1 : ℕ → R) (-q) * infZigZagColFinite 1 q = 1 := by
  simpa using infZigZagColFinite_one_mul_neg (-q)

/-- Right inverse identity `infTransZigZagColFinite 1 q * infTransZigZagColFinite 1 (-q) = 1`. -/
theorem infTransZigZagColFinite_one_mul_neg [CommRing R] (q : ℕ → R) :
    infTransZigZagColFinite (1 : ℕ → R) q * infTransZigZagColFinite 1 (-q) = 1 := by
  rw [infTransZigZagColFinite_mul, infTransZigZagMulOffDiag_eq_infZzMulOffDiag]
  change infTransZigZagColFinite (infZzMulDiag (1 : ℕ → R) 1) (infZzMulOffDiag 1 1 (-q) q) = 1
  have hd : infZzMulDiag (1 : ℕ → R) 1 = 1 := funext fun j ↦ mul_one 1
  have ho : infZzMulOffDiag (1 : ℕ → R) 1 (-q) q = 0 := by
    ext k; rw [infZzMulOffDiag_apply]; split_ifs <;> simp
  rw [hd, ho]
  ext i j
  rw [infTransZigZagColFinite_apply, infTransZigZagMatrix_one_zero]
  by_cases hij : i = j
  · subst hij; simp
  · rw [Matrix.one_apply_ne hij, Matrix.ColFinite.one_apply_ne hij]

/-- Left inverse identity `infTransZigZagColFinite 1 (-q) * infTransZigZagColFinite 1 q = 1`. -/
theorem infTransZigZagColFinite_neg_mul_one [CommRing R] (q : ℕ → R) :
    infTransZigZagColFinite (1 : ℕ → R) (-q) * infTransZigZagColFinite 1 q = 1 := by
  simpa using infTransZigZagColFinite_one_mul_neg (-q)

private lemma infZigZagColFinite_mul_diag_of_offDiag [CommRing R] {a c x y : ℕ → R}
    (hoff : infZzMulOffDiag a x c y = infZzMulOffDiag x a y 0) :
    infZigZagColFinite a c * infZigZagColFinite x y =
      infZigZagColFinite x y * Matrix.ColFinite.diagonal a := by
  rw [← infZigZagColFinite_zero_offdiag a, infZigZagColFinite_mul, infZigZagColFinite_mul,
    ← infZzMulOffDiag_eq_infZigZagMulOffDiag, ← infZzMulOffDiag_eq_infZigZagMulOffDiag]
  exact congrArg₂ infZigZagColFinite (funext fun j ↦ mul_comm _ _) hoff

private lemma infZigZagRcfMatrix_mul_diag_of_offDiag [CommSemiring R] {a c x y : ℕ → R}
    (hoff : infZzMulOffDiag a x c y = infZzMulOffDiag x a y 0) :
    infZigZagRcfMatrix a c * infZigZagRcfMatrix x y =
      infZigZagRcfMatrix x y * infThetaDiagRcfMatrix a := by
  have hdiag : infThetaDiagRcfMatrix a = infZigZagRcfMatrix a 0 := by
    ext i j
    change infThetaDiag a i j = infZigZagMatrix a 0 i j
    rw [infThetaDiag_apply, infZigZagMatrix_apply]
    split_ifs <;> rfl
  rw [hdiag, infZigZagRcfMatrix_mul, infZigZagRcfMatrix_mul,
    ← infZzMulOffDiag_eq_infZigZagMulOffDiag, ← infZzMulOffDiag_eq_infZigZagMulOffDiag]
  exact congrArg₂ infZigZagRcfMatrix (funext fun j ↦ mul_comm _ _) hoff

private lemma inf_mulVec_col_of_mul_diag [CommRing R] {A Q : Matrix.ColFinite ℕ R} {a : ℕ → R}
    (h : A * Q = Q * Matrix.ColFinite.diagonal a) (n i : ℕ) :
    (∑ᶠ k : ℕ, A i k * Q k n) = a n * Q i n := by
  have hin : (A * Q) i n = (Q * Matrix.ColFinite.diagonal a) i n :=
    congrArg (fun M : Matrix.ColFinite ℕ R ↦ M i n) h
  rw [Matrix.ColFinite.mul_apply, Matrix.ColFinite.mul_apply] at hin
  refine hin.trans ?_
  rw [finsum_eq_single _ n]
  · rw [Matrix.ColFinite.diagonal_apply_same, mul_comm]
  · intro k hkn
    rw [Matrix.ColFinite.diagonal_apply_ne a hkn, mul_zero]

private lemma toEnd_colFinsupp_of_mul_diag [CommRing R] {A Q : Matrix.ColFinite ℕ R} {a : ℕ → R}
    (hcol : ∀ n i : ℕ, (∑ᶠ k : ℕ, A i k * Q k n) = a n * Q i n) (n : ℕ) :
    Matrix.ColFinite.toEnd A (Matrix.ColFinite.colFinsupp Q n) =
      MulOpposite.op (a n) • Matrix.ColFinite.colFinsupp Q n := by
  ext i
  rw [Finsupp.smul_apply, Matrix.ColFinite.colFinsupp_apply, smul_eq_mul,
    ← MulOpposite.op_mul, mul_comm _ (a n), ← hcol n i]
  have h1 :
      (Matrix.ColFinite.toEnd A (Matrix.ColFinite.colFinsupp Q n)) i =
        (Matrix.ColFinite.toEnd (A * Q) (Finsupp.single n 1)) i := by
    rw [Matrix.ColFinite.toEnd_mul]
    change (Matrix.ColFinite.toEnd A (Matrix.ColFinite.colFinsupp Q n)) i =
      (Matrix.ColFinite.toEnd A (Matrix.ColFinite.toEnd Q (Finsupp.single n 1))) i
    rw [Matrix.ColFinite.toEnd_single, one_smul]
  rw [h1, Matrix.ColFinite.toEnd_single_one_apply, Matrix.ColFinite.mul_apply]

end ZZMAlgebra

/-! ### 2. Infinite-dimensional matrix of solutions and finite-$M$ truncation -/

section MatrixOfSolutions

variable {K : Type*} [Field K]

/-- Diagonal parameter sequence $\vec{x}$ for $Q_{\mathrm{solution}} = H^{(ZZM)}(\vec{x}, \vec{y})$.
-/
def infEigenDiagX (a c : ℕ → K) : ℕ → K :=
  fun j ↦ if Even j then (a j - a (j + 1)) / c j else 1

/-- Defining equation for `infEigenDiagX`. -/
theorem infEigenDiagX_def (a c : ℕ → K) :
    infEigenDiagX a c = fun j ↦ if Even j then (a j - a (j + 1)) / c j else 1 := rfl

/-- Entrywise evaluation of `infEigenDiagX`. -/
@[simp, grind =] theorem infEigenDiagX_apply (a c : ℕ → K) (j : ℕ) :
    infEigenDiagX a c j = if Even j then (a j - a (j + 1)) / c j else 1 := rfl

/-- Evaluation of `infEigenDiagX` at a 0-based even index (`Even j`). -/
theorem infEigenDiagX_of_even (a c : ℕ → K) {j : ℕ} (hj : Even j) :
    infEigenDiagX a c j = (a j - a (j + 1)) / c j := ite_eq_left hj

/-- Evaluation of `infEigenDiagX` at a 0-based odd index (`Odd j`). -/
theorem infEigenDiagX_of_odd (a c : ℕ → K) {j : ℕ} (hj : Odd j) :
    infEigenDiagX a c j = 1 := ite_eq_right (Nat.not_even_iff_odd.mpr hj)

/-- Off-diagonal parameter sequence $\vec{y}$ for
$Q_{\mathrm{solution}} = H^{(ZZM)}(\vec{x}, \vec{y})$. -/
def infEigenOffDiagY (a c : ℕ → K) : ℕ → K :=
  fun k ↦
    if Even k then 1
    else -((a (k + 1) - a (k + 2)) * c k) / ((a k - a (k + 1)) * c (k + 1))

/-- Defining equation for `infEigenOffDiagY`. -/
theorem infEigenOffDiagY_def (a c : ℕ → K) :
    infEigenOffDiagY a c = fun k ↦
      if Even k then 1
      else -((a (k + 1) - a (k + 2)) * c k) / ((a k - a (k + 1)) * c (k + 1)) := rfl

/-- Entrywise evaluation of `infEigenOffDiagY`. -/
@[simp, grind =] theorem infEigenOffDiagY_apply (a c : ℕ → K) (k : ℕ) :
    infEigenOffDiagY a c k =
      if Even k then 1
      else -((a (k + 1) - a (k + 2)) * c k) / ((a k - a (k + 1)) * c (k + 1)) := rfl

/-- Evaluation of `infEigenOffDiagY` at a 0-based even index (`Even k`). -/
theorem infEigenOffDiagY_of_even (a c : ℕ → K) {k : ℕ} (hk : Even k) :
    infEigenOffDiagY a c k = 1 := ite_eq_left hk

/-- Evaluation of `infEigenOffDiagY` at a 0-based odd index (`Odd k`). -/
theorem infEigenOffDiagY_of_odd (a c : ℕ → K) {k : ℕ} (hk : Odd k) :
    infEigenOffDiagY a c k =
      -((a (k + 1) - a (k + 2)) * c k) / ((a k - a (k + 1)) * c (k + 1)) :=
  ite_eq_right (Nat.not_even_iff_odd.mpr hk)

/-- Infinite-dimensional matrix of solutions $Q_{\mathrm{solution}} = H^{(ZZM)}(\vec{x}, \vec{y})$.
-/
def infSolutionMatrix (a c : ℕ → K) : Matrix ℕ ℕ K :=
  infZigZagMatrix (infEigenDiagX a c) (infEigenOffDiagY a c)

/-- Defining equation for `infSolutionMatrix`. -/
theorem infSolutionMatrix_def (a c : ℕ → K) :
    infSolutionMatrix a c = infZigZagMatrix (infEigenDiagX a c) (infEigenOffDiagY a c) := rfl

/-- Entrywise evaluation of `infSolutionMatrix`. -/
@[simp, grind =] theorem infSolutionMatrix_apply (a c : ℕ → K) (i j : ℕ) :
    infSolutionMatrix a c i j =
      infZigZagMatrix (infEigenDiagX a c) (infEigenOffDiagY a c) i j := rfl

/-- Infinite-dimensional matrix of solutions realized in `Matrix.RcfMatrix ℕ K`. -/
def infSolutionRcfMatrix (a c : ℕ → K) : Matrix.RcfMatrix ℕ K :=
  infZigZagRcfMatrix (infEigenDiagX a c) (infEigenOffDiagY a c)

/-- Entry evaluation of `infSolutionRcfMatrix`. -/
@[simp, grind =] theorem infSolutionRcfMatrix_entry (a c : ℕ → K) :
    (infSolutionRcfMatrix a c).entry = infSolutionMatrix a c := rfl

/-- Infinite-dimensional matrix of solutions realized in `Matrix.ColFinite ℕ K`. -/
def infSolutionColFinite (a c : ℕ → K) : Matrix.ColFinite ℕ K :=
  infZigZagColFinite (infEigenDiagX a c) (infEigenOffDiagY a c)

/-- Entry evaluation of `infSolutionColFinite`. -/
@[simp, grind =] theorem infSolutionColFinite_apply (a c : ℕ → K) (i j : ℕ) :
    infSolutionColFinite a c i j = infSolutionMatrix a c i j := rfl

/-- Underlying `Matrix ℕ ℕ K` of `infSolutionColFinite`. -/
@[simp] theorem infSolutionColFinite_toMatrix (a c : ℕ → K) :
    (infSolutionColFinite a c).toMatrix = infSolutionMatrix a c := rfl

private lemma infZzMulOffDiag_solution (a c : ℕ → K)
    (hc : ∀ j : ℕ, Even j → c j ≠ 0) (ha : ∀ k : ℕ, Odd k → a k ≠ a (k + 1)) :
    infZzMulOffDiag a (infEigenDiagX a c) c (infEigenOffDiagY a c) =
      infZzMulOffDiag (infEigenDiagX a c) a (infEigenOffDiagY a c) 0 := by
  ext k
  rw [infZzMulOffDiag_apply, infZzMulOffDiag_apply]
  rcases Nat.even_or_odd k with hk | hk
  · rw [ite_eq_left hk, ite_eq_left hk, infEigenDiagX_apply, ite_eq_left hk,
      infEigenOffDiagY_of_even a c hk, Pi.zero_apply, mul_zero, add_zero, mul_one, one_mul]
    have hck : c k ≠ 0 := hc k hk
    field_simp; ring
  · have hnot : ¬Even k := Nat.not_even_iff_odd.mpr hk
    have hk1 : Even (k + 1) := hk.add_one
    rw [ite_eq_right hnot, ite_eq_right hnot, infEigenOffDiagY_of_odd a c hk,
      infEigenDiagX_apply, ite_eq_left hk1, Pi.zero_apply, mul_zero, zero_add]
    have hck1 : c (k + 1) ≠ 0 := hc (k + 1) hk1
    have hadiff : a k - a (k + 1) ≠ 0 := sub_ne_zero.mpr (ha k hk)
    field_simp; ring

/-- Intertwining identity `infZigZagColFinite a c * infSolutionColFinite a c =
infSolutionColFinite a c * Matrix.ColFinite.diagonal a`. -/
theorem infZigZagColFinite_mul_infSolutionColFinite (a c : ℕ → K)
    (hc : ∀ j : ℕ, Even j → c j ≠ 0) (ha : ∀ k : ℕ, Odd k → a k ≠ a (k + 1)) :
    infZigZagColFinite a c * infSolutionColFinite a c =
      infSolutionColFinite a c * Matrix.ColFinite.diagonal a :=
  infZigZagColFinite_mul_diag_of_offDiag (infZzMulOffDiag_solution a c hc ha)

/-- `Matrix.RcfMatrix` version of `infZigZagColFinite_mul_infSolutionColFinite`. -/
theorem infZigZagRcfMatrix_mul_infSolutionRcfMatrix (a c : ℕ → K)
    (hc : ∀ j : ℕ, Even j → c j ≠ 0) (ha : ∀ k : ℕ, Odd k → a k ≠ a (k + 1)) :
    infZigZagRcfMatrix a c * infSolutionRcfMatrix a c =
      infSolutionRcfMatrix a c * infThetaDiagRcfMatrix a :=
  infZigZagRcfMatrix_mul_diag_of_offDiag (infZzMulOffDiag_solution a c hc ha)

/-- Column-wise infinite-dimensional Schrödinger equation for `infSolutionMatrix`. -/
theorem infZigZagMatrix_mulVec_infSolutionMatrix_col (a c : ℕ → K)
    (hc : ∀ j : ℕ, Even j → c j ≠ 0) (ha : ∀ k : ℕ, Odd k → a k ≠ a (k + 1)) (n i : ℕ) :
    (∑ᶠ k : ℕ, infZigZagMatrix a c i k * infSolutionMatrix a c k n) =
      a n * infSolutionMatrix a c i n :=
  inf_mulVec_col_of_mul_diag (infZigZagColFinite_mul_infSolutionColFinite a c hc ha) n i

/-- Entrywise `Matrix ℕ ℕ K` multiplication identity for `infSolutionMatrix`. -/
theorem infZigZagMatrix_mul_infSolutionMatrix (a c : ℕ → K)
    (hc : ∀ j : ℕ, Even j → c j ≠ 0) (ha : ∀ k : ℕ, Odd k → a k ≠ a (k + 1)) (i n : ℕ) :
    (∑ᶠ k : ℕ, infZigZagMatrix a c i k * infSolutionMatrix a c k n) =
      ∑ᶠ k : ℕ, infSolutionMatrix a c i k * Matrix.diagonal a k n := by
  rw [infZigZagMatrix_mulVec_infSolutionMatrix_col a c hc ha n i, finsum_eq_single _ n]
  · simp [mul_comm]
  · intro k hkn; rw [Matrix.diagonal_apply_ne a hkn, mul_zero]

/-- Every column of `infSolutionMatrix a c` is nonzero (`1` at `(n, n)` or `(n + 1, n)`). -/
theorem infSolutionMatrix_col_nonzero (a c : ℕ → K) (n : ℕ) :
    ∃ i : ℕ, infSolutionMatrix a c i n ≠ 0 := by
  rcases Nat.even_or_odd n with hn | hn
  · exact ⟨n + 1, by
      rw [infSolutionMatrix_apply, infZigZagMatrix_subdiag_of_odd _ _ hn.add_one rfl,
        infEigenOffDiagY_of_even a c hn]; exact one_ne_zero⟩
  · exact ⟨n, by
      rw [infSolutionMatrix_apply, infZigZagMatrix_diag, infEigenDiagX_of_odd a c hn]
      exact one_ne_zero⟩

/-- Every finitely supported column `colFinsupp (infSolutionColFinite a c) n` is nonzero. -/
theorem infSolutionColFinite_colFinsupp_ne_zero (a c : ℕ → K) (n : ℕ) :
    Matrix.ColFinite.colFinsupp (infSolutionColFinite a c) n ≠ 0 := by
  obtain ⟨i, hi⟩ := infSolutionMatrix_col_nonzero a c n
  intro h0
  have h1 := DFunLike.congr_fun h0 i
  rw [Matrix.ColFinite.colFinsupp_apply, Finsupp.zero_apply] at h1
  exact hi (MulOpposite.op_inj.mp h1)

/-- Action of `Matrix.ColFinite.toEnd (infZigZagColFinite a c)` on `colFinsupp`. -/
theorem toEnd_infZigZagColFinite_colFinsupp (a c : ℕ → K)
    (hc : ∀ j : ℕ, Even j → c j ≠ 0) (ha : ∀ k : ℕ, Odd k → a k ≠ a (k + 1)) (n : ℕ) :
    Matrix.ColFinite.toEnd (infZigZagColFinite a c)
        (Matrix.ColFinite.colFinsupp (infSolutionColFinite a c) n) =
      MulOpposite.op (a n) • Matrix.ColFinite.colFinsupp (infSolutionColFinite a c) n :=
  toEnd_colFinsupp_of_mul_diag (infZigZagMatrix_mulVec_infSolutionMatrix_col a c hc ha) n

/-- The `n`-th column of `infSolutionMatrix a c` packaged in `ℕ →₀ K`. -/
noncomputable def infSolutionColVec (a c : ℕ → K) (n : ℕ) : ℕ →₀ K :=
  Finsupp.onFinset ({n - 1, n, n + 1} : Finset ℕ) (fun i ↦ infSolutionMatrix a c i n)
    fun i hi ↦ by
      have hsub := infZigZagMatrix_col_support_subset
        (infEigenDiagX a c) (infEigenOffDiagY a c) n hi
      simpa using hsub

/-- Entrywise evaluation of `infSolutionColVec`. -/
@[simp, grind =] theorem infSolutionColVec_apply (a c : ℕ → K) (n i : ℕ) :
    infSolutionColVec a c n i = infSolutionMatrix a c i n := rfl

/-- Every `infSolutionColVec a c n` is a nonzero vector in `ℕ →₀ K`. -/
theorem infSolutionColVec_ne_zero (a c : ℕ → K) (n : ℕ) : infSolutionColVec a c n ≠ 0 := by
  obtain ⟨i, hi⟩ := infSolutionMatrix_col_nonzero a c n
  exact fun h0 ↦ hi (DFunLike.congr_fun h0 i)

/-- Finitely supported eigenvector equation for `infSolutionColVec` in `ℕ →₀ K`. -/
theorem infZigZag_finsupp_eigenvec (a c : ℕ → K)
    (hc : ∀ j : ℕ, Even j → c j ≠ 0) (ha : ∀ k : ℕ, Odd k → a k ≠ a (k + 1)) (n i : ℕ) :
    (infSolutionColVec a c n).sum (fun k val ↦ infZigZagMatrix a c i k * val) =
      a n * infSolutionColVec a c n i := by
  rw [Finsupp.sum, ← finsum_eq_sum_of_support_subset _ (s := (infSolutionColVec a c n).support)]
  · exact infZigZagMatrix_mulVec_infSolutionMatrix_col a c hc ha n i
  · intro k hk
    rw [Finset.mem_coe, Finsupp.mem_support_iff, infSolutionColVec_apply]
    intro h0
    apply hk
    change infZigZagMatrix a c i k * infSolutionColVec a c n k = 0
    rw [infSolutionColVec_apply, h0, mul_zero]

/-! #### Finite-$M$ zero-truncation of the infinite-dimensional solution -/

/-- Top-left $M \times M$ block of `infSolutionMatrix` on the zero-extended parameters. -/
def truncSolutionMatrix {M : ℕ} (a : Fin M → K) (c : Fin (M - 1) → K) :
    Matrix (Fin M) (Fin M) K :=
  Matrix.of fun i j ↦
    infSolutionMatrix (truncExtendDiag a) (truncExtendOffDiag c) i.val j.val

/-- Defining equation for `truncSolutionMatrix`. -/
theorem truncSolutionMatrix_def {M : ℕ} (a : Fin M → K) (c : Fin (M - 1) → K) :
    truncSolutionMatrix a c =
      Matrix.of fun i j ↦
        infSolutionMatrix (truncExtendDiag a) (truncExtendOffDiag c) i.val j.val := rfl

/-- Entrywise evaluation of `truncSolutionMatrix`. -/
@[simp, grind =] theorem truncSolutionMatrix_apply {M : ℕ}
    (a : Fin M → K) (c : Fin (M - 1) → K) (i j : Fin M) :
    truncSolutionMatrix a c i j =
      infSolutionMatrix (truncExtendDiag a) (truncExtendOffDiag c) i.val j.val := rfl

/-- `truncSolutionMatrix a c` is itself an $M \times M$ zig-zag matrix. -/
theorem truncSolutionMatrix_eq_zigZagMatrix {M : ℕ} (a : Fin M → K) (c : Fin (M - 1) → K) :
    truncSolutionMatrix a c =
      zigZagMatrix
        (fun j : Fin M ↦ infEigenDiagX (truncExtendDiag a) (truncExtendOffDiag c) j.val)
        (fun k : Fin (M - 1) ↦
          infEigenOffDiagY (truncExtendDiag a) (truncExtendOffDiag c) k.val) := by
  ext i j
  rw [truncSolutionMatrix_apply, infSolutionMatrix_apply, infZigZagMatrix_apply, zigZagMatrix_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hval : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
    rw [ite_eq_right hval, ite_eq_right hij]
    by_cases hsub : Odd i.val ∧ j.val + 1 = i.val
    · rw [ite_eq_left hsub, dite_eq_left hsub]
    · rw [ite_eq_right hsub, dite_eq_right hsub]
      by_cases hsup : Odd i.val ∧ i.val + 1 = j.val
      · rw [ite_eq_left hsup, dite_eq_left hsup]
      · rw [ite_eq_right hsup, dite_eq_right hsup]

/-- Truncated intertwining equation
`zigZagMatrix a c * truncSolutionMatrix a c = truncSolutionMatrix a c * Matrix.diagonal a`
for even $M$ (`Even M`), where formal zero-extension avoids dividing by $c_M = 0$. -/
theorem zigZagMatrix_mul_truncSolutionMatrix {M : ℕ} (a : Fin M → K) (c : Fin (M - 1) → K)
    (hM : Even M)
    (hc : ∀ j : Fin (M - 1), Even j.val → c j ≠ 0)
    (ha : ∀ k : Fin (M - 1), Odd k.val → a ⟨k.val, by omega⟩ ≠ a ⟨k.val + 1, by omega⟩) :
    zigZagMatrix a c * truncSolutionMatrix a c = truncSolutionMatrix a c * Matrix.diagonal a := by
  rw [truncSolutionMatrix_eq_zigZagMatrix a c, ← zigZagMatrix_zero_offdiag a,
    zigZagMatrix_mul, zigZagMatrix_mul,
    ← zzMulOffDiag_eq_zigZagMulOffDiag, ← zzMulOffDiag_eq_zigZagMulOffDiag]
  congr 1
  · ext j; exact mul_comm _ _
  · ext k
    rw [zzMulOffDiag_apply, zzMulOffDiag_apply]
    rcases Nat.even_or_odd k.val with hk | hk
    · have hkM : k.val < M := by omega
      have hk1M : k.val + 1 < M := by omega
      have hck : c k ≠ 0 := hc k hk
      rw [ite_eq_left hk, ite_eq_left hk, Pi.zero_apply, mul_zero, add_zero,
        infEigenDiagX_of_even _ _ hk, infEigenOffDiagY_of_even _ _ hk,
        truncExtendDiag_of_lt a hkM, truncExtendDiag_of_lt a hk1M,
        truncExtendOffDiag_of_lt c k.isLt, mul_one, one_mul]
      field_simp; ring
    · have hnot : ¬Even k.val := Nat.not_even_iff_odd.mpr hk
      rw [ite_eq_right hnot, ite_eq_right hnot, Pi.zero_apply, mul_zero, zero_add]
      have hk1 : k.val + 1 < M - 1 := by
        obtain ⟨m, hm⟩ := hM
        obtain ⟨r, hr⟩ := hk
        omega
      have hck1 : c ⟨k.val + 1, hk1⟩ ≠ 0 := hc ⟨k.val + 1, hk1⟩ hk.add_one
      have hadiff : a ⟨k.val, by omega⟩ ≠ a ⟨k.val + 1, by omega⟩ := ha k hk
      have h0 : k.val < M := by omega
      have h1 : k.val + 1 < M := by omega
      have h2 : k.val + 2 < M := by omega
      rw [infEigenOffDiagY_of_odd _ _ hk, infEigenDiagX_of_even _ _ hk.add_one,
        truncExtendDiag_of_lt a h0, truncExtendDiag_of_lt a h1, truncExtendDiag_of_lt a h2,
        truncExtendOffDiag_of_lt c k.isLt, truncExtendOffDiag_of_lt c hk1]
      have hsub : a ⟨k.val, h0⟩ - a ⟨k.val + 1, h1⟩ ≠ 0 := sub_ne_zero.mpr hadiff
      field_simp; ring

/-- Any column `n` of `truncSolutionMatrix a c` with `n.val + 1 < M ∨ Odd n.val` is nonzero. -/
theorem truncSolutionMatrix_col_nonzero_of_lt {M : ℕ} (a : Fin M → K) (c : Fin (M - 1) → K)
    (n : Fin M) (hn : n.val + 1 < M ∨ Odd n.val) :
    ∃ i : Fin M, truncSolutionMatrix a c i n ≠ 0 := by
  rcases Nat.even_or_odd n.val with hev | hodd
  · refine ⟨⟨n.val + 1, hn.resolve_right (Nat.not_odd_iff_even.mpr hev)⟩, ?_⟩
    rw [truncSolutionMatrix_apply, infSolutionMatrix_apply,
      infZigZagMatrix_subdiag_of_odd _ _ hev.add_one rfl, infEigenOffDiagY_of_even _ _ hev]
    exact one_ne_zero
  · refine ⟨n, ?_⟩
    rw [truncSolutionMatrix_apply, infSolutionMatrix_apply, infZigZagMatrix_diag,
      infEigenDiagX_of_odd _ _ hodd]
    exact one_ne_zero

/-- When $M$ is even (`Even M`), every column of `truncSolutionMatrix a c` is nonzero. -/
theorem truncSolutionMatrix_col_nonzero_of_even {M : ℕ} (a : Fin M → K) (c : Fin (M - 1) → K)
    (hM : Even M) (n : Fin M) :
    ∃ i : Fin M, truncSolutionMatrix a c i n ≠ 0 :=
  truncSolutionMatrix_col_nonzero_of_lt a c n
    (Nat.even_or_odd n.val |>.imp (fun hev ↦ by grind) id)

end MatrixOfSolutions

/-! ### 3. Unit-diagonal eigenvectors and diagonalizability of $H^{(ZZM)}$ -/

section ZZMEigenvectors

variable {M : ℕ} {K : Type*} [Field K]

private lemma mulVec_col_of_mul_diagonal {A Q : Matrix (Fin M) (Fin M) K} {d : Fin M → K}
    (h : A * Q = Q * Matrix.diagonal d) (n : Fin M) :
    A *ᵥ (fun i ↦ Q i n) = d n • (fun i ↦ Q i n) := by
  ext i
  rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  have hin : (A * Q) i n = (Q * Matrix.diagonal d) i n := congrFun (congrFun h i) n
  rw [Matrix.mul_apply, Matrix.mul_apply] at hin
  rw [hin, Finset.sum_eq_single n]
  · rw [Matrix.diagonal_apply_eq, mul_comm]
  · intro k _ hkn; rw [Matrix.diagonal_apply_ne d hkn, mul_zero]
  · intro hn; exact (hn (Finset.mem_univ n)).elim

/-- Column-wise Schrödinger equation for `truncSolutionMatrix a c` when $M$ is even (`Even M`).
-/
theorem zigZagMatrix_mulVec_truncSolutionMatrix_col (a : Fin M → K) (c : Fin (M - 1) → K)
    (hM : Even M)
    (hc : ∀ j : Fin (M - 1), Even j.val → c j ≠ 0)
    (ha : ∀ k : Fin (M - 1), Odd k.val → a ⟨k.val, by omega⟩ ≠ a ⟨k.val + 1, by omega⟩)
    (n : Fin M) :
    zigZagMatrix a c *ᵥ (fun i ↦ truncSolutionMatrix a c i n) =
      a n • (fun i ↦ truncSolutionMatrix a c i n) :=
  mulVec_col_of_mul_diagonal (zigZagMatrix_mul_truncSolutionMatrix a c hM hc ha) n

/-- Unit-diagonal off-diagonal eigenvector parameter $q_k = (-1)^k c_k / (a_k - a_{k+1})$ (0-based
index `k : Fin (M - 1)`). -/
def zzEigenParam (a : Fin M → K) (c : Fin (M - 1) → K) (k : Fin (M - 1)) : K :=
  ((-1 : K) ^ k.val) * c k / (a ⟨k.val, by omega⟩ - a ⟨k.val + 1, by omega⟩)

/-- Defining equation for `zzEigenParam`. -/
theorem zzEigenParam_def (a : Fin M → K) (c : Fin (M - 1) → K) :
    zzEigenParam a c = fun k ↦
      ((-1 : K) ^ k.val) * c k / (a ⟨k.val, by omega⟩ - a ⟨k.val + 1, by omega⟩) := rfl

/-- Entrywise evaluation of `zzEigenParam`. -/
@[simp, grind =] theorem zzEigenParam_apply (a : Fin M → K) (c : Fin (M - 1) → K)
    (k : Fin (M - 1)) :
    zzEigenParam a c k =
      ((-1 : K) ^ k.val) * c k / (a ⟨k.val, by omega⟩ - a ⟨k.val + 1, by omega⟩) := rfl

/-- Evaluation of `zzEigenParam` at a 0-based even index (`Even k.val`). -/
theorem zzEigenParam_of_even (a : Fin M → K) (c : Fin (M - 1) → K) {k : Fin (M - 1)}
    (hk : Even k.val) :
    zzEigenParam a c k = c k / (a ⟨k.val, by omega⟩ - a ⟨k.val + 1, by omega⟩) := by
  rw [zzEigenParam_apply, hk.neg_one_pow, one_mul]

/-- Evaluation of `zzEigenParam` at a 0-based odd index (`Odd k.val`). -/
theorem zzEigenParam_of_odd (a : Fin M → K) (c : Fin (M - 1) → K) {k : Fin (M - 1)}
    (hk : Odd k.val) :
    zzEigenParam a c k = -c k / (a ⟨k.val, by omega⟩ - a ⟨k.val + 1, by omega⟩) := by
  rw [zzEigenParam_apply, hk.neg_one_pow, neg_one_mul]

/-- Unit-diagonal off-diagonal eigenvector parameter $q_k = (-1)^k c_k / (a_k - a_{k+1})$ in
infinite dimension (`k : ℕ`). -/
def infZzEigenParam (a c : ℕ → K) (k : ℕ) : K := ((-1 : K) ^ k) * c k / (a k - a (k + 1))

/-- Defining equation for `infZzEigenParam`. -/
theorem infZzEigenParam_def (a c : ℕ → K) :
    infZzEigenParam a c = fun k ↦ ((-1 : K) ^ k) * c k / (a k - a (k + 1)) := rfl

/-- Entrywise evaluation of `infZzEigenParam`. -/
@[simp, grind =] theorem infZzEigenParam_apply (a c : ℕ → K) (k : ℕ) :
    infZzEigenParam a c k = ((-1 : K) ^ k) * c k / (a k - a (k + 1)) := rfl

/-- Evaluation of `infZzEigenParam` at a 0-based even index (`Even k`). -/
theorem infZzEigenParam_of_even (a c : ℕ → K) {k : ℕ} (hk : Even k) :
    infZzEigenParam a c k = c k / (a k - a (k + 1)) := by
  rw [infZzEigenParam_apply, hk.neg_one_pow, one_mul]

/-- Evaluation of `infZzEigenParam` at a 0-based odd index (`Odd k`). -/
theorem infZzEigenParam_of_odd (a c : ℕ → K) {k : ℕ} (hk : Odd k) :
    infZzEigenParam a c k = -c k / (a k - a (k + 1)) := by
  rw [infZzEigenParam_apply, hk.neg_one_pow, neg_one_mul]

/-- Unit-diagonal eigenvector matrix $Q^{(ZZM)} = H^{(ZZM)}(\vec{1}, \vec{q})$. -/
def zzEigenMatrix (a : Fin M → K) (c : Fin (M - 1) → K) : Matrix (Fin M) (Fin M) K :=
  zigZagMatrix 1 (zzEigenParam a c)

/-- Defining equation for `zzEigenMatrix`. -/
theorem zzEigenMatrix_def (a : Fin M → K) (c : Fin (M - 1) → K) :
    zzEigenMatrix a c = zigZagMatrix 1 (zzEigenParam a c) := rfl

/-- Entrywise evaluation of `zzEigenMatrix`. -/
@[simp, grind =] theorem zzEigenMatrix_apply (a : Fin M → K) (c : Fin (M - 1) → K)
    (i j : Fin M) :
    zzEigenMatrix a c i j = zigZagMatrix 1 (zzEigenParam a c) i j := rfl

/-- Explicit inverse $H^{(ZZM)}(\vec{1}, -\vec{q})$ of `zzEigenMatrix a c`. -/
def zzEigenMatrixInv (a : Fin M → K) (c : Fin (M - 1) → K) : Matrix (Fin M) (Fin M) K :=
  zigZagMatrix 1 (-zzEigenParam a c)

/-- Defining equation for `zzEigenMatrixInv`. -/
theorem zzEigenMatrixInv_def (a : Fin M → K) (c : Fin (M - 1) → K) :
    zzEigenMatrixInv a c = zigZagMatrix 1 (-zzEigenParam a c) := rfl

/-- Entrywise evaluation of `zzEigenMatrixInv`. -/
@[simp, grind =] theorem zzEigenMatrixInv_apply (a : Fin M → K) (c : Fin (M - 1) → K)
    (i j : Fin M) :
    zzEigenMatrixInv a c i j = zigZagMatrix 1 (-zzEigenParam a c) i j := rfl

/-- Right inverse identity `zzEigenMatrix a c * zzEigenMatrixInv a c = 1`. -/
theorem zzEigenMatrix_mul_inv (a : Fin M → K) (c : Fin (M - 1) → K) :
    zzEigenMatrix a c * zzEigenMatrixInv a c = 1 :=
  zigZagMatrix_one_mul_neg (zzEigenParam a c)

/-- Left inverse identity `zzEigenMatrixInv a c * zzEigenMatrix a c = 1`. -/
theorem zzEigenMatrixInv_mul (a : Fin M → K) (c : Fin (M - 1) → K) :
    zzEigenMatrixInv a c * zzEigenMatrix a c = 1 :=
  zigZagMatrix_neg_mul_one (zzEigenParam a c)

/-- `zzEigenMatrix a c` is a unit in `Matrix (Fin M) (Fin M) K`. -/
theorem isUnit_zzEigenMatrix (a : Fin M → K) (c : Fin (M - 1) → K) :
    IsUnit (zzEigenMatrix a c) :=
  ⟨⟨zzEigenMatrix a c, zzEigenMatrixInv a c,
    zzEigenMatrix_mul_inv a c, zzEigenMatrixInv_mul a c⟩, rfl⟩

/-- The matrix inverse `(zzEigenMatrix a c)⁻¹` equals `zzEigenMatrixInv a c`. -/
theorem zzEigenMatrix_inv_eq (a : Fin M → K) (c : Fin (M - 1) → K) :
    (zzEigenMatrix a c)⁻¹ = zzEigenMatrixInv a c :=
  Matrix.inv_eq_right_inv (zzEigenMatrix_mul_inv a c)

private lemma zzMulOffDiag_zzEigenParam (a : Fin M → K) (c : Fin (M - 1) → K)
    (ha : ∀ k : Fin (M - 1), a ⟨k.val, by omega⟩ ≠ a ⟨k.val + 1, by omega⟩) :
    zzMulOffDiag a 1 c (zzEigenParam a c) = zzMulOffDiag 1 a (zzEigenParam a c) 0 := by
  ext k
  have hadiff : a ⟨k.val, by omega⟩ - a ⟨k.val + 1, by omega⟩ ≠ 0 := sub_ne_zero.mpr (ha k)
  rw [zzMulOffDiag_apply, zzMulOffDiag_apply]
  rcases Nat.even_or_odd k.val with hk | hk
  · rw [ite_eq_left hk, ite_eq_left hk, zzEigenParam_of_even a c hk,
      Pi.one_apply, Pi.one_apply, Pi.zero_apply, mul_one, mul_zero, add_zero]
    field_simp; ring
  · have hnot : ¬Even k.val := Nat.not_even_iff_odd.mpr hk
    rw [ite_eq_right hnot, ite_eq_right hnot, zzEigenParam_of_odd a c hk,
      Pi.one_apply, Pi.one_apply, Pi.zero_apply, mul_one, mul_zero, zero_add]
    field_simp; ring

/-- Right-multiplication eigenvector identity
`zigZagMatrix a c * zzEigenMatrix a c = zzEigenMatrix a c * Matrix.diagonal a`. -/
theorem zigZagMatrix_mul_zzEigenMatrix (a : Fin M → K) (c : Fin (M - 1) → K)
    (ha : ∀ k : Fin (M - 1), a ⟨k.val, by omega⟩ ≠ a ⟨k.val + 1, by omega⟩) :
    zigZagMatrix a c * zzEigenMatrix a c = zzEigenMatrix a c * Matrix.diagonal a := by
  rw [zzEigenMatrix, ← zigZagMatrix_zero_offdiag a, zigZagMatrix_mul, zigZagMatrix_mul,
    ← zzMulOffDiag_eq_zigZagMulOffDiag, ← zzMulOffDiag_eq_zigZagMulOffDiag]
  exact congrArg₂ zigZagMatrix (funext fun j ↦ mul_comm _ _) (zzMulOffDiag_zzEigenParam a c ha)

/-- Similarity diagonalization
`zzEigenMatrixInv a c * zigZagMatrix a c * zzEigenMatrix a c = Matrix.diagonal a`. -/
theorem zzEigenMatrixInv_mul_zigZagMatrix_mul_zzEigenMatrix (a : Fin M → K) (c : Fin (M - 1) → K)
    (ha : ∀ k : Fin (M - 1), a ⟨k.val, by omega⟩ ≠ a ⟨k.val + 1, by omega⟩) :
    zzEigenMatrixInv a c * zigZagMatrix a c * zzEigenMatrix a c = Matrix.diagonal a := by
  rw [Matrix.mul_assoc, zigZagMatrix_mul_zzEigenMatrix a c ha, ← Matrix.mul_assoc,
    zzEigenMatrixInv_mul a c, Matrix.one_mul]

/-- Every column of `zzEigenMatrix a c` is nonzero (its `n`-th entry equals `1`). -/
theorem zzEigenMatrix_col_ne_zero (a : Fin M → K) (c : Fin (M - 1) → K) (n : Fin M) :
    (fun i ↦ zzEigenMatrix a c i n) ≠ 0 := by
  intro h0
  have hn : zzEigenMatrix a c n n = 0 := congrFun h0 n
  rw [zzEigenMatrix_apply, zigZagMatrix_diag, Pi.one_apply] at hn
  exact one_ne_zero hn

/-- Column-wise Schrödinger equation for `zzEigenMatrix a c`. -/
theorem zigZagMatrix_mulVec_zzEigenMatrix_col (a : Fin M → K) (c : Fin (M - 1) → K)
    (ha : ∀ k : Fin (M - 1), a ⟨k.val, by omega⟩ ≠ a ⟨k.val + 1, by omega⟩) (n : Fin M) :
    zigZagMatrix a c *ᵥ (fun i ↦ zzEigenMatrix a c i n) =
      a n • (fun i ↦ zzEigenMatrix a c i n) :=
  mulVec_col_of_mul_diagonal (zigZagMatrix_mul_zzEigenMatrix a c ha) n

/-- Every $M \times M$ zig-zag matrix `zigZagMatrix a c` with distinct adjacent diagonal entries is
diagonalizable over any field `K`. -/
theorem isDiagonalizable_zigZagMatrix (a : Fin M → K) (c : Fin (M - 1) → K)
    (ha : ∀ k : Fin (M - 1), a ⟨k.val, by omega⟩ ≠ a ⟨k.val + 1, by omega⟩) :
    (zigZagMatrix a c).IsDiagonalizable :=
  ⟨⟨zzEigenMatrix a c, zzEigenMatrixInv a c,
    zzEigenMatrix_mul_inv a c, zzEigenMatrixInv_mul a c⟩,
    a, zzEigenMatrixInv_mul_zigZagMatrix_mul_zzEigenMatrix a c ha⟩

/-- Uniqueness of the unit-diagonal zig-zag eigenvector parameter `zzEigenParam a c`. -/
theorem zzEigenParam_eq_of_mul_diagonal (a : Fin M → K) (c : Fin (M - 1) → K)
    (ha : ∀ k : Fin (M - 1), a ⟨k.val, by omega⟩ ≠ a ⟨k.val + 1, by omega⟩)
    (q : Fin (M - 1) → K)
    (hq : zigZagMatrix a c * zigZagMatrix 1 q = zigZagMatrix 1 q * Matrix.diagonal a) :
    q = zzEigenParam a c := by
  rw [← zigZagMatrix_zero_offdiag a, zigZagMatrix_mul, zigZagMatrix_mul,
    ← zzMulOffDiag_eq_zigZagMulOffDiag, ← zzMulOffDiag_eq_zigZagMulOffDiag] at hq
  have hoff := (zigZagMatrix_eq_iff _ _ _ _).mp hq |>.2
  ext k
  have hk_eq := congrFun hoff k
  rw [zzMulOffDiag_apply, zzMulOffDiag_apply] at hk_eq
  have hadiff : a ⟨k.val, by omega⟩ - a ⟨k.val + 1, by omega⟩ ≠ 0 := sub_ne_zero.mpr (ha k)
  rcases Nat.even_or_odd k.val with hk | hk
  · rw [ite_eq_left hk, ite_eq_left hk, Pi.one_apply, Pi.one_apply, Pi.zero_apply,
      mul_one, mul_zero, add_zero] at hk_eq
    rw [zzEigenParam_of_even a c hk]
    exact eq_div_of_mul_eq hadiff (by linear_combination -hk_eq)
  · have hnot : ¬Even k.val := Nat.not_even_iff_odd.mpr hk
    rw [ite_eq_right hnot, ite_eq_right hnot, Pi.one_apply, Pi.one_apply, Pi.zero_apply,
      mul_one, mul_zero, zero_add] at hk_eq
    rw [zzEigenParam_of_odd a c hk]
    exact eq_div_of_mul_eq hadiff (by linear_combination hk_eq)

/-! #### Infinite-dimensional unit-diagonal eigenvectors of $H^{(ZZM)}$ -/

/-- Infinite-dimensional unit-diagonal eigenvector matrix $H^{(ZZM)}(\vec{1}, \vec{q})$. -/
def infZzEigenMatrix (a c : ℕ → K) : Matrix ℕ ℕ K :=
  infZigZagMatrix 1 (infZzEigenParam a c)

/-- Entrywise evaluation of `infZzEigenMatrix`. -/
@[simp, grind =] theorem infZzEigenMatrix_apply (a c : ℕ → K) (i j : ℕ) :
    infZzEigenMatrix a c i j = infZigZagMatrix 1 (infZzEigenParam a c) i j := rfl

/-- Infinite-dimensional unit-diagonal eigenvector matrix in `Matrix.RcfMatrix ℕ K`. -/
def infZzEigenRcfMatrix (a c : ℕ → K) : Matrix.RcfMatrix ℕ K :=
  infZigZagRcfMatrix 1 (infZzEigenParam a c)

/-- Entry evaluation of `infZzEigenRcfMatrix`. -/
@[simp, grind =] theorem infZzEigenRcfMatrix_entry (a c : ℕ → K) :
    (infZzEigenRcfMatrix a c).entry = infZzEigenMatrix a c := rfl

/-- Infinite-dimensional unit-diagonal eigenvector matrix in `Matrix.ColFinite ℕ K`. -/
def infZzEigenColFinite (a c : ℕ → K) : Matrix.ColFinite ℕ K :=
  infZigZagColFinite 1 (infZzEigenParam a c)

/-- Entry evaluation of `infZzEigenColFinite`. -/
@[simp, grind =] theorem infZzEigenColFinite_apply (a c : ℕ → K) (i j : ℕ) :
    infZzEigenColFinite a c i j = infZzEigenMatrix a c i j := rfl

/-- Explicit inverse of `infZzEigenColFinite a c` in `Matrix.ColFinite ℕ K`. -/
def infZzEigenInvColFinite (a c : ℕ → K) : Matrix.ColFinite ℕ K :=
  infZigZagColFinite 1 (-infZzEigenParam a c)

/-- Entry evaluation of `infZzEigenInvColFinite`. -/
@[simp, grind =] theorem infZzEigenInvColFinite_apply (a c : ℕ → K) (i j : ℕ) :
    infZzEigenInvColFinite a c i j = infZigZagMatrix 1 (-infZzEigenParam a c) i j := rfl

/-- Right inverse identity `infZzEigenColFinite a c * infZzEigenInvColFinite a c = 1`. -/
theorem infZzEigenColFinite_mul_inv (a c : ℕ → K) :
    infZzEigenColFinite a c * infZzEigenInvColFinite a c = 1 :=
  infZigZagColFinite_one_mul_neg (infZzEigenParam a c)

/-- Left inverse identity `infZzEigenInvColFinite a c * infZzEigenColFinite a c = 1`. -/
theorem infZzEigenInvColFinite_mul (a c : ℕ → K) :
    infZzEigenInvColFinite a c * infZzEigenColFinite a c = 1 :=
  infZigZagColFinite_neg_mul_one (infZzEigenParam a c)

/-- `infZzEigenColFinite a c` is a unit in `Matrix.ColFinite ℕ K`. -/
theorem isUnit_infZzEigenColFinite (a c : ℕ → K) : IsUnit (infZzEigenColFinite a c) :=
  ⟨⟨infZzEigenColFinite a c, infZzEigenInvColFinite a c,
    infZzEigenColFinite_mul_inv a c, infZzEigenInvColFinite_mul a c⟩, rfl⟩

private lemma infZzMulOffDiag_infZzEigenParam (a c : ℕ → K) (ha : ∀ k : ℕ, a k ≠ a (k + 1)) :
    infZzMulOffDiag a 1 c (infZzEigenParam a c) = infZzMulOffDiag 1 a (infZzEigenParam a c) 0 := by
  ext k
  have hadiff : a k - a (k + 1) ≠ 0 := sub_ne_zero.mpr (ha k)
  rw [infZzMulOffDiag_apply, infZzMulOffDiag_apply]
  rcases Nat.even_or_odd k with hk | hk
  · rw [ite_eq_left hk, ite_eq_left hk, infZzEigenParam_of_even a c hk,
      Pi.one_apply, Pi.one_apply, Pi.zero_apply, mul_one, mul_zero, add_zero]
    field_simp; ring
  · have hnot : ¬Even k := Nat.not_even_iff_odd.mpr hk
    rw [ite_eq_right hnot, ite_eq_right hnot, infZzEigenParam_of_odd a c hk,
      Pi.one_apply, Pi.one_apply, Pi.zero_apply, mul_one, mul_zero, zero_add]
    field_simp; ring

/-- Infinite-dimensional intertwining identity `infZigZagColFinite a c * infZzEigenColFinite a c =
infZzEigenColFinite a c * Matrix.ColFinite.diagonal a`. -/
theorem infZigZagColFinite_mul_infZzEigenColFinite (a c : ℕ → K)
    (ha : ∀ k : ℕ, a k ≠ a (k + 1)) :
    infZigZagColFinite a c * infZzEigenColFinite a c =
      infZzEigenColFinite a c * Matrix.ColFinite.diagonal a :=
  infZigZagColFinite_mul_diag_of_offDiag (infZzMulOffDiag_infZzEigenParam a c ha)

/-- Infinite-dimensional similarity diagonalization for `infZigZagColFinite a c`. -/
theorem infZzEigenInvColFinite_mul_infZigZagColFinite_mul_infZzEigenColFinite (a c : ℕ → K)
    (ha : ∀ k : ℕ, a k ≠ a (k + 1)) :
    infZzEigenInvColFinite a c * infZigZagColFinite a c * infZzEigenColFinite a c =
      Matrix.ColFinite.diagonal a := by
  rw [mul_assoc, infZigZagColFinite_mul_infZzEigenColFinite a c ha, ← mul_assoc,
    infZzEigenInvColFinite_mul a c, one_mul]

/-- `Matrix.RcfMatrix` version of `infZigZagColFinite_mul_infZzEigenColFinite`. -/
theorem infZigZagRcfMatrix_mul_infZzEigenRcfMatrix (a c : ℕ → K)
    (ha : ∀ k : ℕ, a k ≠ a (k + 1)) :
    infZigZagRcfMatrix a c * infZzEigenRcfMatrix a c =
      infZzEigenRcfMatrix a c * infThetaDiagRcfMatrix a :=
  infZigZagRcfMatrix_mul_diag_of_offDiag (infZzMulOffDiag_infZzEigenParam a c ha)

/-- Every column of `infZzEigenMatrix a c` is nonzero (`1` at entry `(n, n)`). -/
theorem infZzEigenMatrix_col_ne_zero (a c : ℕ → K) (n : ℕ) :
    ∃ i : ℕ, infZzEigenMatrix a c i n ≠ 0 :=
  ⟨n, by rw [infZzEigenMatrix_apply, infZigZagMatrix_diag, Pi.one_apply]; exact one_ne_zero⟩

/-- Column-wise infinite-dimensional Schrödinger equation for `infZzEigenMatrix a c`. -/
theorem infZigZagMatrix_mulVec_infZzEigenMatrix_col (a c : ℕ → K)
    (ha : ∀ k : ℕ, a k ≠ a (k + 1)) (n i : ℕ) :
    (∑ᶠ k : ℕ, infZigZagMatrix a c i k * infZzEigenMatrix a c k n) =
      a n * infZzEigenMatrix a c i n :=
  inf_mulVec_col_of_mul_diag (infZigZagColFinite_mul_infZzEigenColFinite a c ha) n i

/-- Action of `Matrix.ColFinite.toEnd (infZigZagColFinite a c)` on `colFinsupp`. -/
theorem toEnd_infZigZagColFinite_zzEigen_colFinsupp (a c : ℕ → K)
    (ha : ∀ k : ℕ, a k ≠ a (k + 1)) (n : ℕ) :
    Matrix.ColFinite.toEnd (infZigZagColFinite a c)
        (Matrix.ColFinite.colFinsupp (infZzEigenColFinite a c) n) =
      MulOpposite.op (a n) • Matrix.ColFinite.colFinsupp (infZzEigenColFinite a c) n :=
  toEnd_colFinsupp_of_mul_diag (infZigZagMatrix_mulVec_infZzEigenMatrix_col a c ha) n

/-- Column-renormalization bridge: right-multiplying `infSolutionColFinite a c` by a diagonal
matrix yields `infZzEigenColFinite a c`. -/
theorem infSolutionColFinite_mul_diagonal_eq_infZzEigenColFinite (a c : ℕ → K)
    (hc : ∀ j : ℕ, Even j → c j ≠ 0) (ha : ∀ k : ℕ, a k ≠ a (k + 1)) :
    infSolutionColFinite a c *
        Matrix.ColFinite.diagonal (fun j ↦ if Even j then c j / (a j - a (j + 1)) else 1) =
      infZzEigenColFinite a c := by
  let ρ : ℕ → K := fun j ↦ if Even j then c j / (a j - a (j + 1)) else 1
  rw [← infZigZagColFinite_zero_offdiag ρ, infSolutionColFinite, infZigZagColFinite_mul,
    ← infZzMulOffDiag_eq_infZigZagMulOffDiag, infZzEigenColFinite]
  change infZigZagColFinite (infZzMulDiag (infEigenDiagX a c) ρ)
      (infZzMulOffDiag (infEigenDiagX a c) ρ (infEigenOffDiagY a c) 0) =
    infZigZagColFinite 1 (infZzEigenParam a c)
  congr 1
  · ext j
    rcases Nat.even_or_odd j with hj | hj
    · rw [infZzMulDiag_apply, infEigenDiagX_of_even a c hj]
      change _ * (if Even j then c j / (a j - a (j + 1)) else 1) = _
      rw [ite_eq_left hj, Pi.one_apply]
      have hcj : c j ≠ 0 := hc j hj
      have hadiff : a j - a (j + 1) ≠ 0 := sub_ne_zero.mpr (ha j)
      field_simp
    · rw [infZzMulDiag_apply, infEigenDiagX_of_odd a c hj]
      change _ * (if Even j then c j / (a j - a (j + 1)) else 1) = _
      rw [ite_eq_right (Nat.not_even_iff_odd.mpr hj), Pi.one_apply, mul_one]
  · ext k
    rcases Nat.even_or_odd k with hk | hk
    · rw [infZzMulOffDiag_apply, ite_eq_left hk, infEigenOffDiagY_of_even a c hk]
      change 1 * (if Even k then c k / (a k - a (k + 1)) else 1) + _ * 0 = _
      rw [ite_eq_left hk, mul_zero, add_zero, one_mul, infZzEigenParam_of_even a c hk]
    · have hk1 : Even (k + 1) := hk.add_one
      rw [infZzMulOffDiag_apply, ite_eq_right (Nat.not_even_iff_odd.mpr hk),
        infEigenOffDiagY_of_odd a c hk]
      change _ * 0 + _ * (if Even (k + 1) then c (k + 1) / (a (k + 1) - a (k + 1 + 1)) else 1) = _
      rw [ite_eq_left hk1, mul_zero, zero_add, infZzEigenParam_of_odd a c hk]
      have hck1 : c (k + 1) ≠ 0 := hc (k + 1) hk1
      have hadiff1 : a (k + 1) - a (k + 2) ≠ 0 := sub_ne_zero.mpr (ha (k + 1))
      field_simp

end ZZMEigenvectors

/-! ### 4. Unit-diagonal ketket eigenvectors and diagonalizability of $H^{(TZZM)}$ -/

section TZZMEigenvectors

variable {M : ℕ} {K : Type*} [Field K]

/-- Unit-diagonal off-diagonal eigenvector parameter $q_k^{(T)} = (-1)^{k+1} c_k / (a_k - a_{k+1})$
(0-based index `k : Fin (M - 1)`). -/
def tzzEigenParam (a : Fin M → K) (c : Fin (M - 1) → K) (k : Fin (M - 1)) : K :=
  ((-1 : K) ^ (k.val + 1)) * c k / (a ⟨k.val, by omega⟩ - a ⟨k.val + 1, by omega⟩)

/-- Defining equation for `tzzEigenParam`. -/
theorem tzzEigenParam_def (a : Fin M → K) (c : Fin (M - 1) → K) :
    tzzEigenParam a c = fun k ↦
      ((-1 : K) ^ (k.val + 1)) * c k / (a ⟨k.val, by omega⟩ - a ⟨k.val + 1, by omega⟩) := rfl

/-- Entrywise evaluation of `tzzEigenParam`. -/
@[simp, grind =] theorem tzzEigenParam_apply (a : Fin M → K) (c : Fin (M - 1) → K)
    (k : Fin (M - 1)) :
    tzzEigenParam a c k =
      ((-1 : K) ^ (k.val + 1)) * c k / (a ⟨k.val, by omega⟩ - a ⟨k.val + 1, by omega⟩) := rfl

/-- Evaluation of `tzzEigenParam` at a 0-based even index (`Even k.val`). -/
theorem tzzEigenParam_of_even (a : Fin M → K) (c : Fin (M - 1) → K)
    {k : Fin (M - 1)} (hk : Even k.val) :
    tzzEigenParam a c k = -c k / (a ⟨k.val, by omega⟩ - a ⟨k.val + 1, by omega⟩) := by
  rw [tzzEigenParam_apply, hk.add_one.neg_one_pow, neg_one_mul]

/-- Evaluation of `tzzEigenParam` at a 0-based odd index (`Odd k.val`). -/
theorem tzzEigenParam_of_odd (a : Fin M → K) (c : Fin (M - 1) → K)
    {k : Fin (M - 1)} (hk : Odd k.val) :
    tzzEigenParam a c k = c k / (a ⟨k.val, by omega⟩ - a ⟨k.val + 1, by omega⟩) := by
  rw [tzzEigenParam_apply, hk.add_one.neg_one_pow, one_mul]

/-- `tzzEigenParam a c` is the negation of `zzEigenParam a c`. -/
theorem tzzEigenParam_eq_neg_zzEigenParam (a : Fin M → K) (c : Fin (M - 1) → K) :
    tzzEigenParam a c = -zzEigenParam a c := by
  ext k
  rw [tzzEigenParam_apply, Pi.neg_apply, zzEigenParam_apply, pow_succ', neg_one_mul, neg_mul,
    neg_div]

/-- Unit-diagonal off-diagonal eigenvector parameter $q_k^{(T)} = (-1)^{k+1} c_k / (a_k - a_{k+1})$
in infinite dimension (`k : ℕ`). -/
def infTzzEigenParam (a c : ℕ → K) (k : ℕ) : K :=
  ((-1 : K) ^ (k + 1)) * c k / (a k - a (k + 1))

/-- Defining equation for `infTzzEigenParam`. -/
theorem infTzzEigenParam_def (a c : ℕ → K) :
    infTzzEigenParam a c = fun k ↦ ((-1 : K) ^ (k + 1)) * c k / (a k - a (k + 1)) := rfl

/-- Entrywise evaluation of `infTzzEigenParam`. -/
@[simp, grind =] theorem infTzzEigenParam_apply (a c : ℕ → K) (k : ℕ) :
    infTzzEigenParam a c k = ((-1 : K) ^ (k + 1)) * c k / (a k - a (k + 1)) := rfl

/-- Evaluation of `infTzzEigenParam` at a 0-based even index (`Even k`). -/
theorem infTzzEigenParam_of_even (a c : ℕ → K) {k : ℕ} (hk : Even k) :
    infTzzEigenParam a c k = -c k / (a k - a (k + 1)) := by
  rw [infTzzEigenParam_apply, hk.add_one.neg_one_pow, neg_one_mul]

/-- Evaluation of `infTzzEigenParam` at a 0-based odd index (`Odd k`). -/
theorem infTzzEigenParam_of_odd (a c : ℕ → K) {k : ℕ} (hk : Odd k) :
    infTzzEigenParam a c k = c k / (a k - a (k + 1)) := by
  rw [infTzzEigenParam_apply, hk.add_one.neg_one_pow, one_mul]

/-- `infTzzEigenParam a c` is the negation of `infZzEigenParam a c`. -/
theorem infTzzEigenParam_eq_neg_infZzEigenParam (a c : ℕ → K) :
    infTzzEigenParam a c = -infZzEigenParam a c := by
  ext k
  rw [infTzzEigenParam_apply, Pi.neg_apply, infZzEigenParam_apply, pow_succ', neg_one_mul,
    neg_mul, neg_div]

/-- Unit-diagonal ketket eigenvector matrix $Q^{(TZZM)} = H^{(TZZM)}(\vec{1}, \vec{q}^{(T)})$. -/
def tzzEigenMatrix (a : Fin M → K) (c : Fin (M - 1) → K) : Matrix (Fin M) (Fin M) K :=
  transZigZagMatrix 1 (tzzEigenParam a c)

/-- Defining equation for `tzzEigenMatrix`. -/
theorem tzzEigenMatrix_def (a : Fin M → K) (c : Fin (M - 1) → K) :
    tzzEigenMatrix a c = transZigZagMatrix 1 (tzzEigenParam a c) := rfl

/-- Entrywise evaluation of `tzzEigenMatrix`. -/
@[simp, grind =] theorem tzzEigenMatrix_apply (a : Fin M → K) (c : Fin (M - 1) → K)
    (i j : Fin M) :
    tzzEigenMatrix a c i j = transZigZagMatrix 1 (tzzEigenParam a c) i j := rfl

/-- Explicit inverse $H^{(TZZM)}(\vec{1}, -\vec{q}^{(T)})$ of `tzzEigenMatrix a c`. -/
def tzzEigenMatrixInv (a : Fin M → K) (c : Fin (M - 1) → K) : Matrix (Fin M) (Fin M) K :=
  transZigZagMatrix 1 (-tzzEigenParam a c)

/-- Defining equation for `tzzEigenMatrixInv`. -/
theorem tzzEigenMatrixInv_def (a : Fin M → K) (c : Fin (M - 1) → K) :
    tzzEigenMatrixInv a c = transZigZagMatrix 1 (-tzzEigenParam a c) := rfl

/-- Entrywise evaluation of `tzzEigenMatrixInv`. -/
@[simp, grind =] theorem tzzEigenMatrixInv_apply (a : Fin M → K) (c : Fin (M - 1) → K)
    (i j : Fin M) :
    tzzEigenMatrixInv a c i j = transZigZagMatrix 1 (-tzzEigenParam a c) i j := rfl

/-- `tzzEigenMatrix a c` equals the transpose of `zzEigenMatrixInv a c`. -/
theorem tzzEigenMatrix_eq_zzEigenMatrixInv_transpose (a : Fin M → K) (c : Fin (M - 1) → K) :
    tzzEigenMatrix a c = (zzEigenMatrixInv a c)ᵀ := by
  rw [tzzEigenMatrix_def, tzzEigenParam_eq_neg_zzEigenParam, zzEigenMatrixInv_def,
    transZigZagMatrix_def]

/-- `tzzEigenMatrixInv a c` equals the transpose of `zzEigenMatrix a c`. -/
theorem tzzEigenMatrixInv_eq_zzEigenMatrix_transpose (a : Fin M → K) (c : Fin (M - 1) → K) :
    tzzEigenMatrixInv a c = (zzEigenMatrix a c)ᵀ := by
  rw [tzzEigenMatrixInv_def, tzzEigenParam_eq_neg_zzEigenParam, neg_neg, zzEigenMatrix_def,
    transZigZagMatrix_def]

/-- Right inverse identity `tzzEigenMatrix a c * tzzEigenMatrixInv a c = 1`. -/
theorem tzzEigenMatrix_mul_inv (a : Fin M → K) (c : Fin (M - 1) → K) :
    tzzEigenMatrix a c * tzzEigenMatrixInv a c = 1 :=
  transZigZagMatrix_one_mul_neg (tzzEigenParam a c)

/-- Left inverse identity `tzzEigenMatrixInv a c * tzzEigenMatrix a c = 1`. -/
theorem tzzEigenMatrixInv_mul (a : Fin M → K) (c : Fin (M - 1) → K) :
    tzzEigenMatrixInv a c * tzzEigenMatrix a c = 1 :=
  transZigZagMatrix_neg_mul_one (tzzEigenParam a c)

/-- `tzzEigenMatrix a c` is a unit in `Matrix (Fin M) (Fin M) K`. -/
theorem isUnit_tzzEigenMatrix (a : Fin M → K) (c : Fin (M - 1) → K) : IsUnit (tzzEigenMatrix a c) :=
  ⟨⟨tzzEigenMatrix a c, tzzEigenMatrixInv a c,
    tzzEigenMatrix_mul_inv a c, tzzEigenMatrixInv_mul a c⟩, rfl⟩

/-- The matrix inverse `(tzzEigenMatrix a c)⁻¹` equals `tzzEigenMatrixInv a c`. -/
theorem tzzEigenMatrix_inv_eq (a : Fin M → K) (c : Fin (M - 1) → K) :
    (tzzEigenMatrix a c)⁻¹ = tzzEigenMatrixInv a c :=
  Matrix.inv_eq_right_inv (tzzEigenMatrix_mul_inv a c)

/-- Right-multiplication eigenvector identity
`transZigZagMatrix a c * tzzEigenMatrix a c = tzzEigenMatrix a c * Matrix.diagonal a`. -/
theorem transZigZagMatrix_mul_tzzEigenMatrix (a : Fin M → K) (c : Fin (M - 1) → K)
    (ha : ∀ k : Fin (M - 1), a ⟨k.val, by omega⟩ ≠ a ⟨k.val + 1, by omega⟩) :
    transZigZagMatrix a c * tzzEigenMatrix a c = tzzEigenMatrix a c * Matrix.diagonal a := by
  have h1 : zzEigenMatrixInv a c * zigZagMatrix a c =
      Matrix.diagonal a * zzEigenMatrixInv a c := by
    rw [← zzEigenMatrixInv_mul_zigZagMatrix_mul_zzEigenMatrix a c ha, Matrix.mul_assoc,
      Matrix.mul_assoc, zzEigenMatrix_mul_inv a c, Matrix.mul_one]
  have h2 := congrArg Matrix.transpose h1
  rwa [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose,
    ← transZigZagMatrix_def, ← tzzEigenMatrix_eq_zzEigenMatrixInv_transpose a c] at h2

/-- Similarity diagonalization for `transZigZagMatrix a c`. -/
theorem tzzEigenMatrixInv_mul_transZigZagMatrix_mul_tzzEigenMatrix
    (a : Fin M → K) (c : Fin (M - 1) → K)
    (ha : ∀ k : Fin (M - 1), a ⟨k.val, by omega⟩ ≠ a ⟨k.val + 1, by omega⟩) :
    tzzEigenMatrixInv a c * transZigZagMatrix a c * tzzEigenMatrix a c = Matrix.diagonal a := by
  rw [Matrix.mul_assoc, transZigZagMatrix_mul_tzzEigenMatrix a c ha, ← Matrix.mul_assoc,
    tzzEigenMatrixInv_mul a c, Matrix.one_mul]

/-- Every column of `tzzEigenMatrix a c` is nonzero (its `n`-th entry equals `1`). -/
theorem tzzEigenMatrix_col_ne_zero (a : Fin M → K) (c : Fin (M - 1) → K) (n : Fin M) :
    (fun i ↦ tzzEigenMatrix a c i n) ≠ 0 := by
  intro h0
  have hn : tzzEigenMatrix a c n n = 0 := congrFun h0 n
  rw [tzzEigenMatrix_apply, transZigZagMatrix_diag, Pi.one_apply] at hn
  exact one_ne_zero hn

/-- Column-wise ketket Schrödinger equation for `tzzEigenMatrix a c`. -/
theorem transZigZagMatrix_mulVec_tzzEigenMatrix_col (a : Fin M → K) (c : Fin (M - 1) → K)
    (ha : ∀ k : Fin (M - 1), a ⟨k.val, by omega⟩ ≠ a ⟨k.val + 1, by omega⟩) (n : Fin M) :
    transZigZagMatrix a c *ᵥ (fun i ↦ tzzEigenMatrix a c i n) =
      a n • (fun i ↦ tzzEigenMatrix a c i n) :=
  mulVec_col_of_mul_diagonal (transZigZagMatrix_mul_tzzEigenMatrix a c ha) n

/-- Every $M \times M$ transposed zig-zag matrix `transZigZagMatrix a c` with distinct adjacent
diagonal entries is diagonalizable over any field `K`. -/
theorem isDiagonalizable_transZigZagMatrix (a : Fin M → K) (c : Fin (M - 1) → K)
    (ha : ∀ k : Fin (M - 1), a ⟨k.val, by omega⟩ ≠ a ⟨k.val + 1, by omega⟩) :
    (transZigZagMatrix a c).IsDiagonalizable :=
  ⟨⟨tzzEigenMatrix a c, tzzEigenMatrixInv a c,
    tzzEigenMatrix_mul_inv a c, tzzEigenMatrixInv_mul a c⟩,
    a, tzzEigenMatrixInv_mul_transZigZagMatrix_mul_tzzEigenMatrix a c ha⟩

/-- Uniqueness of the unit-diagonal transposed zig-zag eigenvector parameter `tzzEigenParam a c`.
-/
theorem tzzEigenParam_eq_of_mul_diagonal (a : Fin M → K) (c : Fin (M - 1) → K)
    (ha : ∀ k : Fin (M - 1), a ⟨k.val, by omega⟩ ≠ a ⟨k.val + 1, by omega⟩)
    (q : Fin (M - 1) → K)
    (hq : transZigZagMatrix a c * transZigZagMatrix 1 q =
      transZigZagMatrix 1 q * Matrix.diagonal a) :
    q = tzzEigenParam a c := by
  have htr := congrArg Matrix.transpose hq
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose,
    transZigZagMatrix_transpose, transZigZagMatrix_transpose] at htr
  have h1 : zigZagMatrix a c * zigZagMatrix 1 (-q) = zigZagMatrix 1 (-q) * Matrix.diagonal a := by
    calc zigZagMatrix a c * zigZagMatrix 1 (-q)
        = zigZagMatrix 1 (-q) * ((zigZagMatrix 1 q * zigZagMatrix a c) * zigZagMatrix 1 (-q)) := by
            rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, zigZagMatrix_neg_mul_one q, Matrix.one_mul]
      _ = zigZagMatrix 1 (-q) * Matrix.diagonal a := by
            rw [htr, Matrix.mul_assoc, zigZagMatrix_one_mul_neg q, Matrix.mul_one]
  rw [tzzEigenParam_eq_neg_zzEigenParam, ← zzEigenParam_eq_of_mul_diagonal a c ha (-q) h1,
    neg_neg]

/-! #### Infinite-dimensional unit-diagonal ketket eigenvectors of $H^{(TZZM)}$ -/

/-- Infinite-dimensional unit-diagonal ketket eigenvector matrix
$H^{(TZZM)}(\vec{1}, \vec{q}^{(T)})$. -/
def infTzzEigenMatrix (a c : ℕ → K) : Matrix ℕ ℕ K :=
  infTransZigZagMatrix 1 (infTzzEigenParam a c)

/-- Entrywise evaluation of `infTzzEigenMatrix`. -/
@[simp, grind =] theorem infTzzEigenMatrix_apply (a c : ℕ → K) (i j : ℕ) :
    infTzzEigenMatrix a c i j = infTransZigZagMatrix 1 (infTzzEigenParam a c) i j := rfl

/-- Infinite-dimensional unit-diagonal ketket eigenvector matrix in `Matrix.RcfMatrix ℕ K`. -/
def infTzzEigenRcfMatrix (a c : ℕ → K) : Matrix.RcfMatrix ℕ K :=
  infTransZigZagRcfMatrix 1 (infTzzEigenParam a c)

/-- Entry evaluation of `infTzzEigenRcfMatrix`. -/
@[simp, grind =] theorem infTzzEigenRcfMatrix_entry (a c : ℕ → K) :
    (infTzzEigenRcfMatrix a c).entry = infTzzEigenMatrix a c := rfl

/-- Infinite-dimensional unit-diagonal ketket eigenvector matrix in `Matrix.ColFinite ℕ K`. -/
def infTzzEigenColFinite (a c : ℕ → K) : Matrix.ColFinite ℕ K :=
  infTransZigZagColFinite 1 (infTzzEigenParam a c)

/-- Entry evaluation of `infTzzEigenColFinite`. -/
@[simp, grind =] theorem infTzzEigenColFinite_apply (a c : ℕ → K) (i j : ℕ) :
    infTzzEigenColFinite a c i j = infTzzEigenMatrix a c i j := rfl

/-- Explicit inverse of `infTzzEigenColFinite a c` in `Matrix.ColFinite ℕ K`. -/
def infTzzEigenInvColFinite (a c : ℕ → K) : Matrix.ColFinite ℕ K :=
  infTransZigZagColFinite 1 (-infTzzEigenParam a c)

/-- Entry evaluation of `infTzzEigenInvColFinite`. -/
@[simp, grind =] theorem infTzzEigenInvColFinite_apply (a c : ℕ → K) (i j : ℕ) :
    infTzzEigenInvColFinite a c i j = infTransZigZagMatrix 1 (-infTzzEigenParam a c) i j := rfl

/-- Right inverse identity `infTzzEigenColFinite a c * infTzzEigenInvColFinite a c = 1`. -/
theorem infTzzEigenColFinite_mul_inv (a c : ℕ → K) :
    infTzzEigenColFinite a c * infTzzEigenInvColFinite a c = 1 :=
  infTransZigZagColFinite_one_mul_neg (infTzzEigenParam a c)

/-- Left inverse identity `infTzzEigenInvColFinite a c * infTzzEigenColFinite a c = 1`. -/
theorem infTzzEigenInvColFinite_mul (a c : ℕ → K) :
    infTzzEigenInvColFinite a c * infTzzEigenColFinite a c = 1 :=
  infTransZigZagColFinite_neg_mul_one (infTzzEigenParam a c)

/-- `infTzzEigenColFinite a c` is a unit in `Matrix.ColFinite ℕ K`. -/
theorem isUnit_infTzzEigenColFinite (a c : ℕ → K) : IsUnit (infTzzEigenColFinite a c) :=
  ⟨⟨infTzzEigenColFinite a c, infTzzEigenInvColFinite a c,
    infTzzEigenColFinite_mul_inv a c, infTzzEigenInvColFinite_mul a c⟩, rfl⟩

private lemma infZzMulOffDiag_infTzzEigenParam (a c : ℕ → K) (ha : ∀ k : ℕ, a k ≠ a (k + 1)) :
    infZzMulOffDiag 1 a (infTzzEigenParam a c) c =
      infZzMulOffDiag a 1 0 (infTzzEigenParam a c) := by
  ext k
  have hadiff : a k - a (k + 1) ≠ 0 := sub_ne_zero.mpr (ha k)
  rw [infZzMulOffDiag_apply, infZzMulOffDiag_apply]
  rcases Nat.even_or_odd k with hk | hk
  · rw [ite_eq_left hk, ite_eq_left hk, infTzzEigenParam_of_even a c hk,
      Pi.one_apply, Pi.one_apply, Pi.zero_apply, one_mul, zero_mul, zero_add]
    field_simp; ring
  · have hnot : ¬Even k := Nat.not_even_iff_odd.mpr hk
    rw [ite_eq_right hnot, ite_eq_right hnot, infTzzEigenParam_of_odd a c hk,
      Pi.one_apply, Pi.one_apply, Pi.zero_apply, one_mul, zero_mul, add_zero]
    field_simp; ring

/-- Infinite-dimensional ketket intertwining identity
`infTransZigZagColFinite a c * infTzzEigenColFinite a c =
  infTzzEigenColFinite a c * Matrix.ColFinite.diagonal a`. -/
theorem infTransZigZagColFinite_mul_infTzzEigenColFinite (a c : ℕ → K)
    (ha : ∀ k : ℕ, a k ≠ a (k + 1)) :
    infTransZigZagColFinite a c * infTzzEigenColFinite a c =
      infTzzEigenColFinite a c * Matrix.ColFinite.diagonal a := by
  have hdiag : Matrix.ColFinite.diagonal a = infTransZigZagColFinite a 0 := by
    ext i j
    rw [infTransZigZagColFinite_apply, infTransZigZagMatrix_zero_offdiag,
      Matrix.ColFinite.diagonal_def, Matrix.diagonal_apply]
    split_ifs <;> rfl
  rw [hdiag, infTzzEigenColFinite, infTransZigZagColFinite_mul, infTransZigZagColFinite_mul,
    infTransZigZagMulOffDiag_eq_infZzMulOffDiag, infTransZigZagMulOffDiag_eq_infZzMulOffDiag]
  exact congrArg₂ infTransZigZagColFinite (funext fun j ↦ mul_comm _ _)
    (infZzMulOffDiag_infTzzEigenParam a c ha)

/-- Infinite-dimensional ketket similarity diagonalization for `infTransZigZagColFinite a c`. -/
theorem infTzzEigenInvColFinite_mul_infTransZigZagColFinite_mul_infTzzEigenColFinite
    (a c : ℕ → K) (ha : ∀ k : ℕ, a k ≠ a (k + 1)) :
    infTzzEigenInvColFinite a c * infTransZigZagColFinite a c * infTzzEigenColFinite a c =
      Matrix.ColFinite.diagonal a := by
  rw [mul_assoc, infTransZigZagColFinite_mul_infTzzEigenColFinite a c ha, ← mul_assoc,
    infTzzEigenInvColFinite_mul a c, one_mul]

/-- `Matrix.RcfMatrix` version of `infTransZigZagColFinite_mul_infTzzEigenColFinite`. -/
theorem infTransZigZagRcfMatrix_mul_infTzzEigenRcfMatrix (a c : ℕ → K)
    (ha : ∀ k : ℕ, a k ≠ a (k + 1)) :
    infTransZigZagRcfMatrix a c * infTzzEigenRcfMatrix a c =
      infTzzEigenRcfMatrix a c * infThetaDiagRcfMatrix a := by
  have hdiag : infThetaDiagRcfMatrix a = infTransZigZagRcfMatrix a 0 := by
    ext i j
    change infThetaDiag a i j = infTransZigZagMatrix a 0 i j
    rw [infThetaDiag_apply, infTransZigZagMatrix_zero_offdiag, Matrix.diagonal_apply]
  rw [hdiag, infTzzEigenRcfMatrix, infTransZigZagRcfMatrix_mul, infTransZigZagRcfMatrix_mul,
    infTransZigZagMulOffDiag_eq_infZzMulOffDiag, infTransZigZagMulOffDiag_eq_infZzMulOffDiag]
  exact congrArg₂ infTransZigZagRcfMatrix (funext fun j ↦ mul_comm _ _)
    (infZzMulOffDiag_infTzzEigenParam a c ha)

/-- Every column of `infTzzEigenMatrix a c` is nonzero (`1` at entry `(n, n)`). -/
theorem infTzzEigenMatrix_col_ne_zero (a c : ℕ → K) (n : ℕ) :
    ∃ i : ℕ, infTzzEigenMatrix a c i n ≠ 0 :=
  ⟨n, by rw [infTzzEigenMatrix_apply, infTransZigZagMatrix_diag, Pi.one_apply]; exact one_ne_zero⟩

/-- Column-wise infinite-dimensional ketket Schrödinger equation for `infTzzEigenMatrix a c`. -/
theorem infTransZigZagMatrix_mulVec_infTzzEigenMatrix_col (a c : ℕ → K)
    (ha : ∀ k : ℕ, a k ≠ a (k + 1)) (n i : ℕ) :
    (∑ᶠ k : ℕ, infTransZigZagMatrix a c i k * infTzzEigenMatrix a c k n) =
      a n * infTzzEigenMatrix a c i n :=
  inf_mulVec_col_of_mul_diag (infTransZigZagColFinite_mul_infTzzEigenColFinite a c ha) n i

/-- Action of `Matrix.ColFinite.toEnd (infTransZigZagColFinite a c)` on `colFinsupp`. -/
theorem toEnd_infTransZigZagColFinite_tzzEigen_colFinsupp (a c : ℕ → K)
    (ha : ∀ k : ℕ, a k ≠ a (k + 1)) (n : ℕ) :
    Matrix.ColFinite.toEnd (infTransZigZagColFinite a c)
        (Matrix.ColFinite.colFinsupp (infTzzEigenColFinite a c) n) =
      MulOpposite.op (a n) • Matrix.ColFinite.colFinsupp (infTzzEigenColFinite a c) n :=
  toEnd_colFinsupp_of_mul_diag (infTransZigZagMatrix_mulVec_infTzzEigenMatrix_col a c ha) n

end TZZMEigenvectors

end Papers.arxiv_2307_03439
