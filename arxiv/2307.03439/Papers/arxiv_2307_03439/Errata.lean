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
public import Papers.arxiv_2307_03439.Eigenvectors
public import PaperLib.LinearAlgebra.Matrix.PseudoHermitian
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Formalization Notes Counterexamples for Zig-Zag-Matrix Algebras and Quasi-Hermitian Models

This module formalizes explicit finite- and infinite-dimensional counterexamples on
`Matrix (Fin M) (Fin M) ℝ` and `Matrix.ColFinite ℕ ℝ` documenting six mathematical discrepancies
in Miloslav Znojil, *"Zig-zag-matrix algebras and solvable quasi-Hermitian quantum models"*
(`arXiv:2307.03439v1`, `main.tex`):

1. **Unalternating sign formula in unit-diagonal ZZM eigenvectors (Section 2, Lemma 2, Eq.
(12))**: `paperUnalternatingParam` and
   `errata_lemma2_sign_counterexample` show that $q_k = -c_k / (a_k - a_{k+1})$ fails to satisfy
   $H Q = Q\,\mathrm{diag}(\vec{a})$ and fails on the first column vector for $M = 2$,
   $\vec{a} = (1, 2)$, $\vec{c} = (1)$.
2. **Unalternating sign formula in unit-diagonal TZZM ketket eigenvectors (Section 3, Lemma 3,
Eq. (17) / `\label{defel}`)**: `errata_lemma3_sign_counterexample` shows
   that the same unalternating formula fails to satisfy $H^T W = W\,\mathrm{diag}(\vec{a})$ and
   fails on the second ketket column for $M = 3$, $\vec{a} = (1, 2, 3)$, $\vec{c} = (1, 1)$.
3. **Unalternating sign formula in three-component metric intertwining (Section 3, Theorem 4,
Eqs. (18)–(23))**: `errata_theorem4_sign_counterexample` shows that
   substituting `paperUnalternatingParam` into `metricTheta` with positive weights
   $\vec{w} = (1, 1, 1)$ violates $H^T \Theta = \Theta H$ at entry $(0, 2)$ ($2 \neq 4$), so $H$ is
   neither weakly pseudo-Hermitian nor quasi-Hermitian with respect to $\Theta$.
4. **Adjacent spectral degeneracy ($a_k = a_{k+1}$ for even 1-based $k$) in the infinite-$M$
   matrix of solutions (Section 2, Lemma 1, Eqs. (7)–(10))**:
   `degenerateInfDiag` and `errata_lemma1_degenerate_counterexample` show that when $a_2 = a_3 = 1$
   (0-based `a 1 = a 2 = 1`) and $c_j = 1$ for all $j$ (so $c_j \neq 0$ at all odd 1-based $j$),
   `infSolutionColFinite a c` fails to satisfy $H Q = Q\,\mathrm{diag}(\vec{a})$ at entry $(1, 2)$
   ($-2 \neq 0$) and no normalized zig-zag matrix $H^{(ZZM)}(\vec{x}, \vec{y})$ solves the
   intertwining equation.
5. **Odd-$M$ breakdown of formal zero-truncation of Lemma 1 (Section 2, lines 517–523)**:
   `errata_lemma1_odd_truncation_conditions` and `errata_lemma1_odd_truncation_counterexample`
   show that for odd $M = 3$, $\vec{a} = (1, 2, 3)$, $\vec{c} = (1, 1)$, formally setting
   $a_{M+1} = \dots = 0$ and $c_M = \dots = 0$ sets $c_3 = 0$ at an odd 1-based index, dividing by
   zero in Eqs. (9)–(10) and collapsing the third column of `truncSolutionMatrix a c` to `0`.
6. **Adjacent spectral degeneracy ($a_k = a_{k+1}$) obstructing unit-diagonal eigenvectors and
   quasi-Hermiticity (Section 2, Lemma 2; Section 3, Theorem 4)**:
   `errata_lemma2_degenerate_no_unit_diag_eigenvector` shows that for
   $M = 2$, $\vec{a} = (1, 1)$, $\vec{c} = (1)$, no unit-diagonal zig-zag matrix
   $H^{(ZZM)}(\vec{1}, \vec{q})$ satisfies $H Q = Q\,\mathrm{diag}(\vec{a})$ and $H$ is not
   quasi-Hermitian with respect to any positive definite matrix $\Theta \in M_2(\mathbb{R})$.
7. **Non-adjacent spectral degeneracy ($a_1 = a_3$) in completeness of the three-component metric
   family (Section 3, Theorem 4)**: `degenerateOffDiagMetric` and
   `errata_theorem4_degenerate_completeness_counterexample` show that for $M = 3$,
   $\vec{a} = (1, 2, 1)$ (adjacent entries distinct), and $\vec{c} = (0, 0)$, the matrix $H$ is
   quasi-Hermitian with respect to a positive definite symmetric matrix outside the range of
   `metricTheta`.

## Main declarations

* `Papers.arxiv_2307_03439.paperUnalternatingParam`,
  `Papers.arxiv_2307_03439.paperUnalternatingParam_def`,
  `Papers.arxiv_2307_03439.paperUnalternatingParam_apply`.
* `Papers.arxiv_2307_03439.errata_lemma2_sign_counterexample_entry`,
  `Papers.arxiv_2307_03439.errata_lemma2_sign_counterexample`.
* `Papers.arxiv_2307_03439.errata_lemma3_sign_counterexample_entry`,
  `Papers.arxiv_2307_03439.errata_lemma3_sign_counterexample`.
* `Papers.arxiv_2307_03439.errata_theorem4_sign_counterexample_entry`,
  `Papers.arxiv_2307_03439.errata_theorem4_sign_weights_pos`,
  `Papers.arxiv_2307_03439.errata_theorem4_sign_counterexample`.
* `Papers.arxiv_2307_03439.degenerateInfDiag`,
  `Papers.arxiv_2307_03439.degenerateInfDiag_def`,
  `Papers.arxiv_2307_03439.degenerateInfDiag_apply`,
  `Papers.arxiv_2307_03439.errata_lemma1_degenerate_conditions`,
  `Papers.arxiv_2307_03439.errata_lemma1_degenerate_entry`,
  `Papers.arxiv_2307_03439.errata_lemma1_degenerate_counterexample`,
  `Papers.arxiv_2307_03439.errata_lemma1_odd_truncation_conditions`,
  `Papers.arxiv_2307_03439.errata_lemma1_odd_truncation_counterexample`.
* `Papers.arxiv_2307_03439.errata_lemma2_degenerate_not_quasiHermitianWith`,
  `Papers.arxiv_2307_03439.errata_lemma2_degenerate_no_unit_diag_eigenvector`.
* `Papers.arxiv_2307_03439.degenerateOffDiagMetric`,
  `Papers.arxiv_2307_03439.degenerateOffDiagMetric_def`,
  `Papers.arxiv_2307_03439.degenerateOffDiagMetric_apply`,
  `Papers.arxiv_2307_03439.degenerateOffDiagMetric_isHermitian`,
  `Papers.arxiv_2307_03439.degenerateOffDiagMetric_dotProduct_mulVec`,
  `Papers.arxiv_2307_03439.degenerateOffDiagMetric_posDef`,
  `Papers.arxiv_2307_03439.errata_theorem4_degenerate_adjacent_distinct`,
  `Papers.arxiv_2307_03439.errata_theorem4_degenerate_completeness_counterexample`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2307.03439v1`):
* Section 2, Lemma 1 (`\label{lemmaacko}`, Eqs. (7)–(10)) and truncation remark (lines 517–523):
  `degenerateInfDiag`, `errata_lemma1_degenerate_conditions`, `errata_lemma1_degenerate_entry`,
  `errata_lemma1_degenerate_counterexample`, `errata_lemma1_odd_truncation_conditions`,
  `errata_lemma1_odd_truncation_counterexample`.
* Section 2, Lemma 2 (`\label{lemmaackobe}`, Eqs. (11)–(12)): `paperUnalternatingParam`,
  `errata_lemma2_sign_counterexample_entry`, `errata_lemma2_sign_counterexample`,
  `errata_lemma2_degenerate_no_unit_diag_eigenvector`.
* Section 3, Lemma 3 (`\label{lemmaTackobe}`, Eqs. (16)–(17) / `\label{defel}`):
  `errata_lemma3_sign_counterexample_entry`, `errata_lemma3_sign_counterexample`.
* Section 3, Theorem 4 (`\label{theorema}`, Eqs. (18)–(23)):
  `errata_theorem4_sign_counterexample_entry`, `errata_theorem4_sign_weights_pos`,
  `errata_theorem4_sign_counterexample`,
  `errata_lemma2_degenerate_not_quasiHermitianWith`, `degenerateOffDiagMetric`,
  `degenerateOffDiagMetric_posDef`, `errata_theorem4_degenerate_adjacent_distinct`,
  `errata_theorem4_degenerate_completeness_counterexample`.

## Formalization Notes

* In `main.tex` (`arXiv:2307.03439v1`), Section 2, Lemma 1
  (`\label{lemmaacko}`, Eqs. (7)–(10)) assumes $c_j \neq 0$ at all odd 1-based $j$ (`Even j` in
  0-based indexing) but omits $a_k \neq a_{k+1}$ for even 1-based $k$ (`Odd k` in 0-based
  indexing). When $a_2 = a_3 = 1$ and $c_j = 1$ for all $j$, the denominator $a_2 - a_3$ in
  Eq. (10) vanishes, `infSolutionColFinite a c` fails $H Q = Q\,\mathrm{diag}(\vec{a})$ at entry
  $(1, 2)$ ($-2 \neq 0$), and no normalized zig-zag matrix $H^{(ZZM)}(\vec{x}, \vec{y})$ satisfies
  the intertwining equation (`errata_lemma1_degenerate_counterexample`).
* In Section 2, lines 517–523, the formal truncation $a_{M+1} = a_{M+2} = \dots = 0$,
  $c_M = c_{M+1} = \dots = 0$ of Lemma 1 holds for even $M$ (`zigZagMatrix_mul_truncSolutionMatrix`,
  `truncSolutionMatrix_col_nonzero_of_even`), where $c_M$ has even 1-based index, but fails for
  odd $M$: at $M = 3$, $\vec{a} = (1, 2, 3)$, $\vec{c} = (1, 1)$, $c_3 = 0$ has odd 1-based index,
  causing Eqs. (9)–(10) to divide by $c_3 = 0$ and collapsing the third column of
  `truncSolutionMatrix a c` to `0` (`errata_lemma1_odd_truncation_counterexample`).
* In Section 2, Lemma 2 (`\label{lemmaackobe}`, Eq. (12)) states $q_k = -c_k / (a_k - a_{k+1})$
  for all $k = 1, \dots, M-1$, whereas the unit-diagonal eigenvalue equation requires alternating
  signs $q_k = (-1)^{k-1} c_k / (a_k - a_{k+1})$ (in 0-based indexing, $(-1)^k c_k / (a_k -
  a_{k+1})$). For $M = 2$, $\vec{a} = (1, 2)$, and $\vec{c} = (1)$, the unalternating choice gives
  $(H Q)_{1,0} = 3 \neq 1 = (Q\,\mathrm{diag}(\vec{a}))_{1,0}$
  (`errata_lemma2_sign_counterexample`).
* In Section 3, Lemma 3 (`\label{lemmaTackobe}`, Eq. (17) / `\label{defel}`), the ketket
  eigenvector formula likewise writes $q_k = -c_k / (a_k - a_{k+1})$ without alternating signs,
  whereas $H^T W = W\,\mathrm{diag}(\vec{a})$ requires $q_k^{(T)} = (-1)^k c_k / (a_k - a_{k+1})$
  (in 0-based indexing, $(-1)^{k+1} c_k / (a_k - a_{k+1})$). For $M = 3$, $\vec{a} = (1, 2, 3)$,
  $\vec{c} = (1, 1)$, the second column fails at entry $2$: $4 \neq 2$
  (`errata_lemma3_sign_counterexample`).
* In Section 3, Theorem 4 (`\label{theorema}`, Eqs. (18)–(23)), substituting the unalternating
  parameters into $\Theta = \Theta^{(\mathrm{diag})} + \Theta^{(\mathrm{tridiag})} +
  \Theta^{(\mathrm{pentadiag})}$ with $\vec{w} = (1, 1, 1)$ gives $(H^T \Theta)_{0,2} = 2 \neq 4 =
  (\Theta H)_{0,2}$ (`errata_theorem4_sign_counterexample`).
* Both Lemma 2 and Theorem 4 implicitly require
  adjacent diagonal entries to be distinct ($a_k \neq a_{k+1}$): for $M = 2$, $\vec{a} = (1, 1)$,
  $\vec{c} = (1)$, the denominator $a_k - a_{k+1}$ vanishes, no unit-diagonal zig-zag matrix
  satisfies $H Q = Q\,\mathrm{diag}(\vec{a})$, and $H$ is not quasi-Hermitian for any positive
  definite metric (`errata_lemma2_degenerate_no_unit_diag_eigenvector`).
* In Theorem 4, the characterization that every metric $\Theta$ for
  $H^{(ZZM)}(\vec{a}, \vec{c})$ has the three-component form `metricTheta w q` omits non-adjacent
  spectral degeneracies: for $M = 3$, $\vec{a} = (1, 2, 1)$ ($a_0 \neq a_1$ and $a_1 \neq a_2$,
  but $a_0 = a_2$), and $\vec{c} = (0, 0)$, the positive definite matrix `degenerateOffDiagMetric`
  satisfies $H^T \Theta = \Theta H$ while lying outside the image of `metricTheta`
  (`errata_theorem4_degenerate_completeness_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2307_03439

open scoped Matrix

/-! ### 1. Unalternating sign formula in unit-diagonal ZZM eigenvectors -/

section Lemma2SignCounterexample

/-- Unalternating off-diagonal eigenvector parameter $q_k = -c_k / (a_k - a_{k+1})$ (0-based
index `k : Fin (M - 1)`), corresponding to the sign convention written without alternating
parity factors. -/
noncomputable def paperUnalternatingParam {M : ℕ} (a : Fin M → ℝ) (c : Fin (M - 1) → ℝ) :
    Fin (M - 1) → ℝ :=
  fun k ↦ -c k / (a ⟨k.val, by omega⟩ - a ⟨k.val + 1, by omega⟩)

/-- Defining equation for `paperUnalternatingParam`. -/
theorem paperUnalternatingParam_def {M : ℕ} (a : Fin M → ℝ) (c : Fin (M - 1) → ℝ) :
    paperUnalternatingParam a c =
      fun k ↦ -c k / (a ⟨k.val, by omega⟩ - a ⟨k.val + 1, by omega⟩) := rfl

/-- Entrywise evaluation of `paperUnalternatingParam`. -/
@[simp, grind =]
theorem paperUnalternatingParam_apply {M : ℕ} (a : Fin M → ℝ) (c : Fin (M - 1) → ℝ)
    (k : Fin (M - 1)) :
    paperUnalternatingParam a c k =
      -c k / (a ⟨k.val, by omega⟩ - a ⟨k.val + 1, by omega⟩) := rfl

/-- Entrywise evaluation at index `1` for the $M = 2$ unalternating eigenvector counterexample:
`(H *ᵥ (fun i ↦ Q i 0)) 1 = 3` whereas `((a 0) • (fun i ↦ Q i 0)) 1 = 1`. -/
theorem errata_lemma2_sign_counterexample_entry :
    let a : Fin 2 → ℝ := ![1, 2]
    let c : Fin 1 → ℝ := ![1]
    let H := zigZagMatrix a c
    let Q := zigZagMatrix (1 : Fin 2 → ℝ) (paperUnalternatingParam a c)
    (H *ᵥ (fun i ↦ Q i 0)) 1 = 3 ∧ ((a 0) • (fun i ↦ Q i 0)) 1 = 1 := by
  dsimp only
  have hq0 : paperUnalternatingParam (![1, 2] : Fin 2 → ℝ) (![1] : Fin 1 → ℝ) 0 = 1 := by
    rw [paperUnalternatingParam_apply]
    norm_num
  have hH10 : zigZagMatrix (![1, 2] : Fin 2 → ℝ) (![1] : Fin 1 → ℝ) 1 0 = 1 := by
    rw [zigZagMatrix_subdiag_of_odd _ _ (by decide) rfl]
    simp
  have hH11 : zigZagMatrix (![1, 2] : Fin 2 → ℝ) (![1] : Fin 1 → ℝ) 1 1 = 2 := by
    rw [zigZagMatrix_diag]
    simp
  have hQ00 :
      zigZagMatrix (1 : Fin 2 → ℝ)
        (paperUnalternatingParam (![1, 2] : Fin 2 → ℝ) (![1] : Fin 1 → ℝ)) 0 0 = 1 := by
    rw [zigZagMatrix_diag, Pi.one_apply]
  have hQ10 :
      zigZagMatrix (1 : Fin 2 → ℝ)
        (paperUnalternatingParam (![1, 2] : Fin 2 → ℝ) (![1] : Fin 1 → ℝ)) 1 0 = 1 := by
    rw [zigZagMatrix_subdiag_of_odd _ _ (by decide) rfl]
    exact hq0
  refine ⟨?_, ?_⟩
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hH10, hH11, hQ00, hQ10]
    norm_num
  · rw [Pi.smul_apply, smul_eq_mul, hQ10]
    norm_num

/-- For $M = 2$, $\vec{a} = (1, 2)$, and $\vec{c} = (1)$, the unalternating parameter vector
`paperUnalternatingParam a c` fails to satisfy the unit-diagonal matrix eigenvector equation
$H Q = Q\,\mathrm{diag}(\vec{a})$ and fails to make the first column of $Q$ an eigenvector of $H$
for eigenvalue $a_0 = 1$. -/
theorem errata_lemma2_sign_counterexample :
    let a : Fin 2 → ℝ := ![1, 2]
    let c : Fin 1 → ℝ := ![1]
    let H := zigZagMatrix a c
    let Q := zigZagMatrix (1 : Fin 2 → ℝ) (paperUnalternatingParam a c)
    H * Q ≠ Q * Matrix.diagonal a ∧
      H *ᵥ (fun i ↦ Q i 0) ≠ (a 0) • (fun i ↦ Q i 0) := by
  dsimp only
  obtain ⟨hL, hR⟩ := errata_lemma2_sign_counterexample_entry
  have hcol :
      zigZagMatrix (![1, 2] : Fin 2 → ℝ) (![1] : Fin 1 → ℝ) *ᵥ
        (fun i ↦ zigZagMatrix (1 : Fin 2 → ℝ)
          (paperUnalternatingParam (![1, 2] : Fin 2 → ℝ) (![1] : Fin 1 → ℝ)) i 0) ≠
      ((![1, 2] : Fin 2 → ℝ) 0) •
        (fun i ↦ zigZagMatrix (1 : Fin 2 → ℝ)
          (paperUnalternatingParam (![1, 2] : Fin 2 → ℝ) (![1] : Fin 1 → ℝ)) i 0) := by
    intro h
    have h1 := congrFun h 1
    rw [hL, hR] at h1
    norm_num at h1
  refine ⟨fun hmat ↦ ?_, hcol⟩
  have h10 := congrFun (congrFun hmat 1) 0
  have hmul :
      (zigZagMatrix (![1, 2] : Fin 2 → ℝ) (![1] : Fin 1 → ℝ) *
        zigZagMatrix (1 : Fin 2 → ℝ)
          (paperUnalternatingParam (![1, 2] : Fin 2 → ℝ) (![1] : Fin 1 → ℝ))) 1 0 =
      (zigZagMatrix (![1, 2] : Fin 2 → ℝ) (![1] : Fin 1 → ℝ) *ᵥ
        (fun i ↦ zigZagMatrix (1 : Fin 2 → ℝ)
          (paperUnalternatingParam (![1, 2] : Fin 2 → ℝ) (![1] : Fin 1 → ℝ)) i 0)) 1 := rfl
  have hdiag :
      (zigZagMatrix (1 : Fin 2 → ℝ)
          (paperUnalternatingParam (![1, 2] : Fin 2 → ℝ) (![1] : Fin 1 → ℝ)) *
        Matrix.diagonal (![1, 2] : Fin 2 → ℝ)) 1 0 =
      (((![1, 2] : Fin 2 → ℝ) 0) •
        (fun i ↦ zigZagMatrix (1 : Fin 2 → ℝ)
          (paperUnalternatingParam (![1, 2] : Fin 2 → ℝ) (![1] : Fin 1 → ℝ)) i 0)) 1 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
      Pi.smul_apply, smul_eq_mul]
    norm_num
  rw [hmul, hdiag, hL, hR] at h10
  norm_num at h10

end Lemma2SignCounterexample

/-! ### 2. Unalternating sign formula in unit-diagonal TZZM ketket eigenvectors -/

section Lemma3SignCounterexample

/-- Entrywise evaluation at index `2` for the $M = 3$ unalternating ketket eigenvector
counterexample: `(HT *ᵥ (fun i ↦ W i 1)) 2 = 4` whereas `((a 1) • (fun i ↦ W i 1)) 2 = 2`. -/
theorem errata_lemma3_sign_counterexample_entry :
    let a : Fin 3 → ℝ := ![1, 2, 3]
    let c : Fin 2 → ℝ := ![1, 1]
    let HT := transZigZagMatrix a c
    let W := transZigZagMatrix (1 : Fin 3 → ℝ) (paperUnalternatingParam a c)
    (HT *ᵥ (fun i ↦ W i 1)) 2 = 4 ∧ ((a 1) • (fun i ↦ W i 1)) 2 = 2 := by
  dsimp only
  have hq0 : paperUnalternatingParam (![1, 2, 3] : Fin 3 → ℝ) (![1, 1] : Fin 2 → ℝ) 0 = 1 := by
    rw [paperUnalternatingParam_apply]
    norm_num
  have hq1 : paperUnalternatingParam (![1, 2, 3] : Fin 3 → ℝ) (![1, 1] : Fin 2 → ℝ) 1 = 1 := by
    rw [paperUnalternatingParam_apply]
    norm_num
  have hHT20 : transZigZagMatrix (![1, 2, 3] : Fin 3 → ℝ) (![1, 1] : Fin 2 → ℝ) 2 0 = 0 := by
    rw [transZigZagMatrix_of_one_lt_dist _ _ (Or.inr (by decide))]
  have hHT21 : transZigZagMatrix (![1, 2, 3] : Fin 3 → ℝ) (![1, 1] : Fin 2 → ℝ) 2 1 = 1 := by
    rw [transZigZagMatrix_subdiag_of_even _ _ (by decide) rfl]
    simp
  have hHT22 : transZigZagMatrix (![1, 2, 3] : Fin 3 → ℝ) (![1, 1] : Fin 2 → ℝ) 2 2 = 3 := by
    rw [transZigZagMatrix_diag]
    simp
  have hW01 :
      transZigZagMatrix (1 : Fin 3 → ℝ)
        (paperUnalternatingParam (![1, 2, 3] : Fin 3 → ℝ) (![1, 1] : Fin 2 → ℝ)) 0 1 = 1 := by
    rw [transZigZagMatrix_supdiag_of_even _ _ (by decide) rfl]
    exact hq0
  have hW11 :
      transZigZagMatrix (1 : Fin 3 → ℝ)
        (paperUnalternatingParam (![1, 2, 3] : Fin 3 → ℝ) (![1, 1] : Fin 2 → ℝ)) 1 1 = 1 := by
    rw [transZigZagMatrix_diag, Pi.one_apply]
  have hW21 :
      transZigZagMatrix (1 : Fin 3 → ℝ)
        (paperUnalternatingParam (![1, 2, 3] : Fin 3 → ℝ) (![1, 1] : Fin 2 → ℝ)) 2 1 = 1 := by
    rw [transZigZagMatrix_subdiag_of_even _ _ (by decide) rfl]
    exact hq1
  refine ⟨?_, ?_⟩
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      hHT20, hHT21, hHT22, hW01, hW11, hW21]
    norm_num
  · rw [Pi.smul_apply, smul_eq_mul, hW21]
    norm_num

/-- For $M = 3$, $\vec{a} = (1, 2, 3)$, and $\vec{c} = (1, 1)$, the unalternating parameter vector
`paperUnalternatingParam a c` fails to satisfy the unit-diagonal ketket matrix equation
$H^T W = W\,\mathrm{diag}(\vec{a})$ and fails to make the second column of $W$ an eigenvector of
$H^T$ for eigenvalue $a_1 = 2$. -/
theorem errata_lemma3_sign_counterexample :
    let a : Fin 3 → ℝ := ![1, 2, 3]
    let c : Fin 2 → ℝ := ![1, 1]
    let HT := transZigZagMatrix a c
    let W := transZigZagMatrix (1 : Fin 3 → ℝ) (paperUnalternatingParam a c)
    HT * W ≠ W * Matrix.diagonal a ∧
      HT *ᵥ (fun i ↦ W i 1) ≠ (a 1) • (fun i ↦ W i 1) := by
  dsimp only
  obtain ⟨hL, hR⟩ := errata_lemma3_sign_counterexample_entry
  have hcol :
      transZigZagMatrix (![1, 2, 3] : Fin 3 → ℝ) (![1, 1] : Fin 2 → ℝ) *ᵥ
        (fun i ↦ transZigZagMatrix (1 : Fin 3 → ℝ)
          (paperUnalternatingParam (![1, 2, 3] : Fin 3 → ℝ) (![1, 1] : Fin 2 → ℝ)) i 1) ≠
      ((![1, 2, 3] : Fin 3 → ℝ) 1) •
        (fun i ↦ transZigZagMatrix (1 : Fin 3 → ℝ)
          (paperUnalternatingParam (![1, 2, 3] : Fin 3 → ℝ) (![1, 1] : Fin 2 → ℝ)) i 1) := by
    intro h
    have h2 := congrFun h 2
    rw [hL, hR] at h2
    norm_num at h2
  refine ⟨fun hmat ↦ ?_, hcol⟩
  have h21 := congrFun (congrFun hmat 2) 1
  have hmul :
      (transZigZagMatrix (![1, 2, 3] : Fin 3 → ℝ) (![1, 1] : Fin 2 → ℝ) *
        transZigZagMatrix (1 : Fin 3 → ℝ)
          (paperUnalternatingParam (![1, 2, 3] : Fin 3 → ℝ) (![1, 1] : Fin 2 → ℝ))) 2 1 =
      (transZigZagMatrix (![1, 2, 3] : Fin 3 → ℝ) (![1, 1] : Fin 2 → ℝ) *ᵥ
        (fun i ↦ transZigZagMatrix (1 : Fin 3 → ℝ)
          (paperUnalternatingParam (![1, 2, 3] : Fin 3 → ℝ) (![1, 1] : Fin 2 → ℝ)) i 1)) 2 := rfl
  have hdiag :
      (transZigZagMatrix (1 : Fin 3 → ℝ)
          (paperUnalternatingParam (![1, 2, 3] : Fin 3 → ℝ) (![1, 1] : Fin 2 → ℝ)) *
        Matrix.diagonal (![1, 2, 3] : Fin 3 → ℝ)) 2 1 =
      (((![1, 2, 3] : Fin 3 → ℝ) 1) •
        (fun i ↦ transZigZagMatrix (1 : Fin 3 → ℝ)
          (paperUnalternatingParam (![1, 2, 3] : Fin 3 → ℝ) (![1, 1] : Fin 2 → ℝ)) i 1)) 2 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply,
      Pi.smul_apply, smul_eq_mul]
    norm_num
  rw [hmul, hdiag, hL, hR] at h21
  norm_num at h21

end Lemma3SignCounterexample

/-! ### 3. Unalternating sign formula in three-component metric intertwining -/

section Theorem4SignCounterexample

/-- Positivity of every weight in $\vec{w} = (1, 1, 1)$ used in
`errata_theorem4_sign_counterexample`. -/
theorem errata_theorem4_sign_weights_pos :
    let w : Fin 3 → ℝ := ![1, 1, 1]
    ∀ i : Fin 3, 0 < w i := by
  intro w i
  fin_cases i <;> simp [w]

/-- Entrywise evaluation at `(0, 2)` for the $M = 3$ metric intertwining counterexample:
`(Hᵀ * Θ) 0 2 = 2` whereas `(Θ * H) 0 2 = 4`. -/
theorem errata_theorem4_sign_counterexample_entry :
    let a : Fin 3 → ℝ := ![1, 2, 3]
    let c : Fin 2 → ℝ := ![1, 1]
    let w : Fin 3 → ℝ := ![1, 1, 1]
    let H := zigZagMatrix a c
    let Θ := metricTheta w (paperUnalternatingParam a c)
    (Hᵀ * Θ) 0 2 = 2 ∧ (Θ * H) 0 2 = 4 := by
  dsimp only
  have hH00 : zigZagMatrix (![1, 2, 3] : Fin 3 → ℝ) (![1, 1] : Fin 2 → ℝ) 0 0 = 1 := by
    rw [zigZagMatrix_diag]
    simp
  have hH10 : zigZagMatrix (![1, 2, 3] : Fin 3 → ℝ) (![1, 1] : Fin 2 → ℝ) 1 0 = 1 := by
    rw [zigZagMatrix_subdiag_of_odd _ _ (by decide) rfl]
    simp
  have hH20 : zigZagMatrix (![1, 2, 3] : Fin 3 → ℝ) (![1, 1] : Fin 2 → ℝ) 2 0 = 0 := by
    rw [zigZagMatrix_of_one_lt_dist _ _ (Or.inr (by decide))]
  have hH02 : zigZagMatrix (![1, 2, 3] : Fin 3 → ℝ) (![1, 1] : Fin 2 → ℝ) 0 2 = 0 := by
    rw [zigZagMatrix_of_one_lt_dist _ _ (Or.inl (by decide))]
  have hH12 : zigZagMatrix (![1, 2, 3] : Fin 3 → ℝ) (![1, 1] : Fin 2 → ℝ) 1 2 = 1 := by
    rw [zigZagMatrix_supdiag_of_odd _ _ (by decide) rfl]
    simp
  have hH22 : zigZagMatrix (![1, 2, 3] : Fin 3 → ℝ) (![1, 1] : Fin 2 → ℝ) 2 2 = 3 := by
    rw [zigZagMatrix_diag]
    simp
  have hΘ00 :
      metricTheta (![1, 1, 1] : Fin 3 → ℝ)
        (paperUnalternatingParam (![1, 2, 3] : Fin 3 → ℝ) (![1, 1] : Fin 2 → ℝ)) 0 0 = 2 := by
    rw [metricTheta_diag_of_even _ _ (by decide)]
    simp
    norm_num
  have hΘ01 :
      metricTheta (![1, 1, 1] : Fin 3 → ℝ)
        (paperUnalternatingParam (![1, 2, 3] : Fin 3 → ℝ) (![1, 1] : Fin 2 → ℝ)) 0 1 = 1 := by
    rw [metricTheta_supdiag_of_even _ _ (by decide) rfl]
    simp
    norm_num
  have hΘ02 :
      metricTheta (![1, 1, 1] : Fin 3 → ℝ)
        (paperUnalternatingParam (![1, 2, 3] : Fin 3 → ℝ) (![1, 1] : Fin 2 → ℝ)) 0 2 = 1 := by
    rw [metricTheta_supdiag2_of_even _ _ (by decide) rfl]
    simp
    norm_num
  have hΘ12 :
      metricTheta (![1, 1, 1] : Fin 3 → ℝ)
        (paperUnalternatingParam (![1, 2, 3] : Fin 3 → ℝ) (![1, 1] : Fin 2 → ℝ)) 1 2 = 1 := by
    rw [metricTheta_supdiag_of_odd _ _ (by decide) rfl]
    simp
    norm_num
  have hΘ22 :
      metricTheta (![1, 1, 1] : Fin 3 → ℝ)
        (paperUnalternatingParam (![1, 2, 3] : Fin 3 → ℝ) (![1, 1] : Fin 2 → ℝ)) 2 2 = 2 := by
    rw [metricTheta_diag_of_even _ _ (by decide)]
    simp
    norm_num
  refine ⟨?_, ?_⟩
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      hH00, hH10, hH20, hΘ02, hΘ12, hΘ22]
    norm_num
  · simp only [Matrix.mul_apply, Fin.sum_univ_three,
      hΘ00, hΘ01, hΘ02, hH02, hH12, hH22]
    norm_num

/-- For $M = 3$, $\vec{a} = (1, 2, 3)$, $\vec{c} = (1, 1)$, and positive metric weights
$\vec{w} = (1, 1, 1)$, substituting `paperUnalternatingParam a c` into `metricTheta` violates the
intertwining relation $H^T \Theta = \Theta H$, so $H$ is neither weakly pseudo-Hermitian nor
quasi-Hermitian with respect to $\Theta$. -/
theorem errata_theorem4_sign_counterexample :
    let a : Fin 3 → ℝ := ![1, 2, 3]
    let c : Fin 2 → ℝ := ![1, 1]
    let w : Fin 3 → ℝ := ![1, 1, 1]
    let H := zigZagMatrix a c
    let Θ := metricTheta w (paperUnalternatingParam a c)
    Hᵀ * Θ ≠ Θ * H ∧
      ¬ PaperLib.Matrix.IsWeaklyPseudoHermitianWith H Θ ∧
      ¬ PaperLib.Matrix.IsQuasiHermitianWith H Θ := by
  dsimp only
  obtain ⟨hL, hR⟩ := errata_theorem4_sign_counterexample_entry
  have hne :
      (zigZagMatrix (![1, 2, 3] : Fin 3 → ℝ) (![1, 1] : Fin 2 → ℝ))ᵀ *
        metricTheta (![1, 1, 1] : Fin 3 → ℝ)
          (paperUnalternatingParam (![1, 2, 3] : Fin 3 → ℝ) (![1, 1] : Fin 2 → ℝ)) ≠
      metricTheta (![1, 1, 1] : Fin 3 → ℝ)
        (paperUnalternatingParam (![1, 2, 3] : Fin 3 → ℝ) (![1, 1] : Fin 2 → ℝ)) *
        zigZagMatrix (![1, 2, 3] : Fin 3 → ℝ) (![1, 1] : Fin 2 → ℝ) := by
    intro h
    have h02 := congrFun (congrFun h 0) 2
    rw [hL, hR] at h02
    norm_num at h02
  have hwph :
      ¬ PaperLib.Matrix.IsWeaklyPseudoHermitianWith
        (zigZagMatrix (![1, 2, 3] : Fin 3 → ℝ) (![1, 1] : Fin 2 → ℝ))
        (metricTheta (![1, 1, 1] : Fin 3 → ℝ)
          (paperUnalternatingParam (![1, 2, 3] : Fin 3 → ℝ) (![1, 1] : Fin 2 → ℝ))) := by
    intro h
    have hinter := h.conjTranspose_mul_eq
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hinter
    exact hne hinter
  exact ⟨hne, hwph, fun hqh ↦ hwph hqh.isWeaklyPseudoHermitianWith⟩

end Theorem4SignCounterexample

/-! ### 4. Adjacent spectral degeneracy in the infinite-M matrix of solutions -/

section Lemma1DegenerateCounterexample

/-- Infinite-dimensional diagonal parameter sequence `n ↦ if n = 0 then 0 else if n ≤ 2 then 1
else (n : ℝ)` with adjacent spectral degeneracy `a 1 = a 2 = 1` (1-based $a_2 = a_3 = 1$). -/
noncomputable def degenerateInfDiag : ℕ → ℝ :=
  fun n ↦ if n = 0 then 0 else if n ≤ 2 then 1 else (n : ℝ)

/-- Defining equation for `degenerateInfDiag`. -/
theorem degenerateInfDiag_def :
    degenerateInfDiag = fun n : ℕ ↦ if n = 0 then 0 else if n ≤ 2 then 1 else (n : ℝ) := rfl

/-- Entrywise evaluation of `degenerateInfDiag`. -/
@[simp, grind =]
theorem degenerateInfDiag_apply (n : ℕ) :
    degenerateInfDiag n = if n = 0 then 0 else if n ≤ 2 then 1 else (n : ℝ) := rfl

/-- The pair `(degenerateInfDiag, (1 : ℕ → ℝ))` satisfies the nonvanishing condition at
0-based even indices while exhibiting an adjacent spectral degeneracy `a 1 = a 2` at 0-based odd
index `1`. -/
theorem errata_lemma1_degenerate_conditions :
    (∀ j : ℕ, Even j → (1 : ℕ → ℝ) j ≠ 0) ∧
      degenerateInfDiag 1 = degenerateInfDiag 2 := by
  refine ⟨fun j _ ↦ by simp, by simp [degenerateInfDiag_apply]⟩

/-- Entrywise evaluation at `(1, 2)` for the infinite-dimensional adjacent-degeneracy
counterexample: `(H * Q) 1 2 = -2` whereas `(Q * Matrix.ColFinite.diagonal a) 1 2 = 0`. -/
theorem errata_lemma1_degenerate_entry :
    let a := degenerateInfDiag
    let c : ℕ → ℝ := 1
    let H := infZigZagColFinite a c
    let Q := infSolutionColFinite a c
    (H * Q) 1 2 = -2 ∧ (Q * Matrix.ColFinite.diagonal a) 1 2 = 0 := by
  dsimp only
  have hy1 : infEigenOffDiagY degenerateInfDiag (1 : ℕ → ℝ) 1 = 0 := by
    rw [infEigenOffDiagY_of_odd _ _ (by decide)]
    simp [degenerateInfDiag_apply]
  have hx2 : infEigenDiagX degenerateInfDiag (1 : ℕ → ℝ) 2 = -2 := by
    rw [infEigenDiagX_of_even _ _ (by decide)]
    simp [degenerateInfDiag_apply]
    norm_num
  have hQ02 : infSolutionColFinite degenerateInfDiag (1 : ℕ → ℝ) 0 2 = 0 := by
    rw [infSolutionColFinite_apply, infSolutionMatrix_apply,
      infZigZagMatrix_of_one_lt_dist _ _ (Or.inl (by decide))]
  have hQ12 : infSolutionColFinite degenerateInfDiag (1 : ℕ → ℝ) 1 2 = 0 := by
    rw [infSolutionColFinite_apply, infSolutionMatrix_apply,
      infZigZagMatrix_supdiag_of_odd _ _ (by decide) rfl, hy1]
  have hQ22 : infSolutionColFinite degenerateInfDiag (1 : ℕ → ℝ) 2 2 = -2 := by
    rw [infSolutionColFinite_apply, infSolutionMatrix_apply, infZigZagMatrix_diag, hx2]
  have hH11 : infZigZagColFinite degenerateInfDiag (1 : ℕ → ℝ) 1 1 = 1 := by
    rw [infZigZagColFinite_apply, infZigZagMatrix_diag]
    simp [degenerateInfDiag_apply]
  have hH12 : infZigZagColFinite degenerateInfDiag (1 : ℕ → ℝ) 1 2 = 1 := by
    rw [infZigZagColFinite_apply, infZigZagMatrix_supdiag_of_odd _ _ (by decide) rfl, Pi.one_apply]
  rw [Matrix.ColFinite.mul_apply, Matrix.ColFinite.mul_apply]
  refine ⟨?_, ?_⟩
  · rw [finsum_eq_sum_of_support_subset _ (s := ({0, 1, 2} : Finset ℕ))]
    · rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
        hQ02, mul_zero, hH11, hQ12, mul_zero, hH12, hQ22]
      norm_num
    · intro k hk
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨hk0, hk1, hk2⟩
      apply hk
      have hdist : infZigZagColFinite degenerateInfDiag (1 : ℕ → ℝ) 1 k = 0 := by
        rw [infZigZagColFinite_apply, infZigZagMatrix_of_one_lt_dist _ _ (Or.inl (by omega))]
      change infZigZagColFinite degenerateInfDiag (1 : ℕ → ℝ) 1 k * _ = 0
      rw [hdist, zero_mul]
  · rw [finsum_eq_single _ 2]
    · rw [hQ12, zero_mul]
    · intro k hk
      rw [Matrix.ColFinite.diagonal_apply_ne degenerateInfDiag hk, mul_zero]

/-- For `a = degenerateInfDiag` (`a 1 = a 2 = 1`) and `c = 1` (`c j ≠ 0` for all even `j`),
`infSolutionColFinite a c` fails to satisfy `H * Q = Q * Matrix.ColFinite.diagonal a`, and no
normalized zig-zag matrix `infZigZagColFinite x y` (`x (2 * m + 1) = 1`, `y (2 * m) = 1`)
satisfies `H * infZigZagColFinite x y = infZigZagColFinite x y * Matrix.ColFinite.diagonal a`. -/
theorem errata_lemma1_degenerate_counterexample :
    let a := degenerateInfDiag
    let c : ℕ → ℝ := 1
    let H := infZigZagColFinite a c
    H * infSolutionColFinite a c ≠
        infSolutionColFinite a c * Matrix.ColFinite.diagonal a ∧
      ∀ x y : ℕ → ℝ,
        (∀ m : ℕ, x (2 * m + 1) = 1) →
        (∀ m : ℕ, y (2 * m) = 1) →
        H * infZigZagColFinite x y ≠
          infZigZagColFinite x y * Matrix.ColFinite.diagonal a := by
  dsimp only
  obtain ⟨hL, hR⟩ := errata_lemma1_degenerate_entry
  refine ⟨fun hmat ↦ ?_, fun x y _ hy hmat ↦ ?_⟩
  · have h12 := congrArg (fun M : Matrix.ColFinite ℕ ℝ ↦ M 1 2) hmat
    rw [hL, hR] at h12
    norm_num at h12
  · rw [← infZigZagColFinite_zero_offdiag degenerateInfDiag,
      infZigZagColFinite_mul, infZigZagColFinite_mul] at hmat
    have h12 := congrArg (fun M : Matrix.ColFinite ℕ ℝ ↦ M 1 2) hmat
    simp only [infZigZagColFinite_apply] at h12
    rw [infZigZagMatrix_supdiag_of_odd _ _ (by decide) rfl,
      infZigZagMatrix_supdiag_of_odd _ _ (by decide) rfl] at h12
    simp only [infZigZagMulOffDiag_apply, show ¬Even (1 : ℕ) by decide, ↓reduceIte,
      Pi.one_apply, Pi.zero_apply, mul_zero, degenerateInfDiag_apply] at h12
    norm_num at h12
    have hx2 : x 2 = 0 := by linarith
    have h32 := congrArg (fun M : Matrix.ColFinite ℕ ℝ ↦ M 3 2) hmat
    simp only [infZigZagColFinite_apply] at h32
    rw [infZigZagMatrix_subdiag_of_odd _ _ (by decide) rfl,
      infZigZagMatrix_subdiag_of_odd _ _ (by decide) rfl] at h32
    simp only [infZigZagMulOffDiag_apply, show Even (2 : ℕ) by decide, ↓reduceIte,
      Pi.one_apply, Pi.zero_apply, mul_zero, add_zero, degenerateInfDiag_apply] at h32
    have hy2 : y 2 = 1 := hy 1
    rw [hx2, hy2] at h32
    norm_num at h32

end Lemma1DegenerateCounterexample

/-! ### 5. Odd-M breakdown of formal zero-truncation of Lemma 1 -/

section Lemma1OddTruncationCounterexample

/-- For $M = 3$, $\vec{a} = (1, 2, 3)$, and $\vec{c} = (1, 1)$, all finite-$M$ non-vanishing
and adjacent-distinctness hypotheses hold, yet the zero-extended off-diagonal sequence vanishes
at 0-based index `2` (1-based odd index $c_3 = 0$). -/
theorem errata_lemma1_odd_truncation_conditions :
    let a : Fin 3 → ℝ := ![1, 2, 3]
    let c : Fin 2 → ℝ := ![1, 1]
    (∀ j : Fin 2, Even j.val → c j ≠ 0) ∧
      (∀ k : Fin 2, Odd k.val → a ⟨k.val, by omega⟩ ≠ a ⟨k.val + 1, by omega⟩) ∧
      truncExtendOffDiag (M := 3) c 2 = 0 := by
  dsimp only
  refine ⟨fun j _ ↦ ?_, fun k hk ↦ ?_,
    truncExtendOffDiag_of_ge (M := 3) (![1, 1] : Fin 2 → ℝ) (by decide)⟩
  · fin_cases j <;> simp
  · fin_cases k
    · exact absurd hk (by decide)
    · norm_num

/-- For odd $M = 3$ with $\vec{a} = (1, 2, 3)$ and $\vec{c} = (1, 1)$, formal zero-extension
$a_4 = \dots = 0$, $c_3 = \dots = 0$ divides by $c_3 = 0$ and collapses the third column of
`truncSolutionMatrix a c` identically to the zero vector `0` (so it is not an eigenstate and
`truncSolutionMatrix a c` is not invertible). -/
theorem errata_lemma1_odd_truncation_counterexample :
    let a : Fin 3 → ℝ := ![1, 2, 3]
    let c : Fin 2 → ℝ := ![1, 1]
    (fun i : Fin 3 ↦ truncSolutionMatrix a c i 2) = 0 ∧
      ¬ IsUnit (truncSolutionMatrix a c) := by
  dsimp only
  have hc2 : truncExtendOffDiag (M := 3) (![1, 1] : Fin 2 → ℝ) 2 = 0 :=
    truncExtendOffDiag_of_ge (M := 3) _ (by decide)
  have hy1 :
      infEigenOffDiagY (truncExtendDiag (![1, 2, 3] : Fin 3 → ℝ))
        (truncExtendOffDiag (M := 3) (![1, 1] : Fin 2 → ℝ)) 1 = 0 := by
    rw [infEigenOffDiagY_of_odd _ _ (by decide), hc2, mul_zero, div_zero]
  have hx2 :
      infEigenDiagX (truncExtendDiag (![1, 2, 3] : Fin 3 → ℝ))
        (truncExtendOffDiag (M := 3) (![1, 1] : Fin 2 → ℝ)) 2 = 0 := by
    rw [infEigenDiagX_of_even _ _ (by decide), hc2, div_zero]
  have hcol :
      (fun i : Fin 3 ↦
        truncSolutionMatrix (![1, 2, 3] : Fin 3 → ℝ) (![1, 1] : Fin 2 → ℝ) i 2) = 0 := by
    ext i
    rw [truncSolutionMatrix_apply, infSolutionMatrix_apply, show (2 : Fin 3).val = 2 from rfl]
    fin_cases i <;> simp only [Pi.zero_apply]
    · exact infZigZagMatrix_of_one_lt_dist _ _ (Or.inl (by decide))
    · rw [infZigZagMatrix_supdiag_of_odd _ _ (by decide) rfl, hy1]
    · rw [infZigZagMatrix_diag, hx2]
  refine ⟨hcol, ?_⟩
  rintro ⟨u, hu⟩
  have hmul :
      (↑u⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) *
        truncSolutionMatrix (![1, 2, 3] : Fin 3 → ℝ) (![1, 1] : Fin 2 → ℝ) = 1 := by
    rw [← hu, Units.inv_mul]
  have h22 := congrFun (congrFun hmul 2) 2
  simp only [Matrix.mul_apply, Matrix.one_apply_eq] at h22
  have hzero :
      ∀ k : Fin 3,
        (↑u⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) 2 k *
          truncSolutionMatrix (![1, 2, 3] : Fin 3 → ℝ) (![1, 1] : Fin 2 → ℝ) k 2 = 0 := by
    intro k
    have hk := congrFun hcol k
    rw [Pi.zero_apply] at hk
    rw [hk, mul_zero]
  simp only [hzero, Finset.sum_const_zero] at h22
  exact zero_ne_one h22

end Lemma1OddTruncationCounterexample

/-! ### 6. Adjacent spectral degeneracy obstructing eigenvectors and quasi-Hermiticity -/

section Lemma2DegenerateCounterexample

/-- For $M = 2$ with adjacent spectral degeneracy $\vec{a} = (1, 1)$ and $\vec{c} = (1)$, no
positive definite matrix $\Theta \in M_2(\mathbb{R})$ satisfies the quasi-Hermiticity
intertwining condition with $H^{(ZZM)}(\vec{a}, \vec{c})$. -/
theorem errata_lemma2_degenerate_not_quasiHermitianWith (Θ : Matrix (Fin 2) (Fin 2) ℝ) :
    let a : Fin 2 → ℝ := ![1, 1]
    let c : Fin 1 → ℝ := ![1]
    let H := zigZagMatrix a c
    ¬ PaperLib.Matrix.IsQuasiHermitianWith H Θ := by
  dsimp only
  intro hqh
  have hinter :
      (zigZagMatrix (![1, 1] : Fin 2 → ℝ) (![1] : Fin 1 → ℝ))ᴴ * Θ =
        Θ * zigZagMatrix (![1, 1] : Fin 2 → ℝ) (![1] : Fin 1 → ℝ) :=
    hqh.conjTranspose_mul_eq
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hinter
  have hH00 : zigZagMatrix (![1, 1] : Fin 2 → ℝ) (![1] : Fin 1 → ℝ) 0 0 = 1 := by
    rw [zigZagMatrix_diag]; simp
  have hH01 : zigZagMatrix (![1, 1] : Fin 2 → ℝ) (![1] : Fin 1 → ℝ) 0 1 = 0 := by
    rw [zigZagMatrix_of_even_row _ _ (by decide) (by decide)]
  have hH10 : zigZagMatrix (![1, 1] : Fin 2 → ℝ) (![1] : Fin 1 → ℝ) 1 0 = 1 := by
    rw [zigZagMatrix_subdiag_of_odd _ _ (by decide) rfl]; simp
  have hH11 : zigZagMatrix (![1, 1] : Fin 2 → ℝ) (![1] : Fin 1 → ℝ) 1 1 = 1 := by
    rw [zigZagMatrix_diag]; simp
  have h01 := congrFun (congrFun hinter 0) 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
    hH00, hH01, hH10, hH11, one_mul, mul_one] at h01
  have h11 : Θ 1 1 = 0 := by linarith
  let v : Fin 2 → ℝ := ![0, 1]
  have hv : v ≠ 0 := fun h ↦ one_ne_zero (congrFun h 1)
  have hpos : 0 < star v ⬝ᵥ (Θ *ᵥ v) := hqh.posDef_metric.dotProduct_mulVec_pos hv
  have hquad : star v ⬝ᵥ (Θ *ᵥ v) = Θ 1 1 := by
    simp [v, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  rw [hquad, h11] at hpos
  exact lt_irrefl 0 hpos

/-- For $M = 2$ with adjacent spectral degeneracy $\vec{a} = (1, 1)$ and $\vec{c} = (1)$, the
defective zig-zag matrix $H = H^{(ZZM)}(\vec{a}, \vec{c})$ admits no unit-diagonal zig-zag
eigenvector matrix $H^{(ZZM)}(\vec{1}, \vec{q})$ and is not quasi-Hermitian. -/
theorem errata_lemma2_degenerate_no_unit_diag_eigenvector :
    let a : Fin 2 → ℝ := ![1, 1]
    let c : Fin 1 → ℝ := ![1]
    let H := zigZagMatrix a c
    (∀ q : Fin 1 → ℝ,
      H * zigZagMatrix (1 : Fin 2 → ℝ) q ≠
        zigZagMatrix (1 : Fin 2 → ℝ) q * Matrix.diagonal a) ∧
      ¬ PaperLib.Matrix.IsQuasiHermitian H := by
  dsimp only
  refine ⟨fun q hmat ↦ ?_, ?_⟩
  · have hH10 : zigZagMatrix (![1, 1] : Fin 2 → ℝ) (![1] : Fin 1 → ℝ) 1 0 = 1 := by
      rw [zigZagMatrix_subdiag_of_odd _ _ (by decide) rfl]; simp
    have hH11 : zigZagMatrix (![1, 1] : Fin 2 → ℝ) (![1] : Fin 1 → ℝ) 1 1 = 1 := by
      rw [zigZagMatrix_diag]; simp
    have hQ00 : zigZagMatrix (1 : Fin 2 → ℝ) q 0 0 = 1 := by
      rw [zigZagMatrix_diag, Pi.one_apply]
    have hQ10 : zigZagMatrix (1 : Fin 2 → ℝ) q 1 0 = q 0 :=
      zigZagMatrix_subdiag_of_odd (1 : Fin 2 → ℝ) q (by decide) rfl
    have h10 := congrFun (congrFun hmat 1) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hH10, hH11, hQ00, hQ10,
      Matrix.diagonal_apply] at h10
    norm_num at h10
  · rintro ⟨Θ, hqh⟩
    exact errata_lemma2_degenerate_not_quasiHermitianWith Θ hqh

end Lemma2DegenerateCounterexample

/-! ### 7. Non-adjacent spectral degeneracy in metric completeness -/

section Theorem4DegenerateCompletenessCounterexample

/-- Symmetric positive definite $3 \times 3$ matrix with diagonal entries $2$ and $(0, 2), (2, 0)$
entries $1$, witnessing a valid quasi-Hermiticity metric outside the three-component family
`metricTheta` when non-adjacent eigenvalues coincide ($a_0 = a_2$). -/
def degenerateOffDiagMetric : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 2
    else if (i.val = 0 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 0) then 1
    else 0

/-- Defining equation for `degenerateOffDiagMetric`. -/
theorem degenerateOffDiagMetric_def :
    degenerateOffDiagMetric =
      Matrix.of fun i j ↦
        if i = j then 2
        else if (i.val = 0 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 0) then 1
        else 0 := rfl

/-- Entrywise evaluation of `degenerateOffDiagMetric`. -/
@[simp, grind =]
theorem degenerateOffDiagMetric_apply (i j : Fin 3) :
    degenerateOffDiagMetric i j =
      if i = j then 2
      else if (i.val = 0 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 0) then 1
      else 0 := rfl

/-- `degenerateOffDiagMetric` is Hermitian (real symmetric). -/
theorem degenerateOffDiagMetric_isHermitian : degenerateOffDiagMetric.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [degenerateOffDiagMetric_apply]

/-- Quadratic-form identity for `degenerateOffDiagMetric`:
$x^T \Theta_{\mathrm{deg}} x = (x_0 + x_2)^2 + x_0^2 + 2 x_1^2 + x_2^2$. -/
theorem degenerateOffDiagMetric_dotProduct_mulVec (x : Fin 3 → ℝ) :
    star x ⬝ᵥ (degenerateOffDiagMetric *ᵥ x) =
      (x 0 + x 2) ^ 2 + x 0 ^ 2 + 2 * x 1 ^ 2 + x 2 ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, star_trivial,
    degenerateOffDiagMetric_apply]
  norm_num
  ring

/-- `degenerateOffDiagMetric` is positive definite. -/
theorem degenerateOffDiagMetric_posDef : degenerateOffDiagMetric.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos degenerateOffDiagMetric_isHermitian fun x hx ↦ ?_
  rw [degenerateOffDiagMetric_dotProduct_mulVec]
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hx
    ext i
    fin_cases i <;> simp [hall]
  have h0 : 0 ≤ (x 0 + x 2) ^ 2 := sq_nonneg _
  have h1 : 0 ≤ x 0 ^ 2 := sq_nonneg _
  have h2 : 0 ≤ x 1 ^ 2 := sq_nonneg _
  have h3 : 0 ≤ x 2 ^ 2 := sq_nonneg _
  rcases hne with hx0 | hx1 | hx2
  · have : 0 < x 0 ^ 2 := sq_pos_of_ne_zero hx0
    linarith
  · have : 0 < x 1 ^ 2 := sq_pos_of_ne_zero hx1
    linarith
  · have : 0 < x 2 ^ 2 := sq_pos_of_ne_zero hx2
    linarith

/-- Adjacent diagonal entries of $\vec{a} = (1, 2, 1)$ are distinct ($a_0 \neq a_1$ and
$a_1 \neq a_2$). -/
theorem errata_theorem4_degenerate_adjacent_distinct :
    let a : Fin 3 → ℝ := ![1, 2, 1]
    a 0 ≠ a 1 ∧ a 1 ≠ a 2 := by
  dsimp only
  refine ⟨?_, ?_⟩ <;> norm_num

/-- For $M = 3$, $\vec{a} = (1, 2, 1)$ (whose adjacent entries satisfy $a_0 \neq a_1$ and
$a_1 \neq a_2$, while the non-adjacent entries coincide: $a_0 = a_2$), and $\vec{c} = (0, 0)$, the
zig-zag matrix $H = H^{(ZZM)}(\vec{a}, \vec{c})$ is quasi-Hermitian with respect to
`degenerateOffDiagMetric`, yet `degenerateOffDiagMetric` does not belong to the three-component
family `metricTheta w q` for any $\vec{w} \in \mathbb{R}^3$ and $\vec{q} \in \mathbb{R}^2$. -/
theorem errata_theorem4_degenerate_completeness_counterexample :
    let a : Fin 3 → ℝ := ![1, 2, 1]
    let c : Fin 2 → ℝ := ![0, 0]
    let H := zigZagMatrix a c
    degenerateOffDiagMetric.PosDef ∧
      PaperLib.Matrix.IsQuasiHermitianWith H degenerateOffDiagMetric ∧
      PaperLib.Matrix.IsQuasiHermitian H ∧
      ∀ (w : Fin 3 → ℝ) (q : Fin 2 → ℝ), degenerateOffDiagMetric ≠ metricTheta w q := by
  dsimp only
  have hc0 : (![0, 0] : Fin 2 → ℝ) = 0 := by
    ext k
    fin_cases k <;> simp
  have hinter :
      (zigZagMatrix (![1, 2, 1] : Fin 3 → ℝ) (![0, 0] : Fin 2 → ℝ))ᴴ *
        degenerateOffDiagMetric =
      degenerateOffDiagMetric *
        zigZagMatrix (![1, 2, 1] : Fin 3 → ℝ) (![0, 0] : Fin 2 → ℝ) := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hc0, zigZagMatrix_zero_offdiag,
      Matrix.diagonal_transpose]
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply,
        degenerateOffDiagMetric_apply]; norm_num)
  have hunit : IsUnit degenerateOffDiagMetric := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    have hdet : degenerateOffDiagMetric.det = 6 := by
      simp [Matrix.det_fin_three, degenerateOffDiagMetric_apply]
      norm_num
    rw [hdet]
    norm_num
  have hqh :
      PaperLib.Matrix.IsQuasiHermitianWith
        (zigZagMatrix (![1, 2, 1] : Fin 3 → ℝ) (![0, 0] : Fin 2 → ℝ))
        degenerateOffDiagMetric :=
    PaperLib.Matrix.isQuasiHermitianWith_iff_conjTranspose_mul_eq.mpr
      ⟨degenerateOffDiagMetric_posDef, hunit, hinter⟩
  refine ⟨degenerateOffDiagMetric_posDef, hqh, hqh.isQuasiHermitian, fun w q h_eq ↦ ?_⟩
  have h01 : degenerateOffDiagMetric 0 1 = metricTheta w q 0 1 :=
    congrFun (congrFun h_eq 0) 1
  rw [metricTheta_supdiag_of_even w q (by decide) rfl] at h01
  have hdeg01 : degenerateOffDiagMetric 0 1 = 0 := by simp [degenerateOffDiagMetric_apply]
  have hqw : q 0 * w 1 = 0 := by
    have hidx : (⟨(0 : Fin 3).val, by omega⟩ : Fin 2) = 0 := rfl
    rw [hdeg01, hidx] at h01
    exact h01.symm
  have h02 : degenerateOffDiagMetric 0 2 = metricTheta w q 0 2 :=
    congrFun (congrFun h_eq 0) 2
  rw [metricTheta_supdiag2_of_even w q (by decide) rfl] at h02
  have hdeg02 : degenerateOffDiagMetric 0 2 = 1 := by simp [degenerateOffDiagMetric_apply]
  have hidx0 : (⟨(0 : Fin 3).val, by omega⟩ : Fin 2) = 0 := rfl
  have hidx1 : (⟨(0 : Fin 3).val + 1, by omega⟩ : Fin 2) = 1 := rfl
  have hidxw1 : (⟨(0 : Fin 3).val + 1, by omega⟩ : Fin 3) = 1 := rfl
  rw [hdeg02, hidx0, hidx1, hidxw1, hqw, zero_mul] at h02
  exact one_ne_zero h02

end Theorem4DegenerateCompletenessCounterexample

end Papers.arxiv_2307_03439
