module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mostafa Einollahzadeh,
   "Minimum trace norm of real symmetric and Hermitian matrices with zero diagonal",
   arXiv:2309.14958 (v1), https://arxiv.org/abs/2309.14958v1. Original paper copyright (c) 2023
   Mostafa Einollahzadeh, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import PaperLib.Analysis.Matrix.SparsityNorm
public import PaperLib.Combinatorics.SpectralGraph.SeidelSwitching
public import Papers.arxiv_2309_14958.Preliminaries

import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Minimum Trace Norm of Real Symmetric Matrices with Zero Diagonal

This module formalizes the real symmetric results of Mostafa Einollahzadeh, *Minimum trace norm of
real symmetric and Hermitian matrices with zero diagonal* (`arXiv:2309.14958v1`), Section 1
(Haemers' Seidel energy conjecture and the main real symmetric statement) and Section 3:

- **Scalar interval bound**: for $d > 0$ and $a, b \in [-d, d]$, $|a - b| \le d - a b / d$.
- **Positive-semidefinite entrywise $L^1$ difference bound**: for two real positive semidefinite
  matrices $A, B$ with equal diagonals, $\sum_{i,j} |A_{ij} - B_{ij}| \le (\sum_i \sqrt{A_{ii}})^2$.
- **Sharp trace-norm lower bound on zero-diagonal real symmetric matrices**: for a real symmetric
  matrix $A$ of order $n$ with $\mathrm{diag}(A) = 0$, $2 \sum_{i,j} |A_{ij}| \le n \|A\|_1$ (for
  all $n \ge 0$) and $\frac{2}{n} \sum_{i,j} |A_{ij}| \le \|A\|_1$ (for $n \ge 1$), together with
  attainment at $J_n - I_n$ ($\|J_n - I_n\|_1 = 2(n - 1)$) and exact `IsGreatest` / `IsLeast`
  sharpness for $n > 1$.
- **Haemers' Seidel matrix energy bound**: every real symmetric zero-diagonal matrix of order
  $n \ge 1$ with off-diagonal entries in $\{\pm 1\}$ — and in particular the Seidel matrix of any
  nonempty finite simple graph — has trace norm at least $2n - 2$, attained at $J_n - I_n$.
- **General rank-one-plus-orthogonal equality family and sign-diagonal scaling invariance**: every
  matrix $A = J_n - B$ with $B \succeq 0$, $B \mathbf{1} = 0$, and $\mathrm{diag}(B) = \mathbf{1}$
  (inhabited for all $n > 1$ via $B = \frac{n}{n - 1}(I_n - \frac{1}{n} J_n)$) satisfies
  $\|A\|_1 = 2n$, $\|A\|_{(1)} = n^2$, and $\|A\|_1 = \frac{2}{n} \|A\|_{(1)}$, and the equality
  locus is preserved under transformations $A \mapsto d \, D A D$ with $d \in \mathbb{R}$ and
  $D = \mathrm{diag}(\pm 1, \dots, \pm 1)$.

## Main declarations

- `Papers.arxiv_2309_14958.abs_sub_le_sub_mul_div`: scalar bound $|a - b| \le d - a b / d$ on
  $[-d, d]$.
- `Papers.arxiv_2309_14958.PosSemidef.entryL1Norm_sub_le_sq_sum_sqrt_diag`,
  `Papers.arxiv_2309_14958.PosSemidef.sum_abs_sub_le_sq_sum_sqrt_diag`: entrywise $L^1$ bound for
  differences of equal-diagonal real positive semidefinite matrices.
- `Papers.arxiv_2309_14958.IsSymm.two_mul_entryL1Norm_le_card_mul_schattenNorm_one`,
  `Papers.arxiv_2309_14958.IsSymm.two_mul_sum_abs_le_mul_schattenNorm_one`,
  `Papers.arxiv_2309_14958.IsSymm.two_div_card_mul_entryL1Norm_le_schattenNorm_one`,
  `Papers.arxiv_2309_14958.IsSymm.two_div_mul_sum_abs_le_schattenNorm_one`,
  `Papers.arxiv_2309_14958.IsSymm.two_div_card_mul_entryL1Norm_le_nuclearNorm`,
  `Papers.arxiv_2309_14958.IsSymm.two_div_mul_entryL1Norm_le_nuclearNorm`: trace-norm lower
  bounds for zero-diagonal real symmetric matrices.
- `Papers.arxiv_2309_14958.schattenNorm_one_allOnes_sub_one`,
  `Papers.arxiv_2309_14958.exists_ne_zero_isSymm_diag_zero_schattenNorm_one_eq`,
  `Papers.arxiv_2309_14958.isGreatest_const_isSymm_diag_zero_schattenNorm_one`,
  `Papers.arxiv_2309_14958.isLeast_ratio_isSymm_diag_zero_schattenNorm_one`: trace norm of
  $J_n - I_n$ and sharpness of the constant $2 / n$ for $n > 1$.
- `Papers.arxiv_2309_14958.IsSymm.two_mul_sub_two_le_schattenNorm_one_of_offDiag_pm_one`,
  `Papers.arxiv_2309_14958.isLeast_schattenNorm_one_isSymm_diag_zero_offDiag_pm_one`,
  `Papers.arxiv_2309_14958.two_mul_card_sub_two_le_schattenNorm_one_seidelMatrix`: Haemers' Seidel
  energy lower bound $2n - 2$ and its attainment.
- `Papers.arxiv_2309_14958.PosSemidef.schattenNorm_one_allOnes_sub_eq`,
  `Papers.arxiv_2309_14958.exists_posSemidef_mulVec_one_eq_zero_diag_eq_one`,
  `Papers.arxiv_2309_14958.schattenNorm_one_smul_diagonal_conj_eq`: general equality family
  $J_n - B$, its non-vacuity for $n > 1$, and sign-diagonal scaling invariance.

## Source correspondence

Source: Mostafa Einollahzadeh, *Minimum trace norm of real symmetric and Hermitian matrices with
zero diagonal*, `arXiv:2309.14958v1`.

- Section 1 unnumbered conjecture / corollary (Haemers' Seidel energy bound):
  `Papers.arxiv_2309_14958.IsSymm.two_mul_sub_two_le_schattenNorm_one_of_offDiag_pm_one`,
  `Papers.arxiv_2309_14958.isLeast_schattenNorm_one_isSymm_diag_zero_offDiag_pm_one`,
  `Papers.arxiv_2309_14958.two_mul_card_sub_two_le_schattenNorm_one_seidelMatrix`.
- `\label{lem1}` (Lemma 3): `Papers.arxiv_2309_14958.abs_sub_le_sub_mul_div`.
- `\label{prop1}` (Proposition 1):
  `Papers.arxiv_2309_14958.PosSemidef.entryL1Norm_sub_le_sq_sum_sqrt_diag`,
  `Papers.arxiv_2309_14958.PosSemidef.sum_abs_sub_le_sq_sum_sqrt_diag`.
- `\label{real}` (Theorem 1, Section 1 and Section 3):
  `Papers.arxiv_2309_14958.IsSymm.two_mul_entryL1Norm_le_card_mul_schattenNorm_one`,
  `Papers.arxiv_2309_14958.IsSymm.two_mul_sum_abs_le_mul_schattenNorm_one`,
  `Papers.arxiv_2309_14958.IsSymm.two_div_card_mul_entryL1Norm_le_schattenNorm_one`,
  `Papers.arxiv_2309_14958.IsSymm.two_div_mul_sum_abs_le_schattenNorm_one`,
  `Papers.arxiv_2309_14958.IsSymm.two_div_card_mul_entryL1Norm_le_nuclearNorm`,
  `Papers.arxiv_2309_14958.IsSymm.two_div_mul_entryL1Norm_le_nuclearNorm`,
  `Papers.arxiv_2309_14958.schattenNorm_one_allOnes_sub_one`,
  `Papers.arxiv_2309_14958.exists_ne_zero_isSymm_diag_zero_schattenNorm_one_eq`,
  `Papers.arxiv_2309_14958.isGreatest_const_isSymm_diag_zero_schattenNorm_one`,
  `Papers.arxiv_2309_14958.isLeast_ratio_isSymm_diag_zero_schattenNorm_one`.
- `\label{remreal}` (Remark 1):
  `Papers.arxiv_2309_14958.PosSemidef.schattenNorm_one_allOnes_sub_eq`,
  `Papers.arxiv_2309_14958.exists_posSemidef_mulVec_one_eq_zero_diag_eq_one`,
  `Papers.arxiv_2309_14958.schattenNorm_one_smul_diagonal_conj_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_14958

open Matrix
open scoped Matrix

/-! ### Scalar Interval Bound -/

/-- For `0 < d` and real numbers `a, b` satisfying `|a| ≤ d` and `|b| ≤ d`,
`|a - b| ≤ d - a * b / d`. -/
theorem abs_sub_le_sub_mul_div {d a b : ℝ} (hd : 0 < d) (ha : |a| ≤ d) (hb : |b| ≤ d) :
    |a - b| ≤ d - a * b / d := by
  rcases abs_le.mp ha with ⟨ha₁, ha₂⟩
  rcases abs_le.mp hb with ⟨hb₁, hb₂⟩
  refine abs_le.mpr ⟨?_, ?_⟩
  · have h : 0 ≤ (d + a) * (d - b) / d :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) hd.le
    have hid : (d + a) * (d - b) / d = d - a * b / d + (a - b) := by
      field_simp [hd.ne']
      ring
    linarith
  · have h : 0 ≤ (d + b) * (d - a) / d :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) hd.le
    have hid : (d + b) * (d - a) / d = d - a * b / d - (a - b) := by
      field_simp [hd.ne']
      ring
    linarith

/-! ### Entrywise $L^1$ Difference Bound for Positive Semidefinite Matrices -/

section PosSemidefDiffBound

private lemma posSemidef_abs_apply_le_sqrt_mul_sqrt {ι : Type*} {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (i j : ι) :
    |A i j| ≤ Real.sqrt (A i i) * Real.sqrt (A j j) := by
  have hsq : (A i j) ^ 2 ≤ A i i * A j j := by
    simpa [RCLike.normSq_eq_def', sq] using hA.normSq_le i j
  rw [← Real.sqrt_mul hA.diag_nonneg, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsq

private lemma posSemidef_abs_sub_apply_le {ι : Type*} {A B : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hdiag : A.diag = B.diag) (i j : ι) :
    |A i j - B i j| ≤
      Real.sqrt (A i i) * Real.sqrt (A j j) -
        (Real.sqrt (A i i))⁻¹ * (Real.sqrt (A j j))⁻¹ * (A ⊙ B) i j := by
  have hBii : B i i = A i i := (congr_fun hdiag i).symm
  have hBjj : B j j = A j j := (congr_fun hdiag j).symm
  rcases eq_or_lt_of_le (hA.diag_nonneg (i := i)) with hi0 | hipos
  · have hAij : A i j = 0 := hA.eq_zero_of_apply_self_eq_zero_left hi0.symm
    have hBij : B i j = 0 := hB.eq_zero_of_apply_self_eq_zero_left (hBii.trans hi0.symm)
    simp [← hi0, hAij, hBij, hadamard_apply]
  · rcases eq_or_lt_of_le (hA.diag_nonneg (i := j)) with hj0 | hjpos
    · have hAij : A i j = 0 := hA.eq_zero_of_apply_self_eq_zero_right hj0.symm
      have hBij : B i j = 0 := hB.eq_zero_of_apply_self_eq_zero_right (hBjj.trans hj0.symm)
      simp [← hj0, hAij, hBij, hadamard_apply]
    · set d : ℝ := Real.sqrt (A i i) * Real.sqrt (A j j)
      have hd : 0 < d := mul_pos (Real.sqrt_pos.mpr hipos) (Real.sqrt_pos.mpr hjpos)
      have hA_le : |A i j| ≤ d := posSemidef_abs_apply_le_sqrt_mul_sqrt hA i j
      have hB_le : |B i j| ≤ d := by
        simpa only [hBii, hBjj] using posSemidef_abs_apply_le_sqrt_mul_sqrt hB i j
      have hlem := abs_sub_le_sub_mul_div hd hA_le hB_le
      have hdiv :
          A i j * B i j / d =
            (Real.sqrt (A i i))⁻¹ * (Real.sqrt (A j j))⁻¹ * (A ⊙ B) i j := by
        simp only [d, hadamard_apply, div_eq_mul_inv, mul_inv]
        ring
      rwa [hdiv] at hlem

/-- For two real positive semidefinite matrices `A` and `B` on a finite index type `ι` with
`A.diag = B.diag`, the entrywise $\ell_1$ norm `(A - B).entryL1Norm` is at most
`(∑ i : ι, √(A i i)) ^ 2`. -/
theorem PosSemidef.entryL1Norm_sub_le_sq_sum_sqrt_diag {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) (hdiag : A.diag = B.diag) :
    (A - B).entryL1Norm ≤ (∑ i : ι, Real.sqrt (A i i)) ^ 2 := by
  let e : ι → ℝ := fun k ↦ (Real.sqrt (A k k))⁻¹
  let C : Matrix ι ι ℝ := A ⊙ B
  have hC : C.PosSemidef := hA.hadamard hB
  have hquad : 0 ≤ ∑ i : ι, ∑ j : ι, e i * e j * C i j := by
    have h0 := hC.dotProduct_mulVec_nonneg e
    have heq : star e ⬝ᵥ (C *ᵥ e) = ∑ i : ι, ∑ j : ι, e i * e j * C i j := by
      simp only [star_trivial, dotProduct, mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rwa [heq] at h0
  have hsum_sqrt :
      (∑ i : ι, ∑ j : ι, Real.sqrt (A i i) * Real.sqrt (A j j)) =
        (∑ i : ι, Real.sqrt (A i i)) ^ 2 := by
    rw [← Finset.sum_mul_sum, sq]
  calc (A - B).entryL1Norm
      = ∑ i : ι, ∑ j : ι, |A i j - B i j| := by simp only [entryL1Norm_def, Matrix.sub_apply]
    _ ≤ ∑ i : ι, ∑ j : ι, (Real.sqrt (A i i) * Real.sqrt (A j j) - e i * e j * C i j) :=
        Finset.sum_le_sum fun i _ ↦
          Finset.sum_le_sum fun j _ ↦ posSemidef_abs_sub_apply_le hA hB hdiag i j
    _ = (∑ i : ι, ∑ j : ι, Real.sqrt (A i i) * Real.sqrt (A j j)) -
          ∑ i : ι, ∑ j : ι, e i * e j * C i j := by
        simp only [Finset.sum_sub_distrib]
    _ ≤ (∑ i : ι, Real.sqrt (A i i)) ^ 2 := by linarith

/-- For two `n × n` real positive semidefinite matrices `A` and `B` with `A.diag = B.diag`,
`∑ i, ∑ j, |A i j - B i j| ≤ (∑ i, √(A i i)) ^ 2`. -/
theorem PosSemidef.sum_abs_sub_le_sq_sum_sqrt_diag {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hdiag : A.diag = B.diag) :
    (∑ i : Fin n, ∑ j : Fin n, |A i j - B i j|) ≤ (∑ i : Fin n, Real.sqrt (A i i)) ^ 2 := by
  simpa only [entryL1Norm_def, Matrix.sub_apply] using
    PosSemidef.entryL1Norm_sub_le_sq_sum_sqrt_diag hA hB hdiag

end PosSemidefDiffBound

/-! ### Trace-Norm Lower Bound for Zero-Diagonal Real Symmetric Matrices -/

section RealSymmetricBound

/-- Division-free trace-norm bound on any finite index type: for a real symmetric matrix `A` with
zero diagonal, `2 * A.entryL1Norm ≤ Fintype.card ι * schattenNorm 1 A`. -/
theorem IsSymm.two_mul_entryL1Norm_le_card_mul_schattenNorm_one
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsSymm) (hdiag : A.diag = 0) :
    2 * A.entryL1Norm ≤ (Fintype.card ι : ℝ) * schattenNorm 1 A := by
  open scoped MatrixOrder in
  have hAh : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
  have hP : (A⁺).PosSemidef := posSemidef_posPart A
  have hN : (A⁻).PosSemidef := posSemidef_negPart A
  have hPN_diag : (A⁺).diag = (A⁻).diag :=
    IsHermitian.diag_posPart_eq_diag_negPart_of_diag_eq_zero hAh hdiag
  have hl1 : A.entryL1Norm ≤ (∑ i : ι, Real.sqrt ((A⁺) i i)) ^ 2 := by
    conv_lhs => rw [IsHermitian.eq_posPart_sub_negPart hAh]
    exact PosSemidef.entryL1Norm_sub_le_sq_sum_sqrt_diag hP hN hPN_diag
  have hcs :
      (∑ i : ι, Real.sqrt ((A⁺) i i)) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i : ι, (A⁺) i i := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
      (fun _ ↦ (1 : ℝ)) (fun i ↦ Real.sqrt ((A⁺) i i))
    have hsq : ∑ i : ι, (Real.sqrt ((A⁺) i i)) ^ 2 = ∑ i : ι, (A⁺) i i :=
      Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt hP.diag_nonneg
    simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      hsq] using h
  have htr : schattenNorm 1 A = 2 * ∑ i : ι, (A⁺) i i := by
    simpa only [RCLike.re_to_real] using
      IsHermitian.schattenNorm_one_eq_two_mul_sum_re_diag_posPart hAh hdiag
  calc 2 * A.entryL1Norm
      ≤ 2 * (∑ i : ι, Real.sqrt ((A⁺) i i)) ^ 2 :=
        mul_le_mul_of_nonneg_left hl1 zero_le_two
    _ ≤ 2 * ((Fintype.card ι : ℝ) * ∑ i : ι, (A⁺) i i) :=
        mul_le_mul_of_nonneg_left hcs zero_le_two
    _ = (Fintype.card ι : ℝ) * (2 * ∑ i : ι, (A⁺) i i) := by ring
    _ = (Fintype.card ι : ℝ) * schattenNorm 1 A := by rw [htr]

/-- Division-free trace-norm bound for `n × n` real symmetric matrices with zero diagonal:
`2 * ∑ i, ∑ j, |A i j| ≤ n * schattenNorm 1 A` for every `n : ℕ`. -/
theorem IsSymm.two_mul_sum_abs_le_mul_schattenNorm_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hdiag : A.diag = 0) :
    2 * (∑ i : Fin n, ∑ j : Fin n, |A i j|) ≤ (n : ℝ) * schattenNorm 1 A := by
  simpa only [entryL1Norm_def, Fintype.card_fin] using
    IsSymm.two_mul_entryL1Norm_le_card_mul_schattenNorm_one hA hdiag

/-- On any nonempty finite index type `ι`, every real symmetric matrix `A` with zero diagonal
satisfies `(2 / Fintype.card ι) * A.entryL1Norm ≤ schattenNorm 1 A`. -/
theorem IsSymm.two_div_card_mul_entryL1Norm_le_schattenNorm_one
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsSymm) (hdiag : A.diag = 0) :
    (2 / (Fintype.card ι : ℝ)) * A.entryL1Norm ≤ schattenNorm 1 A := by
  have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_mul_eq_mul_div, div_le_iff₀' hpos]
  exact IsSymm.two_mul_entryL1Norm_le_card_mul_schattenNorm_one hA hdiag

/-- For `1 ≤ n` and any `n × n` real symmetric matrix `A` with zero diagonal,
`(2 / n) * ∑ i, ∑ j, |A i j| ≤ schattenNorm 1 A`. -/
theorem IsSymm.two_div_mul_sum_abs_le_schattenNorm_one {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (hdiag : A.diag = 0) :
    (2 / (n : ℝ)) * (∑ i : Fin n, ∑ j : Fin n, |A i j|) ≤ schattenNorm 1 A := by
  have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [div_mul_eq_mul_div, div_le_iff₀' hpos]
  exact IsSymm.two_mul_sum_abs_le_mul_schattenNorm_one hA hdiag

/-- Nuclear-norm formulation on any nonempty finite index type `ι`: for a real symmetric matrix
`A` with zero diagonal, `(2 / Fintype.card ι) * A.entryL1Norm ≤ A.nuclearNorm`. -/
theorem IsSymm.two_div_card_mul_entryL1Norm_le_nuclearNorm
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsSymm) (hdiag : A.diag = 0) :
    (2 / (Fintype.card ι : ℝ)) * A.entryL1Norm ≤ A.nuclearNorm := by
  rw [← schattenNorm_one_eq_nuclearNorm]
  exact IsSymm.two_div_card_mul_entryL1Norm_le_schattenNorm_one hA hdiag

/-- Nuclear-norm formulation for `1 ≤ n`: for any `n × n` real symmetric matrix `A` with zero
diagonal, `(2 / n) * A.entryL1Norm ≤ A.nuclearNorm`. -/
theorem IsSymm.two_div_mul_entryL1Norm_le_nuclearNorm {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (hdiag : A.diag = 0) :
    (2 / (n : ℝ)) * A.entryL1Norm ≤ A.nuclearNorm := by
  rw [← schattenNorm_one_eq_nuclearNorm, entryL1Norm_def]
  exact IsSymm.two_div_mul_sum_abs_le_schattenNorm_one hn hA hdiag

end RealSymmetricBound

/-! ### Sharpness and Extremal All-Ones-Minus-Identity Witness -/

section Sharpness

private lemma sum_offDiag_indicator_eq_card_sub_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) :
    (∑ j : ι, (if i = j then (0 : ℝ) else 1)) = (Fintype.card ι : ℝ) - 1 := by
  have hsplit (j : ι) : (if i = j then (1 : ℝ) else 0) + (if i = j then 0 else 1) = 1 := by
    by_cases hij : i = j <;> simp [hij]
  have hsum :
      (∑ j : ι, (if i = j then (1 : ℝ) else 0)) + ∑ j : ι, (if i = j then (0 : ℝ) else 1) =
        (Fintype.card ι : ℝ) := by
    rw [← Finset.sum_add_distrib]
    simp [hsplit]
  have hdiag : (∑ j : ι, (if i = j then (1 : ℝ) else 0)) = 1 := by simp
  linarith

private lemma sum_sum_offDiag_indicator_eq {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (∑ i : ι, ∑ j : ι, (if i = j then (0 : ℝ) else 1)) =
      (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) := by
  simp only [sum_offDiag_indicator_eq_card_sub_one, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]

private lemma sum_abs_allOnes_sub_one (n : ℕ) :
    (∑ i : Fin n, ∑ j : Fin n, |(Matrix.of (1 : Fin n → Fin n → ℝ) - 1) i j|) =
      (n : ℝ) * ((n : ℝ) - 1) := by
  have hentry (i j : Fin n) :
      |(Matrix.of (1 : Fin n → Fin n → ℝ) - 1) i j| = if i = j then (0 : ℝ) else 1 := by
    by_cases hij : i = j <;> simp [hij]
  simp_rw [hentry]
  simpa only [Fintype.card_fin] using sum_sum_offDiag_indicator_eq (ι := Fin n)

private lemma allOnes_mul_allOnes (n : ℕ) :
    Matrix.of (1 : Fin n → Fin n → ℝ) * Matrix.of (1 : Fin n → Fin n → ℝ) =
      (n : ℝ) • Matrix.of (1 : Fin n → Fin n → ℝ) := by
  ext i j
  simp [Matrix.mul_apply]

private lemma posSemidef_proj_allOnes {n : ℕ} (hn : 1 ≤ n) :
    let J : Matrix (Fin n) (Fin n) ℝ := Matrix.of 1
    let P : Matrix (Fin n) (Fin n) ℝ := (1 / (n : ℝ)) • J
    P * P = P ∧ P.PosSemidef ∧ (1 - P).PosSemidef ∧ P * (1 - P) = 0 := by
  intro J P
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
  have hPP : P * P = P := by
    dsimp only [P]
    rw [Matrix.smul_mul, Matrix.mul_smul, allOnes_mul_allOnes, smul_smul, smul_smul]
    congr 1
    field_simp [hn_ne]
  have hPsymm : P.IsSymm := by
    ext i j
    simp [P, J]
  have hP_psd : P.PosSemidef := by
    have hsq : Pᴴ * P = P := by
      rw [conjTranspose_eq_transpose_of_trivial, hPsymm.eq, hPP]
    rw [← hsq]
    exact posSemidef_conjTranspose_mul_self P
  have hPQ : P * (1 - P) = 0 := by
    rw [mul_sub, Matrix.mul_one, hPP, sub_self]
  have hQQ : (1 - P) * (1 - P) = 1 - P := by
    rw [sub_mul, one_mul, hPQ, sub_zero]
  have hQsymm : (1 - P).IsSymm := isSymm_one.sub hPsymm
  have hQ_psd : (1 - P).PosSemidef := by
    have hsq : (1 - P)ᴴ * (1 - P) = 1 - P := by
      rw [conjTranspose_eq_transpose_of_trivial, hQsymm.eq, hQQ]
    rw [← hsq]
    exact posSemidef_conjTranspose_mul_self (1 - P)
  exact ⟨hPP, hP_psd, hQ_psd, hPQ⟩

/-- For `1 ≤ n`, the `n × n` all-ones-minus-identity matrix `J_n - I_n` has trace norm
`2 * (n - 1)`. -/
theorem schattenNorm_one_allOnes_sub_one {n : ℕ} (hn : 1 ≤ n) :
    schattenNorm 1 (Matrix.of (1 : Fin n → Fin n → ℝ) - 1) = 2 * ((n : ℝ) - 1) := by
  open scoped MatrixOrder in
  let J : Matrix (Fin n) (Fin n) ℝ := Matrix.of 1
  let P : Matrix (Fin n) (Fin n) ℝ := (1 / (n : ℝ)) • J
  let Q : Matrix (Fin n) (Fin n) ℝ := 1 - P
  let B : Matrix (Fin n) (Fin n) ℝ := ((n : ℝ) - 1) • P
  obtain ⟨_, hP_psd, hQ_psd, hPQ⟩ := posSemidef_proj_allOnes hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
  have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hB_psd : B.PosSemidef := hP_psd.smul (sub_nonneg.mpr hn_ge)
  have hsub : J - 1 = B - Q := by
    dsimp only [B, Q, P]
    have hJ : (n : ℝ) • ((1 / (n : ℝ)) • J) = J := by
      rw [smul_smul, mul_one_div_cancel hn_ne, one_smul]
    calc J - 1
        = (n : ℝ) • ((1 / (n : ℝ)) • J) - 1 := by rw [hJ]
      _ = ((n : ℝ) - 1) • ((1 / (n : ℝ)) • J) - (1 - (1 / (n : ℝ)) • J) := by module
  have hBQ : B * Q = 0 := by
    dsimp only [B, Q]
    rw [smul_mul, hPQ, smul_zero]
  have huniq := CFC.posPart_negPart_unique hsub hBQ hB_psd.nonneg hQ_psd.nonneg
  have hAsymm : (J - 1).IsSymm := (show J.IsSymm by ext i j; rfl).sub isSymm_one
  have hAh : (J - 1).IsHermitian := isHermitian_iff_isSymm.mpr hAsymm
  have hAdiag : (J - 1).diag = 0 := by
    ext i
    simp [J]
  rw [IsHermitian.schattenNorm_one_eq_two_mul_sum_re_diag_posPart hAh hAdiag, huniq.1]
  have hsum : (∑ i : Fin n, RCLike.re (B i i)) = (n : ℝ) - 1 := by
    have hBii (i : Fin n) : RCLike.re (B i i) = ((n : ℝ) - 1) * (1 / (n : ℝ)) := by
      simp [B, P, J]
    simp only [hBii, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_ne]
  rw [hsum]

/-- For `1 < n`, there exists a nonzero `n × n` real symmetric matrix `A` with zero diagonal
attaining `schattenNorm 1 A = (2 / n) * ∑ i, ∑ j, |A i j|`. -/
theorem exists_ne_zero_isSymm_diag_zero_schattenNorm_one_eq {n : ℕ} (hn : 1 < n) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ,
      A ≠ 0 ∧ A.IsSymm ∧ A.diag = 0 ∧
        schattenNorm 1 A = (2 / (n : ℝ)) * (∑ i : Fin n, ∑ j : Fin n, |A i j|) := by
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of (1 : Fin n → Fin n → ℝ) - 1
  have hAne : A ≠ 0 := by
    intro h0
    let i₀ : Fin n := ⟨0, by omega⟩
    let j₀ : Fin n := ⟨1, hn⟩
    have hij : i₀ ≠ j₀ := by simp [i₀, j₀]
    have hval := congr_fun (congr_fun h0 i₀) j₀
    simp [A, hij] at hval
  have hAsymm : A.IsSymm :=
    (show (Matrix.of (1 : Fin n → Fin n → ℝ)).IsSymm by ext i j; rfl).sub isSymm_one
  have hAdiag : A.diag = 0 := by
    ext i
    simp [A]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨A, hAne, hAsymm, hAdiag, ?_⟩
  rw [schattenNorm_one_allOnes_sub_one hn.le, sum_abs_allOnes_sub_one, ← mul_assoc,
    div_mul_cancel₀ 2 hn_ne]

/-- For `1 < n`, `2 / n` is the greatest constant `c` satisfying
`c * ∑ i, ∑ j, |A i j| ≤ schattenNorm 1 A` for all `n × n` zero-diagonal real symmetric matrices
`A`. -/
theorem isGreatest_const_isSymm_diag_zero_schattenNorm_one {n : ℕ} (hn : 1 < n) :
    IsGreatest
      {c : ℝ | ∀ A : Matrix (Fin n) (Fin n) ℝ,
        A.IsSymm → A.diag = 0 → c * (∑ i : Fin n, ∑ j : Fin n, |A i j|) ≤ schattenNorm 1 A}
      (2 / (n : ℝ)) := by
  refine ⟨fun A hA hdiag ↦ IsSymm.two_div_mul_sum_abs_le_schattenNorm_one hn.le hA hdiag, ?_⟩
  intro c hc
  obtain ⟨A, hAne, hAsymm, hAdiag, heq⟩ := exists_ne_zero_isSymm_diag_zero_schattenNorm_one_eq hn
  have hl1_pos : 0 < ∑ i : Fin n, ∑ j : Fin n, |A i j| := by
    rw [← entryL1Norm_def]
    exact lt_of_le_of_ne A.entryL1Norm_nonneg
      (Ne.symm (entryL1Norm_eq_zero_iff A |>.not.mpr hAne))
  have hle := hc A hAsymm hAdiag
  rw [heq] at hle
  exact le_of_mul_le_mul_right hle hl1_pos

/-- For `1 < n`, `2 / n` is the minimum value of the ratio
`schattenNorm 1 A / (∑ i, ∑ j, |A i j|)` over all nonzero `n × n` zero-diagonal real symmetric
matrices `A`. -/
theorem isLeast_ratio_isSymm_diag_zero_schattenNorm_one {n : ℕ} (hn : 1 < n) :
    IsLeast
      {r : ℝ | ∃ A : Matrix (Fin n) (Fin n) ℝ,
        A ≠ 0 ∧ A.IsSymm ∧ A.diag = 0 ∧
          r = schattenNorm 1 A / (∑ i : Fin n, ∑ j : Fin n, |A i j|)}
      (2 / (n : ℝ)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨A, hAne, hAsymm, hAdiag, heq⟩ :=
      exists_ne_zero_isSymm_diag_zero_schattenNorm_one_eq hn
    have hl1_ne : (∑ i : Fin n, ∑ j : Fin n, |A i j|) ≠ 0 := by
      rw [← entryL1Norm_def]
      exact (entryL1Norm_eq_zero_iff A).not.mpr hAne
    exact ⟨A, hAne, hAsymm, hAdiag, by rw [heq, mul_div_cancel_right₀ _ hl1_ne]⟩
  · rintro _ ⟨A, hAne, hAsymm, hAdiag, rfl⟩
    have hl1_pos : 0 < ∑ i : Fin n, ∑ j : Fin n, |A i j| := by
      rw [← entryL1Norm_def]
      exact lt_of_le_of_ne A.entryL1Norm_nonneg
        (Ne.symm ((entryL1Norm_eq_zero_iff A).not.mpr hAne))
    rw [le_div_iff₀ hl1_pos]
    exact IsSymm.two_div_mul_sum_abs_le_schattenNorm_one hn.le hAsymm hAdiag

end Sharpness

/-! ### Haemers' Seidel Energy Lower Bound -/

section SeidelEnergy

/-- Every `n × n` real symmetric matrix (`1 ≤ n`) with zero diagonal and off-diagonal entries in
`{1, -1}` has trace norm at least `2 * n - 2`. -/
theorem IsSymm.two_mul_sub_two_le_schattenNorm_one_of_offDiag_pm_one {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (hdiag : A.diag = 0)
    (hoff : ∀ i j : Fin n, i ≠ j → A i j = 1 ∨ A i j = -1) :
    2 * (n : ℝ) - 2 ≤ schattenNorm 1 A := by
  have hentry (i j : Fin n) : |A i j| = if i = j then (0 : ℝ) else 1 := by
    by_cases hij : i = j
    · subst hij
      simpa using congr_arg abs (congr_fun hdiag i)
    · simp only [hij, ↓reduceIte]
      rcases hoff i j hij with h1 | hm1 <;> [simp [h1]; simp [hm1]]
  have hsum : (∑ i : Fin n, ∑ j : Fin n, |A i j|) = (n : ℝ) * ((n : ℝ) - 1) := by
    simp_rw [hentry]
    simpa only [Fintype.card_fin] using sum_sum_offDiag_indicator_eq (ι := Fin n)
  have hle := IsSymm.two_div_mul_sum_abs_le_schattenNorm_one hn hA hdiag
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
  rw [hsum, ← mul_assoc, div_mul_cancel₀ 2 hn_ne] at hle
  linarith

/-- For `1 ≤ n`, `2 * n - 2` (attained at `J_n - I_n`) is the minimum trace norm among all `n × n`
real symmetric matrices with zero diagonal and off-diagonal entries in `{1, -1}`. -/
theorem isLeast_schattenNorm_one_isSymm_diag_zero_offDiag_pm_one {n : ℕ} (hn : 1 ≤ n) :
    IsLeast
      {r : ℝ | ∃ A : Matrix (Fin n) (Fin n) ℝ,
        A.IsSymm ∧ A.diag = 0 ∧ (∀ i j : Fin n, i ≠ j → A i j = 1 ∨ A i j = -1) ∧
          r = schattenNorm 1 A}
      (2 * (n : ℝ) - 2) := by
  refine ⟨?_, ?_⟩
  · let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of (1 : Fin n → Fin n → ℝ) - 1
    refine ⟨A, (show (Matrix.of (1 : Fin n → Fin n → ℝ)).IsSymm by ext i j; rfl).sub isSymm_one,
      by ext i; simp [A], fun i j hij ↦ Or.inl (by simp [A, hij]), ?_⟩
    rw [schattenNorm_one_allOnes_sub_one hn]
    ring
  · rintro _ ⟨A, hA, hdiag, hoff, rfl⟩
    exact IsSymm.two_mul_sub_two_le_schattenNorm_one_of_offDiag_pm_one hn hA hdiag hoff

/-- **Haemers' Seidel energy bound**: for any simple graph `G` on a nonempty finite vertex type
`V`, the trace norm (Seidel energy) of `G.seidelMatrix ℝ` is at least `2 * |V| - 2`. -/
theorem two_mul_card_sub_two_le_schattenNorm_one_seidelMatrix
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * (Fintype.card V : ℝ) - 2 ≤ Matrix.schattenNorm 1 (G.seidelMatrix ℝ) := by
  have hsymm : (G.seidelMatrix ℝ).IsSymm := G.isSymm_seidelMatrix ℝ
  have hdiag : (G.seidelMatrix ℝ).diag = 0 := by
    ext x
    exact G.seidelMatrix_apply_self ℝ x
  have hentry (x y : V) : |G.seidelMatrix ℝ x y| = if x = y then (0 : ℝ) else 1 := by
    rw [G.seidelMatrix_apply ℝ x y]
    by_cases hxy : x = y
    · simp [hxy]
    · simp only [hxy, ↓reduceIte]
      split_ifs <;> norm_num
  have hl1 :
      (G.seidelMatrix ℝ).entryL1Norm =
        (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
    rw [entryL1Norm_def]
    simp_rw [hentry]
    exact sum_sum_offDiag_indicator_eq
  have hle := IsSymm.two_div_card_mul_entryL1Norm_le_schattenNorm_one hsymm hdiag
  have hcard_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [hl1, ← mul_assoc, div_mul_cancel₀ 2 hcard_ne] at hle
  linarith

end SeidelEnergy

/-! ### General Rank-One-Plus-Orthogonal Equality Family and Sign-Diagonal Invariance -/

section EqualityFamily

/-- For `1 ≤ n` and any real positive semidefinite `n × n` matrix `B` satisfying `B *ᵥ 1 = 0` and
`B.diag = 1`, the difference `A = J_n - B` is symmetric with zero diagonal and satisfies
`schattenNorm 1 A = 2 * n`, `∑ i, ∑ j, |A i j| = n ^ 2`, and
`schattenNorm 1 A = (2 / n) * ∑ i, ∑ j, |A i j|`. -/
theorem PosSemidef.schattenNorm_one_allOnes_sub_eq {n : ℕ} (hn : 1 ≤ n)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosSemidef)
    (hB1 : B *ᵥ 1 = 0) (hBdiag : B.diag = 1) :
    (Matrix.of (1 : Fin n → Fin n → ℝ) - B).IsSymm ∧
      (Matrix.of (1 : Fin n → Fin n → ℝ) - B).diag = 0 ∧
      schattenNorm 1 (Matrix.of (1 : Fin n → Fin n → ℝ) - B) = 2 * (n : ℝ) ∧
      (∑ i : Fin n, ∑ j : Fin n, |(Matrix.of (1 : Fin n → Fin n → ℝ) - B) i j|) = (n : ℝ) ^ 2 ∧
      schattenNorm 1 (Matrix.of (1 : Fin n → Fin n → ℝ) - B) =
        (2 / (n : ℝ)) *
          (∑ i : Fin n, ∑ j : Fin n, |(Matrix.of (1 : Fin n → Fin n → ℝ) - B) i j|) := by
  open scoped MatrixOrder in
  let J : Matrix (Fin n) (Fin n) ℝ := Matrix.of 1
  have hBs : B.IsSymm := isHermitian_iff_isSymm.mp hB.isHermitian
  have hJs : J.IsSymm := by ext i j; rfl
  have hAs : (J - B).IsSymm := hJs.sub hBs
  have hAdiag : (J - B).diag = 0 := by
    ext i
    simpa [J] using sub_eq_zero.mpr (congr_fun hBdiag i).symm
  have hJ_psd : J.PosSemidef := by
    rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_iff_isSymm.mpr hJs, fun x ↦ ?_⟩
    have hsq : star x ⬝ᵥ (J *ᵥ x) = (∑ i : Fin n, x i) ^ 2 := by
      simp only [J, star_trivial, dotProduct, mulVec, of_apply, Pi.one_apply, one_mul, sq,
        Finset.sum_mul]
    rw [hsq]
    exact sq_nonneg _
  have hJB : J * B = 0 := by
    ext i j
    have hrow : ∑ k : Fin n, B k j = 0 := by
      have h0 : ∑ k : Fin n, B j k = 0 := by simpa [mulVec, dotProduct] using congr_fun hB1 j
      rwa [Finset.sum_congr rfl fun k _ ↦ hBs.apply k j] at h0
    simpa [J, Matrix.mul_apply] using hrow
  have huniq := CFC.posPart_negPart_unique (rfl : J - B = J - B) hJB hJ_psd.nonneg hB.nonneg
  have hAh : (J - B).IsHermitian := isHermitian_iff_isSymm.mpr hAs
  have htr : schattenNorm 1 (J - B) = 2 * (n : ℝ) := by
    rw [IsHermitian.schattenNorm_one_eq_two_mul_sum_re_diag_posPart hAh hAdiag, huniq.1]
    simp [J]
  have hl1 : (∑ i : Fin n, ∑ j : Fin n, |(J - B) i j|) = (n : ℝ) ^ 2 := by
    have hentry (i j : Fin n) : |(J - B) i j| = 1 - B i j := by
      have hle : ‖B i j‖ ≤ 1 :=
        hB.norm_le_one_of_apply_self_eq_one (congr_fun hBdiag i) (congr_fun hBdiag j)
      have hBij_le : B i j ≤ 1 := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hle)
      change |1 - B i j| = 1 - B i j
      exact abs_of_nonneg (sub_nonneg.mpr hBij_le)
    simp_rw [hentry, Finset.sum_sub_distrib]
    have hrow (i : Fin n) : ∑ j : Fin n, B i j = 0 := by
      simpa [mulVec, dotProduct] using congr_fun hB1 i
    simp [hrow, sq]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
  have heq : schattenNorm 1 (J - B) =
      (2 / (n : ℝ)) * (∑ i : Fin n, ∑ j : Fin n, |(J - B) i j|) := by
    rw [htr, hl1, sq, ← mul_assoc, div_mul_cancel₀ 2 hn_ne]
  exact ⟨hAs, hAdiag, htr, hl1, heq⟩

/-- Non-vacuity of the equality-family hypotheses for every `1 < n`: the scaled centering
projection `B = (n / (n - 1)) • (1 - (1 / n) • J_n)` is positive semidefinite and satisfies
`B *ᵥ 1 = 0` and `B.diag = 1`. -/
theorem exists_posSemidef_mulVec_one_eq_zero_diag_eq_one {n : ℕ} (hn : 1 < n) :
    ∃ B : Matrix (Fin n) (Fin n) ℝ,
      B.PosSemidef ∧ B *ᵥ 1 = 0 ∧ B.diag = 1 := by
  let J : Matrix (Fin n) (Fin n) ℝ := Matrix.of 1
  let P : Matrix (Fin n) (Fin n) ℝ := (1 / (n : ℝ)) • J
  let B : Matrix (Fin n) (Fin n) ℝ := ((n : ℝ) / ((n : ℝ) - 1)) • (1 - P)
  obtain ⟨_, _, hQ_psd, _⟩ := posSemidef_proj_allOnes hn.le
  have hn_gt : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hsub_pos : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr hn_gt
  have hB_psd : B.PosSemidef := hQ_psd.smul (div_nonneg hn_pos.le hsub_pos.le)
  have hJ1 : J *ᵥ (1 : Fin n → ℝ) = (n : ℝ) • (1 : Fin n → ℝ) := by
    ext i
    simp [J, mulVec, dotProduct]
  have hP1 : P *ᵥ (1 : Fin n → ℝ) = 1 := by
    dsimp only [P]
    rw [smul_mulVec, hJ1, smul_smul, one_div_mul_cancel hn_pos.ne', one_smul]
  have hB1 : B *ᵥ 1 = 0 := by
    dsimp only [B]
    rw [smul_mulVec, sub_mulVec, one_mulVec, hP1, sub_self, smul_zero]
  have hBdiag : B.diag = 1 := by
    ext i
    have hii : B i i = ((n : ℝ) / ((n : ℝ) - 1)) * (1 - 1 / (n : ℝ)) := by
      simp [B, P, J]
    change B i i = 1
    rw [hii]
    field_simp [hn_pos.ne', hsub_pos.ne']
  exact ⟨B, hB_psd, hB1, hBdiag⟩

/-- **Sign-diagonal scaling invariance of the equality locus**: if an `n × n` real symmetric
zero-diagonal matrix `A` attains `schattenNorm 1 A = (2 / n) * ∑ i, ∑ j, |A i j|`, then for every
scalar `d : ℝ` and every sign vector `s : Fin n → ℝ` with `s i ∈ {1, -1}`, the matrix
`d • (diagonal s * A * diagonal s)` is symmetric with zero diagonal and also attains equality. -/
theorem schattenNorm_one_smul_diagonal_conj_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hdiag : A.diag = 0)
    (heq : schattenNorm 1 A = (2 / (n : ℝ)) * (∑ i : Fin n, ∑ j : Fin n, |A i j|))
    (d : ℝ) (s : Fin n → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1) :
    (d • (diagonal s * A * diagonal s)).IsSymm ∧
      (d • (diagonal s * A * diagonal s)).diag = 0 ∧
      schattenNorm 1 (d • (diagonal s * A * diagonal s)) =
        (2 / (n : ℝ)) *
          (∑ i : Fin n, ∑ j : Fin n, |(d • (diagonal s * A * diagonal s)) i j|) := by
  have hconj_symm : (diagonal s * A * diagonal s).IsSymm := by
    rw [IsSymm, transpose_mul, transpose_mul, diagonal_transpose, hA.eq, Matrix.mul_assoc]
  have hsymm : (d • (diagonal s * A * diagonal s)).IsSymm := hconj_symm.smul d
  have hdiag' : (d • (diagonal s * A * diagonal s)).diag = 0 := by
    ext i
    have hii : A i i = 0 := congr_fun hdiag i
    simp [diagonal_mul, mul_diagonal, hii]
  have hs_sq : (fun i ↦ s i * s i) = fun _ ↦ 1 := by
    ext i
    rcases hs i with h1 | hm1 <;> [simp [h1]; simp [hm1]]
  have hU_mem : diagonal s ∈ unitaryGroup (Fin n) ℝ := by
    rw [mem_unitaryGroup_iff]
    simp only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, diagonal_transpose,
      diagonal_mul_diagonal, hs_sq, diagonal_one]
  let U : unitaryGroup (Fin n) ℝ := ⟨diagonal s, hU_mem⟩
  have hU_coe : diagonal s = (U : Matrix (Fin n) (Fin n) ℝ) := rfl
  have hnorm :
      schattenNorm 1 (d • (diagonal s * A * diagonal s)) = |d| * schattenNorm 1 A := by
    rw [schattenNorm_smul zero_lt_one, Real.norm_eq_abs, hU_coe,
      schattenNorm_mul_unitary, schattenNorm_unitary_mul]
  have hl1 :
      (∑ i : Fin n, ∑ j : Fin n, |(d • (diagonal s * A * diagonal s)) i j|) =
        |d| * ∑ i : Fin n, ∑ j : Fin n, |A i j| := by
    have habs_s (k : Fin n) : |s k| = 1 := by
      rcases hs k with h1 | hm1 <;> [simp [h1]; simp [hm1]]
    have hentry (i j : Fin n) :
        |(d • (diagonal s * A * diagonal s)) i j| = |d| * |A i j| := by
      simp only [Matrix.smul_apply, smul_eq_mul, mul_diagonal, diagonal_mul, abs_mul, habs_s]
      ring
    simp_rw [hentry, ← Finset.mul_sum]
  refine ⟨hsymm, hdiag', ?_⟩
  rw [hnorm, hl1, heq]
  ring

end EqualityFamily

end Papers.arxiv_2309_14958
