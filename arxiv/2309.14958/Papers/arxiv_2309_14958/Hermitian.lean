module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mostafa Einollahzadeh,
   "Minimum trace norm of real symmetric and Hermitian matrices with zero diagonal",
   arXiv:2309.14958 (v2), https://arxiv.org/abs/2309.14958v2. Original paper copyright (c) 2023
   Mostafa Einollahzadeh, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import Papers.arxiv_2309_14958.CircleConst
public import Papers.arxiv_2309_14958.Preliminaries

import Papers.arxiv_2309_14958.CircleInequality
import TauCeti.Analysis.Matrix.GramFactorization
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Minimum Trace Norm of Zero-Diagonal Hermitian Matrices

This module formalizes the complex positive-semidefinite entrywise difference inequality, the sharp
trace-norm lower bound for zero-diagonal Hermitian matrices, the extremal roots-of-unity rank-two
construction attaining equality, and the dimension-independent $\pi / 2$ constant of Mostafa
Einollahzadeh, *Minimum trace norm of real symmetric and Hermitian matrices with zero diagonal*
(`arXiv:2309.14958v2`), Section 1 and Section 4:

- **Positive-semidefinite entrywise difference bound**: for positive semidefinite complex matrices
  $A, B \in M_n(\mathbb{C})$ with equal diagonals $d_i = \mathrm{Re}(A_{ii})$,
  $\sum_{i,j} |A_{ij} - B_{ij}| \le \gamma_n (\sum_i \sqrt{d_i})^2$.
- **Sharp trace-norm bound for zero-diagonal Hermitian matrices**: for every Hermitian matrix
  $A \in M_n(\mathbb{C})$ with $\mathrm{diag}(A) = 0$,
  $\sum_{i,j} |A_{ij}| \le \frac{n \gamma_n}{2} \|A\|_1$, so for $n > 1$,
  $\tan(\frac{\pi}{2n}) \sum_{i,j} |A_{ij}| \le \|A\|_1$.
- **Extremal roots-of-unity matrix and sharpness**: the rank-two zero-diagonal Hermitian matrix
  $\mathbf{1}\mathbf{1}^* - \boldsymbol{\alpha}\boldsymbol{\alpha}^*$ built from the $n$-th roots of
  unity has entrywise $\ell^1$-sum $n^2 \gamma_n$ and trace norm $2n$ for $n > 1$, establishing that
  $\tan(\frac{\pi}{2n})$ is the greatest constant in the trace-norm inequality and the minimum ratio
  $\|A\|_1 / \sum_{i,j} |A_{ij}|$ among nonzero zero-diagonal Hermitian matrices of order $n$.
- **Universal asymptotic constant**: for every nonzero zero-diagonal Hermitian matrix $A$ of order
  $n$, $\frac{\pi}{2n} \sum_{i,j} |A_{ij}| < \|A\|_1$, and $\pi / 2$ is the greatest constant
  independent of $n$ for which the corresponding non-strict bound holds across all dimensions.

## Main declarations

- `PosSemidef.sum_norm_sub_le_circleChordConst_mul_sq_sum_sqrt_re_diag`: entrywise $\ell^1$
  difference inequality for complex positive semidefinite matrices with equal diagonals.
- `IsHermitian.sum_norm_le_half_mul_circleChordConst_mul_schattenNorm_one`: pole-free
  $\gamma_n$-form of the trace-norm bound for zero-diagonal Hermitian matrices.
- `IsHermitian.tan_pi_div_two_mul_sum_norm_le_schattenNorm_one`: sharp tangent trace-norm
  lower bound $\tan(\frac{\pi}{2n}) \sum_{i,j} |A_{ij}| \le \|A\|_1$ for $n > 1$.
- `rootsOfUnityZeroDiag`, `isHermitian_rootsOfUnityZeroDiag`, `diag_rootsOfUnityZeroDiag`,
  `rootsOfUnityZeroDiag_ne_zero`, `sum_norm_rootsOfUnityZeroDiag`,
  `schattenNorm_one_rootsOfUnityZeroDiag`: the extremal rank-two roots-of-unity zero-diagonal
  Hermitian matrix and its norm evaluations.
- `exists_ne_zero_isHermitian_diag_zero_schattenNorm_one_eq`,
  `isGreatest_const_isHermitian_diag_zero_schattenNorm_one`,
  `isLeast_ratio_isHermitian_diag_zero_schattenNorm_one`: sharpness of $\tan(\frac{\pi}{2n})$
  for every $n > 1$.
- `IsHermitian.pi_div_two_mul_sum_norm_lt_schattenNorm_one`,
  `isGreatest_universal_const_isHermitian_diag_zero`: strict universal bound with constant
  $\pi / 2$ and optimality of $\pi / 2$ across all matrix orders.

## Source correspondence

Source: Mostafa Einollahzadeh, *Minimum trace norm of real symmetric and Hermitian matrices with
zero diagonal*, `arXiv:2309.14958v2`. All declarations below
reside in `namespace Papers.arxiv_2309_14958`.

- `\label{cprop}` (Section 4, Proposition 2, including equations `\label{ineq1}`,
  and `\label{ineq3}`):
  `PosSemidef.sum_norm_sub_le_circleChordConst_mul_sq_sum_sqrt_re_diag`.
- `\label{complex}` and `\label{comst}` (Section 1, Theorem 2 and Section 4 proof and equality
  construction):
  `IsHermitian.sum_norm_le_half_mul_circleChordConst_mul_schattenNorm_one`,
  `IsHermitian.tan_pi_div_two_mul_sum_norm_le_schattenNorm_one`,
  `rootsOfUnityZeroDiag`, `sum_norm_rootsOfUnityZeroDiag`,
  `schattenNorm_one_rootsOfUnityZeroDiag`,
  `exists_ne_zero_isHermitian_diag_zero_schattenNorm_one_eq`,
  `isGreatest_const_isHermitian_diag_zero_schattenNorm_one`,
  `isLeast_ratio_isHermitian_diag_zero_schattenNorm_one`.
- Section 4 Remark 2 (strict universal $\pi / 2$ inequality and optimality):
  `IsHermitian.pi_div_two_mul_sum_norm_lt_schattenNorm_one`,
  `isGreatest_universal_const_isHermitian_diag_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_14958

open Filter Set Matrix
open scoped Topology Matrix MatrixOrder ComplexOrder

/-! ### Entrywise Difference Inequality for Complex Positive Semidefinite Matrices -/

private lemma posSemidef_re_diag_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (i : Fin n) : 0 ≤ (A i i).re :=
  (Complex.nonneg_iff.mp hA.diag_nonneg).1

private lemma posSemidef_diag_eq_ofReal_re {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (i : Fin n) : A i i = ((A i i).re : ℂ) := by
  apply Complex.ext
  · simp
  · simpa using (Complex.nonneg_iff.mp hA.diag_nonneg).2.symm

private lemma posSemidef_norm_apply_le_sqrt_re_diag {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (i j : Fin n) :
    ‖A i j‖ ≤ Real.sqrt ((A i i).re * (A j j).re) := by
  have hsq : ‖A i j‖ ^ 2 ≤ (A i i).re * (A j j).re := by
    simpa only [RCLike.normSq_eq_def', RCLike.re_to_complex] using hA.normSq_le i j
  rw [← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt hsq

private lemma norm_sub_le_norm_sqrt_sub_rescaled_hadamard {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hdiag : A.diag = B.diag) (i j : Fin n) :
    let d : Fin n → ℝ := fun k ↦ (A k k).re
    let e : Fin n → ℝ := fun k ↦ (Real.sqrt (d k))⁻¹
    let X : Matrix (Fin n) (Fin n) ℂ := diagonal fun k ↦ (e k : ℂ)
    let C : Matrix (Fin n) (Fin n) ℂ := Xᴴ * (Aᵀ ⊙ B) * X
    ‖A i j - B i j‖ ≤ ‖(Real.sqrt (d i * d j) : ℂ) - C i j‖ := by
  intro d e X C
  have hBij_diag : ∀ k : Fin n, B k k = A k k := fun k ↦ (congr_fun hdiag k).symm
  have hdi_nn : 0 ≤ d i := posSemidef_re_diag_nonneg hA i
  have hdj_nn : 0 ≤ d j := posSemidef_re_diag_nonneg hA j
  have hAji : A j i = starRingEnd ℂ (A i j) := by
    have h := congrArg (starRingEnd ℂ) (hA.isHermitian.apply i j)
    simpa using h
  have hCij : C i j = ((e i * e j : ℝ) : ℂ) * (starRingEnd ℂ (A i j) * B i j) := by
    simp only [C, X, diagonal_conjTranspose, Pi.star_def, Complex.star_def, Complex.conj_ofReal,
      diagonal_mul, mul_diagonal, hadamard_apply, transpose_apply, hAji, Complex.ofReal_mul]
    ring
  rcases eq_or_lt_of_le hdi_nn with hdi0 | hdi_pos
  · have hAii0 : A i i = 0 := by rw [posSemidef_diag_eq_ofReal_re hA i]; simp [← hdi0, d]
    have hBii0 : B i i = 0 := (hBij_diag i).trans hAii0
    have hAij0 : A i j = 0 := hA.eq_zero_of_apply_self_eq_zero_left hAii0
    have hBij0 : B i j = 0 := hB.eq_zero_of_apply_self_eq_zero_left hBii0
    simp [hCij, ← hdi0, hAij0, hBij0]
  · rcases eq_or_lt_of_le hdj_nn with hdj0 | hdj_pos
    · have hAjj0 : A j j = 0 := by rw [posSemidef_diag_eq_ofReal_re hA j]; simp [← hdj0, d]
      have hBjj0 : B j j = 0 := (hBij_diag j).trans hAjj0
      have hAij0 : A i j = 0 := hA.eq_zero_of_apply_self_eq_zero_right hAjj0
      have hBij0 : B i j = 0 := hB.eq_zero_of_apply_self_eq_zero_right hBjj0
      simp [hCij, ← hdj0, hAij0, hBij0]
    · set r : ℝ := Real.sqrt (d i * d j)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr (mul_pos hdi_pos hdj_pos)
      have hA_le : ‖A i j‖ ≤ r := posSemidef_norm_apply_le_sqrt_re_diag hA i j
      have hB_le : ‖B i j‖ ≤ r := by
        simpa [d, hBij_diag i, hBij_diag j] using posSemidef_norm_apply_le_sqrt_re_diag hB i j
      have he_prod : e i * e j = r⁻¹ := by
        dsimp [e, r]
        rw [Real.sqrt_mul hdi_nn, mul_inv]
      have hC_div : C i j = starRingEnd ℂ (A i j) * B i j / (r : ℂ) := by
        rw [hCij, he_prod, Complex.ofReal_inv, div_eq_mul_inv, mul_comm]
      rw [hC_div]
      exact norm_sub_le_norm_sub_conj_mul_div hr_pos hA_le hB_le

private lemma sum_norm_sqrt_sub_le_circleChordConst_of_eq_conjTranspose_mul_self {n : ℕ}
    (hn : 2 ≤ n) {d : Fin n → ℝ} (hd_nn : ∀ i : Fin n, 0 ≤ d i)
    {C M : Matrix (Fin n) (Fin n) ℂ} (hM : C = Mᴴ * M)
    (hC_diag : ∀ i : Fin n, C i i = (d i : ℂ)) :
    (∑ i : Fin n, ∑ j : Fin n, ‖(Real.sqrt (d i * d j) : ℂ) - C i j‖) ≤
      circleChordConst n * (∑ i : Fin n, Real.sqrt (d i)) ^ 2 := by
  let x : Fin n → Fin n → ℂ := fun s i ↦ starRingEnd ℂ (M s i)
  have hC_sum : ∀ i j : Fin n, C i j = ∑ s : Fin n, x s i * starRingEnd ℂ (x s j) := by
    intro i j
    rw [hM, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun s _ ↦ by simp [x]
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ ∑ s : Fin n, ‖x s i‖ * ‖x s j‖
  have hD_apply : ∀ i j : Fin n, D i j = ∑ s : Fin n, ‖x s i‖ * ‖x s j‖ := fun _ _ ↦ rfl
  have hD_diag : ∀ i : Fin n, D i i = d i := by
    intro i
    have hre := congrArg Complex.re (hC_diag i)
    rw [hC_sum i i, Complex.ofReal_re, Complex.re_sum] at hre
    rw [hD_apply i i, ← hre]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re, sq]
  have hD_le : ∀ i j : Fin n, D i j ≤ Real.sqrt (d i * d j) := by
    intro i j
    have hD_nn : 0 ≤ D i j := by
      rw [hD_apply]
      exact Finset.sum_nonneg fun s _ ↦ by positivity
    have hcs : D i j ^ 2 ≤ d i * d j := by
      calc D i j ^ 2
          = (∑ s : Fin n, ‖x s i‖ * ‖x s j‖) ^ 2 := by rw [hD_apply]
        _ ≤ (∑ s : Fin n, ‖x s i‖ ^ 2) * ∑ s : Fin n, ‖x s j‖ ^ 2 :=
            Finset.sum_mul_sq_le_sq_mul_sq _ _ _
        _ = D i i * D j j := by simp only [hD_apply, sq]
        _ = d i * d j := by rw [hD_diag i, hD_diag j]
    rw [← Real.sqrt_sq hD_nn]
    exact Real.sqrt_le_sqrt hcs
  have hineq2 :
      (∑ i : Fin n, ∑ j : Fin n, ‖(Real.sqrt (d i * d j) : ℂ) - C i j‖) ≤
        (∑ i : Fin n, ∑ j : Fin n, (Real.sqrt (d i * d j) - D i j)) +
          ∑ i : Fin n, ∑ j : Fin n, ‖(D i j : ℂ) - C i j‖ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hsplit : (Real.sqrt (d i * d j) : ℂ) - C i j =
        ((Real.sqrt (d i * d j) - D i j : ℝ) : ℂ) + ((D i j : ℂ) - C i j) := by
      push_cast; ring
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (hD_le i j))]
  have hineq3 :
      (∑ i : Fin n, ∑ j : Fin n, ‖(D i j : ℂ) - C i j‖) ≤
        circleChordConst n * ∑ i : Fin n, ∑ j : Fin n, D i j := by
    have hpoint : ∀ i j : Fin n,
        ‖(D i j : ℂ) - C i j‖ ≤
          ∑ s : Fin n, ‖((‖x s i * x s j‖ : ℝ) : ℂ) - x s i * starRingEnd ℂ (x s j)‖ := by
      intro i j
      have hsub : (D i j : ℂ) - C i j =
          ∑ s : Fin n, (((‖x s i * x s j‖ : ℝ) : ℂ) - x s i * starRingEnd ℂ (x s j)) := by
        simp only [hD_apply i j, hC_sum i j, Complex.ofReal_sum, ← Finset.sum_sub_distrib,
          norm_mul]
      rw [hsub]
      exact norm_sum_le _ _
    calc (∑ i : Fin n, ∑ j : Fin n, ‖(D i j : ℂ) - C i j‖)
        ≤ ∑ i : Fin n, ∑ j : Fin n, ∑ s : Fin n,
            ‖((‖x s i * x s j‖ : ℝ) : ℂ) - x s i * starRingEnd ℂ (x s j)‖ :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpoint i j
      _ = ∑ s : Fin n, ∑ i : Fin n, ∑ j : Fin n,
            ‖((‖x s i * x s j‖ : ℝ) : ℂ) - x s i * starRingEnd ℂ (x s j)‖ := by
          have hswap : ∀ i : Fin n,
              (∑ j : Fin n, ∑ s : Fin n,
                ‖((‖x s i * x s j‖ : ℝ) : ℂ) - x s i * starRingEnd ℂ (x s j)‖) =
                ∑ s : Fin n, ∑ j : Fin n,
                  ‖((‖x s i * x s j‖ : ℝ) : ℂ) - x s i * starRingEnd ℂ (x s j)‖ :=
            fun _ ↦ Finset.sum_comm
          simp_rw [hswap]
          exact Finset.sum_comm
      _ ≤ ∑ s : Fin n, circleChordConst n * (∑ i : Fin n, ‖x s i‖) ^ 2 :=
          Finset.sum_le_sum fun s _ ↦
            sum_norm_mul_norm_sub_mul_conj_le_circleChordConst (x s)
      _ = circleChordConst n * ∑ i : Fin n, ∑ j : Fin n, D i j := by
          rw [← Finset.mul_sum]
          congr 1
          have hsq_sum : ∀ s : Fin n,
              (∑ i : Fin n, ‖x s i‖) ^ 2 = ∑ i : Fin n, ∑ j : Fin n, ‖x s i‖ * ‖x s j‖ := by
            intro s
            rw [sq, Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
          simp_rw [hsq_sum, hD_apply]
          have hswap : ∀ i : Fin n,
              (∑ j : Fin n, ∑ s : Fin n, ‖x s i‖ * ‖x s j‖) =
                ∑ s : Fin n, ∑ j : Fin n, ‖x s i‖ * ‖x s j‖ :=
            fun _ ↦ Finset.sum_comm
          simp_rw [hswap]
          exact Finset.sum_comm.symm
  have hrem_nn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (Real.sqrt (d i * d j) - D i j) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sub_nonneg.mpr (hD_le i j)
  have hγ1 : 1 ≤ circleChordConst n := one_le_circleChordConst hn
  have hsqrt_sum :
      (∑ i : Fin n, ∑ j : Fin n, Real.sqrt (d i * d j)) =
        (∑ i : Fin n, Real.sqrt (d i)) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Real.sqrt_mul (hd_nn i) (d j)
  calc (∑ i : Fin n, ∑ j : Fin n, ‖(Real.sqrt (d i * d j) : ℂ) - C i j‖)
      ≤ (∑ i : Fin n, ∑ j : Fin n, (Real.sqrt (d i * d j) - D i j)) +
          circleChordConst n * ∑ i : Fin n, ∑ j : Fin n, D i j :=
        hineq2.trans (add_le_add le_rfl hineq3)
    _ ≤ circleChordConst n *
          (∑ i : Fin n, ∑ j : Fin n, (Real.sqrt (d i * d j) - D i j)) +
          circleChordConst n * ∑ i : Fin n, ∑ j : Fin n, D i j :=
        add_le_add (le_mul_of_one_le_left hrem_nn hγ1) le_rfl
    _ = circleChordConst n * ∑ i : Fin n, ∑ j : Fin n, Real.sqrt (d i * d j) := by
        rw [← mul_add, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ sub_add_cancel _ _
    _ = circleChordConst n * (∑ i : Fin n, Real.sqrt (d i)) ^ 2 := by
        rw [hsqrt_sum]

/-- For two positive semidefinite complex matrices $A, B \in M_n(\mathbb{C})$ with equal diagonals,
the entrywise $\ell^1$ norm of $A - B$ satisfies
$\sum_{i,j} \|A_{ij} - B_{ij}\| \le \gamma_n (\sum_i \sqrt{\mathrm{Re}(A_{ii})})^2$. -/
theorem PosSemidef.sum_norm_sub_le_circleChordConst_mul_sq_sum_sqrt_re_diag {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hdiag : A.diag = B.diag) :
    (∑ i : Fin n, ∑ j : Fin n, ‖A i j - B i j‖) ≤
      circleChordConst n * (∑ i : Fin n, Real.sqrt (A i i).re) ^ 2 := by
  rcases lt_or_ge n 2 with hn_lt | hn
  · rcases n with _ | _ | _
    · simp
    · have hAB : ∀ i j : Fin 1, A i j = B i j := by
        intro i j
        rw [Fin.eq_zero i, Fin.eq_zero j]
        exact congr_fun hdiag 0
      simp [hAB]
    · omega
  · let d : Fin n → ℝ := fun i ↦ (A i i).re
    have hd_nn : ∀ i : Fin n, 0 ≤ d i := posSemidef_re_diag_nonneg hA
    let e : Fin n → ℝ := fun i ↦ (Real.sqrt (d i))⁻¹
    let X : Matrix (Fin n) (Fin n) ℂ := diagonal fun i ↦ (e i : ℂ)
    let C : Matrix (Fin n) (Fin n) ℂ := Xᴴ * (Aᵀ ⊙ B) * X
    have hC_psd : C.PosSemidef := (hA.transpose.hadamard hB).conjTranspose_mul_mul_same X
    have hC_diag : ∀ i : Fin n, C i i = (d i : ℂ) := by
      intro i
      have hAii : A i i = (d i : ℂ) := posSemidef_diag_eq_ofReal_re hA i
      have hBii : B i i = (d i : ℂ) := (congr_fun hdiag i).symm.trans hAii
      simp only [C, X, diagonal_conjTranspose, Pi.star_def, Complex.star_def, Complex.conj_ofReal,
        diagonal_mul, mul_diagonal, hadamard_apply, transpose_apply, hAii, hBii]
      rcases eq_or_lt_of_le (hd_nn i) with hdi0 | hdi_pos
      · simp [e, ← hdi0]
      · have hsqrt_ne : (Real.sqrt (d i) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hdi_pos).ne'
        have hsq : (Real.sqrt (d i) : ℂ) * (Real.sqrt (d i) : ℂ) = (d i : ℂ) := by
          exact_mod_cast Real.mul_self_sqrt (hd_nn i)
        dsimp [e]
        push_cast
        rw [← hsq]
        field_simp [hsqrt_ne]
    have hineq1 :
        (∑ i : Fin n, ∑ j : Fin n, ‖A i j - B i j‖) ≤
          ∑ i : Fin n, ∑ j : Fin n, ‖(Real.sqrt (d i * d j) : ℂ) - C i j‖ :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
        norm_sub_le_norm_sqrt_sub_rescaled_hadamard hA hB hdiag i j
    obtain ⟨M, hM⟩ := posSemidef_iff_eq_conjTranspose_mul_self.mp hC_psd
    exact hineq1.trans
      (sum_norm_sqrt_sub_le_circleChordConst_of_eq_conjTranspose_mul_self hn hd_nn hM hC_diag)

/-! ### Trace-Norm Lower Bound for Zero-Diagonal Hermitian Matrices -/

private lemma tan_pi_div_two_mul_pos {n : ℕ} (hn : 1 < n) :
    0 < Real.tan (Real.pi / (2 * (n : ℝ))) := by
  set θ : ℝ := Real.pi / (2 * (n : ℝ))
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hθ_pos : 0 < θ := by dsimp [θ]; positivity
  have hθ_lt : θ < Real.pi / 2 := by
    dsimp [θ]
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith [Real.pi_pos]
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_lt⟩
  rw [Real.tan_eq_sin_div_cos]
  exact div_pos hsin hcos

/-- For every Hermitian matrix $A \in M_n(\mathbb{C})$ with $\mathrm{diag}(A) = 0$,
$\sum_{i,j} \|A_{ij}\| \le \frac{n \gamma_n}{2} \|A\|_1$. -/
theorem IsHermitian.sum_norm_le_half_mul_circleChordConst_mul_schattenNorm_one {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (hdiag : A.diag = 0) :
    (∑ i : Fin n, ∑ j : Fin n, ‖A i j‖) ≤
      ((n : ℝ) * circleChordConst n / 2) * schattenNorm 1 A := by
  have hpos : (A⁺).PosSemidef := posSemidef_posPart A
  have hneg : (A⁻).PosSemidef := posSemidef_negPart A
  have hdiag_eq : (A⁺).diag = (A⁻).diag :=
    IsHermitian.diag_posPart_eq_diag_negPart_of_diag_eq_zero hA hdiag
  have htr : schattenNorm 1 A = 2 * ∑ i : Fin n, (A⁺ i i).re := by
    simpa only [RCLike.re_to_complex] using
      IsHermitian.schattenNorm_one_eq_two_mul_sum_re_diag_posPart hA hdiag
  have hnorm_eq : (∑ i : Fin n, ∑ j : Fin n, ‖A i j‖) =
      ∑ i : Fin n, ∑ j : Fin n, ‖A⁺ i j - A⁻ i j‖ := by
    conv_lhs => rw [IsHermitian.eq_posPart_sub_negPart hA]
    rfl
  have hcs : (∑ i : Fin n, Real.sqrt (A⁺ i i).re) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, (A⁺ i i).re := by
    calc (∑ i : Fin n, Real.sqrt (A⁺ i i).re) ^ 2
        = (∑ i : Fin n, (1 : ℝ) * Real.sqrt (A⁺ i i).re) ^ 2 := by simp
      _ ≤ (∑ _i : Fin n, (1 : ℝ) ^ 2) * ∑ i : Fin n, (Real.sqrt (A⁺ i i).re) ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = (n : ℝ) * ∑ i : Fin n, (A⁺ i i).re := by
          simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_one]
          congr 1
          exact Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (posSemidef_re_diag_nonneg hpos i)
  calc (∑ i : Fin n, ∑ j : Fin n, ‖A i j‖)
      = ∑ i : Fin n, ∑ j : Fin n, ‖A⁺ i j - A⁻ i j‖ := hnorm_eq
    _ ≤ circleChordConst n * (∑ i : Fin n, Real.sqrt (A⁺ i i).re) ^ 2 :=
        PosSemidef.sum_norm_sub_le_circleChordConst_mul_sq_sum_sqrt_re_diag hpos hneg hdiag_eq
    _ ≤ circleChordConst n * ((n : ℝ) * ∑ i : Fin n, (A⁺ i i).re) :=
        mul_le_mul_of_nonneg_left hcs (circleChordConst_nonneg n)
    _ = ((n : ℝ) * circleChordConst n / 2) * schattenNorm 1 A := by
        rw [htr]; ring

/-- For $n > 1$ and every Hermitian matrix $A \in M_n(\mathbb{C})$ with $\mathrm{diag}(A) = 0$,
$\tan(\frac{\pi}{2n}) \sum_{i,j} \|A_{ij}\| \le \|A\|_1$. -/
theorem IsHermitian.tan_pi_div_two_mul_sum_norm_le_schattenNorm_one {n : ℕ} (hn : 1 < n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (hdiag : A.diag = 0) :
    Real.tan (Real.pi / (2 * (n : ℝ))) * (∑ i : Fin n, ∑ j : Fin n, ‖A i j‖) ≤
      schattenNorm 1 A := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have htan_pos : 0 < Real.tan (Real.pi / (2 * (n : ℝ))) := tan_pi_div_two_mul_pos hn
  have hγ : circleChordConst n = 2 / ((n : ℝ) * Real.tan (Real.pi / (2 * (n : ℝ)))) :=
    circleChordConst_eq_two_div_mul_tan hn
  have hle := mul_le_mul_of_nonneg_left
    (IsHermitian.sum_norm_le_half_mul_circleChordConst_mul_schattenNorm_one hA hdiag) htan_pos.le
  refine hle.trans_eq ?_
  rw [hγ]
  field_simp [hn_pos.ne', htan_pos.ne']

/-! ### Extremal Roots-of-Unity Zero-Diagonal Hermitian Matrix and Sharpness -/

/-- The rank-two zero-diagonal Hermitian matrix
$\mathbf{1}\mathbf{1}^* - \boldsymbol{\alpha}\boldsymbol{\alpha}^* \in M_n(\mathbb{C})$ with
entries $1 - \exp(2\pi i k / n) \overline{\exp(2\pi i \ell / n)}$ built from the $n$-th roots of
unity. -/
noncomputable def rootsOfUnityZeroDiag (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j : Fin n ↦
    1 - Complex.exp (2 * Real.pi * (i : ℝ) / (n : ℝ) * Complex.I) *
      starRingEnd ℂ (Complex.exp (2 * Real.pi * (j : ℝ) / (n : ℝ) * Complex.I))

/-- Definitional expansion of `rootsOfUnityZeroDiag`. -/
theorem rootsOfUnityZeroDiag_def (n : ℕ) :
    rootsOfUnityZeroDiag n =
      Matrix.of fun i j : Fin n ↦
        1 - Complex.exp (2 * Real.pi * (i : ℝ) / (n : ℝ) * Complex.I) *
          starRingEnd ℂ (Complex.exp (2 * Real.pi * (j : ℝ) / (n : ℝ) * Complex.I)) := (rfl)

@[simp, grind =]
theorem rootsOfUnityZeroDiag_apply {n : ℕ} (i j : Fin n) :
    rootsOfUnityZeroDiag n i j =
      1 - Complex.exp (2 * Real.pi * (i : ℝ) / (n : ℝ) * Complex.I) *
        starRingEnd ℂ (Complex.exp (2 * Real.pi * (j : ℝ) / (n : ℝ) * Complex.I)) := (rfl)

/-- The matrix `rootsOfUnityZeroDiag n` is Hermitian for every `n : ℕ`. -/
theorem isHermitian_rootsOfUnityZeroDiag (n : ℕ) : (rootsOfUnityZeroDiag n).IsHermitian := by
  ext i j
  simp [conjTranspose_apply, rootsOfUnityZeroDiag_apply, mul_comm]

@[simp]
theorem diag_rootsOfUnityZeroDiag (n : ℕ) : (rootsOfUnityZeroDiag n).diag = 0 := by
  ext i
  simp only [diag_apply, rootsOfUnityZeroDiag_apply, Pi.zero_apply]
  have hnorm : ‖Complex.exp (2 * Real.pi * (i : ℝ) / (n : ℝ) * Complex.I)‖ = 1 := by
    exact_mod_cast Complex.norm_exp_ofReal_mul_I (2 * Real.pi * (i : ℝ) / (n : ℝ))
  rw [Complex.mul_conj', hnorm]
  norm_num

/-- The entrywise $\ell^1$ sum of `rootsOfUnityZeroDiag n` equals $n^2 \gamma_n$. -/
theorem sum_norm_rootsOfUnityZeroDiag (n : ℕ) :
    (∑ i : Fin n, ∑ j : Fin n, ‖rootsOfUnityZeroDiag n i j‖) =
      (n : ℝ) ^ 2 * circleChordConst n := by
  let α : Fin n → ℂ := fun i ↦ Complex.exp (2 * Real.pi * (i : ℝ) / (n : ℝ) * Complex.I)
  have hα_norm : ∀ i : Fin n, ‖α i‖ = 1 := fun i ↦ by
    dsimp [α]
    exact_mod_cast Complex.norm_exp_ofReal_mul_I (2 * Real.pi * (i : ℝ) / (n : ℝ))
  have hterm : ∀ i j : Fin n, ‖rootsOfUnityZeroDiag n i j‖ = ‖α i - α j‖ := by
    intro i j
    have hconj : α j * starRingEnd ℂ (α j) = 1 := by
      rw [Complex.mul_conj', hα_norm j]
      norm_num
    have hfac : rootsOfUnityZeroDiag n i j = (α j - α i) * starRingEnd ℂ (α j) := by
      simp only [rootsOfUnityZeroDiag_apply, α]
      rw [sub_mul, hconj]
    rw [hfac, norm_mul, Complex.norm_conj, hα_norm j, mul_one, norm_sub_rev]
  simp_rw [hterm]
  exact sum_norm_sub_rootsOfUnity n

/-- For $n > 1$, `rootsOfUnityZeroDiag n` is nonzero. -/
theorem rootsOfUnityZeroDiag_ne_zero {n : ℕ} (hn : 1 < n) : rootsOfUnityZeroDiag n ≠ 0 := by
  intro h0
  have hsum := sum_norm_rootsOfUnityZeroDiag n
  rw [h0] at hsum
  simp only [Matrix.zero_apply, norm_zero, Finset.sum_const_zero] at hsum
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hγ_ge : 1 ≤ circleChordConst n := one_le_circleChordConst hn
  nlinarith [sq_pos_of_pos hn_pos]

private lemma sum_rootsOfUnity_eq_zero {n : ℕ} (hn : 1 < n) :
    (∑ k : Fin n, Complex.exp (2 * Real.pi * (k : ℝ) / (n : ℝ) * Complex.I)) = 0 := by
  let ζ : ℂ := Complex.exp (2 * Real.pi / (n : ℝ) * Complex.I)
  have hpow : ∀ k : ℕ,
      Complex.exp (2 * Real.pi * (k : ℝ) / (n : ℝ) * Complex.I) = ζ ^ k := by
    intro k
    dsimp [ζ]
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  rw [Fin.sum_univ_eq_sum_range
    (fun k : ℕ ↦ Complex.exp (2 * Real.pi * (k : ℝ) / (n : ℝ) * Complex.I)) n]
  simp_rw [hpow]
  have hζ_pow : ζ ^ n = 1 := by
    rw [← hpow n]
    have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    push_cast
    have harg : 2 * (Real.pi : ℂ) * (n : ℂ) / (n : ℂ) * Complex.I = 2 * Real.pi * Complex.I := by
      field_simp [hn_ne]
    rw [harg, Complex.exp_two_pi_mul_I]
  have hζ_ne : ζ - 1 ≠ 0 := by
    intro hsub
    have hnorm0 : ‖ζ - 1‖ = 0 := by rw [hsub, norm_zero]
    have hζ_eq : ζ = Complex.exp (Complex.I * ((2 * Real.pi / (n : ℝ) : ℝ) : ℂ)) := by
      dsimp [ζ]; congr 1; push_cast; ring
    rw [hζ_eq, Complex.norm_exp_I_mul_ofReal_sub_one] at hnorm0
    have harg : (2 * Real.pi / (n : ℝ)) / 2 = Real.pi / (n : ℝ) := by ring
    rw [harg, Real.norm_eq_abs] at hnorm0
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hsin_pos : 0 < Real.sin (Real.pi / (n : ℝ)) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity)
        (by rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos])
    have habs_pos : 0 < |2 * Real.sin (Real.pi / (n : ℝ))| := abs_pos.mpr (by linarith)
    linarith
  have hmul : (∑ k ∈ Finset.range n, ζ ^ k) * (ζ - 1) = 0 := by
    rw [geom_sum_mul, hζ_pow, sub_self]
  exact (mul_eq_zero.mp hmul).resolve_right hζ_ne

/-- For $n > 1$, the trace norm (`Matrix.schattenNorm 1`) of `rootsOfUnityZeroDiag n`
equals $2n$. -/
theorem schattenNorm_one_rootsOfUnityZeroDiag {n : ℕ} (hn : 1 < n) :
    schattenNorm 1 (rootsOfUnityZeroDiag n) = 2 * (n : ℝ) := by
  let u : Fin n → ℂ := fun _ ↦ 1
  let α : Fin n → ℂ := fun i ↦ Complex.exp (2 * Real.pi * (i : ℝ) / (n : ℝ) * Complex.I)
  let B₁ : Matrix (Fin n) (Fin n) ℂ := vecMulVec u (star u)
  let B₂ : Matrix (Fin n) (Fin n) ℂ := vecMulVec α (star α)
  have hdecomp : rootsOfUnityZeroDiag n = B₁ - B₂ := by
    ext i j
    simp [B₁, B₂, u, α, vecMulVec_apply]
  have horth : B₁ * B₂ = 0 := by
    ext i j
    simp only [B₁, B₂, u, Matrix.mul_apply, vecMulVec_apply, Pi.star_apply, star_one, mul_one,
      one_mul, Matrix.zero_apply]
    rw [← Finset.sum_mul, sum_rootsOfUnity_eq_zero hn, zero_mul]
  have hB₁_nn : 0 ≤ B₁ := (posSemidef_vecMulVec_self_star u).nonneg
  have hB₂_nn : 0 ≤ B₂ := (posSemidef_vecMulVec_self_star α).nonneg
  have hposPart : (rootsOfUnityZeroDiag n)⁺ = B₁ :=
    (CFC.posPart_negPart_unique hdecomp horth hB₁_nn hB₂_nn).1
  rw [IsHermitian.schattenNorm_one_eq_two_mul_sum_re_diag_posPart
      (isHermitian_rootsOfUnityZeroDiag n) (diag_rootsOfUnityZeroDiag n), hposPart]
  simp [B₁, u, vecMulVec_apply]

private lemma sum_norm_pos_of_ne_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hAne : A ≠ 0) :
    0 < ∑ i : Fin n, ∑ j : Fin n, ‖A i j‖ := by
  have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, ‖A i j‖ :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ norm_nonneg _
  refine lt_of_le_of_ne hnn fun h0 ↦ hAne ?_
  have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ norm_nonneg (A i j)).mp h0.symm
  ext i j
  have hcol := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ norm_nonneg (A i k)).mp
    (hrow i (Finset.mem_univ i)) j (Finset.mem_univ j)
  exact norm_eq_zero.mp hcol

/-- For every $n > 1$, there exists a nonzero zero-diagonal Hermitian matrix $A \in M_n(\mathbb{C})$
attaining equality $\|A\|_1 = \tan(\frac{\pi}{2n}) \sum_{i,j} \|A_{ij}\|$. -/
theorem exists_ne_zero_isHermitian_diag_zero_schattenNorm_one_eq {n : ℕ} (hn : 1 < n) :
    ∃ A : Matrix (Fin n) (Fin n) ℂ,
      A ≠ 0 ∧ A.IsHermitian ∧ A.diag = 0 ∧
        schattenNorm 1 A =
          Real.tan (Real.pi / (2 * (n : ℝ))) * (∑ i : Fin n, ∑ j : Fin n, ‖A i j‖) := by
  refine ⟨rootsOfUnityZeroDiag n, rootsOfUnityZeroDiag_ne_zero hn,
    isHermitian_rootsOfUnityZeroDiag n, diag_rootsOfUnityZeroDiag n, ?_⟩
  rw [schattenNorm_one_rootsOfUnityZeroDiag hn, sum_norm_rootsOfUnityZeroDiag n,
    circleChordConst_eq_two_div_mul_tan hn]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have htan_pos : 0 < Real.tan (Real.pi / (2 * (n : ℝ))) := tan_pi_div_two_mul_pos hn
  field_simp [hn_pos.ne', htan_pos.ne']

/-- For $n > 1$, $\tan(\frac{\pi}{2n})$ is the greatest constant $c \in \mathbb{R}$ satisfying
$c \sum_{i,j} \|A_{ij}\| \le \|A\|_1$ for all zero-diagonal Hermitian matrices
$A \in M_n(\mathbb{C})$. -/
theorem isGreatest_const_isHermitian_diag_zero_schattenNorm_one {n : ℕ} (hn : 1 < n) :
    IsGreatest
      {c : ℝ | ∀ A : Matrix (Fin n) (Fin n) ℂ,
        A.IsHermitian → A.diag = 0 →
          c * (∑ i : Fin n, ∑ j : Fin n, ‖A i j‖) ≤ schattenNorm 1 A}
      (Real.tan (Real.pi / (2 * (n : ℝ)))) := by
  refine ⟨fun A hA hdiag ↦
    IsHermitian.tan_pi_div_two_mul_sum_norm_le_schattenNorm_one hn hA hdiag, ?_⟩
  intro c hc
  obtain ⟨A, hAne, hA, hdiag, heq⟩ := exists_ne_zero_isHermitian_diag_zero_schattenNorm_one_eq hn
  have hle := (hc A hA hdiag).trans_eq heq
  exact le_of_mul_le_mul_right hle (sum_norm_pos_of_ne_zero hAne)

/-- For $n > 1$, $\tan(\frac{\pi}{2n})$ is the least value of the ratio
$\|A\|_1 / \sum_{i,j} \|A_{ij}\|$ over all nonzero zero-diagonal Hermitian matrices
$A \in M_n(\mathbb{C})$. -/
theorem isLeast_ratio_isHermitian_diag_zero_schattenNorm_one {n : ℕ} (hn : 1 < n) :
    IsLeast
      {r : ℝ | ∃ A : Matrix (Fin n) (Fin n) ℂ,
        A ≠ 0 ∧ A.IsHermitian ∧ A.diag = 0 ∧
          r = schattenNorm 1 A / (∑ i : Fin n, ∑ j : Fin n, ‖A i j‖)}
      (Real.tan (Real.pi / (2 * (n : ℝ)))) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨A, hAne, hA, hdiag, heq⟩ := exists_ne_zero_isHermitian_diag_zero_schattenNorm_one_eq hn
    have hpos := sum_norm_pos_of_ne_zero hAne
    refine ⟨A, hAne, hA, hdiag, ?_⟩
    rw [heq, mul_div_cancel_right₀ _ hpos.ne']
  · rintro _ ⟨A, hAne, hA, hdiag, rfl⟩
    rw [le_div_iff₀ (sum_norm_pos_of_ne_zero hAne)]
    exact IsHermitian.tan_pi_div_two_mul_sum_norm_le_schattenNorm_one hn hA hdiag

/-! ### Strict Dimension-Independent $\pi / 2$ Bound and Optimality -/

/-- For every nonzero Hermitian matrix $A \in M_n(\mathbb{C})$ with $\mathrm{diag}(A) = 0$,
$\frac{\pi}{2} \cdot \frac{1}{n} \sum_{i,j} \|A_{ij}\| < \|A\|_1$. -/
theorem IsHermitian.pi_div_two_mul_sum_norm_lt_schattenNorm_one {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hAne : A ≠ 0) (hA : A.IsHermitian) (hdiag : A.diag = 0) :
    (Real.pi / 2) * (1 / (n : ℝ)) * (∑ i : Fin n, ∑ j : Fin n, ‖A i j‖) < schattenNorm 1 A := by
  have hn : 1 < n := by
    by_contra! hle
    rcases n with _ | _ | _
    · exact hAne (Subsingleton.elim A 0)
    · apply hAne
      ext i j
      rw [Fin.eq_zero i, Fin.eq_zero j]
      exact congr_fun hdiag 0
    · omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have htan_pos : 0 < Real.tan (Real.pi / (2 * (n : ℝ))) := tan_pi_div_two_mul_pos hn
  have hγ_lt : 2 / ((n : ℝ) * Real.tan (Real.pi / (2 * (n : ℝ)))) < 4 / Real.pi := by
    rw [← circleChordConst_eq_two_div_mul_tan hn]
    exact circleChordConst_lt_four_div_pi n
  have hcoef_lt : (Real.pi / 2) * (1 / (n : ℝ)) < Real.tan (Real.pi / (2 * (n : ℝ))) := by
    rw [div_lt_div_iff₀ (mul_pos hn_pos htan_pos) Real.pi_pos] at hγ_lt
    rw [show (Real.pi / 2) * (1 / (n : ℝ)) = Real.pi / (2 * (n : ℝ)) by ring,
      div_lt_iff₀ (by positivity)]
    linarith
  exact (mul_lt_mul_of_pos_right hcoef_lt (sum_norm_pos_of_ne_zero hAne)).trans_le
    (IsHermitian.tan_pi_div_two_mul_sum_norm_le_schattenNorm_one hn hA hdiag)

/-- The constant $\pi / 2$ is the greatest real number $c$ independent of $n$ such that
$\frac{c}{n} \sum_{i,j} \|A_{ij}\| \le \|A\|_1$ holds for all $n$ and all nonzero zero-diagonal
Hermitian matrices $A \in M_n(\mathbb{C})$. -/
theorem isGreatest_universal_const_isHermitian_diag_zero :
    IsGreatest
      {c : ℝ | ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ),
        A ≠ 0 → A.IsHermitian → A.diag = 0 →
          (c / (n : ℝ)) * (∑ i : Fin n, ∑ j : Fin n, ‖A i j‖) ≤ schattenNorm 1 A}
      (Real.pi / 2) := by
  refine ⟨?_, ?_⟩
  · intro n A hAne hA hdiag
    have hlt := IsHermitian.pi_div_two_mul_sum_norm_lt_schattenNorm_one hAne hA hdiag
    rw [show (Real.pi / 2) / (n : ℝ) = (Real.pi / 2) * (1 / (n : ℝ)) by ring]
    exact hlt.le
  · intro c hc
    by_contra! hc_gt
    have hc_pos : 0 < c := lt_trans (by positivity) hc_gt
    have hdiv_lt : 2 / c < 4 / Real.pi := by
      rw [div_lt_div_iff₀ hc_pos Real.pi_pos]
      linarith
    have hev : ∀ᶠ n : ℕ in atTop, 2 / c < circleChordConst n ∧ 2 ≤ n :=
      (tendsto_circleChordConst_atTop.eventually (Ioi_mem_nhds hdiv_lt)).and
        (eventually_ge_atTop 2)
    obtain ⟨n, hn_gt, hn2⟩ := hev.exists
    have hn1 : 1 < n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hle := hc n (rootsOfUnityZeroDiag n) (rootsOfUnityZeroDiag_ne_zero hn1)
      (isHermitian_rootsOfUnityZeroDiag n) (diag_rootsOfUnityZeroDiag n)
    rw [sum_norm_rootsOfUnityZeroDiag n, schattenNorm_one_rootsOfUnityZeroDiag hn1] at hle
    have hsimp : (c / (n : ℝ)) * ((n : ℝ) ^ 2 * circleChordConst n) =
        (n : ℝ) * (c * circleChordConst n) := by
      field_simp [hn_pos.ne']
    rw [hsimp] at hle
    have hmul_gt : 2 < c * circleChordConst n := by
      have h := (div_lt_iff₀ hc_pos).mp hn_gt
      linarith
    nlinarith

end Papers.arxiv_2309_14958
