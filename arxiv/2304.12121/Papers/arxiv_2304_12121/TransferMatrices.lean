module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomislav Došlić, Luka Podrug, "Sweet
   division problems: from chocolate bars to honeycomb strips and back", arXiv:2304.12121,
   https://arxiv.org/abs/2304.12121. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2304_12121.ChocolateBars
public import Papers.arxiv_2304_12121.Defs
public import Papers.arxiv_2304_12121.HoneycombStrips

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Transfer Matrix Method for Honeycomb Strips and Chocolate Bars

This module formalizes the transfer matrix representations for divisions of length-$n$ staggered
hexagonal strips ("honeycomb strips") and $2 \times n$ rectangular strips ("chocolate bars")
under standard Lean axioms.

## Main declarations

- **Honeycomb transfer matrix and state evolution**: `hexTransferMatrix`, `det_hexTransferMatrix`,
  `hexTransferUnit`, `isUnit_hexTransferMatrix`, `hexInitVec`, `hexStatePolyVec`,
  `hexStatePolyVec_one`, `hexStatePolyVec_two`, `hexStatePolyVec_succ`,
  `hexStatePolyVec_eq_pow_mulVec`, `hexStatePolyVec_eq_zpow_mulVec`.
- **Honeycomb bivariate polynomial theorem and small-$n$ evaluations**:
  `hexTransferMatrixMv`, `hexTransferMvUnit`, `hexInitVecMv`, `hexBivarPoly`, `hexBivarPolyZpow`,
  `hex_transfer_matrix_poly_coeff`, `hex_transfer_matrix_coeff`,
  `hex_transfer_matrix_poly_coeff_zpow`, `hex_transfer_matrix_coeff_zpow`,
  `hexBivarPolyZpow_one`, `hexBivarPolyZpow_two`, `hexBivarPolyZpow_three`,
  `hexBivarPolyZpow_four`, `hexBivarPolyZpow_five`, `hexBivarPolyZpow_six`.
- **Powers of $H(y)$ and binomial closed-form simplification**:
  `hexTransferMatrix_sq`, `hexTransferMatrix_cube`, `hexPolyP`, `hexPolyS`, `hexPolyP_succ`,
  `hexPolyS_succ`, `hexTransferMatrix_pow`, `hexTransferMatrix_quadForm_eq_X_mul_hexPolyP`,
  `hexBivarPoly_eq_sum_choose`, `dHex_eq_choose_of_transferMatrix`.
- **Powers of $H(1)$ and odd-Fibonacci simplification**:
  `hexTransferMatrixAtOne`, `map_eval_one_hexTransferMatrix`, `hexTransferMatrixAtOne_eq_fib`,
  `hexTransferMatrixAtOne_pow`, `hexTransferMatrixAtOne_quadForm_eq_fib`,
  `dHexTotal_eq_fib_of_transferMatrix`.
- **Chocolate bar transfer matrix and state evolution**:
  `rectTransferMatrix`, `det_rectTransferMatrix`, `rectInitVec`, `rectStatePolyVec`,
  `rectStatePolyVec_one`, `rectStatePolyVec_succ`, `rectStatePolyVec_eq_pow_mulVec`,
  `rectTransferMatrixMv`, `rectBivarPoly`, `rect_transfer_matrix_poly_coeff`,
  `rect_transfer_matrix_coeff`, `rectBivarPoly_one`, `rectBivarPoly_two`,
  `rectTransferMatrixAtOne`, `map_eval_one_rectTransferMatrix`, `trace_rectTransferMatrixAtOne`,
  `det_rectTransferMatrixAtOneZ`, `rectTransferMatrixAtOne_quadForm_eq_rRectTotal`.

## Source correspondence

Corresponds to Section 5 of `main.tex` (`arXiv:2304.12121v1`,
lines 1385–1651, including `\label{fig:columns}`, `\label{tm:matrix}`, `\label{expression}`,
`\label{table:matrix}`, `\label{lm:matrix xy}`, `\label{lm:matrix}`, and Subsection 5.2).
-/

public section

namespace Papers.arxiv_2304_12121

open Finset Matrix Polynomial

/-! ### 1. Algebraic Bridges Between Univariate and Bivariate Polynomials -/

private lemma poly_coeff_sum {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → Polynomial R)
    (k : ℕ) : (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  induction s using Finset.cons_induction <;> simp [*]

private noncomputable def polyToMvY (R : Type*) [CommSemiring R] :
    Polynomial R →+* MvPolynomial (Fin 2) R :=
  Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 1)

private lemma map_dotProduct_mulVec {α β : Type*} [CommSemiring α] [CommSemiring β]
    (f : α →+* β) (M : Matrix (Fin 2) (Fin 2) α) (u v : Fin 2 → α) :
    f (dotProduct u (M.mulVec v)) = dotProduct (f ∘ u) ((M.map f).mulVec (f ∘ v)) := by
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]

private lemma single_zero_add_single_one_inj {n m j k : ℕ} :
    (Finsupp.single (0 : Fin 2) n + Finsupp.single (1 : Fin 2) j) =
      (Finsupp.single (0 : Fin 2) m + Finsupp.single (1 : Fin 2) k) ↔ n = m ∧ j = k := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩
  have h0 := DFunLike.congr_fun h 0
  have h1 := DFunLike.congr_fun h 1
  simp only [Finsupp.add_apply, Finsupp.single_eq_same] at h0 h1
  have h10 : (Finsupp.single (1 : Fin 2) j) 0 = 0 := Finsupp.single_eq_of_ne (by decide)
  have h10' : (Finsupp.single (1 : Fin 2) k) 0 = 0 := Finsupp.single_eq_of_ne (by decide)
  have h01 : (Finsupp.single (0 : Fin 2) n) 1 = 0 := Finsupp.single_eq_of_ne (by decide)
  have h01' : (Finsupp.single (0 : Fin 2) m) 1 = 0 := Finsupp.single_eq_of_ne (by decide)
  omega

/-- Monomial representation of $x^n y^k$ in `MvPolynomial (Fin 2) R` with $x = X_0$ and
$y = X_1$. -/
theorem mvMonomial_x_pow_mul_y_pow (R : Type*) [CommSemiring R] (n k : ℕ) :
    (MvPolynomial.X (0 : Fin 2) ^ n * MvPolynomial.X (1 : Fin 2) ^ k : MvPolynomial (Fin 2) R) =
      MvPolynomial.monomial (Finsupp.single 0 n + Finsupp.single 1 k) 1 := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, one_mul]

private lemma coeff_polyToMvY_mul_X0_pow {R : Type*} [CommSemiring R]
    (P : Polynomial R) (n m k : ℕ) :
    (polyToMvY R P * MvPolynomial.X (0 : Fin 2) ^ n).coeff
      (Finsupp.single 0 m + Finsupp.single 1 k) =
      if m = n then P.coeff k else 0 := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    have hadd :
        (polyToMvY R (p + q) * MvPolynomial.X (0 : Fin 2) ^ n).coeff
          (Finsupp.single 0 m + Finsupp.single 1 k) =
        (polyToMvY R p * MvPolynomial.X (0 : Fin 2) ^ n).coeff
          (Finsupp.single 0 m + Finsupp.single 1 k) +
        (polyToMvY R q * MvPolynomial.X (0 : Fin 2) ^ n).coeff
          (Finsupp.single 0 m + Finsupp.single 1 k) := by
      rw [(polyToMvY R).map_add, add_mul]
      simp
    rw [hadd, ihp, ihq, Polynomial.coeff_add]
    split_ifs <;> simp
  | monomial j r =>
    dsimp [polyToMvY]
    rw [Polynomial.eval₂_monomial, mul_assoc, mul_comm (MvPolynomial.X (1 : Fin 2) ^ j),
      mvMonomial_x_pow_mul_y_pow, MvPolynomial.C_mul_monomial, mul_one,
      MvPolynomial.coeff_monomial, Polynomial.coeff_monomial]
    simp only [single_zero_add_single_one_inj]
    by_cases hmn : n = m <;> by_cases hjk : j = k <;> simp [hmn, hjk, eq_comm]

/-! ### 2. Honeycomb Strip Transfer Matrix $H(y)$ and State Evolution -/

/-- The $2 \times 2$ honeycomb transfer matrix $H(y) = \begin{bmatrix} 1 & 1 \\ y & 1 + y
\end{bmatrix}$ over `Polynomial R`, indexed by state $0$ (last two hexagons together, type $T$)
and state $1$ (last two hexagons separated, type $S$). -/
noncomputable def hexTransferMatrix (R : Type*) [CommSemiring R] :
    Matrix (Fin 2) (Fin 2) (Polynomial R) :=
  !![1, 1; Polynomial.X, 1 + Polynomial.X]

/-- Explicit matrix unfolding of `hexTransferMatrix`. -/
theorem hexTransferMatrix_def (R : Type*) [CommSemiring R] :
    hexTransferMatrix R = !![1, 1; Polynomial.X, 1 + Polynomial.X] := by rfl

@[simp]
theorem hexTransferMatrix_zero_zero (R : Type*) [CommSemiring R] :
    hexTransferMatrix R 0 0 = 1 := by rfl

@[simp]
theorem hexTransferMatrix_zero_one (R : Type*) [CommSemiring R] :
    hexTransferMatrix R 0 1 = 1 := by rfl

@[simp]
theorem hexTransferMatrix_one_zero (R : Type*) [CommSemiring R] :
    hexTransferMatrix R 1 0 = Polynomial.X := by rfl

@[simp]
theorem hexTransferMatrix_one_one (R : Type*) [CommSemiring R] :
    hexTransferMatrix R 1 1 = 1 + Polynomial.X := by rfl

/-- The honeycomb transfer matrix $H(y)$ has determinant $1$ over every commutative ring. -/
@[simp]
theorem det_hexTransferMatrix (R : Type*) [CommRing R] :
    (hexTransferMatrix R).det = 1 := by
  rw [hexTransferMatrix_def, Matrix.det_fin_two_of]
  ring

/-- Explicit unit structure on `hexTransferMatrix R` in `(Matrix (Fin 2) (Fin 2) (Polynomial R))ˣ`
with inverse $\begin{bmatrix} 1 + y & -1 \\ -y & 1 \end{bmatrix}$. -/
noncomputable def hexTransferUnit (R : Type*) [CommRing R] :
    (Matrix (Fin 2) (Fin 2) (Polynomial R))ˣ where
  val := hexTransferMatrix R
  inv := !![1 + Polynomial.X, -1; -Polynomial.X, 1]
  val_inv := Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      dsimp [hexTransferMatrix, Matrix.mul_apply, Matrix.one_apply] <;>
      rw [Fin.sum_univ_two] <;> dsimp <;> ring
  inv_val := Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      dsimp [hexTransferMatrix, Matrix.mul_apply, Matrix.one_apply] <;>
      rw [Fin.sum_univ_two] <;> dsimp <;> ring

@[simp]
theorem val_hexTransferUnit (R : Type*) [CommRing R] :
    (hexTransferUnit R).val = hexTransferMatrix R := by rfl

theorem val_inv_hexTransferUnit (R : Type*) [CommRing R] :
    (hexTransferUnit R)⁻¹.val = !![1 + Polynomial.X, -1; -Polynomial.X, 1] := by rfl

/-- Over any commutative ring, `hexTransferMatrix R` is an invertible matrix. -/
theorem isUnit_hexTransferMatrix (R : Type*) [CommRing R] :
    IsUnit (hexTransferMatrix R) :=
  (hexTransferUnit R).isUnit

/-- Initial state polynomial vector $\begin{bmatrix} y \\ y^2 \end{bmatrix}$ for a honeycomb strip
of length $2$. -/
noncomputable def hexInitVec (R : Type*) [CommSemiring R] : Fin 2 → Polynomial R :=
  ![Polynomial.X, Polynomial.X ^ 2]

/-- Explicit unfolding of `hexInitVec`. -/
theorem hexInitVec_def (R : Type*) [CommSemiring R] :
    hexInitVec R = ![Polynomial.X, Polynomial.X ^ 2] := by rfl

@[simp]
theorem hexInitVec_zero (R : Type*) [CommSemiring R] :
    hexInitVec R 0 = Polynomial.X := by rfl

@[simp]
theorem hexInitVec_one (R : Type*) [CommSemiring R] :
    hexInitVec R 1 = Polynomial.X ^ 2 := by rfl

/-- State-enumerating polynomial vector $\begin{bmatrix} \sum_{k=0}^n t_k(n) y^k \\
\sum_{k=0}^n s_k(n) y^k \end{bmatrix}$ for divisions of a honeycomb strip of length $n$. -/
noncomputable def hexStatePolyVec (R : Type*) [CommSemiring R] (n : ℕ) : Fin 2 → Polynomial R :=
  ![∑ k ∈ Finset.range (n + 1), Polynomial.C (tHex n k : R) * Polynomial.X ^ k,
    ∑ k ∈ Finset.range (n + 1), Polynomial.C (sHex n k : R) * Polynomial.X ^ k]

/-- Explicit unfolding of `hexStatePolyVec`. -/
theorem hexStatePolyVec_def (R : Type*) [CommSemiring R] (n : ℕ) :
    hexStatePolyVec R n =
      ![∑ k ∈ Finset.range (n + 1), Polynomial.C (tHex n k : R) * Polynomial.X ^ k,
        ∑ k ∈ Finset.range (n + 1), Polynomial.C (sHex n k : R) * Polynomial.X ^ k] := by rfl

@[simp]
theorem coeff_hexStatePolyVec_zero (R : Type*) [CommSemiring R] (n k : ℕ) :
    (hexStatePolyVec R n 0).coeff k = (tHex n k : R) := by
  rw [hexStatePolyVec_def, Matrix.cons_val_zero, poly_coeff_sum]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hk
  · rfl
  · rw [tHex_eq_zero_of_lt (by omega), Nat.cast_zero]

@[simp]
theorem coeff_hexStatePolyVec_one (R : Type*) [CommSemiring R] (n k : ℕ) :
    (hexStatePolyVec R n 1).coeff k = (sHex n k : R) := by
  rw [hexStatePolyVec_def, Matrix.cons_val_one, Matrix.cons_val_zero, poly_coeff_sum]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hk
  · rfl
  · rw [sHex_eq_zero_of_lt (by omega), Nat.cast_zero]

theorem coeff_dotProduct_ones_hexStatePolyVec (R : Type*) [CommSemiring R] {n : ℕ} (hn : 1 ≤ n)
    (k : ℕ) :
    (dotProduct ![1, 1] (hexStatePolyVec R n)).coeff k = (dHex n k : R) := by
  simp [dotProduct, Fin.sum_univ_two, dHex_eq_tHex_add_sHex hn]

/-- At strip length $n = 1$, the honeycomb state vector is $\begin{bmatrix} y \\ 0
\end{bmatrix}$. -/
theorem hexStatePolyVec_one (R : Type*) [CommSemiring R] :
    hexStatePolyVec R 1 = ![Polynomial.X, 0] := by
  funext i
  fin_cases i <;> dsimp
  · ext k
    rw [coeff_hexStatePolyVec_zero, Polynomial.coeff_X]
    rcases eq_or_ne k 0 with rfl | hk0
    · have hd0 : dHex 1 0 = 0 := dHex_of_pos_zero le_rfl
      have hs0 := dHex_eq_tHex_add_sHex le_rfl 0
      have ht0 : tHex 1 0 = 0 := by omega
      simp [ht0]
    · rcases eq_or_ne k 1 with rfl | hk1
      · have hd1 : dHex 1 1 = 1 := dHex_of_pos_one le_rfl
        have hs1 : sHex 1 1 = 0 := sHex_one 1
        have hsum := dHex_eq_tHex_add_sHex le_rfl 1
        have ht1 : tHex 1 1 = 1 := by omega
        simp [ht1]
      · have ht : tHex 1 (k : ℕ) = 0 := tHex_eq_zero_of_lt (by omega)
        simp [ht, Ne.symm hk1]
  · ext k
    rw [coeff_hexStatePolyVec_one, Polynomial.coeff_zero, sHex_one, Nat.cast_zero]

/-- Base case $n = 2$: the honeycomb state vector equals $\begin{bmatrix} y \\ y^2
\end{bmatrix}$. -/
theorem hexStatePolyVec_two (R : Type*) [CommSemiring R] :
    hexStatePolyVec R 2 = hexInitVec R := by
  funext i
  fin_cases i <;> dsimp
  · ext k
    rw [coeff_hexStatePolyVec_zero, hexInitVec_zero, Polynomial.coeff_X]
    rcases eq_or_ne k 1 with rfl | hk1
    · have ht : tHex 2 1 = 1 :=
        (tHex_eq_dHex_pred le_rfl 1).trans (dHex_of_pos_one le_rfl)
      simp [ht]
    · have ht : tHex 2 (k : ℕ) = 0 := by
        rw [tHex_eq_dHex_pred le_rfl]
        rcases eq_or_ne k 0 with rfl | hk0
        · exact dHex_of_pos_zero le_rfl
        · exact dHex_eq_zero_of_lt_of_pos le_rfl (by omega)
      simp [ht, Ne.symm hk1]
  · ext k
    rw [coeff_hexStatePolyVec_one, hexInitVec_one, Polynomial.coeff_X_pow]
    rcases eq_or_ne k 2 with rfl | hk2
    · have hs : sHex 2 2 = 1 := by
        have hc := sHex_closed_form (n := 2) (k := 2) le_rfl (by omega) le_rfl
        simpa using hc
      simp [hs]
    · have hs : sHex 2 (k : ℕ) = 0 := by
        rcases eq_or_ne k 0 with rfl | hk0
        · have hd := dHex_eq_tHex_add_sHex (n := 2) (by omega) (0 : ℕ)
          have hd0 : dHex 2 (0 : ℕ) = 0 := dHex_of_pos_zero (by omega)
          omega
        · rcases eq_or_ne k 1 with rfl | hk1
          · rw [sHex_closed_form le_rfl le_rfl (by omega)]; decide
          · exact sHex_eq_zero_of_lt (by omega)
      simp [hs, hk2]

/-- Adding one hexagon multiplies the honeycomb state vector on the left by $H(y)$ for all
$n \ge 1$. -/
theorem hexStatePolyVec_succ (R : Type*) [CommSemiring R] {n : ℕ} (hn : 1 ≤ n) :
    hexStatePolyVec R (n + 1) = (hexTransferMatrix R).mulVec (hexStatePolyVec R n) := by
  funext i
  fin_cases i <;> dsimp
  · ext k
    have hmul : (hexTransferMatrix R).mulVec (hexStatePolyVec R n) 0 =
        hexStatePolyVec R n 0 + hexStatePolyVec R n 1 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hmul, coeff_hexStatePolyVec_zero, Polynomial.coeff_add,
      coeff_hexStatePolyVec_zero, coeff_hexStatePolyVec_one]
    have ht : tHex (n + 1) (k : ℕ) = tHex n k + sHex n k := by
      rw [tHex_eq_dHex_pred (by omega), Nat.add_sub_cancel, dHex_eq_tHex_add_sHex hn]
    rw [ht, Nat.cast_add]
  · ext k
    have hmul : (hexTransferMatrix R).mulVec (hexStatePolyVec R n) 1 =
        Polynomial.X * hexStatePolyVec R n 0 +
          hexStatePolyVec R n 1 + Polynomial.X * hexStatePolyVec R n 1 := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
        hexTransferMatrix_one_zero, hexTransferMatrix_one_one]
      ring
    rw [hmul, coeff_hexStatePolyVec_one, Polynomial.coeff_add, Polynomial.coeff_add]
    cases k with
    | zero =>
      simp only [Nat.cast_zero, Polynomial.coeff_X_mul_zero, zero_add, add_zero,
        coeff_hexStatePolyVec_one]
      have hs1 : sHex (n + 1) 0 = 0 := by
        have h := dHex_eq_tHex_add_sHex (show 1 ≤ n + 1 by omega) 0
        rw [dHex_of_pos_zero (by omega)] at h; omega
      have hs0 : sHex n 0 = 0 := by
        have h := dHex_eq_tHex_add_sHex hn 0
        rw [dHex_of_pos_zero hn] at h; omega
      simp [hs1, hs0]
    | succ m =>
      rw [Polynomial.coeff_X_mul, Polynomial.coeff_X_mul, coeff_hexStatePolyVec_zero,
        coeff_hexStatePolyVec_one, coeff_hexStatePolyVec_one]
      have hs : sHex (n + 1) ((m + 1 : ℕ) : ℤ) =
          sHex n ((m + 1 : ℕ) : ℤ) + tHex n m + sHex n m := by
        rw [sHex_aux_recurrence hn ((m + 1 : ℕ) : ℤ),
          show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by omega, dHex_eq_tHex_add_sHex hn]
        omega
      rw [hs]
      push_cast
      ring

/-- For all $n \ge 2$, the honeycomb state vector equals $H(y)^{n - 2} \begin{bmatrix} y \\ y^2
\end{bmatrix}$. -/
theorem hexStatePolyVec_eq_pow_mulVec (R : Type*) [CommSemiring R] {n : ℕ} (hn : 2 ≤ n) :
    hexStatePolyVec R n = (hexTransferMatrix R ^ (n - 2)).mulVec (hexInitVec R) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
  rw [Nat.add_sub_cancel]
  induction m with
  | zero => simp [hexStatePolyVec_two]
  | succ m ih =>
    rw [show m + 1 + 2 = (m + 2) + 1 by omega, hexStatePolyVec_succ R (by omega), ih (by omega),
      Matrix.mulVec_mulVec, ← pow_succ']

/-- Over any commutative ring, the honeycomb state vector equals $H(y)^{n - 2} \begin{bmatrix} y \\
y^2 \end{bmatrix}$ via integer powers of `hexTransferUnit R` for all $n \ge 1$ (including
$n = 1$). -/
theorem hexStatePolyVec_eq_zpow_mulVec (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    hexStatePolyVec R n =
      ((hexTransferUnit R ^ ((n : ℤ) - 2)).val).mulVec (hexInitVec R) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [show ((1 : ℕ) : ℤ) - 2 = -1 by decide, zpow_neg_one, val_inv_hexTransferUnit,
      hexStatePolyVec_one]
    funext i
    fin_cases i <;> simp [hexInitVec_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  · rw [hexStatePolyVec_eq_pow_mulVec R hn2,
      show (n : ℤ) - 2 = ((n - 2 : ℕ) : ℤ) by omega, zpow_natCast, Units.val_pow_eq_pow_val,
      val_hexTransferUnit]

/-! ### 3. Bivariate Honeycomb Transfer Matrix Expression and Table Evaluations -/

/-- The honeycomb transfer matrix $\begin{bmatrix} 1 & 1 \\ y & 1 + y \end{bmatrix}$ over
`MvPolynomial (Fin 2) R` with formal length variable $x = X_0$ and piece variable $y = X_1$. -/
noncomputable def hexTransferMatrixMv (R : Type*) [CommSemiring R] :
    Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) R) :=
  !![1, 1; MvPolynomial.X 1, 1 + MvPolynomial.X 1]

/-- Explicit unfolding of `hexTransferMatrixMv`. -/
theorem hexTransferMatrixMv_def (R : Type*) [CommSemiring R] :
    hexTransferMatrixMv R = !![1, 1; MvPolynomial.X 1, 1 + MvPolynomial.X 1] := by rfl

/-- Explicit unit structure on `hexTransferMatrixMv R` in
`(Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) R))ˣ`. -/
noncomputable def hexTransferMvUnit (R : Type*) [CommRing R] :
    (Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) R))ˣ where
  val := hexTransferMatrixMv R
  inv := !![1 + MvPolynomial.X 1, -1; -MvPolynomial.X 1, 1]
  val_inv := Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      dsimp [hexTransferMatrixMv, Matrix.mul_apply, Matrix.one_apply] <;>
      rw [Fin.sum_univ_two] <;> dsimp <;> ring
  inv_val := Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      dsimp [hexTransferMatrixMv, Matrix.mul_apply, Matrix.one_apply] <;>
      rw [Fin.sum_univ_two] <;> dsimp <;> ring

@[simp]
theorem val_hexTransferMvUnit (R : Type*) [CommRing R] :
    (hexTransferMvUnit R).val = hexTransferMatrixMv R := by rfl

theorem val_inv_hexTransferMvUnit (R : Type*) [CommRing R] :
    (hexTransferMvUnit R)⁻¹.val = !![1 + MvPolynomial.X 1, -1; -MvPolynomial.X 1, 1] := by rfl

/-- Initial state vector $\begin{bmatrix} y \\ y^2 \end{bmatrix}$ in `MvPolynomial (Fin 2) R`. -/
noncomputable def hexInitVecMv (R : Type*) [CommSemiring R] : Fin 2 → MvPolynomial (Fin 2) R :=
  ![MvPolynomial.X 1, MvPolynomial.X 1 ^ 2]

/-- Explicit unfolding of `hexInitVecMv`. -/
theorem hexInitVecMv_def (R : Type*) [CommSemiring R] :
    hexInitVecMv R = ![MvPolynomial.X 1, MvPolynomial.X 1 ^ 2] := by rfl

/-- Bivariate transfer matrix polynomial $\begin{bmatrix} 1 & 1 \end{bmatrix} H(y)^{n - 2}
\begin{bmatrix} y \\ y^2 \end{bmatrix} x^n$ over a commutative semiring (using natural-number
matrix powers for $n \ge 2$). -/
noncomputable def hexBivarPoly (R : Type*) [CommSemiring R] (n : ℕ) : MvPolynomial (Fin 2) R :=
  dotProduct ![1, 1] ((hexTransferMatrixMv R ^ (n - 2)).mulVec (hexInitVecMv R)) *
    MvPolynomial.X 0 ^ n

/-- Explicit unfolding of `hexBivarPoly`. -/
theorem hexBivarPoly_def (R : Type*) [CommSemiring R] (n : ℕ) :
    hexBivarPoly R n =
      dotProduct ![1, 1] ((hexTransferMatrixMv R ^ (n - 2)).mulVec (hexInitVecMv R)) *
        MvPolynomial.X 0 ^ n := by rfl

/-- Bivariate transfer matrix polynomial $\begin{bmatrix} 1 & 1 \end{bmatrix} H(y)^{n - 2}
\begin{bmatrix} y \\ y^2 \end{bmatrix} x^n$ over a commutative ring using integer unit powers
`hexTransferMvUnit R ^ ((n : ℤ) - 2)` (valid for all $n \ge 1$). -/
noncomputable def hexBivarPolyZpow (R : Type*) [CommRing R] (n : ℕ) : MvPolynomial (Fin 2) R :=
  dotProduct ![1, 1] (((hexTransferMvUnit R ^ ((n : ℤ) - 2)).val).mulVec (hexInitVecMv R)) *
    MvPolynomial.X 0 ^ n

/-- Explicit unfolding of `hexBivarPolyZpow`. -/
theorem hexBivarPolyZpow_def (R : Type*) [CommRing R] (n : ℕ) :
    hexBivarPolyZpow R n =
      dotProduct ![1, 1] (((hexTransferMvUnit R ^ ((n : ℤ) - 2)).val).mulVec (hexInitVecMv R)) *
        MvPolynomial.X 0 ^ n := by rfl

/-- For $n \ge 2$, the integer-power bivariate expression agrees with the natural-power bivariate
expression. -/
theorem hexBivarPolyZpow_eq_hexBivarPoly (R : Type*) [CommRing R] {n : ℕ} (hn : 2 ≤ n) :
    hexBivarPolyZpow R n = hexBivarPoly R n := by
  rw [hexBivarPolyZpow_def, hexBivarPoly_def,
    show (n : ℤ) - 2 = ((n - 2 : ℕ) : ℤ) by omega, zpow_natCast, Units.val_pow_eq_pow_val,
    val_hexTransferMvUnit]

private lemma map_polyToMvY_hexTransferMatrix (R : Type*) [CommSemiring R] :
    (hexTransferMatrix R).map (polyToMvY R) = hexTransferMatrixMv R :=
  Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [hexTransferMatrix_def, hexTransferMatrixMv_def, polyToMvY]

private lemma map_polyToMvY_hexTransferMatrix_pow (R : Type*) [CommSemiring R] (m : ℕ) :
    (hexTransferMatrix R ^ m).map (polyToMvY R) = hexTransferMatrixMv R ^ m := by
  change (polyToMvY R).mapMatrix (hexTransferMatrix R ^ m) = hexTransferMatrixMv R ^ m
  rw [map_pow]
  congr 1
  exact map_polyToMvY_hexTransferMatrix R

private lemma map_polyToMvY_hexTransferUnit_zpow (R : Type*) [CommRing R] (z : ℤ) :
    ((hexTransferUnit R ^ z).val).map (polyToMvY R) = (hexTransferMvUnit R ^ z).val := by
  have hu : Units.map (polyToMvY R).mapMatrix.toMonoidHom (hexTransferUnit R) =
      hexTransferMvUnit R := by
    refine Units.ext (Matrix.ext fun i j ↦ ?_)
    exact congr_fun (congr_fun (map_polyToMvY_hexTransferMatrix R) i) j
  rw [← hu, ← map_zpow]
  rfl

private lemma comp_polyToMvY_ones (R : Type*) [CommSemiring R] :
    polyToMvY R ∘ (![1, 1] : Fin 2 → Polynomial R) = ![1, 1] := by
  funext i; fin_cases i <;> simp [polyToMvY]

private lemma comp_polyToMvY_hexInitVec (R : Type*) [CommSemiring R] :
    polyToMvY R ∘ hexInitVec R = hexInitVecMv R := by
  funext i; fin_cases i <;> simp [hexInitVec_def, hexInitVecMv_def, polyToMvY]

/-- Univariate transfer matrix formula for honeycomb strips ($n \ge 2$): the coefficient of $y^k$
in $\begin{bmatrix} 1 & 1 \end{bmatrix} H(y)^{n - 2} \begin{bmatrix} y \\ y^2 \end{bmatrix}$ is
$d_k(n)$. -/
theorem hex_transfer_matrix_poly_coeff (R : Type*) [CommSemiring R] {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    (dotProduct ![1, 1] ((hexTransferMatrix R ^ (n - 2)).mulVec (hexInitVec R))).coeff k =
      (dHex n k : R) := by
  rw [← hexStatePolyVec_eq_pow_mulVec R hn, coeff_dotProduct_ones_hexStatePolyVec _ (by omega)]

/-- Bivariate transfer matrix formula for honeycomb strips ($n \ge 2$): the coefficient of
$x^n y^k$ in $\begin{bmatrix} 1 & 1 \end{bmatrix} H(y)^{n - 2} \begin{bmatrix} y \\ y^2
\end{bmatrix} x^n$ equals $d_k(n)$. -/
theorem hex_transfer_matrix_coeff (R : Type*) [CommSemiring R] {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    (hexBivarPoly R n).coeff (Finsupp.single 0 n + Finsupp.single 1 k) =
      (dHex n k : R) := by
  have heq : hexBivarPoly R n =
      polyToMvY R (dotProduct ![1, 1] ((hexTransferMatrix R ^ (n - 2)).mulVec (hexInitVec R))) *
        MvPolynomial.X 0 ^ n := by
    rw [map_dotProduct_mulVec, map_polyToMvY_hexTransferMatrix_pow, comp_polyToMvY_ones,
      comp_polyToMvY_hexInitVec, hexBivarPoly_def]
  rw [heq, coeff_polyToMvY_mul_X0_pow, ite_eq_left rfl, hex_transfer_matrix_poly_coeff R hn k]

/-- Univariate integer-power transfer matrix formula for honeycomb strips valid for all $n \ge 1$
(including $n = 1$). -/
theorem hex_transfer_matrix_poly_coeff_zpow (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (dotProduct ![1, 1] (((hexTransferUnit R ^ ((n : ℤ) - 2)).val).mulVec (hexInitVec R))).coeff
        k = (dHex n k : R) := by
  rw [← hexStatePolyVec_eq_zpow_mulVec R hn, coeff_dotProduct_ones_hexStatePolyVec _ hn]

/-- Bivariate integer-power transfer matrix formula for honeycomb strips valid for all $n \ge 1$:
the coefficient of $x^n y^k$ in $\begin{bmatrix} 1 & 1 \end{bmatrix} H(y)^{n - 2}
\begin{bmatrix} y \\ y^2 \end{bmatrix} x^n$ equals $d_k(n)$. -/
theorem hex_transfer_matrix_coeff_zpow (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (hexBivarPolyZpow R n).coeff (Finsupp.single 0 n + Finsupp.single 1 k) =
      (dHex n k : R) := by
  have heq : hexBivarPolyZpow R n =
      polyToMvY R
        (dotProduct ![1, 1] (((hexTransferUnit R ^ ((n : ℤ) - 2)).val).mulVec (hexInitVec R))) *
        MvPolynomial.X 0 ^ n := by
    rw [map_dotProduct_mulVec, map_polyToMvY_hexTransferUnit_zpow, comp_polyToMvY_ones,
      comp_polyToMvY_hexInitVec, hexBivarPolyZpow_def]
  rw [heq, coeff_polyToMvY_mul_X0_pow, ite_eq_left rfl, hex_transfer_matrix_poly_coeff_zpow R hn k]

/-- Explicit bivariate polynomial for $n = 1$: $x y$. -/
theorem hexBivarPolyZpow_one (R : Type*) [CommRing R] :
    hexBivarPolyZpow R 1 = MvPolynomial.X 0 * MvPolynomial.X 1 := by
  rw [hexBivarPolyZpow_def, show ((1 : ℕ) : ℤ) - 2 = -1 by decide, zpow_neg_one,
    val_inv_hexTransferMvUnit]
  simp [hexInitVecMv_def, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  ring

/-- Explicit bivariate polynomial for $n = 2$: $x^2 (y + y^2)$. -/
theorem hexBivarPolyZpow_two (R : Type*) [CommRing R] :
    hexBivarPolyZpow R 2 =
      MvPolynomial.X 0 ^ 2 * (MvPolynomial.X 1 + MvPolynomial.X 1 ^ 2) := by
  rw [hexBivarPolyZpow_eq_hexBivarPoly R le_rfl, hexBivarPoly_def]
  simp [hexInitVecMv_def, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  ring

/-- Explicit bivariate polynomial for $n = 3$: $x^3 (y + 3 y^2 + y^3)$. -/
theorem hexBivarPolyZpow_three (R : Type*) [CommRing R] :
    hexBivarPolyZpow R 3 =
      MvPolynomial.X 0 ^ 3 *
        (MvPolynomial.X 1 + 3 * MvPolynomial.X 1 ^ 2 + MvPolynomial.X 1 ^ 3) := by
  rw [hexBivarPolyZpow_eq_hexBivarPoly R (by omega), hexBivarPoly_def]
  simp [hexTransferMatrixMv_def, hexInitVecMv_def, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  ring

/-- Explicit bivariate polynomial for $n = 4$: $x^4 (y + 6 y^2 + 5 y^3 + y^4)$. -/
theorem hexBivarPolyZpow_four (R : Type*) [CommRing R] :
    hexBivarPolyZpow R 4 =
      MvPolynomial.X 0 ^ 4 *
        (MvPolynomial.X 1 + 6 * MvPolynomial.X 1 ^ 2 + 5 * MvPolynomial.X 1 ^ 3 +
          MvPolynomial.X 1 ^ 4) := by
  rw [hexBivarPolyZpow_eq_hexBivarPoly R (by omega), hexBivarPoly_def,
    show 4 - 2 = 2 from rfl, sq]
  simp [hexTransferMatrixMv_def, hexInitVecMv_def, dotProduct, Matrix.mulVec, Matrix.mul_apply,
    Fin.sum_univ_two]
  ring

/-- Explicit bivariate polynomial for $n = 5$: $x^5 (y + 10 y^2 + 15 y^3 + 7 y^4 + y^5)$. -/
theorem hexBivarPolyZpow_five (R : Type*) [CommRing R] :
    hexBivarPolyZpow R 5 =
      MvPolynomial.X 0 ^ 5 *
        (MvPolynomial.X 1 + 10 * MvPolynomial.X 1 ^ 2 + 15 * MvPolynomial.X 1 ^ 3 +
          7 * MvPolynomial.X 1 ^ 4 + MvPolynomial.X 1 ^ 5) := by
  rw [hexBivarPolyZpow_eq_hexBivarPoly R (by omega), hexBivarPoly_def,
    show 5 - 2 = 3 from rfl, pow_succ, sq]
  simp [hexTransferMatrixMv_def, hexInitVecMv_def, dotProduct, Matrix.mulVec, Matrix.mul_apply,
    Fin.sum_univ_two]
  ring

/-- Explicit bivariate polynomial for $n = 6$:
$x^6 (y + 15 y^2 + 35 y^3 + 28 y^4 + 9 y^5 + y^6)$. -/
theorem hexBivarPolyZpow_six (R : Type*) [CommRing R] :
    hexBivarPolyZpow R 6 =
      MvPolynomial.X 0 ^ 6 *
        (MvPolynomial.X 1 + 15 * MvPolynomial.X 1 ^ 2 + 35 * MvPolynomial.X 1 ^ 3 +
          28 * MvPolynomial.X 1 ^ 4 + 9 * MvPolynomial.X 1 ^ 5 + MvPolynomial.X 1 ^ 6) := by
  rw [hexBivarPolyZpow_eq_hexBivarPoly R (by omega), hexBivarPoly_def,
    show 6 - 2 = 4 from rfl, pow_succ, pow_succ, sq]
  simp [hexTransferMatrixMv_def, hexInitVecMv_def, dotProduct, Matrix.mulVec, Matrix.mul_apply,
    Fin.sum_univ_two]
  ring

/-! ### 4. Powers of $H(y)$ and Closed Binomial Simplification -/

/-- Explicit square of the honeycomb transfer matrix:
$H(y)^2 = \begin{bmatrix} 1 + y & 2 + y \\ 2 y + y^2 & 1 + 3 y + y^2 \end{bmatrix}$. -/
theorem hexTransferMatrix_sq (R : Type*) [CommSemiring R] :
    hexTransferMatrix R ^ 2 =
      !![1 + Polynomial.X, 2 + Polynomial.X;
         2 * Polynomial.X + Polynomial.X ^ 2, 1 + 3 * Polynomial.X + Polynomial.X ^ 2] := by
  rw [sq]
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    dsimp [hexTransferMatrix, Matrix.mul_apply] <;>
    rw [Fin.sum_univ_two] <;> dsimp <;> ring

/-- Explicit cube of the honeycomb transfer matrix:
$H(y)^3 = \begin{bmatrix} 1 + 3 y + y^2 & 3 + 4 y + y^2 \\
3 y + 4 y^2 + y^3 & 1 + 6 y + 5 y^2 + y^3 \end{bmatrix}$. -/
theorem hexTransferMatrix_cube (R : Type*) [CommSemiring R] :
    hexTransferMatrix R ^ 3 =
      !![1 + 3 * Polynomial.X + Polynomial.X ^ 2, 3 + 4 * Polynomial.X + Polynomial.X ^ 2;
         3 * Polynomial.X + 4 * Polynomial.X ^ 2 + Polynomial.X ^ 3,
         1 + 6 * Polynomial.X + 5 * Polynomial.X ^ 2 + Polynomial.X ^ 3] := by
  rw [pow_succ, hexTransferMatrix_sq]
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    dsimp [hexTransferMatrix, Matrix.mul_apply] <;>
    rw [Fin.sum_univ_two] <;> dsimp <;> ring

/-- Entry polynomial $p(n) = \sum_{k=1}^n \binom{n + k - 2}{n - k} y^{k - 1}$ in the power formula
for $H(y)^n$. -/
noncomputable def hexPolyP (R : Type*) [CommSemiring R] (n : ℕ) : Polynomial R :=
  ∑ k ∈ Finset.Icc 1 n, Polynomial.C ((n + k - 2).choose (n - k) : R) * Polynomial.X ^ (k - 1)

/-- Explicit unfolding of `hexPolyP`. -/
theorem hexPolyP_def (R : Type*) [CommSemiring R] (n : ℕ) :
    hexPolyP R n =
      ∑ k ∈ Finset.Icc 1 n,
        Polynomial.C ((n + k - 2).choose (n - k) : R) * Polynomial.X ^ (k - 1) := by rfl

/-- Entry polynomial $s(n) = \sum_{k=1}^n \binom{n + k - 1}{n - k} y^{k - 1}$ in the power formula
for $H(y)^n$. -/
noncomputable def hexPolyS (R : Type*) [CommSemiring R] (n : ℕ) : Polynomial R :=
  ∑ k ∈ Finset.Icc 1 n, Polynomial.C ((n + k - 1).choose (n - k) : R) * Polynomial.X ^ (k - 1)

/-- Explicit unfolding of `hexPolyS`. -/
theorem hexPolyS_def (R : Type*) [CommSemiring R] (n : ℕ) :
    hexPolyS R n =
      ∑ k ∈ Finset.Icc 1 n,
        Polynomial.C ((n + k - 1).choose (n - k) : R) * Polynomial.X ^ (k - 1) := by rfl

private lemma coeff_hexPolyP (R : Type*) [CommSemiring R] (n j : ℕ) :
    (hexPolyP R n).coeff j =
      if j < n then (((n + j - 1).choose (n - 1 - j) : ℕ) : R) else 0 := by
  have hsum : hexPolyP R n =
      ∑ m ∈ Finset.range n,
        Polynomial.C ((n + m - 1).choose (n - 1 - m) : R) * Polynomial.X ^ m := by
    rw [hexPolyP_def]
    refine Finset.sum_bij (fun k _ ↦ k - 1) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ heq ↦ ?_)
      (fun m hm ↦ ?_) (fun k hk ↦ ?_)
    · rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
    · rw [Finset.mem_Icc] at hk₁ hk₂; omega
    · rw [Finset.mem_range] at hm
      exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel m 1⟩
    · rw [Finset.mem_Icc] at hk
      rw [show n + (k - 1) - 1 = n + k - 2 by omega, show n - 1 - (k - 1) = n - k by omega]
  rw [hsum, poly_coeff_sum]
  simp [Polynomial.coeff_X_pow]

private lemma coeff_hexPolyS (R : Type*) [CommSemiring R] (n j : ℕ) :
    (hexPolyS R n).coeff j =
      if j < n then (((n + j).choose (n - 1 - j) : ℕ) : R) else 0 := by
  have hsum : hexPolyS R n =
      ∑ m ∈ Finset.range n,
        Polynomial.C ((n + m).choose (n - 1 - m) : R) * Polynomial.X ^ m := by
    rw [hexPolyS_def]
    refine Finset.sum_bij (fun k _ ↦ k - 1) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ heq ↦ ?_)
      (fun m hm ↦ ?_) (fun k hk ↦ ?_)
    · rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
    · rw [Finset.mem_Icc] at hk₁ hk₂; omega
    · rw [Finset.mem_range] at hm
      exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel m 1⟩
    · rw [Finset.mem_Icc] at hk
      rw [show n + (k - 1) = n + k - 1 by omega, show n - 1 - (k - 1) = n - k by omega]
  rw [hsum, poly_coeff_sum]
  simp [Polynomial.coeff_X_pow]

private lemma hexPolyP_one (R : Type*) [CommSemiring R] : hexPolyP R 1 = 1 := by
  ext j
  rw [coeff_hexPolyP, Polynomial.coeff_one]
  rcases eq_or_ne j 0 with rfl | hj
  · simp
  · simp [hj, show ¬j < 1 by omega]

private lemma hexPolyS_one (R : Type*) [CommSemiring R] : hexPolyS R 1 = 1 := by
  ext j
  rw [coeff_hexPolyS, Polynomial.coeff_one]
  rcases eq_or_ne j 0 with rfl | hj
  · simp
  · simp [hj, show ¬j < 1 by omega]

/-- Polynomial recurrence $p(n + 1) = p(n) + y s(n)$ for $n \ge 1$. -/
theorem hexPolyP_succ (R : Type*) [CommSemiring R] {n : ℕ} (hn : 1 ≤ n) :
    hexPolyP R (n + 1) = hexPolyP R n + Polynomial.X * hexPolyS R n := by
  ext j
  rw [Polynomial.coeff_add, coeff_hexPolyP, coeff_hexPolyP]
  cases j with
  | zero =>
    rw [Polynomial.coeff_X_mul_zero, add_zero, ite_eq_left (by omega), ite_eq_left (by omega)]
    simp
  | succ m =>
    rw [Polynomial.coeff_X_mul, coeff_hexPolyS]
    rcases lt_trichotomy (m + 1) n with hlt | heq | hgt
    · rw [ite_eq_left (by omega), ite_eq_left hlt, ite_eq_left (by omega)]
      have hp := Nat.choose_succ_succ' (n + m) (n - 2 - m)
      rw [show n + 1 + (m + 1) - 1 = n + m + 1 by omega,
        show n + 1 - 1 - (m + 1) = n - 2 - m + 1 by omega,
        show n + (m + 1) - 1 = n + m by omega,
        show n - 1 - (m + 1) = n - 2 - m by omega,
        show n - 1 - m = n - 2 - m + 1 by omega, hp, Nat.cast_add]
    · obtain rfl : n = m + 1 := heq.symm
      rw [ite_eq_left (by omega), ite_eq_right (by omega), zero_add, ite_eq_left (by omega),
        show m + 1 + 1 + (m + 1) - 1 = 2 * m + 2 by omega,
        show m + 1 + 1 - 1 - (m + 1) = 0 by omega,
        show m + 1 - 1 - m = 0 by omega, Nat.choose_zero_right, Nat.choose_zero_right]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), add_zero]

/-- Polynomial recurrence $s(n + 1) = p(n + 1) + s(n)$ for all $n$. -/
theorem hexPolyS_succ (R : Type*) [CommSemiring R] (n : ℕ) :
    hexPolyS R (n + 1) = hexPolyP R (n + 1) + hexPolyS R n := by
  ext j
  rw [Polynomial.coeff_add, coeff_hexPolyS, coeff_hexPolyP, coeff_hexPolyS]
  rcases lt_trichotomy j n with hlt | heq | hgt
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left hlt]
    have hp := Nat.choose_succ_succ' (n + j) (n - 1 - j)
    rw [show n + 1 + j - 1 = n + j by omega, show n + 1 + j = n + j + 1 by omega,
      show n + 1 - 1 - j = n - 1 - j + 1 by omega, hp, Nat.cast_add, add_comm]
  · subst heq
    rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega), add_zero,
      show j + 1 - 1 - j = 0 by omega, Nat.choose_zero_right, Nat.choose_zero_right]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), add_zero]

/-- Closed-form matrix entries of $H(y)^n$ for all $n \ge 1$:
$H(y)^n = \begin{bmatrix} p(n) & s(n) \\ y s(n) & p(n + 1) \end{bmatrix}$. -/
theorem hexTransferMatrix_pow (R : Type*) [CommSemiring R] {n : ℕ} (hn : 1 ≤ n) :
    hexTransferMatrix R ^ n =
      !![hexPolyP R n, hexPolyS R n; Polynomial.X * hexPolyS R n, hexPolyP R (n + 1)] := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  induction m with
  | zero =>
    have hp2 : hexPolyP R 2 = 1 + Polynomial.X := by
      rw [hexPolyP_succ R le_rfl, hexPolyP_one, hexPolyS_one, mul_one]
    simp [hexTransferMatrix_def, hexPolyP_one, hexPolyS_one, hp2]
  | succ m ih =>
    rw [pow_succ, ih (by omega)]
    have hp_next := hexPolyP_succ R (n := m + 1) (by omega)
    have hs_next := hexPolyS_succ R (m + 1)
    have hp_next2 := hexPolyP_succ R (n := m + 2) (by omega)
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      dsimp [hexTransferMatrix, Matrix.mul_apply] <;>
      rw [Fin.sum_univ_two] <;> dsimp
    · rw [hp_next]; ring
    · calc
        hexPolyP R (m + 1) * 1 + hexPolyS R (m + 1) * (1 + Polynomial.X) =
            (hexPolyP R (m + 1) + Polynomial.X * hexPolyS R (m + 1)) + hexPolyS R (m + 1) := by
          ring
        _ = hexPolyP R (m + 2) + hexPolyS R (m + 1) := by rw [← hp_next]
        _ = hexPolyS R (m + 2) := hs_next.symm
    · calc
        Polynomial.X * hexPolyS R (m + 1) * 1 + hexPolyP R (m + 2) * Polynomial.X =
            Polynomial.X * (hexPolyP R (m + 2) + hexPolyS R (m + 1)) := by ring
        _ = Polynomial.X * hexPolyS R (m + 2) := by rw [← hs_next]
    · calc
        Polynomial.X * hexPolyS R (m + 1) * 1 + hexPolyP R (m + 2) * (1 + Polynomial.X) =
            hexPolyP R (m + 2) + Polynomial.X * (hexPolyP R (m + 2) + hexPolyS R (m + 1)) := by
          ring
        _ = hexPolyP R (m + 2) + Polynomial.X * hexPolyS R (m + 2) := by rw [← hs_next]
        _ = hexPolyP R (m + 3) := hp_next2.symm

/-- Simplification of the univariate transfer matrix form: for $n \ge 2$,
$\begin{bmatrix} 1 & 1 \end{bmatrix} H(y)^{n - 2} \begin{bmatrix} y \\ y^2 \end{bmatrix} =
y p(n) = \sum_{k=1}^n \binom{n + k - 2}{n - k} y^k$. -/
theorem hexTransferMatrix_quadForm_eq_X_mul_hexPolyP (R : Type*) [CommSemiring R] {n : ℕ}
    (hn : 2 ≤ n) :
    dotProduct ![1, 1] ((hexTransferMatrix R ^ (n - 2)).mulVec (hexInitVec R)) =
      Polynomial.X * hexPolyP R n := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · rw [Nat.sub_self, pow_zero, hexPolyP_succ R le_rfl, hexPolyP_one, hexPolyS_one]
    simp [hexInitVec_def, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    ring
  · have hm : 1 ≤ n - 2 := by omega
    rw [hexTransferMatrix_pow R hm, show n - 2 + 1 = n - 1 by omega]
    have hp_prev : hexPolyP R (n - 2) + Polynomial.X * hexPolyS R (n - 2) = hexPolyP R (n - 1) := by
      have h := (hexPolyP_succ R hm).symm
      rwa [show n - 2 + 1 = n - 1 by omega] at h
    have hs_prev : hexPolyP R (n - 1) + hexPolyS R (n - 2) = hexPolyS R (n - 1) := by
      have h := (hexPolyS_succ R (n - 2)).symm
      rwa [show n - 2 + 1 = n - 1 by omega] at h
    have hp_curr : hexPolyP R (n - 1) + Polynomial.X * hexPolyS R (n - 1) = hexPolyP R n := by
      have h := (hexPolyP_succ R (n := n - 1) (by omega)).symm
      rwa [show n - 1 + 1 = n by omega] at h
    simp only [hexInitVec_def, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Fin.isValue, one_mul]
    calc
      hexPolyP R (n - 2) * Polynomial.X + hexPolyS R (n - 2) * Polynomial.X ^ 2 +
          (Polynomial.X * hexPolyS R (n - 2) * Polynomial.X +
            hexPolyP R (n - 1) * Polynomial.X ^ 2) =
          Polynomial.X * (hexPolyP R (n - 2) + Polynomial.X * hexPolyS R (n - 2)) +
            Polynomial.X ^ 2 * (hexPolyP R (n - 1) + hexPolyS R (n - 2)) := by ring
      _ = Polynomial.X * hexPolyP R (n - 1) + Polynomial.X ^ 2 * hexPolyS R (n - 1) := by
          rw [hp_prev, hs_prev]
      _ = Polynomial.X * (hexPolyP R (n - 1) + Polynomial.X * hexPolyS R (n - 1)) := by ring
      _ = Polynomial.X * hexPolyP R n := by rw [hp_curr]

/-- Explicit bivariate binomial expansion of $\begin{bmatrix} 1 & 1 \end{bmatrix} H(y)^{n - 2}
\begin{bmatrix} y \\ y^2 \end{bmatrix} x^n$ for $n \ge 2$. -/
theorem hexBivarPoly_eq_sum_choose (R : Type*) [CommSemiring R] {n : ℕ} (hn : 2 ≤ n) :
    hexBivarPoly R n =
      ∑ k ∈ Finset.Icc 1 n,
        MvPolynomial.C ((n + k - 2).choose (n - k) : R) * MvPolynomial.X 1 ^ k *
          MvPolynomial.X 0 ^ n := by
  have heq : hexBivarPoly R n =
      polyToMvY R (dotProduct ![1, 1] ((hexTransferMatrix R ^ (n - 2)).mulVec (hexInitVec R))) *
        MvPolynomial.X 0 ^ n := by
    rw [map_dotProduct_mulVec, map_polyToMvY_hexTransferMatrix_pow, comp_polyToMvY_ones,
      comp_polyToMvY_hexInitVec, hexBivarPoly_def]
  rw [heq, hexTransferMatrix_quadForm_eq_X_mul_hexPolyP R hn, hexPolyP_def, Finset.mul_sum,
    map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  dsimp [polyToMvY]
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_X_pow]
  have hpow : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) R) *
      MvPolynomial.X (1 : Fin 2) ^ (k - 1) = MvPolynomial.X (1 : Fin 2) ^ k := by
    conv_rhs => rw [show k = k - 1 + 1 by omega, pow_succ']
  calc
    MvPolynomial.X (1 : Fin 2) * (MvPolynomial.C ((n + k - 2).choose (n - k) : R) *
        MvPolynomial.X (1 : Fin 2) ^ (k - 1)) * MvPolynomial.X (0 : Fin 2) ^ n =
        MvPolynomial.C ((n + k - 2).choose (n - k) : R) *
          (MvPolynomial.X (1 : Fin 2) * MvPolynomial.X (1 : Fin 2) ^ (k - 1)) *
          MvPolynomial.X (0 : Fin 2) ^ n := by ring
    _ = MvPolynomial.C ((n + k - 2).choose (n - k) : R) * MvPolynomial.X (1 : Fin 2) ^ k *
          MvPolynomial.X (0 : Fin 2) ^ n := by rw [hpow]

/-- Recovering $d_k(n) = \binom{n + k - 2}{n - k}$ for $1 \le k \le n$ directly from the transfer
matrix identity and the power formula for $H(y)^n$. -/
theorem dHex_eq_choose_of_transferMatrix {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    dHex n k = (n + k - 2).choose (n - k) := by
  have hn : 1 ≤ n := hk.trans hkn
  rcases eq_or_lt_of_le hn with rfl | hn2
  · obtain rfl : k = 1 := by omega
    have h := hex_transfer_matrix_coeff_zpow ℤ le_rfl 1
    rw [hexBivarPolyZpow_one,
      show (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) =
        MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ 1 by ring,
      mvMonomial_x_pow_mul_y_pow, MvPolynomial.coeff_monomial, ite_eq_left rfl] at h
    have h1 : dHex 1 1 = 1 := by exact_mod_cast h.symm
    simp [h1]
  · have h := hex_transfer_matrix_poly_coeff ℕ hn2 k
    rw [hexTransferMatrix_quadForm_eq_X_mul_hexPolyP ℕ hn2] at h
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
    rw [Polynomial.coeff_X_mul, coeff_hexPolyP, ite_eq_left (by omega),
      show n + m - 1 = n + (m + 1) - 2 by omega,
      show n - 1 - m = n - (m + 1) by omega] at h
    exact_mod_cast h.symm

/-! ### 5. Powers of $H(1)$ and Odd-Fibonacci Simplification -/

/-- The honeycomb transfer matrix specialized at $y = 1$:
$H(1) = \begin{bmatrix} 1 & 1 \\ 1 & 2 \end{bmatrix}$. -/
def hexTransferMatrixAtOne : Matrix (Fin 2) (Fin 2) ℕ :=
  !![1, 1; 1, 2]

/-- Explicit unfolding of `hexTransferMatrixAtOne`. -/
theorem hexTransferMatrixAtOne_def : hexTransferMatrixAtOne = !![1, 1; 1, 2] := by rfl

/-- Evaluating `hexTransferMatrix ℕ` entrywise at $y = 1$ yields `hexTransferMatrixAtOne`. -/
theorem map_eval_one_hexTransferMatrix :
    (hexTransferMatrix ℕ).map (Polynomial.eval 1) = hexTransferMatrixAtOne :=
  Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [hexTransferMatrix_def, hexTransferMatrixAtOne_def]

/-- Fibonacci representation $H(1) = \begin{bmatrix} F_1 & F_2 \\ F_2 & F_3 \end{bmatrix}$. -/
theorem hexTransferMatrixAtOne_eq_fib :
    hexTransferMatrixAtOne = !![Nat.fib 1, Nat.fib 2; Nat.fib 2, Nat.fib 3] :=
  Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> decide

/-- Fibonacci power formula for $H(1)$: for all $n \ge 1$,
$H(1)^n = \begin{bmatrix} F_{2n - 1} & F_{2n} \\ F_{2n} & F_{2n + 1} \end{bmatrix}$. -/
theorem hexTransferMatrixAtOne_pow {n : ℕ} (hn : 1 ≤ n) :
    hexTransferMatrixAtOne ^ n =
      !![Nat.fib (2 * n - 1), Nat.fib (2 * n); Nat.fib (2 * n), Nat.fib (2 * n + 1)] := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  induction m with
  | zero =>
    rw [pow_one, show 2 * 1 - 1 = 1 from rfl, show 2 * 1 = 2 from rfl,
      show 2 * 1 + 1 = 3 from rfl, hexTransferMatrixAtOne_eq_fib]
  | succ m ih =>
    rw [pow_succ, ih (by omega), show 2 * (m + 1 + 1) - 1 = 2 * (m + 1) + 1 by omega,
      show 2 * (m + 1 + 1) = 2 * (m + 2) by omega]
    have hf1 : Nat.fib (2 * (m + 1) - 1) + Nat.fib (2 * (m + 1)) =
        Nat.fib (2 * (m + 1) + 1) := by
      have h := (Nat.fib_add_two (n := 2 * m + 1)).symm
      rwa [show 2 * m + 1 + 1 = 2 * (m + 1) by omega,
        show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by omega,
        show 2 * m + 1 = 2 * (m + 1) - 1 by omega] at h
    have hf2 : Nat.fib (2 * (m + 1)) + Nat.fib (2 * (m + 1) + 1) =
        Nat.fib (2 * (m + 2)) := by
      have h := (Nat.fib_add_two (n := 2 * m + 2)).symm
      rwa [show 2 * m + 2 + 1 = 2 * (m + 1) + 1 by omega,
        show 2 * m + 2 + 2 = 2 * (m + 2) by omega,
        show 2 * m + 2 = 2 * (m + 1) by omega] at h
    have hf3 : Nat.fib (2 * (m + 1) + 1) + Nat.fib (2 * (m + 2)) =
        Nat.fib (2 * (m + 2) + 1) := by
      have h := (Nat.fib_add_two (n := 2 * m + 3)).symm
      rwa [show 2 * m + 3 + 1 = 2 * (m + 2) by omega,
        show 2 * m + 3 + 2 = 2 * (m + 2) + 1 by omega,
        show 2 * m + 3 = 2 * (m + 1) + 1 by omega] at h
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      dsimp [hexTransferMatrixAtOne, Matrix.mul_apply] <;>
      rw [Fin.sum_univ_two] <;> dsimp <;>
      omega

/-- Simplification of $\begin{bmatrix} 1 & 1 \end{bmatrix} H(1)^{n - 2} \begin{bmatrix} 1 \\ 1
\end{bmatrix} = F_{2n - 1}$ for all $n \ge 2$. -/
theorem hexTransferMatrixAtOne_quadForm_eq_fib {n : ℕ} (hn : 2 ≤ n) :
    dotProduct ![1, 1] ((hexTransferMatrixAtOne ^ (n - 2)).mulVec ![1, 1]) =
      Nat.fib (2 * n - 1) := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · decide
  · rw [hexTransferMatrixAtOne_pow (by omega)]
    have hf1 : Nat.fib (2 * (n - 2) - 1) + Nat.fib (2 * (n - 2)) = Nat.fib (2 * n - 3) := by
      have h := (Nat.fib_add_two (n := 2 * n - 5)).symm
      rwa [show 2 * n - 5 + 1 = 2 * (n - 2) by omega,
        show 2 * n - 5 + 2 = 2 * n - 3 by omega,
        show 2 * n - 5 = 2 * (n - 2) - 1 by omega] at h
    have hf2 : Nat.fib (2 * (n - 2)) + Nat.fib (2 * (n - 2) + 1) = Nat.fib (2 * n - 2) := by
      have h := (Nat.fib_add_two (n := 2 * n - 4)).symm
      rwa [show 2 * n - 4 + 1 = 2 * (n - 2) + 1 by omega,
        show 2 * n - 4 + 2 = 2 * n - 2 by omega,
        show 2 * n - 4 = 2 * (n - 2) by omega] at h
    have hf3 : Nat.fib (2 * n - 3) + Nat.fib (2 * n - 2) = Nat.fib (2 * n - 1) := by
      have h := (Nat.fib_add_two (n := 2 * n - 3)).symm
      rwa [show 2 * n - 3 + 1 = 2 * n - 2 by omega,
        show 2 * n - 3 + 2 = 2 * n - 1 by omega] at h
    dsimp [dotProduct, Matrix.mulVec]
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    dsimp
    omega

/-- Recovering $d(n) = F_{2n - 1}$ from the transfer matrix representation at $y = 1$. -/
theorem dHexTotal_eq_fib_of_transferMatrix {n : ℕ} (hn : 1 ≤ n) :
    dHexTotal n = Nat.fib (2 * n - 1) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · exact dHexTotal_one
  · let ev1 : Polynomial ℕ →+* ℕ := Polynomial.evalRingHom 1
    have hmap : (hexTransferMatrix ℕ ^ (n - 2)).map ev1 = hexTransferMatrixAtOne ^ (n - 2) := by
      change ev1.mapMatrix (hexTransferMatrix ℕ ^ (n - 2)) = hexTransferMatrixAtOne ^ (n - 2)
      rw [map_pow]
      congr 1
      exact map_eval_one_hexTransferMatrix
    have hvec1 : ev1 ∘ (![1, 1] : Fin 2 → Polynomial ℕ) = ![1, 1] := by
      funext i; fin_cases i <;> simp [ev1]
    have hinit1 : ev1 ∘ hexInitVec ℕ = ![1, 1] := by
      funext i; fin_cases i <;> simp [ev1, hexInitVec_def]
    have heval_rhs :
        ev1 (dotProduct ![1, 1] ((hexTransferMatrix ℕ ^ (n - 2)).mulVec (hexInitVec ℕ))) =
          Nat.fib (2 * n - 1) := by
      rw [map_dotProduct_mulVec, hmap, hvec1, hinit1, hexTransferMatrixAtOne_quadForm_eq_fib hn2]
    have heval_lhs :
        ev1 (dotProduct ![1, 1] (hexStatePolyVec ℕ n)) = dHexTotal n := by
      have hdot : dotProduct ![1, 1] (hexStatePolyVec ℕ n) =
          (∑ k ∈ Finset.range (n + 1), Polynomial.C (tHex n k) * Polynomial.X ^ k) +
            ∑ k ∈ Finset.range (n + 1), Polynomial.C (sHex n k) * Polynomial.X ^ k := by
        simp [dotProduct, Fin.sum_univ_two, hexStatePolyVec_def]
      rw [hdot, map_add, map_sum, map_sum]
      simp only [ev1, Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one]
      rw [← Finset.sum_add_distrib, dHexTotal_eq_sum hn]
      exact Finset.sum_congr rfl fun k _ ↦ (dHex_eq_tHex_add_sHex hn k).symm
    rw [← heval_lhs, hexStatePolyVec_eq_pow_mulVec ℕ hn2, heval_rhs]

/-! ### 6. Chocolate Bar Transfer Matrix $Q(y)$ -/

/-- The $2 \times 2$ chocolate bar transfer matrix
$Q(y) = \begin{bmatrix} 1 + y & 2 + y \\ y (2 + y) & (1 + y)^2 \end{bmatrix}$ over `Polynomial R`,
indexed by state $0$ (rightmost-column squares in the same part) and state $1$ (rightmost-column
squares in different parts). -/
noncomputable def rectTransferMatrix (R : Type*) [CommSemiring R] :
    Matrix (Fin 2) (Fin 2) (Polynomial R) :=
  !![1 + Polynomial.X, 2 + Polynomial.X;
     Polynomial.X * (2 + Polynomial.X), (1 + Polynomial.X) ^ 2]

/-- Explicit matrix unfolding of `rectTransferMatrix`. -/
theorem rectTransferMatrix_def (R : Type*) [CommSemiring R] :
    rectTransferMatrix R =
      !![1 + Polynomial.X, 2 + Polynomial.X;
         Polynomial.X * (2 + Polynomial.X), (1 + Polynomial.X) ^ 2] := by rfl

@[simp]
theorem rectTransferMatrix_zero_zero (R : Type*) [CommSemiring R] :
    rectTransferMatrix R 0 0 = 1 + Polynomial.X := by rfl

@[simp]
theorem rectTransferMatrix_zero_one (R : Type*) [CommSemiring R] :
    rectTransferMatrix R 0 1 = 2 + Polynomial.X := by rfl

@[simp]
theorem rectTransferMatrix_one_zero (R : Type*) [CommSemiring R] :
    rectTransferMatrix R 1 0 = Polynomial.X * (2 + Polynomial.X) := by rfl

@[simp]
theorem rectTransferMatrix_one_one (R : Type*) [CommSemiring R] :
    rectTransferMatrix R 1 1 = (1 + Polynomial.X) ^ 2 := by rfl

/-- Determinant of the chocolate bar transfer matrix:
$\det Q(y) = 1 - y - y^2$. -/
theorem det_rectTransferMatrix (R : Type*) [CommRing R] :
    (rectTransferMatrix R).det = 1 - Polynomial.X - Polynomial.X ^ 2 := by
  rw [rectTransferMatrix_def, Matrix.det_fin_two_of]
  ring

/-- Initial state polynomial vector $\begin{bmatrix} y \\ y^2 \end{bmatrix}$ for a $2 \times 1$
chocolate bar. -/
noncomputable def rectInitVec (R : Type*) [CommSemiring R] : Fin 2 → Polynomial R :=
  ![Polynomial.X, Polynomial.X ^ 2]

/-- Explicit unfolding of `rectInitVec`. -/
theorem rectInitVec_def (R : Type*) [CommSemiring R] :
    rectInitVec R = ![Polynomial.X, Polynomial.X ^ 2] := by rfl

@[simp]
theorem rectInitVec_zero (R : Type*) [CommSemiring R] :
    rectInitVec R 0 = Polynomial.X := by rfl

@[simp]
theorem rectInitVec_one (R : Type*) [CommSemiring R] :
    rectInitVec R 1 = Polynomial.X ^ 2 := by rfl

/-- State-enumerating polynomial vector $\begin{bmatrix} \sum_{k=0}^{2n} t_k(n) y^k \\
\sum_{k=0}^{2n} q_k(n) y^k \end{bmatrix}$ for divisions of a $2 \times n$ chocolate bar. -/
noncomputable def rectStatePolyVec (R : Type*) [CommSemiring R] (n : ℕ) : Fin 2 → Polynomial R :=
  ![∑ k ∈ Finset.range (2 * n + 1), Polynomial.C (tRect n k : R) * Polynomial.X ^ k,
    ∑ k ∈ Finset.range (2 * n + 1), Polynomial.C (qRect n k : R) * Polynomial.X ^ k]

/-- Explicit unfolding of `rectStatePolyVec`. -/
theorem rectStatePolyVec_def (R : Type*) [CommSemiring R] (n : ℕ) :
    rectStatePolyVec R n =
      ![∑ k ∈ Finset.range (2 * n + 1), Polynomial.C (tRect n k : R) * Polynomial.X ^ k,
        ∑ k ∈ Finset.range (2 * n + 1), Polynomial.C (qRect n k : R) * Polynomial.X ^ k] := by rfl

private lemma tRect_eq_zero_of_two_mul_lt {n : ℕ} {k : ℤ} (hk : 2 * (n : ℤ) < k) :
    tRect n k = 0 := by
  have h := rRect_eq_tRect_add_qRect n k
  rw [rRect_eq_zero_of_two_mul_lt hk] at h
  omega

private lemma qRect_eq_zero_of_two_mul_lt {n : ℕ} {k : ℤ} (hk : 2 * (n : ℤ) < k) :
    qRect n k = 0 := by
  have h := rRect_eq_tRect_add_qRect n k
  rw [rRect_eq_zero_of_two_mul_lt hk] at h
  omega

@[simp]
theorem coeff_rectStatePolyVec_zero (R : Type*) [CommSemiring R] (n k : ℕ) :
    (rectStatePolyVec R n 0).coeff k = (tRect n k : R) := by
  rw [rectStatePolyVec_def, Matrix.cons_val_zero, poly_coeff_sum]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hk
  · rfl
  · rw [tRect_eq_zero_of_two_mul_lt (by omega), Nat.cast_zero]

@[simp]
theorem coeff_rectStatePolyVec_one (R : Type*) [CommSemiring R] (n k : ℕ) :
    (rectStatePolyVec R n 1).coeff k = (qRect n k : R) := by
  rw [rectStatePolyVec_def, Matrix.cons_val_one, Matrix.cons_val_zero, poly_coeff_sum]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hk
  · rfl
  · rw [qRect_eq_zero_of_two_mul_lt (by omega), Nat.cast_zero]

theorem coeff_dotProduct_ones_rectStatePolyVec (R : Type*) [CommSemiring R] (n k : ℕ) :
    (dotProduct ![1, 1] (rectStatePolyVec R n)).coeff k = (rRect n k : R) := by
  simp [dotProduct, Fin.sum_univ_two, rRect_eq_tRect_add_qRect]

/-- Base case $n = 1$: the $2 \times 1$ chocolate bar state vector equals
$\begin{bmatrix} y \\ y^2 \end{bmatrix}$. -/
theorem rectStatePolyVec_one (R : Type*) [CommSemiring R] :
    rectStatePolyVec R 1 = rectInitVec R := by
  funext i
  fin_cases i <;> dsimp
  · ext k
    rw [coeff_rectStatePolyVec_zero, rectInitVec_zero, Polynomial.coeff_X]
    rcases eq_or_ne k 1 with rfl | hk1
    · have hr1 : rRect 1 1 = 1 := rRect_of_pos_one le_rfl
      have hq1 : qRect 1 1 = 0 := qRect_one_one
      have hsum := rRect_eq_tRect_add_qRect 1 1
      have ht1 : tRect 1 1 = 1 := by omega
      simp [ht1]
    · have ht : tRect 1 (k : ℕ) = 0 := by
        rcases eq_or_ne k 0 with rfl | hk0
        · have hr0 : rRect 1 (0 : ℕ) = 0 := rRect_of_pos_zero le_rfl
          have hsum := rRect_eq_tRect_add_qRect 1 (0 : ℕ)
          omega
        · rcases eq_or_ne k 2 with rfl | hk2
          · have hr2 : rRect 1 (2 : ℕ) = 1 := rRect_one_two
            have hq2 : qRect 1 (2 : ℕ) = 1 := qRect_one_two
            have hsum := rRect_eq_tRect_add_qRect 1 (2 : ℕ)
            omega
          · exact tRect_eq_zero_of_two_mul_lt (by omega)
      simp [ht, Ne.symm hk1]
  · ext k
    rw [coeff_rectStatePolyVec_one, rectInitVec_one, Polynomial.coeff_X_pow]
    rcases eq_or_ne k 2 with rfl | hk2
    · have hq2 : qRect 1 2 = 1 := qRect_one_two
      simp [hq2]
    · have hq : qRect 1 (k : ℕ) = 0 := by
        rcases eq_or_ne k 0 with rfl | hk0
        · have hr0 : rRect 1 (0 : ℕ) = 0 := rRect_of_pos_zero le_rfl
          have hsum := rRect_eq_tRect_add_qRect 1 (0 : ℕ)
          omega
        · rcases eq_or_ne k 1 with rfl | hk1
          · exact qRect_one_one
          · exact qRect_eq_zero_of_two_mul_lt (by omega)
      simp [hq, hk2]

/-- Appending one column to a $2 \times n$ chocolate bar multiplies the state polynomial vector on
the left by $Q(y)$ for all $n \ge 1$. -/
theorem rectStatePolyVec_succ (R : Type*) [CommSemiring R] {n : ℕ} (hn : 1 ≤ n) :
    rectStatePolyVec R (n + 1) = (rectTransferMatrix R).mulVec (rectStatePolyVec R n) := by
  have ht0_curr : tRect n 0 = 0 := by
    have h := rRect_eq_tRect_add_qRect n 0
    rw [rRect_of_pos_zero hn] at h; omega
  have hq0_curr : qRect n 0 = 0 := by
    have h := rRect_eq_tRect_add_qRect n 0
    rw [rRect_of_pos_zero hn] at h; omega
  have ht0_next : tRect (n + 1) 0 = 0 := by
    have h := rRect_eq_tRect_add_qRect (n + 1) 0
    rw [rRect_of_pos_zero (by omega)] at h; omega
  have hq0_next : qRect (n + 1) 0 = 0 := by
    have h := rRect_eq_tRect_add_qRect (n + 1) 0
    rw [rRect_of_pos_zero (by omega)] at h; omega
  funext i
  fin_cases i <;> dsimp
  · ext k
    have hmul : (rectTransferMatrix R).mulVec (rectStatePolyVec R n) 0 =
        rectStatePolyVec R n 0 + (rectStatePolyVec R n 1 + rectStatePolyVec R n 1) +
          Polynomial.X * (rectStatePolyVec R n 0 + rectStatePolyVec R n 1) := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
        rectTransferMatrix_zero_zero, rectTransferMatrix_zero_one]
      ring
    rw [hmul, coeff_rectStatePolyVec_zero, Polynomial.coeff_add, Polynomial.coeff_add,
      Polynomial.coeff_add]
    cases k with
    | zero =>
      simp [ht0_next, ht0_curr, hq0_curr]
    | succ m =>
      rw [Polynomial.coeff_X_mul, Polynomial.coeff_add, coeff_rectStatePolyVec_zero,
        coeff_rectStatePolyVec_one, coeff_rectStatePolyVec_zero, coeff_rectStatePolyVec_one]
      have ht : tRect (n + 1) ((m + 1 : ℕ) : ℤ) =
          tRect n ((m + 1 : ℕ) : ℤ) + tRect n m + qRect n m +
            2 * qRect n ((m + 1 : ℕ) : ℤ) := by
        rw [tRect_recurrence hn ((m + 1 : ℕ) : ℤ),
          show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by omega, rRect_eq_tRect_add_qRect]
        omega
      rw [ht]
      push_cast
      ring
  · ext k
    have hmul : (rectTransferMatrix R).mulVec (rectStatePolyVec R n) 1 =
        rectStatePolyVec R n 1 +
          Polynomial.X * (rectStatePolyVec R n 0 + rectStatePolyVec R n 0 +
            rectStatePolyVec R n 1 + rectStatePolyVec R n 1) +
          Polynomial.X * (Polynomial.X *
            (rectStatePolyVec R n 0 + rectStatePolyVec R n 1)) := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
        rectTransferMatrix_one_zero, rectTransferMatrix_one_one]
      ring
    rw [hmul, coeff_rectStatePolyVec_one, Polynomial.coeff_add, Polynomial.coeff_add]
    rcases k with _ | _ | m
    · simp [hq0_next, hq0_curr]
    · rw [Polynomial.coeff_X_mul, Polynomial.coeff_X_mul, Polynomial.coeff_X_mul_zero, add_zero]
      simp only [zero_add, Nat.cast_one, Polynomial.coeff_add, coeff_rectStatePolyVec_one,
        coeff_rectStatePolyVec_zero, ht0_curr, hq0_curr, Nat.cast_zero, add_zero]
      have hq1 : qRect (n + 1) 1 = qRect n 1 := by
        have hr := qRect_recurrence hn 1
        rw [show (1 : ℤ) - 1 = 0 by decide, show (1 : ℤ) - 2 = -1 by decide,
          rRect_of_pos_zero hn, rRect_of_neg (by decide)] at hr
        omega
      rw [hq1]
    · change (qRect (n + 1) ((m + 1 + 1 : ℕ) : ℤ) : R) = _
      rw [Polynomial.coeff_X_mul, Polynomial.coeff_X_mul, Polynomial.coeff_X_mul]
      simp only [Polynomial.coeff_add, coeff_rectStatePolyVec_one, coeff_rectStatePolyVec_zero]
      have hq : qRect (n + 1) ((m + 1 + 1 : ℕ) : ℤ) =
          2 * tRect n ((m + 1 : ℕ) : ℤ) + 2 * qRect n ((m + 1 : ℕ) : ℤ) +
            tRect n m + qRect n m + qRect n ((m + 1 + 1 : ℕ) : ℤ) := by
        have hr := qRect_recurrence hn ((m + 1 + 1 : ℕ) : ℤ)
        rw [show ((m + 1 + 1 : ℕ) : ℤ) - 1 = ((m + 1 : ℕ) : ℤ) by omega,
          show ((m + 1 + 1 : ℕ) : ℤ) - 2 = (m : ℤ) by omega,
          rRect_eq_tRect_add_qRect, rRect_eq_tRect_add_qRect] at hr
        omega
      rw [hq]
      push_cast
      ring

/-- For all $n \ge 1$, the chocolate bar state polynomial vector equals
$Q(y)^{n - 1} \begin{bmatrix} y \\ y^2 \end{bmatrix}$. -/
theorem rectStatePolyVec_eq_pow_mulVec (R : Type*) [CommSemiring R] {n : ℕ} (hn : 1 ≤ n) :
    rectStatePolyVec R n = (rectTransferMatrix R ^ (n - 1)).mulVec (rectInitVec R) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  induction m with
  | zero => simp [rectStatePolyVec_one]
  | succ m ih =>
    rw [show m + 1 + 1 = (m + 1) + 1 from rfl, rectStatePolyVec_succ R (by omega),
      ih (by omega), Matrix.mulVec_mulVec, ← pow_succ']

/-- The chocolate bar transfer matrix
$\begin{bmatrix} 1 + y & 2 + y \\ y (2 + y) & (1 + y)^2 \end{bmatrix}$ over
`MvPolynomial (Fin 2) R` with $x = X_0$ and $y = X_1$. -/
noncomputable def rectTransferMatrixMv (R : Type*) [CommSemiring R] :
    Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) R) :=
  !![1 + MvPolynomial.X 1, 2 + MvPolynomial.X 1;
     MvPolynomial.X 1 * (2 + MvPolynomial.X 1), (1 + MvPolynomial.X 1) ^ 2]

/-- Explicit unfolding of `rectTransferMatrixMv`. -/
theorem rectTransferMatrixMv_def (R : Type*) [CommSemiring R] :
    rectTransferMatrixMv R =
      !![1 + MvPolynomial.X 1, 2 + MvPolynomial.X 1;
         MvPolynomial.X 1 * (2 + MvPolynomial.X 1), (1 + MvPolynomial.X 1) ^ 2] := by rfl

/-- Bivariate chocolate bar transfer matrix polynomial
$\begin{bmatrix} 1 & 1 \end{bmatrix} Q(y)^{n - 1} \begin{bmatrix} y \\ y^2 \end{bmatrix} x^n$. -/
noncomputable def rectBivarPoly (R : Type*) [CommSemiring R] (n : ℕ) : MvPolynomial (Fin 2) R :=
  dotProduct ![1, 1] ((rectTransferMatrixMv R ^ (n - 1)).mulVec (hexInitVecMv R)) *
    MvPolynomial.X 0 ^ n

/-- Explicit unfolding of `rectBivarPoly`. -/
theorem rectBivarPoly_def (R : Type*) [CommSemiring R] (n : ℕ) :
    rectBivarPoly R n =
      dotProduct ![1, 1] ((rectTransferMatrixMv R ^ (n - 1)).mulVec (hexInitVecMv R)) *
        MvPolynomial.X 0 ^ n := by rfl

private lemma map_polyToMvY_rectTransferMatrix (R : Type*) [CommSemiring R] :
    (rectTransferMatrix R).map (polyToMvY R) = rectTransferMatrixMv R :=
  Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [rectTransferMatrix_def, rectTransferMatrixMv_def, polyToMvY, Polynomial.eval₂_pow]

private lemma map_polyToMvY_rectTransferMatrix_pow (R : Type*) [CommSemiring R] (m : ℕ) :
    (rectTransferMatrix R ^ m).map (polyToMvY R) = rectTransferMatrixMv R ^ m := by
  change (polyToMvY R).mapMatrix (rectTransferMatrix R ^ m) = rectTransferMatrixMv R ^ m
  rw [map_pow]
  congr 1
  exact map_polyToMvY_rectTransferMatrix R

/-- Univariate transfer matrix formula for $2 \times n$ chocolate bars ($n \ge 1$): the
coefficient of $y^k$ in $\begin{bmatrix} 1 & 1 \end{bmatrix} Q(y)^{n - 1} \begin{bmatrix} y \\
y^2 \end{bmatrix}$ equals $r_k(n)$. -/
theorem rect_transfer_matrix_poly_coeff (R : Type*) [CommSemiring R] {n : ℕ} (hn : 1 ≤ n)
    (k : ℕ) :
    (dotProduct ![1, 1] ((rectTransferMatrix R ^ (n - 1)).mulVec (rectInitVec R))).coeff k =
      (rRect n k : R) := by
  rw [← rectStatePolyVec_eq_pow_mulVec R hn, coeff_dotProduct_ones_rectStatePolyVec]

/-- Bivariate transfer matrix formula for $2 \times n$ chocolate bars ($n \ge 1$): the
coefficient of $x^n y^k$ in $\begin{bmatrix} 1 & 1 \end{bmatrix} Q(y)^{n - 1}
\begin{bmatrix} y \\ y^2 \end{bmatrix} x^n$ equals $r_k(n)$. -/
theorem rect_transfer_matrix_coeff (R : Type*) [CommSemiring R] {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (rectBivarPoly R n).coeff (Finsupp.single 0 n + Finsupp.single 1 k) =
      (rRect n k : R) := by
  have hinit : polyToMvY R ∘ rectInitVec R = hexInitVecMv R := by
    funext i; fin_cases i <;> simp [rectInitVec_def, hexInitVecMv_def, polyToMvY]
  have heq : rectBivarPoly R n =
      polyToMvY R (dotProduct ![1, 1] ((rectTransferMatrix R ^ (n - 1)).mulVec (rectInitVec R))) *
        MvPolynomial.X 0 ^ n := by
    rw [map_dotProduct_mulVec, map_polyToMvY_rectTransferMatrix_pow, comp_polyToMvY_ones,
      hinit, rectBivarPoly_def]
  rw [heq, coeff_polyToMvY_mul_X0_pow, ite_eq_left rfl, rect_transfer_matrix_poly_coeff R hn k]

/-- Explicit bivariate chocolate bar polynomial for $n = 1$: $x (y + y^2)$. -/
theorem rectBivarPoly_one (R : Type*) [CommSemiring R] :
    rectBivarPoly R 1 = MvPolynomial.X 0 * (MvPolynomial.X 1 + MvPolynomial.X 1 ^ 2) := by
  rw [rectBivarPoly_def]
  simp [hexInitVecMv_def, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  ring

/-- Explicit bivariate chocolate bar polynomial for $n = 2$:
$x^2 (y + 6 y^2 + 4 y^3 + y^4)$. -/
theorem rectBivarPoly_two (R : Type*) [CommSemiring R] :
    rectBivarPoly R 2 =
      MvPolynomial.X 0 ^ 2 *
        (MvPolynomial.X 1 + 6 * MvPolynomial.X 1 ^ 2 + 4 * MvPolynomial.X 1 ^ 3 +
          MvPolynomial.X 1 ^ 4) := by
  rw [rectBivarPoly_def]
  simp [rectTransferMatrixMv_def, hexInitVecMv_def, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  ring

/-- The chocolate bar transfer matrix specialized at $y = 1$:
$Q(1) = \begin{bmatrix} 2 & 3 \\ 3 & 4 \end{bmatrix}$. -/
def rectTransferMatrixAtOne : Matrix (Fin 2) (Fin 2) ℕ :=
  !![2, 3; 3, 4]

/-- Explicit unfolding of `rectTransferMatrixAtOne`. -/
theorem rectTransferMatrixAtOne_def : rectTransferMatrixAtOne = !![2, 3; 3, 4] := by rfl

/-- Evaluating `rectTransferMatrix ℕ` entrywise at $y = 1$ yields `rectTransferMatrixAtOne`. -/
theorem map_eval_one_rectTransferMatrix :
    (rectTransferMatrix ℕ).map (Polynomial.eval 1) = rectTransferMatrixAtOne :=
  Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [rectTransferMatrix_def, rectTransferMatrixAtOne_def]

/-- Trace of $Q(1)$ equals $6$. -/
theorem trace_rectTransferMatrixAtOne : rectTransferMatrixAtOne.trace = 6 := by
  simp [rectTransferMatrixAtOne_def, Matrix.trace_fin_two]

/-- Determinant of $Q(1) = \begin{bmatrix} 2 & 3 \\ 3 & 4 \end{bmatrix}$ over $\mathbb{Z}$
equals $-1$. -/
theorem det_rectTransferMatrixAtOneZ :
    (!![2, 3; 3, 4] : Matrix (Fin 2) (Fin 2) ℤ).det = -1 := by
  rw [Matrix.det_fin_two_of]
  decide

/-- Specializing at $y = 1$: for all $n \ge 1$,
$\begin{bmatrix} 1 & 1 \end{bmatrix} Q(1)^{n - 1} \begin{bmatrix} 1 \\ 1 \end{bmatrix} = r(n)$. -/
theorem rectTransferMatrixAtOne_quadForm_eq_rRectTotal {n : ℕ} (hn : 1 ≤ n) :
    dotProduct ![1, 1] ((rectTransferMatrixAtOne ^ (n - 1)).mulVec ![1, 1]) = rRectTotal n := by
  let ev1 : Polynomial ℕ →+* ℕ := Polynomial.evalRingHom 1
  have hmap : (rectTransferMatrix ℕ ^ (n - 1)).map ev1 = rectTransferMatrixAtOne ^ (n - 1) := by
    change ev1.mapMatrix (rectTransferMatrix ℕ ^ (n - 1)) = rectTransferMatrixAtOne ^ (n - 1)
    rw [map_pow]
    congr 1
    exact map_eval_one_rectTransferMatrix
  have hvec1 : ev1 ∘ (![1, 1] : Fin 2 → Polynomial ℕ) = ![1, 1] := by
    funext i; fin_cases i <;> simp [ev1]
  have hinit1 : ev1 ∘ rectInitVec ℕ = ![1, 1] := by
    funext i; fin_cases i <;> simp [ev1, rectInitVec_def]
  have heval_rhs :
      ev1 (dotProduct ![1, 1] ((rectTransferMatrix ℕ ^ (n - 1)).mulVec (rectInitVec ℕ))) =
        dotProduct ![1, 1] ((rectTransferMatrixAtOne ^ (n - 1)).mulVec ![1, 1]) := by
    rw [map_dotProduct_mulVec, hmap, hvec1, hinit1]
  have heval_lhs :
      ev1 (dotProduct ![1, 1] (rectStatePolyVec ℕ n)) = rRectTotal n := by
    have hdot : dotProduct ![1, 1] (rectStatePolyVec ℕ n) =
        (∑ k ∈ Finset.range (2 * n + 1), Polynomial.C (tRect n k) * Polynomial.X ^ k) +
          ∑ k ∈ Finset.range (2 * n + 1), Polynomial.C (qRect n k) * Polynomial.X ^ k := by
      simp [dotProduct, Fin.sum_univ_two, rectStatePolyVec_def]
    rw [hdot, map_add, map_sum, map_sum]
    simp only [ev1, Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one]
    rw [← Finset.sum_add_distrib, rRectTotal_eq_sum]
    exact Finset.sum_congr rfl fun k _ ↦ (rRect_eq_tRect_add_qRect n k).symm
  rw [← heval_rhs, ← rectStatePolyVec_eq_pow_mulVec ℕ hn, heval_lhs]

end Papers.arxiv_2304_12121
