module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesse Leo Kass, "Joseph Carter Corbin:
   Arkansas's "Profound Mathematician''", arXiv:2310.13958 (v1),
   https://arxiv.org/abs/2310.13958v1, DOI: https://doi.org/10.1090/noti2612. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Field.Rat
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Determinants in Joseph Carter Corbin's Mathematical Work

This module formalizes the two determinant problems from Jesse Leo Kass's historical and
mathematical survey of Joseph Carter Corbin (`arXiv:2310.13958v1`), under standard Lean axioms.

## Main declarations

- `corbinNumMatrix`, `corbinNumMatrix_apply_diag`, `corbinNumMatrix_apply_ne`,
  `corbinNumMatrix_apply`: the $n \times n$ numerator matrix with diagonal entries $(s - a_i)^2$
  and off-diagonal entries $a_i^2$.
- `corbinDenMatrix`, `corbinDenMatrix_apply_diag`, `corbinDenMatrix_apply_ne`,
  `corbinDenMatrix_apply`: the $n \times n$ denominator matrix with diagonal entries $s - a_i$ and
  off-diagonal entries $a_i$.
- `arrowheadMatrix`, `arrowheadMatrix_zero_zero`, `arrowheadMatrix_zero_succ`,
  `arrowheadMatrix_succ_zero`, `arrowheadMatrix_succ_succ`: $(n + 1) \times (n + 1)$ bordered
  arrowhead matrix.
- `det_arrowheadMatrix`: general determinant formula for a bordered arrowhead matrix over any
  commutative ring.
- `det_corbinNumMatrix_eq_arrowhead`, `det_corbinDenMatrix_eq_arrowhead`: bordering and
  column-reduction identities reducing the numerator and denominator determinants to arrowhead
  determinants.
- `det_corbinNumMatrix_eq_sum`, `det_corbinDenMatrix_eq_sum`: first-row Laplace expansion
  formulas for both determinants.
- `det_corbinNumMatrix_mul_eq`, `det_corbinDenMatrix_ne_zero`,
  `det_corbinNumMatrix_div_det_corbinDenMatrix`: factored product identities and Corbin's 1895
  determinant quotient formula over any field, together with `corbinDetQuotient_witness_fin_three`.
- `muirMatrix4`, `muirMatrix4_apply`, `muirMatrix3`, `muirMatrix3_apply`, `det_muirMatrix4`,
  `muirDet_witness`: Corbin's 1908 determinant identity from Thomas Muir's treatise.

## Source correspondence

- Section *Corbin's mathematical work* (`CorbinToArxiv.tex`, lines 130–203): Corbin's 1895
  *American Mathematical Monthly* determinant quotient problem (`corbin95f`), bordered arrowhead
  reduction, Laplace expansions, and quotient formula.
- Section *Corbin's mathematical work* (`CorbinToArxiv.tex`, lines 206–226): Corbin's 1908
  *American Mathematical Monthly* problem on Muir's $4 \times 4$ determinant (`corbin08`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_13958

/-! ### Bordered Arrowhead Matrices and Corbin's 1895 Determinant Quotient -/

/-- The $n \times n$ numerator matrix in Corbin's 1895 determinant quotient problem, with
diagonal entry $(s - a_i)^2$ and off-diagonal entry $a_i^2$ in row $i$. -/
def corbinNumMatrix {R : Type*} [CommRing R] {n : ℕ} (s : R) (a : Fin n → R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if i = j then (s - a i) ^ 2 else a i ^ 2

/-- Diagonal entry of `corbinNumMatrix`. -/
@[simp]
theorem corbinNumMatrix_apply_diag {R : Type*} [CommRing R] {n : ℕ}
    (s : R) (a : Fin n → R) (i : Fin n) :
    corbinNumMatrix s a i i = (s - a i) ^ 2 := by
  simp [corbinNumMatrix]

/-- Off-diagonal entry of `corbinNumMatrix`. -/
@[simp]
theorem corbinNumMatrix_apply_ne {R : Type*} [CommRing R] {n : ℕ}
    (s : R) (a : Fin n → R) {i j : Fin n} (hij : i ≠ j) :
    corbinNumMatrix s a i j = a i ^ 2 := by
  simp [corbinNumMatrix, hij]

/-- General entry evaluation for `corbinNumMatrix`. -/
theorem corbinNumMatrix_apply {R : Type*} [CommRing R] {n : ℕ}
    (s : R) (a : Fin n → R) (i j : Fin n) :
    corbinNumMatrix s a i j = if i = j then (s - a i) ^ 2 else a i ^ 2 :=
  rfl

/-- The $n \times n$ denominator matrix in Corbin's 1895 determinant quotient problem, with
diagonal entry $s - a_i$ and off-diagonal entry $a_i$ in row $i$. -/
def corbinDenMatrix {R : Type*} [CommRing R] {n : ℕ} (s : R) (a : Fin n → R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if i = j then s - a i else a i

/-- Diagonal entry of `corbinDenMatrix`. -/
@[simp]
theorem corbinDenMatrix_apply_diag {R : Type*} [CommRing R] {n : ℕ}
    (s : R) (a : Fin n → R) (i : Fin n) :
    corbinDenMatrix s a i i = s - a i := by
  simp [corbinDenMatrix]

/-- Off-diagonal entry of `corbinDenMatrix`. -/
@[simp]
theorem corbinDenMatrix_apply_ne {R : Type*} [CommRing R] {n : ℕ}
    (s : R) (a : Fin n → R) {i j : Fin n} (hij : i ≠ j) :
    corbinDenMatrix s a i j = a i := by
  simp [corbinDenMatrix, hij]

/-- General entry evaluation for `corbinDenMatrix`. -/
theorem corbinDenMatrix_apply {R : Type*} [CommRing R] {n : ℕ}
    (s : R) (a : Fin n → R) (i j : Fin n) :
    corbinDenMatrix s a i j = if i = j then s - a i else a i :=
  rfl

/-- Bordered $(n + 1) \times (n + 1)$ arrowhead matrix with top-left entry `x₀`, top-right row
`u`, bottom-left column `1`, and bottom-right block `Matrix.diagonal v`. -/
def arrowheadMatrix {R : Type*} [CommRing R] {n : ℕ}
    (x₀ : R) (u v : Fin n → R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases x₀ u j) (fun i' ↦ Fin.cases 1 (Matrix.diagonal v i') j) i

/-- Top-left entry of `arrowheadMatrix`. -/
@[simp]
theorem arrowheadMatrix_zero_zero {R : Type*} [CommRing R] {n : ℕ}
    (x₀ : R) (u v : Fin n → R) :
    arrowheadMatrix x₀ u v 0 0 = x₀ :=
  rfl

/-- Top-right border entry of `arrowheadMatrix`. -/
@[simp]
theorem arrowheadMatrix_zero_succ {R : Type*} [CommRing R] {n : ℕ}
    (x₀ : R) (u v : Fin n → R) (j : Fin n) :
    arrowheadMatrix x₀ u v 0 j.succ = u j :=
  rfl

/-- Bottom-left border entry of `arrowheadMatrix`. -/
@[simp]
theorem arrowheadMatrix_succ_zero {R : Type*} [CommRing R] {n : ℕ}
    (x₀ : R) (u v : Fin n → R) (i : Fin n) :
    arrowheadMatrix x₀ u v i.succ 0 = 1 :=
  rfl

/-- Bottom-right diagonal-block entry of `arrowheadMatrix`. -/
@[simp]
theorem arrowheadMatrix_succ_succ {R : Type*} [CommRing R] {n : ℕ}
    (x₀ : R) (u v : Fin n → R) (i j : Fin n) :
    arrowheadMatrix x₀ u v i.succ j.succ = if i = j then v i else 0 :=
  rfl

private theorem det_arrowheadMatrix_minor {R : Type*} [CommRing R] :
    ∀ {n : ℕ} (x₀ : R) (u v : Fin n → R) (j : Fin n),
      ((arrowheadMatrix x₀ u v).submatrix Fin.succ j.succ.succAbove).det =
        (-1 : R) ^ (j : ℕ) * ∏ i ∈ Finset.univ.erase j, v i
  | 0, _, _, _, j => Fin.elim0 j
  | m + 1, x₀, u, v, j => by
    let M : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
      (arrowheadMatrix x₀ u v).submatrix Fin.succ j.succ.succAbove
    change M.det = (-1 : R) ^ (j : ℕ) * ∏ i ∈ Finset.univ.erase j, v i
    rw [Matrix.det_succ_row M j, Fin.sum_univ_succ]
    have h0 : M j 0 = 1 := by
      simp [M, Fin.succAbove_ne_zero_zero (Fin.succ_ne_zero j)]
    have hsub : M.submatrix j.succAbove (0 : Fin (m + 1)).succAbove =
        Matrix.diagonal (fun r ↦ v (j.succAbove r)) := by
      ext r c
      by_cases hrc : r = c
      · subst hrc
        simp [M, Fin.succ_succAbove_succ]
      · have hjrc : j.succAbove r ≠ j.succAbove c := Fin.succAbove_right_injective.ne hrc
        simp [M, Fin.succ_succAbove_succ, hjrc, hrc]
    have hrest : (∑ c : Fin m, (-1 : R) ^ (j + c.succ : ℕ) * M j c.succ *
        (M.submatrix j.succAbove c.succ.succAbove).det) = 0 := by
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      have hjc : j ≠ j.succAbove c := Fin.ne_succAbove j c
      have hM : M j c.succ = 0 := by
        simp [M, Fin.succ_succAbove_succ, hjc]
      simp [hM]
    have hprod : (∏ r : Fin m, v (j.succAbove r)) = ∏ i ∈ Finset.univ.erase j, v i := by
      have huniv := Fin.univ_succAbove m j
      have herase : Finset.univ.erase j = Finset.univ.map (Fin.succAboveEmb j) := by
        rw [huniv]
        simp
      rw [herase, Finset.prod_map]
      rfl
    rw [h0, hsub, Matrix.det_diagonal, hprod, hrest, add_zero, Fin.val_zero, add_zero, mul_one]

/-- General determinant formula for a bordered $(n + 1) \times (n + 1)$ arrowhead matrix over
any commutative ring. -/
theorem det_arrowheadMatrix {R : Type*} [CommRing R] {n : ℕ}
    (x₀ : R) (u v : Fin n → R) :
    (arrowheadMatrix x₀ u v).det =
      x₀ * ∏ i : Fin n, v i - ∑ j : Fin n, u j * ∏ i ∈ Finset.univ.erase j, v i := by
  rw [Matrix.det_succ_row_zero (arrowheadMatrix x₀ u v), Fin.sum_univ_succ]
  have hsub0 : (arrowheadMatrix x₀ u v).submatrix Fin.succ (0 : Fin (n + 1)).succAbove =
      Matrix.diagonal v := by
    ext r c
    by_cases hrc : r = c
    · subst hrc
      simp
    · simp [hrc]
  have hsum : (∑ j : Fin n, (-1 : R) ^ (j.succ : ℕ) * arrowheadMatrix x₀ u v 0 j.succ *
      ((arrowheadMatrix x₀ u v).submatrix Fin.succ j.succ.succAbove).det) =
      -∑ j : Fin n, u j * ∏ i ∈ Finset.univ.erase j, v i := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [arrowheadMatrix_zero_succ, det_arrowheadMatrix_minor]
    have hsign : (-1 : R) ^ (j.succ : ℕ) * (-1 : R) ^ (j : ℕ) = -1 := by
      rw [Fin.val_succ, pow_succ', mul_assoc, ← mul_pow]
      simp
    calc
      (-1 : R) ^ (j.succ : ℕ) * u j *
          ((-1 : R) ^ (j : ℕ) * ∏ i ∈ Finset.univ.erase j, v i)
        = ((-1 : R) ^ (j.succ : ℕ) * (-1 : R) ^ (j : ℕ)) *
            (u j * ∏ i ∈ Finset.univ.erase j, v i) := by ring
      _ = -(u j * ∏ i ∈ Finset.univ.erase j, v i) := by rw [hsign, neg_one_mul]
  rw [Fin.val_zero, pow_zero, one_mul, arrowheadMatrix_zero_zero, hsub0, Matrix.det_diagonal, hsum,
    sub_eq_add_neg]

private theorem det_offDiagRowConst_eq_arrowhead {R : Type*} [CommRing R] {n : ℕ}
    (d b : Fin n → R) :
    (Matrix.of fun i j : Fin n ↦ if i = j then d i else b i).det =
      (arrowheadMatrix 1 (fun j ↦ -b j) (fun j ↦ d j - b j)).det := by
  let M : Matrix (Fin n) (Fin n) R := Matrix.of fun i j ↦ if i = j then d i else b i
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
    Matrix.of fun r c ↦
      Fin.cases (Fin.cases 1 (fun _ ↦ 0) c) (fun i ↦ Fin.cases 1 (fun j ↦ M j i) c) r
  have hB : B.det = M.det := by
    rw [Matrix.det_succ_row_zero B, Fin.sum_univ_succ]
    have hB00 : B 0 0 = 1 := rfl
    have hBsub : B.submatrix Fin.succ (0 : Fin (n + 1)).succAbove = Matrix.transpose M := by
      ext i j
      simp [B]
    have hBrest : (∑ j : Fin n, (-1 : R) ^ (j.succ : ℕ) * B 0 j.succ *
        (B.submatrix Fin.succ j.succ.succAbove).det) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have h0j : B 0 j.succ = 0 := rfl
      simp [h0j]
    rw [Fin.val_zero, pow_zero, one_mul, hB00, one_mul, hBsub, Matrix.det_transpose, hBrest,
      add_zero]
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
    arrowheadMatrix 1 (fun j ↦ -b j) (fun j ↦ d j - b j)
  let coeff : Fin (n + 1) → R := Fin.cases 0 b
  have hcoeff0 : coeff 0 = 0 := rfl
  have hcol : ∀ r c : Fin (n + 1), B r c = A r c + coeff c * A r 0 := by
    intro r c
    refine Fin.cases ?_ (fun i ↦ ?_) r <;> refine Fin.cases ?_ (fun j ↦ ?_) c
    · simp [B, A, coeff]
    · simp [B, A, coeff]
    · simp [B, A, coeff]
    · by_cases hij : i = j
      · subst hij
        simp [B, A, M, coeff]
      · have hji : j ≠ i := Ne.symm hij
        simp [B, A, M, coeff, hij, hji]
  have hAB : B.det = A.det := by
    rw [← Matrix.det_transpose B, ← Matrix.det_transpose A]
    refine Matrix.det_eq_of_forall_row_eq_smul_add_const coeff 0 hcoeff0 fun c r ↦ ?_
    simpa [Matrix.transpose_apply] using hcol r c
  exact hB.symm.trans hAB

/-- Bordering and column-reduction identity reducing `corbinNumMatrix` to an arrowhead
determinant. -/
theorem det_corbinNumMatrix_eq_arrowhead {R : Type*} [CommRing R] {n : ℕ}
    (s : R) (a : Fin n → R) :
    (corbinNumMatrix s a).det =
      (arrowheadMatrix 1 (fun j ↦ -(a j ^ 2)) (fun j ↦ s * (s - 2 * a j))).det := by
  have hdiff : (fun j ↦ (s - a j) ^ 2 - a j ^ 2) = fun j ↦ s * (s - 2 * a j) := by
    ext j
    ring
  rw [corbinNumMatrix, det_offDiagRowConst_eq_arrowhead, hdiff]

/-- Bordering and column-reduction identity reducing `corbinDenMatrix` to an arrowhead
determinant. -/
theorem det_corbinDenMatrix_eq_arrowhead {R : Type*} [CommRing R] {n : ℕ}
    (s : R) (a : Fin n → R) :
    (corbinDenMatrix s a).det =
      (arrowheadMatrix 1 (fun j ↦ -a j) (fun j ↦ s - 2 * a j)).det := by
  have hdiff : (fun j ↦ (s - a j) - a j) = fun j ↦ s - 2 * a j := by
    ext j
    ring
  rw [corbinDenMatrix, det_offDiagRowConst_eq_arrowhead, hdiff]

/-- First-row Laplace expansion formula for `(corbinNumMatrix s a).det` over any commutative ring
for $n > 0$. -/
theorem det_corbinNumMatrix_eq_sum {R : Type*} [CommRing R] {n : ℕ}
    (hn : 0 < n) (s : R) (a : Fin n → R) :
    (corbinNumMatrix s a).det =
      s ^ n * ∏ i : Fin n, (s - 2 * a i) +
        ∑ j : Fin n, a j ^ 2 * s ^ (n - 1) * ∏ i ∈ Finset.univ.erase j, (s - 2 * a i) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [det_corbinNumMatrix_eq_arrowhead, det_arrowheadMatrix, one_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_fin, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [neg_mul, neg_neg, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
  have hsub : m.succ - 1 = m := rfl
  rw [hsub]
  ring

/-- First-row Laplace expansion formula for `(corbinDenMatrix s a).det` over any commutative
ring. -/
theorem det_corbinDenMatrix_eq_sum {R : Type*} [CommRing R] {n : ℕ}
    (s : R) (a : Fin n → R) :
    (corbinDenMatrix s a).det =
      ∏ i : Fin n, (s - 2 * a i) +
        ∑ j : Fin n, a j * ∏ i ∈ Finset.univ.erase j, (s - 2 * a i) := by
  rw [det_corbinDenMatrix_eq_arrowhead, det_arrowheadMatrix, one_mul, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private theorem prod_mul_div_eq_erase {K : Type*} [Field K] {n : ℕ}
    (f g : Fin n → K) (hg : ∀ i : Fin n, g i ≠ 0) :
    (∏ i : Fin n, g i) * ∑ j : Fin n, f j / g j =
      ∑ j : Fin n, f j * ∏ i ∈ Finset.univ.erase j, g i := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ j)]
  have hgj : g j ≠ 0 := hg j
  calc
    (g j * ∏ i ∈ Finset.univ.erase j, g i) * (f j / g j)
      = (g j * (f j / g j)) * ∏ i ∈ Finset.univ.erase j, g i := by ring
    _ = f j * ∏ i ∈ Finset.univ.erase j, g i := by rw [mul_div_cancel₀ _ hgj]

private theorem det_corbinDenMatrix_eq_prod_mul {K : Type*} [Field K] {n : ℕ}
    (s : K) (a : Fin n → K) (hsa : ∀ i : Fin n, s - 2 * a i ≠ 0) :
    (corbinDenMatrix s a).det =
      (∏ i : Fin n, (s - 2 * a i)) * (1 + ∑ i : Fin n, a i / (s - 2 * a i)) := by
  rw [det_corbinDenMatrix_eq_sum, mul_add, mul_one, prod_mul_div_eq_erase a _ hsa]

private theorem det_corbinNumMatrix_eq_prod_mul {K : Type*} [Field K] {n : ℕ}
    (hn : 0 < n) (s : K) (a : Fin n → K) (hsa : ∀ i : Fin n, s - 2 * a i ≠ 0) :
    (corbinNumMatrix s a).det =
      (∏ i : Fin n, (s - 2 * a i)) * s ^ (n - 1) *
        (s + ∑ i : Fin n, a i ^ 2 / (s - 2 * a i)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [det_corbinNumMatrix_eq_sum hn]
  have hsub : m.succ - 1 = m := rfl
  rw [hsub]
  have hmul : (∏ i : Fin (m + 1), (s - 2 * a i)) * s ^ m *
      (s + ∑ i : Fin (m + 1), a i ^ 2 / (s - 2 * a i)) =
      s ^ (m + 1) * (∏ i : Fin (m + 1), (s - 2 * a i)) +
        s ^ m * ((∏ i : Fin (m + 1), (s - 2 * a i)) *
          ∑ i : Fin (m + 1), a i ^ 2 / (s - 2 * a i)) := by
    ring
  rw [hmul, prod_mul_div_eq_erase (fun i ↦ a i ^ 2) _ hsa, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Cross-multiplied product identity relating `(corbinNumMatrix s a).det` and
`(corbinDenMatrix s a).det` over any field. -/
theorem det_corbinNumMatrix_mul_eq {K : Type*} [Field K] {n : ℕ}
    (hn : 0 < n) (s : K) (a : Fin n → K) (hsa : ∀ i : Fin n, s - 2 * a i ≠ 0) :
    (corbinNumMatrix s a).det * (1 + ∑ i : Fin n, a i / (s - 2 * a i)) =
      (corbinDenMatrix s a).det * s ^ (n - 1) * (s + ∑ i : Fin n, a i ^ 2 / (s - 2 * a i)) := by
  rw [det_corbinNumMatrix_eq_prod_mul hn s a hsa, det_corbinDenMatrix_eq_prod_mul s a hsa]
  ring

/-- Nonvanishing of `(corbinDenMatrix s a).det` under nonvanishing denominator factors. -/
theorem det_corbinDenMatrix_ne_zero {K : Type*} [Field K] {n : ℕ}
    (s : K) (a : Fin n → K) (hsa : ∀ i : Fin n, s - 2 * a i ≠ 0)
    (hden : 1 + ∑ i : Fin n, a i / (s - 2 * a i) ≠ 0) :
    (corbinDenMatrix s a).det ≠ 0 := by
  rw [det_corbinDenMatrix_eq_prod_mul s a hsa]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hsa i) hden

/-- Corbin's 1895 determinant quotient formula over any field. -/
theorem det_corbinNumMatrix_div_det_corbinDenMatrix {K : Type*} [Field K] {n : ℕ}
    (hn : 0 < n) (s : K) (a : Fin n → K) (hsa : ∀ i : Fin n, s - 2 * a i ≠ 0)
    (hden : 1 + ∑ i : Fin n, a i / (s - 2 * a i) ≠ 0) :
    (corbinNumMatrix s a).det / (corbinDenMatrix s a).det =
      s ^ (n - 1) * (s + ∑ i : Fin n, a i ^ 2 / (s - 2 * a i)) *
        (1 + ∑ i : Fin n, a i / (s - 2 * a i))⁻¹ := by
  have hD : (corbinDenMatrix s a).det ≠ 0 := det_corbinDenMatrix_ne_zero s a hsa hden
  rw [div_eq_iff hD, mul_comm _ (corbinDenMatrix s a).det, ← mul_assoc, ← mul_assoc,
    ← det_corbinNumMatrix_mul_eq hn s a hsa, mul_inv_cancel_right₀ hden]

/-- Concrete $n = 3$ witness over $\mathbb{Q}$ verifying Corbin's 1895 determinant formulas. -/
theorem corbinDetQuotient_witness_fin_three :
    let s : ℚ := 5
    let a : Fin 3 → ℚ := ![1, 2, 0]
    (corbinNumMatrix s a).det = 3500 ∧
      (corbinDenMatrix s a).det = 50 ∧
      (corbinNumMatrix s a).det / (corbinDenMatrix s a).det =
        s ^ 2 * (s + ∑ i : Fin 3, a i ^ 2 / (s - 2 * a i)) *
          (1 + ∑ i : Fin 3, a i / (s - 2 * a i))⁻¹ := by
  intro s a
  have hsa : ∀ i : Fin 3, s - 2 * a i ≠ 0 := by
    intro i
    fin_cases i <;> norm_num [s, a]
  have hden : 1 + ∑ i : Fin 3, a i / (s - 2 * a i) ≠ 0 := by
    norm_num [Fin.sum_univ_three, s, a]
  refine ⟨?_, ?_, det_corbinNumMatrix_div_det_corbinDenMatrix (by norm_num) s a hsa hden⟩
  · rw [Matrix.det_fin_three]
    norm_num [s, a]
  · rw [Matrix.det_fin_three]
    norm_num [s, a]

/-! ### Corbin's 1908 Muir Determinant Identity -/

/-- The $4 \times 4$ matrix in Corbin's 1908 determinant problem from Muir's treatise. -/
def muirMatrix4 {R : Type*} [CommRing R] (a b c c' d d' : R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of ![![1, a, a, a ^ 2], ![1, b, b, b ^ 2], ![1, c, c', c * c'], ![1, d, d', d * d']]

/-- Entry evaluation lemma for `muirMatrix4`. -/
@[simp]
theorem muirMatrix4_apply {R : Type*} [CommRing R] (a b c c' d d' : R) (i j : Fin 4) :
    muirMatrix4 a b c c' d d' i j =
      (![![1, a, a, a ^ 2], ![1, b, b, b ^ 2], ![1, c, c', c * c'], ![1, d, d', d * d']] :
        Fin 4 → Fin 4 → R) i j :=
  rfl

/-- The $3 \times 3$ matrix on the right-hand side of Corbin's 1908 Muir determinant identity. -/
def muirMatrix3 {R : Type*} [CommRing R] (a b c c' d d' : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of ![![1, a * b, a + b], ![1, c * d', c + d'], ![1, c' * d, c' + d]]

/-- Entry evaluation lemma for `muirMatrix3`. -/
@[simp]
theorem muirMatrix3_apply {R : Type*} [CommRing R] (a b c c' d d' : R) (i j : Fin 3) :
    muirMatrix3 a b c c' d d' i j =
      (![![1, a * b, a + b], ![1, c * d', c + d'], ![1, c' * d, c' + d]] :
        Fin 3 → Fin 3 → R) i j :=
  rfl

/-- Corbin's 1908 determinant identity from Muir's treatise over any commutative ring. -/
theorem det_muirMatrix4 {R : Type*} [CommRing R] (a b c c' d d' : R) :
    (muirMatrix4 a b c c' d d').det = (a - b) * (muirMatrix3 a b c c' d d').det := by
  rw [Matrix.det_succ_row_zero (muirMatrix4 a b c c' d d'), Fin.sum_univ_four,
    Matrix.det_fin_three (muirMatrix3 a b c c' d d')]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_zero, Fin.val_one,
    Fin.val_two, muirMatrix4_apply, muirMatrix3_apply, Matrix.cons_val_zero,
    Matrix.cons_val_succ]
  norm_num
  ring

/-- Concrete integer witness verifying `det_muirMatrix4`. -/
theorem muirDet_witness :
    (muirMatrix4 (3 : ℤ) 1 2 5 4 7).det = (3 - 1) * (muirMatrix3 (3 : ℤ) 1 2 5 4 7).det :=
  det_muirMatrix4 (3 : ℤ) 1 2 5 4 7

end Papers.arxiv_2310_13958

end
