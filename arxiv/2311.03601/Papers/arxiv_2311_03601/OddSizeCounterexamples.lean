module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roger Casals, "A binary invariant of matrix
   mutation", arXiv:2311.03601, https://arxiv.org/abs/2311.03601v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Determinant.UpperHessenberg
public import Papers.arxiv_2311_03601.Invariance

import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Odd-Size Congruent Counterexamples in All Odd Dimensions

Formalization of the infinite family of odd-size congruent counterexamples (`\label{prop:not_cong}`
and `\label{ssec:prop_not_cong}`) from Roger Casals, *A binary invariant of matrix mutation*
(`arXiv:2311.03601v1`):

1. The linear-$A_n$ skew-symmetric matrix `linearA n` has quasi-Cartan companion equal to the
   $(1, 2, 1)$ tridiagonal matrix of determinant $n + 1$, giving
   `deltaInvariant (linearA n) = ((n : ℤ) + 1 : ZMod 4)` (`0` when $n \equiv 3 \pmod 4$ and `2`
   when $n \equiv 1 \pmod 4$).
2. The unimodular shear `shearX n = 1 + ε_{0, n-1}` has determinant `1`, satisfies
   `shearX n * linearA n * (shearX n)ᵀ = linearA n + (ε_{n-2, 0} - ε_{0, n-2})` for $n \ge 5$,
   and flips the $\delta$-invariant to `(1 - (n : ℤ) : ZMod 4)` for every $n \ge 3$ (`2` when
   $n \equiv 3 \pmod 4$ and `0` when $n \equiv 1 \pmod 4$).
3. Consequently, for every odd $n \ge 3$, there exist congruent skew-symmetric integer matrices
   with distinct $\delta$-invariants (`prop_not_cong`), hence not mutation equivalent.

## Main declarations

- `Papers.arxiv_2311_03601.linearA`, `Papers.arxiv_2311_03601.shearX`: the linear-$A_n$
  skew-symmetric matrix and unimodular shear $I_n + \varepsilon_{1, n}$.
- `Papers.arxiv_2311_03601.det_quasiCartanCompanion_linearA`,
  `Papers.arxiv_2311_03601.deltaInvariant_linearA`,
  `Papers.arxiv_2311_03601.deltaInvariant_linearA_of_odd`: exact determinant and modulo-$4$
  values of $\mathfrak{S}(A_n)$.
- `Papers.arxiv_2311_03601.shearX_conj_linearA`,
  `Papers.arxiv_2311_03601.deltaInvariant_shearX_conj_linearA`,
  `Papers.arxiv_2311_03601.deltaInvariant_shearX_conj_linearA_of_odd`: shear-congruent formula
  and flipped $\delta$-values.
- `Papers.arxiv_2311_03601.prop_not_cong`: existence of congruent skew-symmetric integer matrices
  with distinct $\delta$-invariants in every odd dimension $n \ge 3$.

## Source correspondence

- `arXiv:2311.03601v1`, `\label{prop:not_cong}` and `\label{ssec:prop_not_cong}`
  (`main.tex:544–551`, `main.tex:792–805`): `linearA`, `shearX`, `det_quasiCartanCompanion_linearA`,
  `deltaInvariant_linearA`, `deltaInvariant_linearA_of_odd`, `shearX_conj_linearA`,
  `deltaInvariant_shearX_conj_linearA`, `deltaInvariant_shearX_conj_linearA_of_odd`,
  `prop_not_cong`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix

namespace Papers.arxiv_2311_03601

section AllOddSizes

/-- The skew-symmetric $n \times n$ matrix $A_n$ of the linear $A_n$ quiver:
$1$ on the first superdiagonal and $-1$ on the first subdiagonal. -/
def linearA (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j : Fin n ↦
    if (i : ℕ) + 1 = j then 1 else if (j : ℕ) + 1 = i then -1 else 0

theorem linearA_def (n : ℕ) :
    linearA n =
      Matrix.of fun i j : Fin n ↦
        if (i : ℕ) + 1 = j then 1 else if (j : ℕ) + 1 = i then -1 else 0 := rfl

/-- Entrywise evaluation of `linearA n`. -/
@[simp, grind =]
theorem linearA_apply (n : ℕ) (i j : Fin n) :
    linearA n i j = if (i : ℕ) + 1 = j then 1 else if (j : ℕ) + 1 = i then -1 else 0 := rfl

/-- `linearA n` is skew-symmetric. -/
theorem linearA_transpose_eq_neg (n : ℕ) : (linearA n)ᵀ = -linearA n := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, linearA_apply]
  split_ifs <;> first | ring | omega

/-- The quasi-Cartan companion of `linearA n` is the tridiagonal matrix with diagonal `2` and
off-diagonals `1`. -/
theorem quasiCartanCompanion_linearA_eq_tridiagonal (n : ℕ) :
    quasiCartanCompanion (linearA n) =
      Matrix.tridiagonalMatrix (fun _ ↦ 1) (fun _ ↦ 2) (fun _ ↦ 1) n := by
  ext i j
  rw [quasiCartanCompanion_apply, Matrix.tridiagonalMatrix_apply, linearA_apply, linearA_apply]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, ite_eq_left (Fin.ext_iff.mp rfl)]
  · have hne : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hij
    rw [ite_eq_right hij, ite_eq_right hne]
    by_cases hlt : i < j
    · rw [ite_eq_left hlt]
      by_cases h1 : (i : ℕ) + 1 = j
      · rw [ite_eq_left h1, ite_eq_left h1]
      · rw [ite_eq_right h1, ite_eq_right h1]
        have h2 : ¬ (j : ℕ) + 1 = i := by have := Fin.lt_def.mp hlt; omega
        rw [ite_eq_right h2, ite_eq_right (by omega : ¬ (i : ℕ) = (j : ℕ) + 1)]
    · have hgt : j < i := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hij)
      rw [ite_eq_right hlt]
      have h1 : ¬ (i : ℕ) + 1 = j := by have := Fin.lt_def.mp hgt; omega
      rw [ite_eq_right h1]
      by_cases h2 : (j : ℕ) + 1 = i
      · rw [ite_eq_left h2, ite_eq_right (by omega : ¬ (i : ℕ) + 1 = j),
          ite_eq_left (by omega : (i : ℕ) = (j : ℕ) + 1)]
      · rw [ite_eq_right h2, ite_eq_right (by omega : ¬ (i : ℕ) + 1 = j),
          ite_eq_right (by omega : ¬ (i : ℕ) = (j : ℕ) + 1)]

/-- Determinant of the tridiagonal matrix with diagonal `2` and off-diagonals `1` is `n + 1`. -/
theorem det_tridiagonal_two_one (n : ℕ) :
    (Matrix.tridiagonalMatrix (fun _ ↦ (1 : ℤ)) (fun _ ↦ 2) (fun _ ↦ 1) n).det =
      (n : ℤ) + 1 := by
  refine Matrix.det_tridiagonalMatrix_eq_of_threeTerm (u := fun k : ℕ ↦ (k : ℤ) + 1)
    (by simp) (fun _ ↦ by simp) fun k _ ↦ ?_
  push_cast
  ring

/-- `det(𝔖(linearA n)) = n + 1`. -/
theorem det_quasiCartanCompanion_linearA (n : ℕ) :
    (quasiCartanCompanion (linearA n)).det = (n : ℤ) + 1 := by
  rw [quasiCartanCompanion_linearA_eq_tridiagonal, det_tridiagonal_two_one]

/-- `deltaInvariant (linearA n) = (n + 1 : ZMod 4)`. -/
theorem deltaInvariant_linearA (n : ℕ) : deltaInvariant (linearA n) = ((n : ℤ) + 1 : ZMod 4) := by
  rw [deltaInvariant_def, det_quasiCartanCompanion_linearA]
  push_cast
  rfl

/-- Exact values of `deltaInvariant (linearA n)` when `n % 4 = 3` or `n % 4 = 1`. -/
theorem deltaInvariant_linearA_of_odd (n : ℕ) :
    (n % 4 = 3 → deltaInvariant (linearA n) = 0) ∧
      (n % 4 = 1 → deltaInvariant (linearA n) = 2) := by
  rw [deltaInvariant_linearA]
  constructor <;> intro hmod
  · have hmul : (n : ℤ) = 4 * ((n / 4 : ℕ) : ℤ) + 3 := by omega
    rw [hmul]
    push_cast
    change (0 : ZMod 4) * ((n / 4 : ℕ) : ZMod 4) + 3 + 1 = 0
    rw [zero_mul, zero_add]
    decide
  · have hmul : (n : ℤ) = 4 * ((n / 4 : ℕ) : ℤ) + 1 := by omega
    rw [hmul]
    push_cast
    change (0 : ZMod 4) * ((n / 4 : ℕ) : ZMod 4) + 1 + 1 = 2
    rw [zero_mul, zero_add]
    decide

/-- The unimodular matrix `X_n = Id_n + ε_{0, n-1}` (defined as `1` if `n < 2`). -/
def shearX (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  if h : 2 ≤ n then 1 + Matrix.single ⟨0, by omega⟩ ⟨n - 1, by omega⟩ (1 : ℤ) else 1

theorem shearX_def (n : ℕ) :
    shearX n =
      if h : 2 ≤ n then 1 + Matrix.single ⟨0, by omega⟩ ⟨n - 1, by omega⟩ (1 : ℤ) else 1 := rfl

/-- `shearX n` has determinant `1`. -/
theorem shearX_det_eq_one (n : ℕ) : (shearX n).det = 1 := by
  by_cases h : 2 ≤ n
  · have htri : (shearX n).IsUpperTriangular := by
      intro i j hij
      simp only [shearX_def, dite_eq_left h, Matrix.add_apply, Matrix.one_apply,
        Matrix.single_apply]
      have hne : i ≠ j := hij.ne'
      have h0 : ¬ (⟨0, by omega⟩ = i ∧ ⟨n - 1, by omega⟩ = j) := by
        rintro ⟨hi, hj⟩
        have hij' : (j : ℕ) < (i : ℕ) := hij
        have h1 : 0 = (i : ℕ) := congrArg Fin.val hi
        have h2 : n - 1 = (j : ℕ) := congrArg Fin.val hj
        omega
      simp [hne, h0]
    rw [Matrix.det_of_isUpperTriangular htri]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    simp only [shearX_def, dite_eq_left h, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply,
      ite_true]
    have h0 : ¬ (⟨0, by omega⟩ = i ∧ ⟨n - 1, by omega⟩ = i) := by
      rintro ⟨h1, h2⟩
      have hval := congrArg Fin.val (h1.trans h2.symm)
      dsimp only at hval
      omega
    simp [h0]
  · simp [shearX_def, h]

/-- Explicit formula `X_n * A_n * X_nᵀ = A_n + (ε_{n-2, 0} - ε_{0, n-2})` for `n ≥ 5`. -/
theorem shearX_conj_linearA {n : ℕ} (hn : 5 ≤ n) :
    shearX n * linearA n * (shearX n)ᵀ =
      linearA n +
        (Matrix.single ⟨n - 2, by omega⟩ ⟨0, by omega⟩ (1 : ℤ) -
          Matrix.single ⟨0, by omega⟩ ⟨n - 2, by omega⟩ (1 : ℤ)) := by
  have h2 : 2 ≤ n := by omega
  let i0 : Fin n := ⟨0, by omega⟩
  let iLast : Fin n := ⟨n - 1, by omega⟩
  let iPrev : Fin n := ⟨n - 2, by omega⟩
  have hX : shearX n = 1 + Matrix.single i0 iLast (1 : ℤ) := dite_eq_left h2
  have hXT : (shearX n)ᵀ = 1 + Matrix.single iLast i0 (1 : ℤ) := by
    rw [hX, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_single]
  have hAX : linearA n * (1 + Matrix.single iLast i0 (1 : ℤ)) =
      linearA n + Matrix.single iPrev i0 (1 : ℤ) := by
    ext i j
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, Matrix.add_apply, Matrix.mul_apply]
    congr 1
    rw [Finset.sum_eq_single iLast]
    · simp only [Matrix.single_apply]
      by_cases hj : j = i0
      · subst hj
        simp only [and_self, ↓reduceIte, mul_one]
        rw [linearA_apply]
        by_cases hi : i = iPrev
        · subst hi
          have hlt : (iPrev : ℕ) + 1 = (iLast : ℕ) := by dsimp [iPrev, iLast]; omega
          simp [hlt]
        · have hne1 : ¬ (i : ℕ) + 1 = (iLast : ℕ) := fun h ↦ by
            apply hi; ext; dsimp [iPrev, iLast] at *; omega
          have hne2 : ¬ (iLast : ℕ) + 1 = (i : ℕ) := by dsimp [iLast]; omega
          have hni : iPrev ≠ i := Ne.symm hi
          simp [hne1, hne2, hni]
      · have hnot : i0 ≠ j := Ne.symm hj
        simp [hnot]
    · intro l _ hl
      have hnot : ¬ (iLast = l ∧ i0 = j) := fun ⟨h, _⟩ ↦ hl h.symm
      rw [Matrix.single_apply, ite_eq_right hnot, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ iLast) hmem
  have hXAX : (1 + Matrix.single i0 iLast (1 : ℤ)) *
      (linearA n + Matrix.single iPrev i0 (1 : ℤ)) =
      linearA n + (Matrix.single iPrev i0 (1 : ℤ) - Matrix.single i0 iPrev (1 : ℤ)) := by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add]
    have h1 : Matrix.single i0 iLast (1 : ℤ) * linearA n = -Matrix.single i0 iPrev (1 : ℤ) := by
      ext i j
      rw [Matrix.mul_apply, Matrix.neg_apply, Finset.sum_eq_single iLast]
      · simp only [Matrix.single_apply]
        by_cases hi : i = i0
        · subst hi
          simp only [and_self, ↓reduceIte, one_mul]
          rw [linearA_apply]
          by_cases hj : j = iPrev
          · subst hj
            have hne : ¬ (iLast : ℕ) + 1 = (iPrev : ℕ) := by dsimp [iLast, iPrev]; omega
            have heq : (iPrev : ℕ) + 1 = (iLast : ℕ) := by dsimp [iLast, iPrev]; omega
            simp [hne, heq]
          · have hne1 : ¬ (iLast : ℕ) + 1 = (j : ℕ) := by dsimp [iLast]; omega
            have hne2 : ¬ (j : ℕ) + 1 = (iLast : ℕ) := fun h ↦ by
              apply hj; ext; dsimp [iPrev, iLast] at *; omega
            have hnj : iPrev ≠ j := Ne.symm hj
            simp [hne1, hne2, hnj]
        · have hnot : i0 ≠ i := Ne.symm hi
          simp [hnot]
      · intro l _ hl
        have hnot : ¬ (i0 = i ∧ iLast = l) := fun ⟨_, h⟩ ↦ hl h.symm
        rw [Matrix.single_apply, ite_eq_right hnot, zero_mul]
      · intro hmem; exact absurd (Finset.mem_univ iLast) hmem
    have h2 : Matrix.single i0 iLast (1 : ℤ) * Matrix.single iPrev i0 (1 : ℤ) = 0 :=
      Matrix.single_mul_single_of_ne 1 i0 iLast iPrev (by simp [iLast, iPrev]; omega) 1
    rw [h1, h2, add_zero]
    abel
  rw [Matrix.mul_assoc, hXT, hAX, hX, hXAX]

private lemma row0_add_last_mul {n : ℕ} (h2 : 2 ≤ n) (R : Matrix (Fin n) (Fin n) ℤ) (k : Fin n) :
    (shearX n * R) ⟨0, by omega⟩ k = R ⟨0, by omega⟩ k + R ⟨n - 1, by omega⟩ k := by
  let i0 : Fin n := ⟨0, by omega⟩
  let iLast : Fin n := ⟨n - 1, by omega⟩
  have hX : shearX n = 1 + Matrix.single i0 iLast (1 : ℤ) := dite_eq_left h2
  change ((shearX n) * R) i0 k = R i0 k + R iLast k
  rw [hX, Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply]
  congr 1
  rw [Finset.sum_eq_single iLast]
  · simp
  · intro l _ hl
    have hnot : ¬ (i0 = i0 ∧ iLast = l) := fun ⟨_, h⟩ ↦ hl h.symm
    rw [Matrix.single_apply, ite_eq_right hnot, zero_mul]
  · intro hm; exact absurd (Finset.mem_univ iLast) hm

/-- For every `n ≥ 3`, `deltaInvariant (shearX n * linearA n * (shearX n)ᵀ) = (1 - n : ZMod 4)`. -/
theorem deltaInvariant_shearX_conj_linearA {n : ℕ} (hn : 3 ≤ n) :
    deltaInvariant (shearX n * linearA n * (shearX n)ᵀ) = ((1 - (n : ℤ)) : ZMod 4) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
  have h2 : 2 ≤ m + 1 := by omega
  let i0 : Fin (m + 1) := 0
  let iLast : Fin (m + 1) := ⟨m, by omega⟩
  let iPrev : Fin (m + 1) := ⟨m - 1, by omega⟩
  let X := shearX (m + 1)
  let A := linearA (m + 1)
  let S := quasiCartanCompanion A
  let S' := quasiCartanCompanion (X * A * Xᵀ)
  let M := X * S * Xᵀ
  let Y : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
    (Matrix.single i0 iPrev (1 : ℤ) + Matrix.single iPrev i0 1) +
      (Matrix.single i0 iLast 1 + Matrix.single iLast i0 1)
  have hX_apply : ∀ i j : Fin (m + 1),
      X i j = (if i = j then 1 else 0) + (if i = i0 ∧ j = iLast then 1 else 0) := by
    intro i j
    simp only [X, shearX_def, dite_eq_left h2, Matrix.add_apply, Matrix.one_apply,
      Matrix.single_apply]
    have hc : ((⟨0, by omega⟩ : Fin (m + 1)) = i ∧ (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = j) ↔
        (i = i0 ∧ j = iLast) := by
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1.symm, h2.symm⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1.symm, h2.symm⟩
    rw [ite_congr (propext hc) (fun _ ↦ rfl) (fun _ ↦ rfl)]
  have hX_row0 : ∀ l : Fin (m + 1),
      X i0 l = if l = i0 then 1 else if l = iLast then 1 else 0 := by
    intro l
    rw [hX_apply]
    have hne : i0 ≠ iLast := by simp [i0, iLast, Fin.ext_iff]; omega
    by_cases hl0 : l = i0
    · subst hl0; simp [hne]
    · by_cases hll : l = iLast
      · subst hll; simp [hne]
      · simp [hl0, Ne.symm hl0, hll]
  have hX_row_ne : ∀ {i : Fin (m + 1)}, i ≠ i0 → ∀ l : Fin (m + 1),
      X i l = if l = i then 1 else 0 := by
    intro i hi l
    rw [hX_apply]
    simp [hi, eq_comm]
  have hM_sub : M.submatrix Fin.succ Fin.succ =
      Matrix.tridiagonalMatrix (fun _ ↦ (1 : ℤ)) (fun _ ↦ 2) (fun _ ↦ 1) m := by
    ext a b
    have ha0 : a.succ ≠ i0 := Fin.succ_ne_zero a
    have hb0 : b.succ ≠ i0 := Fin.succ_ne_zero b
    rw [Matrix.submatrix_apply]
    dsimp only [M]
    rw [Matrix.mul_apply, Finset.sum_eq_single b.succ]
    · rw [Matrix.transpose_apply, hX_row_ne hb0, ite_eq_left rfl, mul_one, Matrix.mul_apply,
        Finset.sum_eq_single a.succ]
      · rw [hX_row_ne ha0, ite_eq_left rfl, one_mul]
        dsimp only [S, A]
        rw [quasiCartanCompanion_linearA_eq_tridiagonal, Matrix.tridiagonalMatrix_apply,
          Matrix.tridiagonalMatrix_apply]
        simp only [Fin.val_succ, add_right_cancel_iff]
      · intro l _ hl; rw [hX_row_ne ha0, ite_eq_right hl, zero_mul]
      · intro ha; exact absurd (Finset.mem_univ a.succ) ha
    · intro l _ hl; rw [Matrix.transpose_apply, hX_row_ne hb0, ite_eq_right hl, mul_zero]
    · intro hb; exact absurd (Finset.mem_univ b.succ) hb
  have hM_00 : M i0 i0 = 4 := by
    have hS_00 : S i0 i0 = 2 := quasiCartanCompanion_apply_self A i0
    have hS_ll : S iLast iLast = 2 := quasiCartanCompanion_apply_self A iLast
    have hS_0l : S i0 iLast = 0 := by
      dsimp only [S, A]
      rw [quasiCartanCompanion_linearA_eq_tridiagonal, Matrix.tridiagonalMatrix_apply]
      have h0 : (i0 : ℕ) ≠ (iLast : ℕ) := by dsimp [i0, iLast]; omega
      have h1 : (i0 : ℕ) + 1 ≠ (iLast : ℕ) := by dsimp [i0, iLast]; omega
      have h2' : (i0 : ℕ) ≠ (iLast : ℕ) + 1 := by dsimp [i0, iLast]; omega
      rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2']
    have hS_l0 : S iLast i0 = 0 := by
      have hT := congrFun (congrFun (quasiCartanCompanion_transpose A) i0) iLast
      simpa [S] using hT.trans hS_0l
    have hM0 (j : Fin (m + 1)) : (X * S) i0 j = S i0 j + S iLast j := row0_add_last_mul h2 S j
    dsimp only [M]
    rw [Matrix.mul_apply]
    have hne : i0 ≠ iLast := by simp [i0, iLast, Fin.ext_iff]; omega
    have hsum : (∑ l : Fin (m + 1), (X * S) i0 l * Xᵀ l i0) =
        (X * S) i0 i0 * Xᵀ i0 i0 + (X * S) i0 iLast * Xᵀ iLast i0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0), Finset.sum_eq_single iLast]
      · intro l hl hll
        have hl0 : l ≠ i0 := (Finset.mem_erase.mp hl).1
        rw [Matrix.transpose_apply, hX_row0, ite_eq_right hl0, ite_eq_right hll, mul_zero]
      · intro hmem; exact absurd (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ iLast⟩) hmem
    rw [hsum, Matrix.transpose_apply, Matrix.transpose_apply, hX_row0 i0, ite_eq_left rfl,
      hX_row0 iLast, ite_eq_right hne.symm, ite_eq_left rfl, hM0 i0, hM0 iLast, hS_00, hS_ll,
      hS_0l, hS_l0]
    norm_num
  have hY_symm : Yᵀ = Y := by
    simp only [Y, Matrix.transpose_add, Matrix.transpose_single]
    abel
  have hY_diag : ∀ a : Fin (m + 1), Y a a = 0 := fun a ↦ by
    simp only [Y, Matrix.add_apply, Matrix.single_apply]
    have h1 : ¬ (i0 = a ∧ iPrev = a) := fun ⟨h1, h2⟩ ↦ by
      have := congrArg Fin.val (h1.trans h2.symm); dsimp [i0, iPrev] at this; omega
    have h2' : ¬ (iPrev = a ∧ i0 = a) := fun ⟨h1, h2⟩ ↦ by
      have := congrArg Fin.val (h1.trans h2.symm); dsimp [i0, iPrev] at this; omega
    have h3 : ¬ (i0 = a ∧ iLast = a) := fun ⟨h1, h2⟩ ↦ by
      have := congrArg Fin.val (h1.trans h2.symm); dsimp [i0, iLast] at this; omega
    have h4 : ¬ (iLast = a ∧ i0 = a) := fun ⟨h1, h2⟩ ↦ by
      have := congrArg Fin.val (h1.trans h2.symm); dsimp [i0, iLast] at this; omega
    simp [h1, h2', h3, h4]
  have hM_eq : S' + (2 : ℤ) • Y = M - (2 : ℤ) • Matrix.single i0 i0 (1 : ℤ) := by
    have hS'_symm : S'ᵀ = S' := quasiCartanCompanion_transpose _
    have hM_symm : Mᵀ = M := by
      dsimp only [M]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        quasiCartanCompanion_transpose, Matrix.mul_assoc]
    have hXAX_skew : (X * A * Xᵀ)ᵀ = -(X * A * Xᵀ) := by
      dsimp only [A]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        linearA_transpose_eq_neg]
      simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    have hrow0 : ∀ j : Fin (m + 1), (X * S * Xᵀ) i0 j - S' i0 j =
        (if j = i0 then 2 else if j = iPrev then 2 else if j = iLast then 2 else 0) := by
      intro j
      have hXS (k : Fin (m + 1)) : (X * S) i0 k = S i0 k + S iLast k := row0_add_last_mul h2 S k
      have hXA (k : Fin (m + 1)) : (X * A) i0 k = A i0 k + A iLast k := row0_add_last_mul h2 A k
      by_cases hj0 : j = i0
      · subst hj0
        have hS'00 : S' i0 i0 = 2 := quasiCartanCompanion_apply_self _ i0
        change M i0 i0 - S' i0 i0 = _
        rw [hM_00, hS'00]
        simp
      · have hjgt : i0 < j := Fin.pos_iff_ne_zero.mpr hj0
        have hS'0j : S' i0 j = (X * A * Xᵀ) i0 j := by
          dsimp only [S']
          rw [quasiCartanCompanion_apply, ite_eq_right (Ne.symm hj0), ite_eq_left hjgt]
        have hmul_col : ∀ B₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ,
            (B₀ * Xᵀ) i0 j = B₀ i0 j := fun B₀ ↦ by
          rw [Matrix.mul_apply, Finset.sum_eq_single j]
          · rw [Matrix.transpose_apply, hX_row_ne hj0, ite_eq_left rfl, mul_one]
          · intro l _ hl; rw [Matrix.transpose_apply, hX_row_ne hj0, ite_eq_right hl, mul_zero]
          · intro hm; exact absurd (Finset.mem_univ j) hm
        rw [hmul_col (X * S), hS'0j, hmul_col (X * A), hXS j, hXA j]
        dsimp only [S, A]
        rw [quasiCartanCompanion_apply, ite_eq_right (Ne.symm hj0), ite_eq_left hjgt]
        by_cases hjp : j = iPrev
        · subst hjp
          have hl : S iLast iPrev = 1 := by
            dsimp only [S, A]
            rw [quasiCartanCompanion_linearA_eq_tridiagonal, Matrix.tridiagonalMatrix_apply]
            have h1 : (iLast : ℕ) ≠ (iPrev : ℕ) := by dsimp [iLast, iPrev]; omega
            have h2' : (iLast : ℕ) + 1 ≠ (iPrev : ℕ) := by dsimp [iLast, iPrev]; omega
            have h3 : (iLast : ℕ) = (iPrev : ℕ) + 1 := by dsimp [iLast, iPrev]; omega
            rw [ite_eq_right h1, ite_eq_right h2', ite_eq_left h3]
          have hAl : A iLast iPrev = -1 := by
            dsimp only [A]
            rw [linearA_apply]
            have h1 : (iLast : ℕ) + 1 ≠ (iPrev : ℕ) := by dsimp [iLast, iPrev]; omega
            have h2' : (iPrev : ℕ) + 1 = (iLast : ℕ) := by dsimp [iLast, iPrev]; omega
            rw [ite_eq_right h1, ite_eq_left h2']
          change (linearA (m + 1) i0 iPrev + S iLast iPrev) -
              (linearA (m + 1) i0 iPrev + A iLast iPrev) = _
          rw [hl, hAl, ite_eq_right hj0, ite_eq_left rfl]
          ring
        · by_cases hjl : j = iLast
          · subst hjl
            have hSll : S iLast iLast = 2 := quasiCartanCompanion_apply_self _ iLast
            have hAll : A iLast iLast = 0 := by simp [A, linearA_apply]
            change (linearA (m + 1) i0 iLast + S iLast iLast) -
                (linearA (m + 1) i0 iLast + A iLast iLast) = _
            rw [hSll, hAll, ite_eq_right hj0, ite_eq_right hjp, ite_eq_left rfl]
            ring
          · have hS0 : S iLast j = 0 := by
              dsimp only [S, A]
              rw [quasiCartanCompanion_linearA_eq_tridiagonal, Matrix.tridiagonalMatrix_apply]
              have h1 : (iLast : ℕ) ≠ (j : ℕ) := fun h ↦ hjl (Fin.ext h.symm)
              have h2' : (iLast : ℕ) + 1 ≠ (j : ℕ) := by dsimp [iLast]; omega
              have h3 : (iLast : ℕ) ≠ (j : ℕ) + 1 := fun h ↦ hjp (Fin.ext (by
                dsimp only [iLast] at h; dsimp only [iPrev]; omega))
              rw [ite_eq_right h1, ite_eq_right h2', ite_eq_right h3]
            have hA0 : A iLast j = 0 := by
              dsimp only [A]
              rw [linearA_apply]
              have h2' : (iLast : ℕ) + 1 ≠ (j : ℕ) := by dsimp [iLast]; omega
              have h3 : (j : ℕ) + 1 ≠ (iLast : ℕ) := fun h ↦ hjp (Fin.ext (by
                dsimp only [iLast] at h; dsimp only [iPrev]; omega))
              rw [ite_eq_right h2', ite_eq_right h3]
            change (linearA (m + 1) i0 j + S iLast j) -
                (linearA (m + 1) i0 j + A iLast j) = _
            rw [hS0, hA0, ite_eq_right hj0, ite_eq_right hjp, ite_eq_right hjl]
            ring
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Y, Matrix.single_apply,
      smul_eq_mul]
    have hni_p : i0 ≠ iPrev := by simp [i0, iPrev, Fin.ext_iff]; omega
    have hni_l : i0 ≠ iLast := by simp [i0, iLast, Fin.ext_iff]; omega
    have hpl : iPrev ≠ iLast := by simp [iPrev, iLast, Fin.ext_iff]; omega
    by_cases hi0 : i = i0
    · subst hi0
      have h := hrow0 j
      dsimp only [M] at h ⊢
      by_cases hj0 : j = i0
      · subst hj0; simp [hni_p.symm, hni_l.symm] at h ⊢; linarith
      · by_cases hjp : j = iPrev
        · subst hjp; simp [hj0, hpl.symm, Ne.symm hj0] at h ⊢; linarith
        · by_cases hjl : j = iLast
          · subst hjl; simp [hj0, hjp, hpl, Ne.symm hj0] at h ⊢; linarith
          · simp [hj0, hjp, hjl, Ne.symm hj0, Ne.symm hjp, Ne.symm hjl] at h ⊢; linarith
    · by_cases hj0 : j = i0
      · subst hj0
        have h := hrow0 i
        dsimp only [M] at h ⊢
        have hMsym : (X * S * Xᵀ) i i0 = (X * S * Xᵀ) i0 i :=
          (congrFun (congrFun hM_symm i) i0).symm
        have hSsym : S' i i0 = S' i0 i := (congrFun (congrFun hS'_symm i) i0).symm
        rw [hMsym, hSsym]
        by_cases hip : i = iPrev
        · subst hip; simp [hi0, hpl.symm, Ne.symm hi0] at h ⊢; linarith
        · by_cases hil : i = iLast
          · subst hil; simp [hi0, hip, hpl, Ne.symm hi0] at h ⊢; linarith
          · simp [hi0, hip, hil, Ne.symm hi0, Ne.symm hip, Ne.symm hil] at h ⊢; linarith
      · have hMij : (X * S * Xᵀ) i j = S i j := by
          rw [Matrix.mul_apply, Finset.sum_eq_single j]
          · rw [Matrix.transpose_apply, hX_row_ne hj0, ite_eq_left rfl, mul_one,
              Matrix.mul_apply, Finset.sum_eq_single i]
            · rw [hX_row_ne hi0, ite_eq_left rfl, one_mul]
            · intro l _ hl; rw [hX_row_ne hi0, ite_eq_right hl, zero_mul]
            · intro hi; exact absurd (Finset.mem_univ i) hi
          · intro l _ hl; rw [Matrix.transpose_apply, hX_row_ne hj0, ite_eq_right hl, mul_zero]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        have hXAij : (X * A * Xᵀ) i j = A i j := by
          rw [Matrix.mul_apply, Finset.sum_eq_single j]
          · rw [Matrix.transpose_apply, hX_row_ne hj0, ite_eq_left rfl, mul_one,
              Matrix.mul_apply, Finset.sum_eq_single i]
            · rw [hX_row_ne hi0, ite_eq_left rfl, one_mul]
            · intro l _ hl; rw [hX_row_ne hi0, ite_eq_right hl, zero_mul]
            · intro hi; exact absurd (Finset.mem_univ i) hi
          · intro l _ hl; rw [Matrix.transpose_apply, hX_row_ne hj0, ite_eq_right hl, mul_zero]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        have hS'ij : S' i j = S i j := by
          dsimp only [S', S]
          rw [quasiCartanCompanion_apply, quasiCartanCompanion_apply]
          by_cases hij : i = j
          · subst hij; simp
          · rw [ite_eq_right hij, ite_eq_right hij]
            by_cases hlt : i < j
            · rw [ite_eq_left hlt, ite_eq_left hlt, hXAij]
            · rw [ite_eq_right hlt, ite_eq_right hlt]
              have hs1 := congrFun (congrFun hXAX_skew i) j
              have hs2 := congrFun (congrFun (linearA_transpose_eq_neg (m + 1)) i) j
              simp only [Matrix.transpose_apply, Matrix.neg_apply] at hs1 hs2
              have hXAij' : (X * A * Xᵀ) i j = linearA (m + 1) i j := hXAij
              linarith
        dsimp only [M]
        rw [hMij, hS'ij]
        have hnot1 : ¬ (i0 = i ∧ iPrev = j) := fun ⟨h, _⟩ ↦ hi0 h.symm
        have hnot2 : ¬ (iPrev = i ∧ i0 = j) := fun ⟨_, h⟩ ↦ hj0 h.symm
        have hnot3 : ¬ (i0 = i ∧ iLast = j) := fun ⟨h, _⟩ ↦ hi0 h.symm
        have hnot4 : ¬ (iLast = i ∧ i0 = j) := fun ⟨_, h⟩ ↦ hj0 h.symm
        have hnot5 : ¬ (i0 = i ∧ i0 = j) := fun ⟨h, _⟩ ↦ hi0 h.symm
        simp [hnot1, hnot2, hnot3, hnot4, hnot5]
  have hdelta : deltaInvariant (X * A * Xᵀ) =
      ((M - (2 : ℤ) • Matrix.single i0 i0 (1 : ℤ)).det : ZMod 4) := by
    rw [deltaInvariant_def]
    change ((S'.det : ℤ) : ZMod 4) = _
    rw [← det_add_two_mul_zmod_four (quasiCartanCompanion_transpose _) hY_symm hY_diag, hM_eq]
  have hdet_sub : (M - (2 : ℤ) • Matrix.single i0 i0 (1 : ℤ)).det =
      M.det - 2 * (M.submatrix Fin.succ Fin.succ).det := by
    let M' := M - (2 : ℤ) • Matrix.single i0 i0 (1 : ℤ)
    have hM'00 : M' 0 0 = M 0 0 - 2 := by
      simp [M', i0, Matrix.sub_apply]
    have hM'0s : ∀ j : Fin m, M' 0 j.succ = M 0 j.succ := fun j ↦ by
      simp [M', i0, Matrix.sub_apply, (Fin.succ_ne_zero j).symm]
    have hM'sub : ∀ j : Fin (m + 1),
        M'.submatrix Fin.succ j.succAbove = M.submatrix Fin.succ j.succAbove := fun j ↦ by
      ext a b
      simp [M', i0, Matrix.submatrix_apply, Matrix.sub_apply, (Fin.succ_ne_zero a).symm]
    rw [Matrix.det_succ_row_zero M', Matrix.det_succ_row_zero M, Fin.sum_univ_succ,
      Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, Fin.val_succ, pow_add,
      pow_one]
    have hM'sub0 : M'.submatrix Fin.succ Fin.succ = M.submatrix Fin.succ Fin.succ := by
      simpa [Fin.succAbove_zero] using hM'sub 0
    rw [hM'00, hM'sub0]
    have htail : (∑ x : Fin m, (-1 : ℤ) ^ (x : ℕ) * -1 * M' 0 x.succ *
        (M'.submatrix Fin.succ x.succ.succAbove).det) =
        ∑ x : Fin m, (-1 : ℤ) ^ (x : ℕ) * -1 * M 0 x.succ *
          (M.submatrix Fin.succ x.succ.succAbove).det := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [hM'0s x, hM'sub x.succ]
    rw [htail]
    ring
  have hM_det : M.det = ((m + 1 : ℕ) : ℤ) + 1 := by
    dsimp only [M]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, shearX_det_eq_one (m + 1), one_mul,
      mul_one]
    exact det_quasiCartanCompanion_linearA (m + 1)
  have hMsub_det : (M.submatrix Fin.succ Fin.succ).det = ((m + 1 : ℕ) : ℤ) := by
    rw [hM_sub, det_tridiagonal_two_one]
    omega
  have hsub_val : ((M - (2 : ℤ) • Matrix.single i0 i0 (1 : ℤ)).det : ZMod 4) =
      ((1 - ((m + 1 : ℕ) : ℤ)) : ZMod 4) := by
    rw [hdet_sub, hM_det, hMsub_det]
    have heq : ((m + 1 : ℕ) : ℤ) + 1 - 2 * ((m + 1 : ℕ) : ℤ) = 1 - ((m + 1 : ℕ) : ℤ) := by ring
    rw [heq, Int.cast_sub, Int.cast_one, Int.cast_natCast]
  exact hdelta.trans hsub_val

/-- Modulo-`4` values of `deltaInvariant (shearX n * linearA n * (shearX n)ᵀ)` for `n ≥ 3`:
`2` when `n % 4 = 3` and `0` when `n % 4 = 1`. -/
theorem deltaInvariant_shearX_conj_linearA_of_odd {n : ℕ} (hn : 3 ≤ n) :
    (n % 4 = 3 → deltaInvariant (shearX n * linearA n * (shearX n)ᵀ) = 2) ∧
      (n % 4 = 1 → deltaInvariant (shearX n * linearA n * (shearX n)ᵀ) = 0) := by
  rw [deltaInvariant_shearX_conj_linearA hn]
  constructor <;> intro hmod
  · have hmul : (n : ℤ) = 4 * ((n / 4 : ℕ) : ℤ) + 3 := by omega
    rw [hmul]
    push_cast
    change 1 - ((0 : ZMod 4) * ((n / 4 : ℕ) : ZMod 4) + 3) = 2
    rw [zero_mul, zero_add]
    decide
  · have hmul : (n : ℤ) = 4 * ((n / 4 : ℕ) : ℤ) + 1 := by omega
    rw [hmul]
    push_cast
    change 1 - ((0 : ZMod 4) * ((n / 4 : ℕ) : ZMod 4) + 1) = 0
    rw [zero_mul, zero_add]
    decide

/-- For every odd `n ≥ 3`, there exist skew-symmetric integer matrices `B, B' : Matrix (Fin n)
(Fin n) ℤ` that are congruent over `ℤ` yet have distinct `δ`-invariants (`δ(B) ≠ δ(B')`), and
hence are not mutation equivalent. -/
theorem prop_not_cong {n : ℕ} (hn3 : 3 ≤ n) (hn_odd : Odd n) :
    ∃ B B' : Matrix (Fin n) (Fin n) ℤ,
      Bᵀ = -B ∧ B'ᵀ = -B' ∧ CongruentOverZ B B' ∧ deltaInvariant B ≠ deltaInvariant B' ∧
        ¬ MutationEquiv B B' := by
  let B := linearA n
  let X := shearX n
  let B' := X * B * Xᵀ
  have hB : Bᵀ = -B := linearA_transpose_eq_neg n
  have hB' : B'ᵀ = -B' := by
    dsimp only [B']
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hB]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  have hXunit : IsUnit X.det := (shearX_det_eq_one n).symm ▸ isUnit_one
  have hne : deltaInvariant B ≠ deltaInvariant B' := by
    dsimp only [B, B', X]
    rw [deltaInvariant_linearA, deltaInvariant_shearX_conj_linearA hn3]
    intro heq
    have hzero : ((2 * (n : ℤ)) : ZMod 4) = 0 := by
      calc ((2 * (n : ℤ)) : ZMod 4) = ((n : ℤ) + 1 : ZMod 4) - (1 - (n : ℤ) : ZMod 4) := by
            push_cast; ring
        _ = 0 := sub_eq_zero.mpr heq
    obtain ⟨k, rfl⟩ := hn_odd
    have h4 : ((4 * (k : ℤ) + 2 : ℤ) : ZMod 4) = 0 := by
      have hrew : (4 * (k : ℤ) + 2 : ℤ) = 2 * ((2 * k + 1 : ℕ) : ℤ) := by push_cast; ring
      have hcast : ((4 * (k : ℤ) + 2 : ℤ) : ZMod 4) =
          ((2 * ((2 * k + 1 : ℕ) : ℤ) : ℤ) : ZMod 4) :=
        congrArg (Int.castRingHom (ZMod 4)) hrew
      exact hcast.trans (by simpa [Int.cast_mul, Int.cast_natCast] using hzero)
    have h4' : (2 : ZMod 4) = 0 := by
      rw [Int.cast_add, Int.cast_mul, Int.cast_natCast] at h4
      rwa [show ((4 : ℤ) : ZMod 4) = 0 by decide, zero_mul, zero_add] at h4
    exact absurd h4' (by decide)
  refine ⟨B, B', hB, hB', (congruentOverZ_iff).mpr ⟨X, hXunit, rfl⟩, hne, fun hmut ↦ ?_⟩
  exact hne (deltaInvariant_eq_of_mutationEquiv hB hmut).symm

end AllOddSizes

end Papers.arxiv_2311_03601
