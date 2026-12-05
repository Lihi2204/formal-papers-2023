module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Azimi, Mohammad Farrokhi Derakhshandeh
   Ghouchan, "Explicit formulas for matrices associated to ladder, circular ladder, and Mobius
   ladder graphs", arXiv:2306.10497, https://arxiv.org/abs/2306.10497v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_10497.Sequences
public import Papers.arxiv_2306_10497.Graphs
public import Papers.arxiv_2306_10497.LadderSpanningTrees
public import Papers.arxiv_2306_10497.CircularLadder

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Spanning Trees of Circular Ladder Graphs `CL_n` and Spoke Contractions `CL_n / f_i`

This module formalizes the spanning-tree formulas of Section 4 (`Circular ladder graph`) of
Azimi and Farrokhi Derakhshandeh Ghouchan, *Explicit formulas for matrices associated to ladder,
circular ladder, and Mobius ladder graphs* (`arXiv:2306.10497`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* Circulant & corner-updated tridiagonal determinants:
  `cycleShiftMatrix`, `cycleStepLap`, `det_cycleStepLap_add_inv_card`,
  `cornerUpdateMatrix`, `det_tridiagFour_add_corner`, `det_cycleStepLap_add_two_one`.
* Circular-ladder spanning trees (`main.tex:483-493`):
  `boolSumDiff_conj_circularLadderQ`, `circularLadder_spanningTreeCount_real`,
  `two_mul_circularLadder_spanningTreeCount`, `circularLadder_spanningTreeCount`,
  `circularLadderSimple_spanningTreeCount`, `boxProd_cycleGraph_two_spanningTreeCount`.
* Spoke-contraction spanning trees (`main.tex:460-481`):
  `circularLadder_contract_spoke_spanningTreeCount_real`,
  `circularLadder_contract_spoke_spanningTreeCount`.
* Odd/even ladder-ratio corollaries (`main.tex:563-575`):
  `circularLadder_spanningTreeCount_odd`, `circularLadderSimple_spanningTreeCount_odd`,
  `circularLadder_spanningTreeCount_even`, `circularLadderSimple_spanningTreeCount_even`.

## Source correspondence

* `main.tex` (Section 4, `arXiv:2306.10497`):
  * Theorem `\label{circular ladder / f: spanning trees}` (`main.tex:460-481`):
    `circularLadder_contract_spoke_spanningTreeCount_real`,
    `circularLadder_contract_spoke_spanningTreeCount`.
  * Theorem `\label{circular ladder: spanning trees}` (`main.tex:483-493`):
    `circularLadder_spanningTreeCount_real`, `two_mul_circularLadder_spanningTreeCount`,
    `circularLadder_spanningTreeCount`, `circularLadderSimple_spanningTreeCount`,
    `boxProd_cycleGraph_two_spanningTreeCount`.
  * Corollary (`main.tex:563-575`):
    `circularLadder_spanningTreeCount_odd`, `circularLadderSimple_spanningTreeCount_odd`,
    `circularLadder_spanningTreeCount_even`, `circularLadderSimple_spanningTreeCount_even`.

## Formalization Notes

None for the theorem statements formalized in this module. In the prose proofs of `main.tex`,
`main.tex:490` prints `(1/2) * n * (a_{n+1} - a_n - 2)` for `(1/2) * n * (a_{n+1} + a_n - 2)`
in the proof of Theorem `\label{circular ladder: spanning trees}`, and `main.tex:573` prints
`s_{k+1} - s_k` for the even denominator `s_{k+1} - s_{k-1}`.
-/

public section

namespace Papers.arxiv_2306_10497

open ElectricalNetwork Matrix SimpleGraph
open scoped BigOperators Graph

/-! ### 1. Circulant Cycle Step Laplacian and Corner-Updated Tridiagonal Determinants -/

section CirculantAndCorner

/-- Forward cyclic shift matrix on `Fin n`, with `(i, j)` entry `1` when `j ≡ i + 1 (mod n)`
and `0` otherwise. -/
def cycleShiftMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if j.1 = (i.1 + 1) % n then 1 else 0

/-- Definitional formula for `cycleShiftMatrix`. -/
theorem cycleShiftMatrix_def (n : ℕ) :
    cycleShiftMatrix n = Matrix.of fun i j ↦ if j.1 = (i.1 + 1) % n then 1 else 0 := by rfl

/-- Entrywise formula for `cycleShiftMatrix`. -/
@[simp]
theorem cycleShiftMatrix_apply (n : ℕ) (i j : Fin n) :
    cycleShiftMatrix n i j = if j.1 = (i.1 + 1) % n then 1 else 0 := by rfl

/-- Cyclic step Laplacian `2 I_n - C - Cᵀ` on `Fin n` (matching `(cycleGraph n).lapMatrix ℝ`
for `n ≥ 3`, `[[2, -2], [-2, 2]]` for `n = 2`, and `[[0]]` for `n = 1`). -/
def cycleStepLap (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  (2 : ℝ) • 1 - cycleShiftMatrix n - (cycleShiftMatrix n)ᵀ

/-- Definitional formula for `cycleStepLap`. -/
theorem cycleStepLap_def (n : ℕ) :
    cycleStepLap n = (2 : ℝ) • 1 - cycleShiftMatrix n - (cycleShiftMatrix n)ᵀ := by rfl

/-- Entrywise formula for `cycleStepLap`. -/
@[simp]
theorem cycleStepLap_apply (n : ℕ) (i j : Fin n) :
    cycleStepLap n i j =
      (if i = j then (2 : ℝ) else 0) -
        (if j.1 = (i.1 + 1) % n then (1 : ℝ) else 0) -
        (if i.1 = (j.1 + 1) % n then (1 : ℝ) else 0) := by
  simp [cycleStepLap_def, Matrix.one_apply]

private lemma cycleShiftMatrix_transpose_mul_self {n : ℕ} (hn : 1 ≤ n) :
    (cycleShiftMatrix n)ᵀ * cycleShiftMatrix n = 1 := by
  have : NeZero n := ⟨by omega⟩
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hmod : ∀ a b : Fin n, a.1 = (b.1 + 1) % n ↔ b = a - 1 := fun a b ↦ by
    have hsucc : (b + 1).val = (b.1 + 1) % n := by simp [Fin.val_add]
    rw [← hsucc, ← Fin.ext_iff]
    exact ⟨fun h ↦ eq_sub_of_add_eq h.symm, fun h ↦ by rw [h, sub_add_cancel]⟩
  simp_rw [Matrix.transpose_apply, cycleShiftMatrix_apply, hmod]
  rw [Finset.sum_eq_single (i - 1)
    (fun k _ hk ↦ by simp [hk])
    (fun hm ↦ absurd (Finset.mem_univ _) hm)]
  simp only [↓reduceIte, one_mul, eq_comm (a := i - 1)]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : i - 1 ≠ j - 1 := fun h ↦
      hij (by rw [← sub_add_cancel i 1, ← sub_add_cancel j 1, h])
    simp [hij, hne, eq_comm]

private lemma cycleStepLap_row_sum {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    ∑ j : Fin n, cycleStepLap n i j = 0 := by
  have : NeZero n := ⟨by omega⟩
  have hmod : ∀ a b : Fin n, b.1 = (a.1 + 1) % n ↔ b = a + 1 := fun a b ↦ by
    have hsucc : (a + 1).val = (a.1 + 1) % n := by simp [Fin.val_add]
    rw [← hsucc, Fin.ext_iff]
  have hmod' : ∀ a b : Fin n, a.1 = (b.1 + 1) % n ↔ b = a - 1 := fun a b ↦ by
    have hsucc : (b + 1).val = (b.1 + 1) % n := by simp [Fin.val_add]
    rw [← hsucc, ← Fin.ext_iff]
    exact ⟨fun h ↦ eq_sub_of_add_eq h.symm, fun h ↦ by rw [h, sub_add_cancel]⟩
  have hrow : ∀ j : Fin n, cycleStepLap n i j =
      (if i = j then (2 : ℝ) else 0) - (if j = i + 1 then 1 else 0) -
        (if j = i - 1 then 1 else 0) := fun j ↦ by
    simp only [cycleStepLap_apply, hmod i j, hmod' i j]
  simp_rw [hrow, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq,
    Finset.mem_univ]
  norm_num

private lemma cycleStepLap_col_sum {n : ℕ} (hn : 1 ≤ n) (j : Fin n) :
    ∑ i : Fin n, cycleStepLap n i j = 0 := by
  have hsym : ∀ i : Fin n, cycleStepLap n i j = cycleStepLap n j i := fun i ↦ by
    simp only [cycleStepLap_apply, eq_comm]; ring
  simp_rw [hsym]
  exact cycleStepLap_row_sum hn j

private lemma cycleStepLap_submatrix_succ (m : ℕ) :
    (cycleStepLap (m + 1)).submatrix Fin.succ Fin.succ = tridiagMatrix m 2 2 := by
  ext i j
  simp only [Matrix.submatrix_apply, cycleStepLap_apply, tridiagMatrix_apply, Fin.succ_inj,
    Fin.val_succ]
  have hi : i.1 < m := i.isLt
  have hj : j.1 < m := j.isLt
  have hmod1 : (j.1 + 1 = (i.1 + 1 + 1) % (m + 1)) ↔ i.1 + 1 = j.1 := by
    by_cases hlt : i.1 + 2 < m + 1
    · rw [show i.1 + 1 + 1 = i.1 + 2 by omega, Nat.mod_eq_of_lt hlt]; omega
    · have heq : i.1 + 1 + 1 = m + 1 := by omega
      rw [heq, Nat.mod_self]; constructor <;> intro h <;> omega
  have hmod2 : (i.1 + 1 = (j.1 + 1 + 1) % (m + 1)) ↔ j.1 + 1 = i.1 := by
    by_cases hlt : j.1 + 2 < m + 1
    · rw [show j.1 + 1 + 1 = j.1 + 2 by omega, Nat.mod_eq_of_lt hlt]; omega
    · have heq : j.1 + 1 + 1 = m + 1 := by omega
      rw [heq, Nat.mod_self]; constructor <;> intro h <;> omega
  simp_rw [hmod1, hmod2]
  by_cases hij : i = j
  · subst hij; simp
  · simp only [hij, ↓reduceIte, zero_sub]
    by_cases h1 : i.1 + 1 = j.1 <;> by_cases h2 : j.1 + 1 = i.1
    · exfalso; omega
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]

/-- Determinant of the rank-one-shifted cyclic step Laplacian: for all `1 ≤ n`,
`det (cycleStepLap n + n⁻¹ J_n) = n ^ 2`. -/
theorem det_cycleStepLap_add_inv_card {n : ℕ} (hn : 1 ≤ n) :
    (cycleStepLap n + Matrix.of fun _ _ : Fin n ↦ (n : ℝ)⁻¹).det = (n : ℝ) ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let v₀ : Fin (m + 1) := 0
  have hJ : (Matrix.of fun _ _ : Fin (m + 1) ↦ ((m + 1 : ℕ) : ℝ)⁻¹) =
      (Fintype.card (Fin (m + 1)) : ℝ)⁻¹ • allOnesMatrix (Fin (m + 1)) := by
    ext i j; simp [allOnesMatrix_apply]
  rw [hJ, det_add_inv_card_allOnes_eq_card_mul_reduced v₀ (cycleStepLap (m + 1))
    (cycleStepLap_col_sum (by omega)) (cycleStepLap_row_sum (by omega))]
  let eSub : Fin m ≃ {v : Fin (m + 1) // v ≠ v₀} :=
    ⟨fun k ↦ ⟨k.succ, Fin.succ_ne_zero k⟩, fun v ↦ v.1.pred v.2,
     fun k ↦ Fin.pred_succ k, fun v ↦ Subtype.ext (Fin.succ_pred v.1 v.2)⟩
  have hsub : ((cycleStepLap (m + 1)).submatrix (Subtype.val : {v : Fin (m + 1) // v ≠ v₀} → _)
      Subtype.val).submatrix eSub eSub =
      (cycleStepLap (m + 1)).submatrix Fin.succ Fin.succ := by
    ext i j; rfl
  rw [← Matrix.det_submatrix_equiv_self eSub, hsub, cycleStepLap_submatrix_succ, det_tridiagTwo,
    Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  ring

/-- Corner perturbation matrix on `Fin n` putting `c` at entries `(0, n - 1)` and `(n - 1, 0)`. -/
def cornerUpdateMatrix (n : ℕ) (c : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if (i.1 = 0 ∧ j.1 + 1 = n) ∨ (i.1 + 1 = n ∧ j.1 = 0) then c else 0

/-- Definitional formula for `cornerUpdateMatrix`. -/
theorem cornerUpdateMatrix_def (n : ℕ) (c : ℝ) :
    cornerUpdateMatrix n c = Matrix.of fun i j ↦
      if (i.1 = 0 ∧ j.1 + 1 = n) ∨ (i.1 + 1 = n ∧ j.1 = 0) then c else 0 := by rfl

/-- Entrywise formula for `cornerUpdateMatrix`. -/
@[simp]
theorem cornerUpdateMatrix_apply (n : ℕ) (c : ℝ) (i j : Fin n) :
    cornerUpdateMatrix n c i j =
      if (i.1 = 0 ∧ j.1 + 1 = n) ∨ (i.1 + 1 = n ∧ j.1 = 0) then c else 0 := by rfl

private lemma det_tridiagFour_updateRow_zero_last (m : ℕ) :
    ((tridiagMatrix (m + 2) 4 4).updateRow 0 (Pi.single (Fin.last (m + 1)) (1 : ℝ))).det = 1 := by
  let T := tridiagMatrix (m + 2) 4 4
  let eLast : Fin (m + 2) → ℝ := Pi.single (Fin.last (m + 1)) 1
  rw [Matrix.det_succ_row_zero]
  rw [Finset.sum_eq_single (Fin.last (m + 1))
    (fun j _ hj ↦ by simp [Matrix.updateRow_self, hj])
    (fun hm ↦ absurd (Finset.mem_univ _) hm)]
  have hsub : ((T.updateRow 0 eLast).submatrix Fin.succ (Fin.last (m + 1)).succAbove) =
      T.submatrix Fin.succ Fin.castSucc := by
    ext i j
    simp only [Matrix.submatrix_apply, Fin.succAbove_last]
    rw [Matrix.updateRow_ne (Fin.succ_ne_zero i)]
  have htri : (T.submatrix Fin.succ Fin.castSucc).IsUpperTriangular := by
    intro i j hij
    change T i.succ j.castSucc = 0
    have hlt : j.1 < i.1 := hij
    have hne : i.succ ≠ j.castSucc := by
      intro h; have hv := congrArg Fin.val h; simp at hv; omega
    simp only [T, tridiagMatrix_apply, hne, ↓reduceIte, Fin.val_succ, Fin.val_castSucc]
    split_ifs with h
    · exfalso; omega
    · rfl
  have hdiag : ∀ i : Fin (m + 1), (T.submatrix Fin.succ Fin.castSucc) i i = -1 := fun i ↦ by
    change T i.succ i.castSucc = -1
    have hne : i.succ ≠ i.castSucc := by
      intro h; have hv := congrArg Fin.val h; simp at hv
    simp [T, tridiagMatrix_apply, hne]
  rw [Matrix.updateRow_self, Pi.single_eq_same, mul_one, hsub,
    Matrix.det_of_isUpperTriangular htri]
  simp only [Fin.val_last, hdiag, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← mul_pow]; norm_num

private lemma det_tridiagFour_updateRow_last_zero (m : ℕ) :
    ((tridiagMatrix (m + 2) 4 4).updateRow (Fin.last (m + 1)) (Pi.single 0 (1 : ℝ))).det = 1 := by
  let T := tridiagMatrix (m + 2) 4 4
  let eZero : Fin (m + 2) → ℝ := Pi.single 0 1
  let eLast : Fin (m + 2) → ℝ := Pi.single (Fin.last (m + 1)) 1
  have hT_rev : T.submatrix Fin.revPerm Fin.revPerm = T := by
    ext i j
    simp only [T, Matrix.submatrix_apply, tridiagMatrix_apply, Equiv.apply_eq_iff_eq]
    have hi := i.isLt; have hj := j.isLt
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ↓reduceIte, Fin.revPerm_apply, Fin.val_rev]
      split_ifs <;> first | rfl | (exfalso; omega)
  have hsub : (T.updateRow (Fin.last (m + 1)) eZero).submatrix Fin.revPerm Fin.revPerm =
      T.updateRow 0 eLast := by
    ext i j
    simp only [Matrix.submatrix_apply]
    by_cases hi0 : i = 0
    · subst hi0
      have hrev0 : Fin.revPerm (0 : Fin (m + 2)) = Fin.last (m + 1) := by
        ext; simp
      rw [hrev0, Matrix.updateRow_self, Matrix.updateRow_self]
      simp only [eZero, eLast, Pi.single_apply, Fin.ext_iff, Fin.revPerm_apply, Fin.val_rev,
        Fin.val_zero, Fin.val_last]
      have hj := j.isLt
      split_ifs <;> first | rfl | (exfalso; omega)
    · have hne : Fin.revPerm i ≠ Fin.last (m + 1) := fun h ↦
        hi0 (Fin.revPerm.injective (h.trans (by ext; simp)))
      rw [Matrix.updateRow_ne hne, Matrix.updateRow_ne hi0]
      exact congrFun (congrFun hT_rev i) j
  rw [← Matrix.det_submatrix_equiv_self Fin.revPerm, hsub]
  exact det_tridiagFour_updateRow_zero_last m

private lemma det_tridiagFour_updateRow_corners (m : ℕ) :
    (((tridiagMatrix (m + 2) 4 4).updateRow (Fin.last (m + 1)) (Pi.single 0 (1 : ℝ))).updateRow
      0 (Pi.single (Fin.last (m + 1)) (1 : ℝ))).det = -(seqS (m + 1) : ℝ) := by
  let T := tridiagMatrix (m + 2) 4 4
  let eZero : Fin (m + 2) → ℝ := Pi.single 0 1
  let eLast : Fin (m + 2) → ℝ := Pi.single (Fin.last (m + 1)) 1
  let B := (T.updateRow (Fin.last (m + 1)) eZero).updateRow 0 eLast
  change B.det = _
  rw [Matrix.det_succ_row_zero]
  rw [Finset.sum_eq_single (Fin.last (m + 1))
    (fun j _ hj ↦ by simp [B, Matrix.updateRow_self, eLast, hj])
    (fun hm ↦ absurd (Finset.mem_univ _) hm)]
  dsimp only [B, eLast]
  rw [Matrix.updateRow_self, Pi.single_eq_same, mul_one, Fin.val_last]
  let C : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    B.submatrix Fin.succ (Fin.last (m + 1)).succAbove
  change (-1 : ℝ) ^ (m + 1) * C.det = _
  rw [Matrix.det_succ_row C (Fin.last m)]
  have hC_last : ∀ j : Fin (m + 1), C (Fin.last m) j = if j = 0 then (1 : ℝ) else 0 := fun j ↦ by
    simp only [C, B, Matrix.submatrix_apply, Fin.succ_last, Fin.succAbove_last]
    have hne : (0 : Fin (m + 2)) ≠ Fin.last (m + 1) := by simp [Fin.ext_iff]
    rw [Matrix.updateRow_ne hne.symm, Matrix.updateRow_self]
    by_cases hj : j = 0
    · subst hj; simp [eZero]
    · simp [eZero, hj]
  rw [Finset.sum_eq_single 0
    (fun j _ hj ↦ by simp [hC_last j, hj])
    (fun hm ↦ absurd (Finset.mem_univ _) hm)]
  rw [hC_last 0, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one, Fin.val_last,
    Fin.val_zero, add_zero]
  have hsub : C.submatrix (Fin.last m).succAbove (0 : Fin (m + 1)).succAbove =
      tridiagMatrix m 4 4 := by
    ext i j
    simp only [C, B, Matrix.submatrix_apply, Fin.succAbove_last, Fin.succAbove_zero]
    have h0 : (Fin.castSucc i).succ ≠ (0 : Fin (m + 2)) := Fin.succ_ne_zero _
    have hlast : (Fin.castSucc i).succ ≠ Fin.last (m + 1) := by
      intro h; have hv := congrArg Fin.val h
      simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_last] at hv
      have := i.isLt; omega
    rw [Matrix.updateRow_ne h0, Matrix.updateRow_ne hlast]
    clear h0 hlast
    simp only [T, tridiagMatrix_apply, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
    split_ifs <;> first | rfl | (exfalso; omega)
  rw [hsub, det_tridiagFour m, ← mul_assoc, ← pow_add, show m + 1 + m = 2 * m + 1 by omega,
    pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one, neg_one_mul]

/-- Determinant of `tridiagMatrix n 4 4 + cornerUpdateMatrix n c` for all `2 ≤ n` and `c : ℝ`:
`det = s_{n + 1} + 2 c - c^2 s_{n - 1}`. -/
theorem det_tridiagFour_add_corner {n : ℕ} (hn : 2 ≤ n) (c : ℝ) :
    (tridiagMatrix n 4 4 + cornerUpdateMatrix n c).det =
      (seqS (n + 1) : ℝ) + 2 * c - c ^ 2 * (seqS (n - 1) : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let T := tridiagMatrix (m + 2) 4 4
  let eZero : Fin (m + 2) → ℝ := Pi.single 0 1
  let eLast : Fin (m + 2) → ℝ := Pi.single (Fin.last (m + 1)) 1
  let A := T.updateRow 0 (T 0 + c • eLast)
  have h0_ne : (0 : Fin (m + 2)) ≠ Fin.last (m + 1) := by simp [Fin.ext_iff]
  have hmat : T + cornerUpdateMatrix (m + 2) c =
      A.updateRow (Fin.last (m + 1)) (T (Fin.last (m + 1)) + c • eZero) := by
    ext i j
    simp only [Matrix.add_apply, cornerUpdateMatrix_apply]
    by_cases hi0 : i = 0
    · subst hi0
      dsimp only [A]
      rw [Matrix.updateRow_ne h0_ne, Matrix.updateRow_self]
      by_cases hj : j = Fin.last (m + 1)
      · subst hj; simp [eLast]
      · have hfalse : ¬ (((0 : Fin (m + 2)).1 = 0 ∧ j.1 + 1 = m + 2) ∨
            ((0 : Fin (m + 2)).1 + 1 = m + 2 ∧ j.1 = 0)) := fun h ↦
          hj (Fin.ext (by
            simp only [Fin.val_last]
            rcases h with ⟨_, h⟩ | ⟨h, _⟩
            · omega
            · simp only [Fin.val_zero] at h; omega))
        dsimp only [eLast]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hfalse), add_zero, Pi.add_apply,
          Pi.smul_apply, Pi.single_eq_of_ne hj, smul_zero, add_zero]
    · by_cases hil : i = Fin.last (m + 1)
      · subst hil
        dsimp only [A]
        rw [Matrix.updateRow_self]
        by_cases hj : j = 0
        · subst hj; simp [eZero]
        · have hfalse : ¬ (((Fin.last (m + 1) : Fin (m + 2)).1 = 0 ∧ j.1 + 1 = m + 2) ∨
              ((Fin.last (m + 1) : Fin (m + 2)).1 + 1 = m + 2 ∧ j.1 = 0)) := fun h ↦
            hj (Fin.ext (by
              simp only [Fin.val_zero]
              rcases h with ⟨h, _⟩ | ⟨_, h⟩
              · simp only [Fin.val_last] at h; omega
              · omega))
          dsimp only [eZero]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hfalse), add_zero, Pi.add_apply,
            Pi.smul_apply, Pi.single_eq_of_ne hj, smul_zero, add_zero]
      · dsimp only [A]
        rw [Matrix.updateRow_ne hil, Matrix.updateRow_ne hi0]
        have hfalse : ¬ ((i.1 = 0 ∧ j.1 + 1 = m + 2) ∨ (i.1 + 1 = m + 2 ∧ j.1 = 0)) := by
          rintro (⟨h1, _⟩ | ⟨h1, _⟩)
          · exact hi0 (Fin.ext h1)
          · exact hil (Fin.ext (by simp; omega))
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hfalse), add_zero]
  have hA_last : A.updateRow (Fin.last (m + 1)) (T (Fin.last (m + 1))) = A := by
    have hrow : T (Fin.last (m + 1)) = A (Fin.last (m + 1)) := by
      dsimp only [A]; rw [Matrix.updateRow_ne h0_ne.symm]
    rw [hrow, Matrix.updateRow_eq_self]
  have hA_zero : A.updateRow (Fin.last (m + 1)) eZero =
      (T.updateRow (Fin.last (m + 1)) eZero).updateRow 0 (T 0 + c • eLast) := by
    ext i j
    dsimp only [A]
    by_cases hi0 : i = 0
    · subst hi0; rw [Matrix.updateRow_ne h0_ne, Matrix.updateRow_self, Matrix.updateRow_self]
    · by_cases hil : i = Fin.last (m + 1)
      · subst hil
        rw [Matrix.updateRow_self, Matrix.updateRow_ne h0_ne.symm, Matrix.updateRow_self]
      · rw [Matrix.updateRow_ne hil, Matrix.updateRow_ne hi0, Matrix.updateRow_ne hi0,
          Matrix.updateRow_ne hil]
  have hTz : (T.updateRow (Fin.last (m + 1)) eZero).updateRow 0 (T 0) =
      T.updateRow (Fin.last (m + 1)) eZero := by
    have hrow : T 0 = (T.updateRow (Fin.last (m + 1)) eZero) 0 := by
      rw [Matrix.updateRow_ne h0_ne]
    rw [hrow, Matrix.updateRow_eq_self]
  have hA_det : A.det = T.det + c := by
    dsimp only [A, T, eLast]
    rw [Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self,
      det_tridiagFour_updateRow_zero_last, mul_one]
  have hAz_det : (A.updateRow (Fin.last (m + 1)) eZero).det = 1 - c * (seqS (m + 1) : ℝ) := by
    rw [hA_zero, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, hTz,
      det_tridiagFour_updateRow_last_zero, det_tridiagFour_updateRow_corners]
    ring
  rw [hmat, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, hA_last, hA_det, hAz_det,
    det_tridiagFour (m + 2)]
  have hsub_n : m + 2 - 1 = m + 1 := by omega
  have hadd_n : m + 2 + 1 = m + 3 := by omega
  rw [hsub_n, hadd_n]
  ring

/-- Determinant of `cycleStepLap n + 2 I_n` for all `1 ≤ n`:
`det (cycleStepLap n + 2 • 1) = a_{n + 1} + a_n - 2`. -/
theorem det_cycleStepLap_add_two_one {n : ℕ} (hn : 1 ≤ n) :
    (cycleStepLap n + (2 : ℝ) • 1).det = ((seqA (n + 1) + seqA n - 2 : ℤ) : ℝ) := by
  obtain rfl | hn2 : n = 1 ∨ 2 ≤ n := by omega
  · rw [Matrix.det_unique (cycleStepLap 1 + (2 : ℝ) • 1)]
    simp [seqA_two, seqA_one]
    norm_num
  · have hmat : cycleStepLap n + (2 : ℝ) • 1 =
        tridiagMatrix n 4 4 + cornerUpdateMatrix n (-1) := by
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        cycleStepLap_apply, tridiagMatrix_apply, cornerUpdateMatrix_apply]
      have hi := i.isLt; have hj := j.isLt
      by_cases hij : i = j
      · subst hij
        have hm : i.1 ≠ (i.1 + 1) % n := by
          by_cases hlt : i.1 + 1 < n
          · rw [Nat.mod_eq_of_lt hlt]; omega
          · rw [show i.1 + 1 = n by omega, Nat.mod_self]; omega
        have hc : ¬ ((i.1 = 0 ∧ i.1 + 1 = n) ∨ (i.1 + 1 = n ∧ i.1 = 0)) := by omega
        simp [hm, hc]; norm_num
      · simp only [hij, ↓reduceIte, mul_zero, add_zero, zero_sub]
        have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
        by_cases hi1 : i.1 + 1 < n <;> by_cases hj1 : j.1 + 1 < n
        · rw [Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hj1]
          split_ifs <;> norm_num <;> omega
        · rw [Nat.mod_eq_of_lt hi1, show j.1 + 1 = n by omega, Nat.mod_self]
          split_ifs <;> norm_num <;> omega
        · rw [Nat.mod_eq_of_lt hj1, show i.1 + 1 = n by omega, Nat.mod_self]
          split_ifs <;> norm_num <;> omega
        · rw [show i.1 + 1 = n by omega, show j.1 + 1 = n by omega, Nat.mod_self]
          split_ifs <;> norm_num <;> omega
    rw [hmat, det_tridiagFour_add_corner hn2 (-1)]
    have hs1 := seqS_succ n
    have hs0 := seqS_succ (n - 1)
    rw [show n - 1 + 1 = n by omega] at hs0
    exact_mod_cast (by linarith :
      seqS (n + 1) + 2 * (-1) - (-1) ^ 2 * seqS (n - 1) = seqA (n + 1) + seqA n - 2)

end CirculantAndCorner

/-! ### 2. Spanning Trees of `CL_n` -/

section CircularLadderSpanningTrees

private lemma circularLadderQ_mul_sumDiff_entries {n : ℕ} (hn : 1 ≤ n) :
    let B : Matrix (Fin n) (Fin n) ℝ := 1 - (cycleShiftMatrix n)ᵀ
    (∀ i k, (boolSumDiffMatrix n * circularLadderQ n) (.inl i) (.inl k) = 0) ∧
      (∀ i k, (boolSumDiffMatrix n * circularLadderQ n) (.inl i) (.inr (.inl k)) = B i k) ∧
      (∀ i k, (boolSumDiffMatrix n * circularLadderQ n) (.inl i) (.inr (.inr k)) = B i k) ∧
      (∀ i k, (boolSumDiffMatrix n * circularLadderQ n) (.inr i) (.inl k) =
        if i = k then 2 else 0) ∧
      (∀ i k, (boolSumDiffMatrix n * circularLadderQ n) (.inr i) (.inr (.inl k)) = B i k) ∧
      (∀ i k, (boolSumDiffMatrix n * circularLadderQ n) (.inr i) (.inr (.inr k)) = -B i k) := by
  have : NeZero n := ⟨by omega⟩
  have hB : ∀ i k : Fin n, ((1 : Matrix (Fin n) (Fin n) ℝ) - (cycleShiftMatrix n)ᵀ) i k =
      (if i = k then (1 : ℝ) else 0) - if i.1 = (k.1 + 1) % n then 1 else 0 := fun i k ↦ by
    simp [Matrix.one_apply]
  have hsum_inl : ∀ (i : Fin n) (e : CircularLadderEdge n),
      (boolSumDiffMatrix n * circularLadderQ n) (.inl i) e =
        circularLadderQ n (i, true) e + circularLadderQ n (i, false) e := fun i e ↦ by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i
      (fun k _ hk ↦ by
        simp only [Fintype.sum_bool, boolSumDiffMatrix_apply_inl, hk, ↓reduceIte, zero_mul,
          add_zero])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    simp only [Fintype.sum_bool, boolSumDiffMatrix_apply_inl, ↓reduceIte, one_mul]
  have hsum_inr : ∀ (i : Fin n) (e : CircularLadderEdge n),
      (boolSumDiffMatrix n * circularLadderQ n) (.inr i) e =
        circularLadderQ n (i, true) e - circularLadderQ n (i, false) e := fun i e ↦ by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i
      (fun k _ hk ↦ by
        simp only [Fintype.sum_bool, boolSumDiffMatrix_apply_inr, hk, ↓reduceIte, zero_mul,
          add_zero])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    simp only [Fintype.sum_bool, boolSumDiffMatrix_apply_inr, ↓reduceIte, Bool.false_eq_true,
      one_mul, neg_one_mul, sub_eq_add_neg]
  refine ⟨fun i k ↦ ?_, fun i k ↦ ?_, fun i k ↦ ?_, fun i k ↦ ?_, fun i k ↦ ?_, fun i k ↦ ?_⟩
  · rw [hsum_inl]; simp [circularLadderQ_apply, clSrc_inl, clTgt_inl]
  · rw [hsum_inl, hB]; simp [circularLadderQ_apply, clSrc_inr_inl, clTgt_inr_inl, Fin.ext_iff]
  · rw [hsum_inl, hB]; simp [circularLadderQ_apply, clSrc_inr_inr, clTgt_inr_inr, Fin.ext_iff]
  · rw [hsum_inr]; simp [circularLadderQ_apply, clSrc_inl, clTgt_inl]
    by_cases h : i = k <;> simp [h]; norm_num
  · rw [hsum_inr, hB]; simp [circularLadderQ_apply, clSrc_inr_inl, clTgt_inr_inl, Fin.ext_iff]
  · rw [hsum_inr, hB]; simp [circularLadderQ_apply, clSrc_inr_inr, clTgt_inr_inr, Fin.ext_iff]

/-- Block-diagonalization of the Laplacian `Q(CL_n) * Q(CL_n)ᵀ` under `boolSumDiffMatrix n` for
all `1 ≤ n`. -/
theorem boolSumDiff_conj_circularLadderQ {n : ℕ} (hn : 1 ≤ n) :
    boolSumDiffMatrix n * (circularLadderQ n * (circularLadderQ n)ᵀ) *
        (boolSumDiffMatrix n)ᵀ =
      Matrix.fromBlocks ((2 : ℝ) • cycleStepLap n) 0 0
        ((2 : ℝ) • (cycleStepLap n + (2 : ℝ) • 1)) := by
  let B : Matrix (Fin n) (Fin n) ℝ := 1 - (cycleShiftMatrix n)ᵀ
  have hBB : B * Bᵀ = cycleStepLap n := by
    simp only [B, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_transpose,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one,
      cycleShiftMatrix_transpose_mul_self hn, cycleStepLap_def, two_smul]
    abel
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := circularLadderQ_mul_sumDiff_entries hn
  have hassoc : boolSumDiffMatrix n * (circularLadderQ n * (circularLadderQ n)ᵀ) *
        (boolSumDiffMatrix n)ᵀ =
      (boolSumDiffMatrix n * circularLadderQ n) * (boolSumDiffMatrix n * circularLadderQ n)ᵀ := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
  rw [hassoc]
  ext r₁ r₂
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
  rcases r₁ with i | i <;> rcases r₂ with j | j
  · simp_rw [Matrix.transpose_apply, h1, h2, h3, zero_mul, Finset.sum_const_zero, zero_add]
    rw [Matrix.fromBlocks_apply₁₁, Matrix.smul_apply, smul_eq_mul, ← hBB, Matrix.mul_apply]
    simp_rw [Matrix.transpose_apply]; ring
  · simp_rw [Matrix.transpose_apply, h1, h2, h3, h4, h5, h6, zero_mul, Finset.sum_const_zero,
      zero_add, mul_neg, Finset.sum_neg_distrib, add_neg_cancel, Matrix.fromBlocks_apply₁₂,
      Matrix.zero_apply]
  · simp_rw [Matrix.transpose_apply, h1, h2, h3, h4, h5, h6, mul_zero, Finset.sum_const_zero,
      zero_add, neg_mul, Finset.sum_neg_distrib, add_neg_cancel, Matrix.fromBlocks_apply₂₁,
      Matrix.zero_apply]
  · simp_rw [Matrix.transpose_apply, h4, h5, h6, neg_mul, mul_neg, neg_neg]
    have hdiag : (∑ k : Fin n, (if i = k then (2 : ℝ) else 0) * if j = k then 2 else 0) =
        if i = j then 4 else 0 := by
      rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk.symm]) (by simp)]
      simp only [↓reduceIte, eq_comm (a := i)]
      split_ifs <;> norm_num
    rw [hdiag, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, smul_eq_mul, ← hBB, Matrix.mul_apply]
    simp_rw [Matrix.transpose_apply]
    dsimp only [B]
    have hsum_eq : (∑ x : Fin n,
          (1 - (cycleShiftMatrix n)ᵀ) i x * (1 - (cycleShiftMatrix n)ᵀ) j x) +
        (∑ x : Fin n,
          -(1 - (cycleShiftMatrix n)ᵀ) i x * -(1 - (cycleShiftMatrix n)ᵀ) j x) =
        2 * ∑ x : Fin n, (1 - (cycleShiftMatrix n)ᵀ) i x * (1 - (cycleShiftMatrix n)ᵀ) j x := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    by_cases hij : i = j <;> simp only [hij, ↓reduceIte] <;> linarith [hsum_eq]

/-- **Theorem (`\label{circular ladder: spanning trees}`, real form)**:
`s(CL_n) = (n / 2) * (a_{n + 1} + a_n - 2)` for all `n : ℕ`. -/
theorem circularLadder_spanningTreeCount_real (n : ℕ) :
    ((circularLadderMultigraph n).spanningTreeCount : ℝ) =
      ((n : ℝ) / 2) * ((seqA (n + 1) + seqA n - 2 : ℤ) : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hnc : ¬ (circularLadderMultigraph 0).Connected := fun h ↦ by
      obtain ⟨v, _⟩ := h.nonempty; exact Fin.elim0 v.1
    rw [circularLadderMultigraph_def] at hnc ⊢
    rw [Graph.spanningTreeCount_def, Graph.spanningTreeSets_eq_empty_of_not_connected hnc]
    simp
  · have hne : Nonempty (CircularLadderVertex n) := ⟨(⟨0, hn⟩, true)⟩
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmt := toMultigraph_det_laplacian_add_inv_card (clTgt (n := n)) (clSrc (n := n))
    rw [← circularLadderQ_def, ← circularLadderMultigraph_def, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat] at hmt
    have hconj : boolSumDiffMatrix n *
        (circularLadderQ n * (circularLadderQ n)ᵀ +
          (n * 2 : ℝ)⁻¹ • allOnesMatrix (CircularLadderVertex n)) *
        (boolSumDiffMatrix n)ᵀ =
        Matrix.fromBlocks ((2 : ℝ) • (cycleStepLap n + Matrix.of fun _ _ ↦ (n : ℝ)⁻¹)) 0 0
          ((2 : ℝ) • (cycleStepLap n + (2 : ℝ) • 1)) := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        boolSumDiff_conj_circularLadderQ hn, boolSumDiff_conj_allOnesMatrix n,
        Matrix.fromBlocks_smul, Matrix.fromBlocks_add]
      congr 1
      · ext i j
        simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.of_apply, allOnesMatrix_apply,
          smul_eq_mul]
        field_simp [hn0]; ring
      · simp
      · simp
      · simp
    have hdet := congrArg Matrix.det hconj
    rw [det_boolSumDiff_conj, hmt, Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul,
      Matrix.det_smul, Fintype.card_fin, det_cycleStepLap_add_inv_card hn,
      det_cycleStepLap_add_two_one hn] at hdet
    have hpow : (2 : ℝ) ^ n * (n : ℝ) ^ 2 *
          ((2 : ℝ) ^ n * ((seqA (n + 1) + seqA n - 2 : ℤ) : ℝ)) =
        (2 : ℝ) ^ (2 * n) * ((n : ℝ) * 2) *
          (((n : ℝ) / 2) * ((seqA (n + 1) + seqA n - 2 : ℤ) : ℝ)) := by
      calc (2 : ℝ) ^ n * (n : ℝ) ^ 2 * ((2 : ℝ) ^ n * ((seqA (n + 1) + seqA n - 2 : ℤ) : ℝ))
          = ((2 : ℝ) ^ n * (2 : ℝ) ^ n) *
              ((n : ℝ) ^ 2 * ((seqA (n + 1) + seqA n - 2 : ℤ) : ℝ)) := by ring
        _ = (2 : ℝ) ^ (2 * n) * ((n : ℝ) * 2) *
              (((n : ℝ) / 2) * ((seqA (n + 1) + seqA n - 2 : ℤ) : ℝ)) := by
            rw [← pow_add, two_mul]; ring
    rw [hpow] at hdet
    have hfac : (2 : ℝ) ^ (2 * n) * ((n : ℝ) * 2) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num)) (mul_ne_zero hn0 two_ne_zero)
    exact mul_left_cancel₀ hfac (by linarith)

/-- Cleared-denominator natural-number identity
`2 * s(CL_n) = n * (a_{n + 1} + a_n - 2).toNat`. -/
theorem two_mul_circularLadder_spanningTreeCount (n : ℕ) :
    2 * (circularLadderMultigraph n).spanningTreeCount =
      n * (seqA (n + 1) + seqA n - 2).toNat := by
  have hr : (2 : ℤ) * ((circularLadderMultigraph n).spanningTreeCount : ℤ) =
      (n : ℤ) * (seqA (n + 1) + seqA n - 2) := by
    have hreal : (2 : ℝ) * ((circularLadderMultigraph n).spanningTreeCount : ℝ) =
        (n : ℝ) * ((seqA (n + 1) + seqA n - 2 : ℤ) : ℝ) := by
      rw [circularLadder_spanningTreeCount_real]; ring
    exact_mod_cast hreal
  have hnn : 0 ≤ seqA (n + 1) + seqA n - 2 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have h := two_lt_seqA_add hn; omega
  have hcast : ((seqA (n + 1) + seqA n - 2).toNat : ℤ) = seqA (n + 1) + seqA n - 2 :=
    Int.toNat_of_nonneg hnn
  have hz : ((2 * (circularLadderMultigraph n).spanningTreeCount : ℕ) : ℤ) =
      ((n * (seqA (n + 1) + seqA n - 2).toNat : ℕ) : ℤ) := by
    push_cast; rw [hcast, hr]
  exact Int.ofNat.inj hz

/-- **Theorem**:
`s(CL_n) = n * (a_{n + 1} + a_n - 2).toNat / 2` for all `n : ℕ`. -/
theorem circularLadder_spanningTreeCount (n : ℕ) :
    (circularLadderMultigraph n).spanningTreeCount =
      n * (seqA (n + 1) + seqA n - 2).toNat / 2 := by
  have h := two_mul_circularLadder_spanningTreeCount n
  omega

/-- Spanning-tree count of `circularLadderSimpleGraph n` for `3 ≤ n`. -/
theorem circularLadderSimple_spanningTreeCount {n : ℕ} (hn : 3 ≤ n) :
    (circularLadderSimpleGraph n).spanningTreeCount =
      n * (seqA (n + 1) + seqA n - 2).toNat / 2 := by
  rw [← circularLadderSpanningTreeCount_eq_simple hn, circularLadder_spanningTreeCount]

/-- Spanning-tree count of the box product `C_n □ P_2` for `3 ≤ n`. -/
theorem boxProd_cycleGraph_two_spanningTreeCount {n : ℕ} (hn : 3 ≤ n) :
    ((cycleGraph n).boxProd (pathGraph 2)).spanningTreeCount =
      n * (seqA (n + 1) + seqA n - 2).toNat / 2 := by
  rw [← (circularLadderSimpleIsoBoxProd n).spanningTreeCount_eq,
    circularLadderSimple_spanningTreeCount hn]

end CircularLadderSpanningTrees

/-! ### 3. Spoke Contractions and Odd/Even Ladder-Ratio Corollaries -/

section SpokeContractionAndCorollaries

/-- **Theorem (`\label{circular ladder / f: spanning trees}`, real form)**:
`s(CL_n / f_i) = n * s_n` for all `1 ≤ n` and `i : Fin n`. -/
theorem circularLadder_contract_spoke_spanningTreeCount_real {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    (((circularLadderMultigraph n).contractEdges {Sum.inl i}).spanningTreeCount : ℝ) =
      (n : ℝ) * (seqS n : ℝ) := by
  let G := toMultigraph (clTgt (n := n)) (clSrc (n := n))
  have hG_eq : circularLadderMultigraph n = G := circularLadderMultigraph_def n
  have hconn : G.Connected := by
    rw [← hG_eq]; exact circularLadderMultigraph_connected hn
  have hV_fin : Finite V(G) := by
    rw [toMultigraph_vertexSet]; exact Set.finite_univ
  have hE_fin : Finite E(G) := by
    rw [toMultigraph_edgeSet]; exact Set.finite_univ
  let _ : Fintype V(G) := Fintype.ofFinite _
  have he : G.IsLink (.inl i) (i, true) (i, false) := by
    rw [toMultigraph_isLink]; exact .inr ⟨clTgt_inl i, clSrc_inl i⟩
  have hne : ((i, true) : CircularLadderVertex n) ≠ (i, false) := by simp
  have hnloop : ∀ x, ¬ G.IsLoopAt (.inl i) x := fun x hloop ↦ by
    have hlink : G.IsLink (.inl i) x x := hloop
    rw [toMultigraph_isLink] at hlink
    rcases hlink with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [clTgt_inl] at h1; rw [clSrc_inl] at h2
      exact hne (h2.trans h1.symm)
    · rw [clTgt_inl] at h1; rw [clSrc_inl] at h2
      exact hne (h2.trans h1.symm)
  have hprob := (Graph.effectiveResistance_eq_spanningTreeProb G hconn he hne).trans
    (Graph.spanningTreeProb_eq_div_contract he.edge_mem hnloop)
  have hres_eq : G.effectiveResistance (fun _ ↦ 1) (fun _ _ ↦ zero_le_one)
      ⟨(i, true), he.left_mem⟩ ⟨(i, false), he.right_mem⟩ =
      (circularLadderNet n).effectiveResistance (i, true) (i, false) := by
    rw [circularLadderNet_def]
    exact toMultigraph_effectiveResistance_eq_toResistorNetwork clTgt clSrc (i, true) (i, false)
  have hres_val : (circularLadderNet n).effectiveResistance (i, true) (i, false) = clRatio n := by
    have h := circularLadder_effectiveResistance hn i hn true false
    have hi0 : i + ⟨0, hn⟩ = i := Fin.ext (by rw [Fin.val_add, add_zero, Nat.mod_eq_of_lt i.isLt])
    rw [hi0] at h
    rw [h]
    simp [seqA_one, seqA_zero]
    ring
  have hdiv : (((G.contractEdges {Sum.inl i}).spanningTreeCount : ℝ) /
      (G.spanningTreeCount : ℝ)) = clRatio n := by
    rw [← hprob, hres_eq, hres_val]
  have hs_ne : (G.spanningTreeCount : ℝ) ≠ 0 := by
    rw [← hG_eq, circularLadder_spanningTreeCount_real]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hden : ((seqA (n + 1) + seqA n - 2 : ℤ) : ℝ) ≠ 0 := by
      exact_mod_cast seqA_add_sub_two_ne_zero hn
    exact mul_ne_zero (div_ne_zero hn0 two_ne_zero) hden
  have hmul : ((G.contractEdges {Sum.inl i}).spanningTreeCount : ℝ) =
      clRatio n * (G.spanningTreeCount : ℝ) := (div_eq_iff hs_ne).mp hdiv
  rw [hG_eq, hmul, ← hG_eq, circularLadder_spanningTreeCount_real, clRatio_def]
  have hden : ((seqA (n + 1) + seqA n - 2 : ℤ) : ℝ) ≠ 0 := by
    exact_mod_cast seqA_add_sub_two_ne_zero hn
  have h2s : (2 : ℝ) * (seqS n : ℝ) = ((seqA (n + 1) - seqA n : ℤ) : ℝ) := by
    exact_mod_cast two_mul_seqS_eq_sub n
  field_simp [hden]
  linarith

/-- **Theorem**:
`s(CL_n / f_i) = n * s_n.toNat` for all `1 ≤ n` and `i : Fin n`. -/
theorem circularLadder_contract_spoke_spanningTreeCount {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    ((circularLadderMultigraph n).contractEdges {Sum.inl i}).spanningTreeCount =
      n * (seqS n).toNat := by
  have hr : (((circularLadderMultigraph n).contractEdges {Sum.inl i}).spanningTreeCount : ℤ) =
      (n : ℤ) * seqS n := by
    exact_mod_cast circularLadder_contract_spoke_spanningTreeCount_real hn i
  have hcast : ((seqS n).toNat : ℤ) = seqS n := Int.toNat_of_nonneg (seqS_nonneg n)
  have hz : ((((circularLadderMultigraph n).contractEdges {Sum.inl i}).spanningTreeCount : ℕ) :
      ℤ) = ((n * (seqS n).toNat : ℕ) : ℤ) := by
    rw [hr]; push_cast; rw [hcast]
  exact Int.ofNat.inj hz

/-- **Corollary (`main.tex:564-565`, odd case)**: for `n = 2k + 1`,
`s(CL_{2k + 1}) = (2k + 1) * s(L_{2k + 1}) * (s(L_{k + 1}) + s(L_k)) / (s(L_{k + 1}) - s(L_k))`.
-/
theorem circularLadder_spanningTreeCount_odd (k : ℕ) :
    ((circularLadderMultigraph (2 * k + 1)).spanningTreeCount : ℝ) =
      ((2 * k + 1 : ℕ) : ℝ) * ((ladderMultigraph (2 * k + 1)).spanningTreeCount : ℝ) *
        (((ladderMultigraph (k + 1)).spanningTreeCount : ℝ) +
          ((ladderMultigraph k).spanningTreeCount : ℝ)) /
        (((ladderMultigraph (k + 1)).spanningTreeCount : ℝ) -
          ((ladderMultigraph k).spanningTreeCount : ℝ)) := by
  rw [circularLadder_spanningTreeCount_real, ladder_spanningTreeCount_real,
    ladder_spanningTreeCount_real, ladder_spanningTreeCount_real]
  have h2s : (seqS (2 * k + 1) : ℝ) =
      ((seqA (2 * k + 2) - seqA (2 * k + 1) : ℤ) : ℝ) / 2 := by
    have h := two_mul_seqS_eq_sub (2 * k + 1)
    rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega] at h
    have h' : (2 : ℝ) * (seqS (2 * k + 1) : ℝ) =
        ((seqA (2 * k + 2) - seqA (2 * k + 1) : ℤ) : ℝ) := by exact_mod_cast h
    linarith
  have hrat := seqA_add_sub_two_div_sub_odd k
  have hd1 : ((seqA (2 * k + 2) - seqA (2 * k + 1) : ℤ) : ℝ) ≠ 0 := by
    exact_mod_cast seqA_succ_sub_ne_zero (by omega)
  have hd2 : (seqS (k + 1) : ℝ) - (seqS k : ℝ) ≠ 0 := by
    exact_mod_cast (sub_pos.mpr (seqS_lt_seqS_succ k)).ne'
  rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega, h2s]
  have hmul : ((seqA (2 * k + 2) + seqA (2 * k + 1) - 2 : ℤ) : ℝ) =
      ((seqA (2 * k + 2) - seqA (2 * k + 1) : ℤ) : ℝ) *
        (((seqS (k + 1) : ℝ) + (seqS k : ℝ)) / ((seqS (k + 1) : ℝ) - (seqS k : ℝ))) := by
    rw [← (by exact_mod_cast rfl : ((seqS (k + 1) + seqS k : ℤ) : ℝ) =
        (seqS (k + 1) : ℝ) + (seqS k : ℝ)),
      ← (by exact_mod_cast rfl : ((seqS (k + 1) - seqS k : ℤ) : ℝ) =
        (seqS (k + 1) : ℝ) - (seqS k : ℝ)), ← hrat]
    field_simp [hd1]
  rw [hmul]
  field_simp [hd2]

/-- Simple-graph odd-index spanning-tree identity (`1 ≤ k`). -/
theorem circularLadderSimple_spanningTreeCount_odd {k : ℕ} (hk : 1 ≤ k) :
    ((circularLadderSimpleGraph (2 * k + 1)).spanningTreeCount : ℝ) =
      ((2 * k + 1 : ℕ) : ℝ) * ((ladderSimpleGraph (2 * k + 1)).spanningTreeCount : ℝ) *
        (((ladderSimpleGraph (k + 1)).spanningTreeCount : ℝ) +
          ((ladderSimpleGraph k).spanningTreeCount : ℝ)) /
        (((ladderSimpleGraph (k + 1)).spanningTreeCount : ℝ) -
          ((ladderSimpleGraph k).spanningTreeCount : ℝ)) := by
  rw [← circularLadderSpanningTreeCount_eq_simple (by omega),
    ← ladderSpanningTreeCount_eq_simple (2 * k + 1),
    ← ladderSpanningTreeCount_eq_simple (k + 1),
    ← ladderSpanningTreeCount_eq_simple k]
  exact circularLadder_spanningTreeCount_odd k

/-- **Corollary (`main.tex:566-567`, even case)**: for `n = 2k` (`1 ≤ k`),
`s(CL_{2k}) = 2k * s(L_{2k}) * (s(L_{k+1}) + 2 s(L_k) + s(L_{k-1})) / (s(L_{k+1}) - s(L_{k-1}))`.
-/
theorem circularLadder_spanningTreeCount_even {k : ℕ} (hk : 1 ≤ k) :
    ((circularLadderMultigraph (2 * k)).spanningTreeCount : ℝ) =
      ((2 * k : ℕ) : ℝ) * ((ladderMultigraph (2 * k)).spanningTreeCount : ℝ) *
        (((ladderMultigraph (k + 1)).spanningTreeCount : ℝ) +
          2 * ((ladderMultigraph k).spanningTreeCount : ℝ) +
          ((ladderMultigraph (k - 1)).spanningTreeCount : ℝ)) /
        (((ladderMultigraph (k + 1)).spanningTreeCount : ℝ) -
          ((ladderMultigraph (k - 1)).spanningTreeCount : ℝ)) := by
  rw [circularLadder_spanningTreeCount_real, ladder_spanningTreeCount_real,
    ladder_spanningTreeCount_real, ladder_spanningTreeCount_real, ladder_spanningTreeCount_real]
  have h2s : (seqS (2 * k) : ℝ) = ((seqA (2 * k + 1) - seqA (2 * k) : ℤ) : ℝ) / 2 := by
    have h' : (2 : ℝ) * (seqS (2 * k) : ℝ) = ((seqA (2 * k + 1) - seqA (2 * k) : ℤ) : ℝ) := by
      exact_mod_cast two_mul_seqS_eq_sub (2 * k)
    linarith
  have hrat := seqA_add_sub_two_div_sub_even hk
  have hd1 : ((seqA (2 * k + 1) - seqA (2 * k) : ℤ) : ℝ) ≠ 0 := by
    exact_mod_cast seqA_succ_sub_ne_zero (by omega)
  have hd2 : (seqS (k + 1) : ℝ) - (seqS (k - 1) : ℝ) ≠ 0 := by
    have hlt1 := seqS_lt_seqS_succ (k - 1)
    have hlt2 := seqS_lt_seqS_succ k
    rw [show k - 1 + 1 = k by omega] at hlt1
    exact_mod_cast (sub_pos.mpr (hlt1.trans hlt2)).ne'
  rw [h2s]
  have hmul : ((seqA (2 * k + 1) + seqA (2 * k) - 2 : ℤ) : ℝ) =
      ((seqA (2 * k + 1) - seqA (2 * k) : ℤ) : ℝ) *
        (((seqS (k + 1) : ℝ) + 2 * (seqS k : ℝ) + (seqS (k - 1) : ℝ)) /
          ((seqS (k + 1) : ℝ) - (seqS (k - 1) : ℝ))) := by
    rw [← (by exact_mod_cast rfl : ((seqS (k + 1) + 2 * seqS k + seqS (k - 1) : ℤ) : ℝ) =
        (seqS (k + 1) : ℝ) + 2 * (seqS k : ℝ) + (seqS (k - 1) : ℝ)),
      ← (by exact_mod_cast rfl : ((seqS (k + 1) - seqS (k - 1) : ℤ) : ℝ) =
        (seqS (k + 1) : ℝ) - (seqS (k - 1) : ℝ)), ← hrat]
    field_simp [hd1]
  rw [hmul]
  field_simp [hd2]

/-- Simple-graph even-index spanning-tree identity (`2 ≤ k`). -/
theorem circularLadderSimple_spanningTreeCount_even {k : ℕ} (hk : 2 ≤ k) :
    ((circularLadderSimpleGraph (2 * k)).spanningTreeCount : ℝ) =
      ((2 * k : ℕ) : ℝ) * ((ladderSimpleGraph (2 * k)).spanningTreeCount : ℝ) *
        (((ladderSimpleGraph (k + 1)).spanningTreeCount : ℝ) +
          2 * ((ladderSimpleGraph k).spanningTreeCount : ℝ) +
          ((ladderSimpleGraph (k - 1)).spanningTreeCount : ℝ)) /
        (((ladderSimpleGraph (k + 1)).spanningTreeCount : ℝ) -
          ((ladderSimpleGraph (k - 1)).spanningTreeCount : ℝ)) := by
  rw [← circularLadderSpanningTreeCount_eq_simple (by omega),
    ← ladderSpanningTreeCount_eq_simple (2 * k),
    ← ladderSpanningTreeCount_eq_simple (k + 1),
    ← ladderSpanningTreeCount_eq_simple k,
    ← ladderSpanningTreeCount_eq_simple (k - 1)]
  exact circularLadder_spanningTreeCount_even (by omega)

end SpokeContractionAndCorollaries

end Papers.arxiv_2306_10497
