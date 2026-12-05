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
public import Papers.arxiv_2306_10497.CircularLadderSpanningTrees
public import Papers.arxiv_2306_10497.MobiusLadder

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Spanning Trees of Mobius Ladder Graphs `M_n` and Spoke Contractions `M_n / f_i`

This module formalizes the spanning-tree formulas of Section 5 (`M\"obius ladder graph`) of Azimi
and Farrokhi Derakhshandeh Ghouchan, *Explicit formulas for matrices associated to ladder,
circular ladder, and Mobius ladder graphs* (`arXiv:2306.10497`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* Vertex bijection & twisted difference block (`1 ≤ n`):
  `mobiusVertexEquiv`, `twistsShiftMatrix`, `mobiusDiffBlock`, `det_mobiusDiffBlock`.
* Mobius-ladder spanning trees (`main.tex:706`):
  `boolSumDiff_conj_mobiusLadderQ`, `mobiusLadder_spanningTreeCount_real`,
  `two_mul_mobiusLadder_spanningTreeCount`, `mobiusLadder_spanningTreeCount_eq_circularLadder_add`,
  `mobiusLadder_spanningTreeCount`, `mobiusLadderSimple_spanningTreeCount`.
* Spoke-contraction spanning trees (`main.tex:705`):
  `mobiusLadder_contract_spoke_spanningTreeCount_real`,
  `mobiusLadder_contract_spoke_spanningTreeCount`,
  `mobiusLadder_contract_spoke_eq_circularLadder`.

## Source correspondence

* `main.tex` (Section 5, `arXiv:2306.10497`):
  * Spanning-tree identity `s(M_n) = s(CL_n) + 2n = (n / 2) * (a_{n + 1} + a_n + 2)`
    (`main.tex:706`): `mobiusLadder_spanningTreeCount_real`,
    `two_mul_mobiusLadder_spanningTreeCount`,
    `mobiusLadder_spanningTreeCount_eq_circularLadder_add`, `mobiusLadder_spanningTreeCount`,
    `mobiusLadderSimple_spanningTreeCount`.
  * Spoke-contraction identity `s(M_n / f_i) = s(CL_n / f_i) = n * s_n` (`main.tex:705`):
    `mobiusLadder_contract_spoke_spanningTreeCount_real`,
    `mobiusLadder_contract_spoke_spanningTreeCount`,
    `mobiusLadder_contract_spoke_eq_circularLadder`.

## Formalization Notes

None for the statements formalized in this module.
-/

public section

namespace Papers.arxiv_2306_10497

open ElectricalNetwork Matrix SimpleGraph
open scoped BigOperators Graph

/-! ### 1. Vertex Equivalence, Twisted Shift Matrix, and Difference Block Determinant -/

section MobiusDiffBlock

/-- Canonical vertex bijection `Fin (2 * n) ≃ Fin n × Bool` sending `i` (`i < n`) to `(i, true)`
and `i + n` to `(i, false)`. -/
def mobiusVertexEquiv (n : ℕ) : Fin (2 * n) ≃ Fin n × Bool where
  toFun v := if hv : v.1 < n then (⟨v.1, hv⟩, true) else (⟨v.1 - n, by omega⟩, false)
  invFun p := if p.2 then ⟨p.1.1, by omega⟩ else ⟨p.1.1 + n, by omega⟩
  left_inv v := by
    by_cases hv : v.1 < n
    · simp [hv]
    · simp only [hv, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
      ext; simp; omega
  right_inv p := by
    rcases p with ⟨i, b⟩
    have hi := i.isLt
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, Fin.val_mk]
      have h : ¬ i.1 + n < n := by omega
      simp [h]
    · simp [hi]

/-- Definitional formula for `mobiusVertexEquiv`. -/
theorem mobiusVertexEquiv_apply (n : ℕ) (v : Fin (2 * n)) :
    mobiusVertexEquiv n v =
      if hv : v.1 < n then (⟨v.1, hv⟩, true) else (⟨v.1 - n, by omega⟩, false) := by rfl

/-- Forward image under `mobiusVertexEquiv` for `v.1 < n`. -/
theorem mobiusVertexEquiv_apply_lt {n : ℕ} (v : Fin (2 * n)) (hv : v.1 < n) :
    mobiusVertexEquiv n v = (⟨v.1, hv⟩, true) := by
  simp [mobiusVertexEquiv_apply, hv]

/-- Forward image under `mobiusVertexEquiv` for `n ≤ v.1`. -/
theorem mobiusVertexEquiv_apply_ge {n : ℕ} (v : Fin (2 * n)) (hv : n ≤ v.1) :
    mobiusVertexEquiv n v = (⟨v.1 - n, by omega⟩, false) := by
  simp [mobiusVertexEquiv_apply, not_lt.mpr hv]

/-- Inverse image under `mobiusVertexEquiv`. -/
theorem mobiusVertexEquiv_symm_apply (n : ℕ) (p : Fin n × Bool) :
    (mobiusVertexEquiv n).symm p =
      if p.2 then ⟨p.1.1, by omega⟩ else ⟨p.1.1 + n, by omega⟩ := by rfl

/-- Inverse image of `(i, true)` under `mobiusVertexEquiv`. -/
@[simp]
theorem mobiusVertexEquiv_symm_true {n : ℕ} (i : Fin n) :
    (mobiusVertexEquiv n).symm (i, true) = ⟨i.1, by omega⟩ := by rfl

/-- Inverse image of `(i, false)` under `mobiusVertexEquiv`. -/
@[simp]
theorem mobiusVertexEquiv_symm_false {n : ℕ} (i : Fin n) :
    (mobiusVertexEquiv n).symm (i, false) = ⟨i.1 + n, by omega⟩ := by rfl

/-- Twisted cyclic shift matrix on `Fin n` with `1` on the cyclic shift `i ↦ i + 1` for
`i + 1 < n` and `-1` on the wrap-around `(n - 1, 0)`. -/
def twistsShiftMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if j.1 = (i.1 + 1) % n then (if i.1 + 1 = n then (-1 : ℝ) else 1) else 0

/-- Definitional formula for `twistsShiftMatrix`. -/
theorem twistsShiftMatrix_def (n : ℕ) :
    twistsShiftMatrix n = Matrix.of fun i j ↦
      if j.1 = (i.1 + 1) % n then (if i.1 + 1 = n then (-1 : ℝ) else 1) else 0 := by rfl

/-- Entrywise formula for `twistsShiftMatrix`. -/
@[simp]
theorem twistsShiftMatrix_apply (n : ℕ) (i j : Fin n) :
    twistsShiftMatrix n i j =
      if j.1 = (i.1 + 1) % n then (if i.1 + 1 = n then (-1 : ℝ) else 1) else 0 := by rfl

/-- Skew-symmetric-difference block `4 I_n - T - Tᵀ` appearing in the `boolSumDiffMatrix`
block-diagonalization of `L(M_n)`. -/
def mobiusDiffBlock (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  (4 : ℝ) • 1 - twistsShiftMatrix n - (twistsShiftMatrix n)ᵀ

/-- Definitional formula for `mobiusDiffBlock`. -/
theorem mobiusDiffBlock_def (n : ℕ) :
    mobiusDiffBlock n = (4 : ℝ) • 1 - twistsShiftMatrix n - (twistsShiftMatrix n)ᵀ := by rfl

/-- Entrywise formula for `mobiusDiffBlock`. -/
@[simp]
theorem mobiusDiffBlock_apply (n : ℕ) (i j : Fin n) :
    mobiusDiffBlock n i j =
      (if i = j then (4 : ℝ) else 0) -
        (if j.1 = (i.1 + 1) % n then (if i.1 + 1 = n then (-1 : ℝ) else 1) else 0) -
        (if i.1 = (j.1 + 1) % n then (if j.1 + 1 = n then (-1 : ℝ) else 1) else 0) := by
  simp [mobiusDiffBlock_def, Matrix.one_apply]

private lemma twistsShiftMatrix_transpose_mul_self {n : ℕ} (hn : 1 ≤ n) :
    (twistsShiftMatrix n)ᵀ * twistsShiftMatrix n = 1 := by
  have : NeZero n := ⟨by omega⟩
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hmod : ∀ a b : Fin n, a.1 = (b.1 + 1) % n ↔ b = a - 1 := fun a b ↦ by
    have hsucc : (b + 1).val = (b.1 + 1) % n := by simp [Fin.val_add]
    rw [← hsucc, ← Fin.ext_iff]
    exact ⟨fun h ↦ eq_sub_of_add_eq h.symm, fun h ↦ by rw [h, sub_add_cancel]⟩
  simp_rw [Matrix.transpose_apply, twistsShiftMatrix_apply, hmod]
  rw [Finset.sum_eq_single (i - 1)
    (fun k _ hk ↦ by simp [hk])
    (fun hm ↦ absurd (Finset.mem_univ _) hm)]
  simp only [↓reduceIte]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]; split_ifs <;> norm_num
  · have hne : i - 1 ≠ j - 1 := fun h ↦
      hij (by rw [← sub_add_cancel i 1, ← sub_add_cancel j 1, h])
    simp [hij, hne]

private lemma mobiusDiffBlock_eq_tridiagFour_add_corner {n : ℕ} (hn : 2 ≤ n) :
    mobiusDiffBlock n = tridiagMatrix n 4 4 + cornerUpdateMatrix n 1 := by
  have hT : ∀ a b : Fin n,
      (if b.1 = (a.1 + 1) % n then (if a.1 + 1 = n then (-1 : ℝ) else 1) else 0) =
        (if a.1 + 1 = b.1 then (1 : ℝ) else 0) -
          (if a.1 + 1 = n ∧ b.1 = 0 then 1 else 0) := fun a b ↦ by
    have ha := a.isLt; have hb := b.isLt
    by_cases halt : a.1 + 1 < n
    · rw [Nat.mod_eq_of_lt halt]
      split_ifs <;> first | omega | norm_num
    · have haeq : a.1 + 1 = n := by omega
      rw [haeq, Nat.mod_self]
      split_ifs <;> first | omega | norm_num
  ext i j
  simp only [mobiusDiffBlock_apply, Matrix.add_apply, tridiagMatrix_apply,
    cornerUpdateMatrix_apply, hT]
  have hi := i.isLt; have hj := j.isLt
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    split_ifs <;> first | omega | norm_num
  · have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
    simp only [hij, ↓reduceIte]
    split_ifs <;> first | omega | norm_num

/-- Determinant of `mobiusDiffBlock n` for all `1 ≤ n`:
`det (mobiusDiffBlock n) = a_{n + 1} + a_n + 2`. -/
theorem det_mobiusDiffBlock {n : ℕ} (hn : 1 ≤ n) :
    (mobiusDiffBlock n).det = ((seqA (n + 1) + seqA n + 2 : ℤ) : ℝ) := by
  obtain rfl | hn2 : n = 1 ∨ 2 ≤ n := by omega
  · rw [Matrix.det_unique (mobiusDiffBlock 1)]
    simp [seqA_two, seqA_one]
    norm_num
  · rw [mobiusDiffBlock_eq_tridiagFour_add_corner hn2, det_tridiagFour_add_corner hn2 1]
    have hs1 := seqS_succ n
    have hs0 := seqS_succ (n - 1)
    rw [show n - 1 + 1 = n by omega] at hs0
    exact_mod_cast (by linarith :
      seqS (n + 1) + 2 * 1 - 1 ^ 2 * seqS (n - 1) = seqA (n + 1) + seqA n + 2)

end MobiusDiffBlock

/-! ### 2. Spanning Trees of `M_n` (`main.tex:706`) -/

section MobiusLadderSpanningTrees

private lemma sum_fin_two_mul_split {M : Type*} [AddCommMonoid M] (n : ℕ) (f : Fin (2 * n) → M) :
    ∑ d : Fin (2 * n), f d =
      ∑ k : Fin n, (f ⟨k.1, by omega⟩ + f ⟨k.1 + n, by omega⟩) := by
  let e : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
    finSumFinEquiv.trans (finCongr (by omega : n + n = 2 * n))
  rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have he1 : e (.inl k) = ⟨k.1, by omega⟩ := Fin.ext rfl
  have he2 : e (.inr k) = ⟨k.1 + n, by omega⟩ := Fin.ext (by simp [e])
  rw [he1, he2]

private lemma mobiusLadderQ_submatrix_mul_sumDiff_entries {n : ℕ} (hn : 1 ≤ n) :
    (∀ i j,
      (boolSumDiffMatrix n * (mobiusLadderQ n).submatrix (mobiusVertexEquiv n).symm id)
        (.inl i) (.inl j) =
        (1 - (cycleShiftMatrix n)ᵀ) i ⟨j.1 % n, Nat.mod_lt _ hn⟩) ∧
      (∀ i k,
        (boolSumDiffMatrix n * (mobiusLadderQ n).submatrix (mobiusVertexEquiv n).symm id)
          (.inl i) (.inr k) = 0) ∧
      (∀ i j,
        (boolSumDiffMatrix n * (mobiusLadderQ n).submatrix (mobiusVertexEquiv n).symm id)
          (.inr i) (.inl j) =
          (if j.1 < n then (1 : ℝ) else -1) *
            (1 - (twistsShiftMatrix n)ᵀ) i ⟨j.1 % n, Nat.mod_lt _ hn⟩) ∧
      (∀ i k,
        (boolSumDiffMatrix n * (mobiusLadderQ n).submatrix (mobiusVertexEquiv n).symm id)
          (.inr i) (.inr k) = if i = k then 2 else 0) := by
  have hBc : ∀ i k : Fin n, (1 - (cycleShiftMatrix n)ᵀ) i k =
      (if i = k then (1 : ℝ) else 0) - if i.1 = (k.1 + 1) % n then 1 else 0 := fun i k ↦ by
    simp [Matrix.one_apply]
  have hBm : ∀ i k : Fin n, (1 - (twistsShiftMatrix n)ᵀ) i k =
      (if i = k then (1 : ℝ) else 0) -
        if i.1 = (k.1 + 1) % n then (if k.1 + 1 = n then (-1 : ℝ) else 1) else 0 := fun i k ↦ by
    simp [Matrix.one_apply]
  have hsum_inl : ∀ (i : Fin n) (e : MobiusEdge n),
      (boolSumDiffMatrix n * (mobiusLadderQ n).submatrix (mobiusVertexEquiv n).symm id)
        (.inl i) e =
        mobiusLadderQ n ⟨i.1, by omega⟩ e + mobiusLadderQ n ⟨i.1 + n, by omega⟩ e := fun i e ↦ by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i
      (fun k _ hk ↦ by
        simp only [Fintype.sum_bool, boolSumDiffMatrix_apply_inl, hk, ↓reduceIte, zero_mul,
          add_zero])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    simp only [Fintype.sum_bool, boolSumDiffMatrix_apply_inl, ↓reduceIte, one_mul,
      Matrix.submatrix_apply, id_eq, mobiusVertexEquiv_symm_true, mobiusVertexEquiv_symm_false]
  have hsum_inr : ∀ (i : Fin n) (e : MobiusEdge n),
      (boolSumDiffMatrix n * (mobiusLadderQ n).submatrix (mobiusVertexEquiv n).symm id)
        (.inr i) e =
        mobiusLadderQ n ⟨i.1, by omega⟩ e - mobiusLadderQ n ⟨i.1 + n, by omega⟩ e := fun i e ↦ by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i
      (fun k _ hk ↦ by
        simp only [Fintype.sum_bool, boolSumDiffMatrix_apply_inr, hk, ↓reduceIte, zero_mul,
          add_zero])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    simp only [Fintype.sum_bool, boolSumDiffMatrix_apply_inr, ↓reduceIte, one_mul,
      Bool.false_eq_true, neg_one_mul, Matrix.submatrix_apply, id_eq,
      mobiusVertexEquiv_symm_true, mobiusVertexEquiv_symm_false, sub_eq_add_neg]
  refine ⟨fun i j ↦ ?_, fun i k ↦ ?_, fun i j ↦ ?_, fun i k ↦ ?_⟩
  · rw [hsum_inl, hBc]
    simp only [mobiusLadderQ_apply, mlSrc_inl, mlTgt_inl]
    have hi := i.isLt; have hj := j.isLt
    by_cases hjn : j.1 < n
    · have htgt : (⟨(j.1 + 1) % (2 * n), Nat.mod_lt _ (Nat.zero_lt_of_lt hj)⟩ :
          Fin (2 * n)) = ⟨j.1 + 1, by omega⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (by omega))
      simp only [htgt, Nat.mod_eq_of_lt hjn]
      have hne1 : (⟨i.1 + n, by omega⟩ : Fin (2 * n)) ≠ j := by
        intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
      have heq1 : (⟨i.1, by omega⟩ : Fin (2 * n)) = j ↔
          i = ⟨j.1, hjn⟩ := by simp [Fin.ext_iff]
      by_cases hj1 : j.1 + 1 < n
      · have hne2 : (⟨i.1 + n, by omega⟩ : Fin (2 * n)) ≠ ⟨j.1 + 1, by omega⟩ := by
          intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
        have heq2 : (⟨i.1, by omega⟩ : Fin (2 * n)) = ⟨j.1 + 1, by omega⟩ ↔
            i.1 = (j.1 + 1) % n := by
          rw [Nat.mod_eq_of_lt hj1]; simp [Fin.ext_iff]
        simp [hne1, hne2, heq1, heq2]
      · have hjn1 : j.1 + 1 = n := by omega
        have hin : i.1 ≠ n := by omega
        have hin0 : i.1 + n = n ↔ i.1 = 0 := by omega
        simp only [hne1, heq1, Fin.ext_iff, hjn1, Nat.mod_self, hin, hin0, ↓reduceIte]
        ring
    · have hjge : n ≤ j.1 := not_lt.mp hjn
      have hmod : j.1 % n = j.1 - n := by
        conv_lhs => rw [show j.1 = (j.1 - n) + n by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hne1 : (⟨i.1, by omega⟩ : Fin (2 * n)) ≠ j := by
        intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
      have heq1 : (⟨i.1 + n, by omega⟩ : Fin (2 * n)) = j ↔
          i = ⟨j.1 % n, Nat.mod_lt _ hn⟩ := by
        simp [Fin.ext_iff, hmod]; omega
      by_cases hj1 : j.1 + 1 < 2 * n
      · have htgt : (⟨(j.1 + 1) % (2 * n), Nat.mod_lt _ (Nat.zero_lt_of_lt hj)⟩ :
            Fin (2 * n)) = ⟨j.1 + 1, hj1⟩ :=
          Fin.ext (Nat.mod_eq_of_lt hj1)
        rw [htgt]
        have hne2 : (⟨i.1, by omega⟩ : Fin (2 * n)) ≠ ⟨j.1 + 1, by omega⟩ := by
          intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
        have heq2 : (⟨i.1 + n, by omega⟩ : Fin (2 * n)) = ⟨j.1 + 1, by omega⟩ ↔
            i.1 = (j.1 % n + 1) % n := by
          rw [hmod, Nat.mod_eq_of_lt (by omega : j.1 - n + 1 < n)]
          simp [Fin.ext_iff]; omega
        simp [hne1, hne2, heq1, heq2]
      · have hj2n : j.1 + 1 = 2 * n := by omega
        have htgt : (⟨(j.1 + 1) % (2 * n), Nat.mod_lt _ (Nat.zero_lt_of_lt hj)⟩ :
            Fin (2 * n)) = ⟨0, by omega⟩ :=
          Fin.ext (by dsimp; rw [hj2n, Nat.mod_self])
        rw [htgt]
        have hne2 : (⟨i.1 + n, by omega⟩ : Fin (2 * n)) ≠ ⟨0, by omega⟩ := by
          intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
        have heq2 : (⟨i.1, by omega⟩ : Fin (2 * n)) = ⟨0, by omega⟩ ↔
            i.1 = (j.1 % n + 1) % n := by
          rw [hmod, show j.1 - n + 1 = n by omega, Nat.mod_self]
          simp [Fin.ext_iff]
        simp [hne1, hne2, heq1, heq2]; ring
  · rw [hsum_inl]
    simp only [mobiusLadderQ_apply, mlSrc_inr, mlTgt_inr, Fin.ext_iff]
    have hi := i.isLt; have hk := k.isLt
    by_cases h : i = k
    · subst h; simp only [↓reduceIte]; split_ifs <;> norm_num <;> omega
    · have hne : i.1 ≠ k.1 := fun he ↦ h (Fin.ext he)
      split_ifs <;> norm_num <;> omega
  · rw [hsum_inr, hBm]
    simp only [mobiusLadderQ_apply, mlSrc_inl, mlTgt_inl]
    have hi := i.isLt; have hj := j.isLt
    by_cases hjn : j.1 < n
    · have htgt : (⟨(j.1 + 1) % (2 * n), Nat.mod_lt _ (Nat.zero_lt_of_lt hj)⟩ :
          Fin (2 * n)) = ⟨j.1 + 1, by omega⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (by omega))
      rw [ite_eq_left_iff.mpr (fun hc ↦ absurd hjn hc), one_mul]
      simp only [htgt, Nat.mod_eq_of_lt hjn]
      have hne1 : (⟨i.1 + n, by omega⟩ : Fin (2 * n)) ≠ j := by
        intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
      have heq1 : (⟨i.1, by omega⟩ : Fin (2 * n)) = j ↔ i = ⟨j.1, hjn⟩ := by
        simp [Fin.ext_iff]
      by_cases hj1 : j.1 + 1 < n
      · have hj1ne : j.1 + 1 ≠ n := by omega
        have hne2 : (⟨i.1 + n, by omega⟩ : Fin (2 * n)) ≠ ⟨j.1 + 1, by omega⟩ := by
          intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
        have heq2 : (⟨i.1, by omega⟩ : Fin (2 * n)) = ⟨j.1 + 1, by omega⟩ ↔
            i.1 = (j.1 + 1) % n := by
          rw [Nat.mod_eq_of_lt hj1]; simp [Fin.ext_iff]
        simp [hne1, hne2, heq1, heq2, hj1ne]
      · have hjn1 : j.1 + 1 = n := by omega
        have hin : i.1 ≠ n := by omega
        have hin0 : i.1 + n = n ↔ i.1 = 0 := by omega
        simp only [hne1, heq1, Fin.ext_iff, hjn1, Nat.mod_self, hin, hin0, ↓reduceIte]
        split_ifs <;> ring
    · have hjge : n ≤ j.1 := not_lt.mp hjn
      rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hjn)]
      have hmod : j.1 % n = j.1 - n := by
        conv_lhs => rw [show j.1 = (j.1 - n) + n by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hne1 : (⟨i.1, by omega⟩ : Fin (2 * n)) ≠ j := by
        intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
      have heq1 : (⟨i.1 + n, by omega⟩ : Fin (2 * n)) = j ↔
          i = ⟨j.1 % n, Nat.mod_lt _ hn⟩ := by
        simp [Fin.ext_iff, hmod]; omega
      by_cases hj1 : j.1 + 1 < 2 * n
      · have htgt : (⟨(j.1 + 1) % (2 * n), Nat.mod_lt _ (Nat.zero_lt_of_lt hj)⟩ :
            Fin (2 * n)) = ⟨j.1 + 1, hj1⟩ :=
          Fin.ext (Nat.mod_eq_of_lt hj1)
        rw [htgt]
        have hjne : (⟨j.1 % n, Nat.mod_lt _ hn⟩ : Fin n).1 + 1 ≠ n := by
          dsimp; omega
        have hne2 : (⟨i.1, by omega⟩ : Fin (2 * n)) ≠ ⟨j.1 + 1, by omega⟩ := by
          intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
        have heq2 : (⟨i.1 + n, by omega⟩ : Fin (2 * n)) = ⟨j.1 + 1, by omega⟩ ↔
            i.1 = ((⟨j.1 % n, Nat.mod_lt _ hn⟩ : Fin n).1 + 1) % n := by
          dsimp only
          rw [hmod, Nat.mod_eq_of_lt (by omega : j.1 - n + 1 < n)]
          simp [Fin.ext_iff]; omega
        simp only [hne1, hne2, ↓reduceIte, zero_sub, heq1, heq2, hjne]
        ring
      · have hj2n : j.1 + 1 = 2 * n := by omega
        have hjne : (⟨j.1 % n, Nat.mod_lt _ hn⟩ : Fin n).1 + 1 = n := by
          dsimp; omega
        have htgt : (⟨(j.1 + 1) % (2 * n), Nat.mod_lt _ (Nat.zero_lt_of_lt hj)⟩ :
            Fin (2 * n)) = ⟨0, by omega⟩ :=
          Fin.ext (by dsimp; rw [hj2n, Nat.mod_self])
        rw [htgt]
        have hne2 : (⟨i.1 + n, by omega⟩ : Fin (2 * n)) ≠ ⟨0, by omega⟩ := by
          intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
        have heq2 : (⟨i.1, by omega⟩ : Fin (2 * n)) = ⟨0, by omega⟩ ↔
            i.1 = ((⟨j.1 % n, Nat.mod_lt _ hn⟩ : Fin n).1 + 1) % n := by
          dsimp only
          rw [hmod, show j.1 - n + 1 = n by omega, Nat.mod_self]
          simp [Fin.ext_iff]
        simp only [hne1, hne2, ↓reduceIte, sub_zero, heq1, hjne, Nat.mod_self]
        simp only [heq2, hjne, Nat.mod_self]
        split_ifs <;> ring
  · rw [hsum_inr]
    simp only [mobiusLadderQ_apply, mlSrc_inr, mlTgt_inr, Fin.ext_iff]
    have hi := i.isLt; have hk := k.isLt
    by_cases h : i = k
    · subst h; simp only [↓reduceIte]; split_ifs <;> norm_num <;> omega
    · have hne : i.1 ≠ k.1 := fun he ↦ h (Fin.ext he)
      split_ifs <;> norm_num <;> omega

/-- Block-diagonalization of the permuted Mobius-ladder Laplacian
`(Q(M_n) * Q(M_n)ᵀ).submatrix e.symm e.symm` under `boolSumDiffMatrix n` for all `1 ≤ n`. -/
theorem boolSumDiff_conj_mobiusLadderQ {n : ℕ} (hn : 1 ≤ n) :
    boolSumDiffMatrix n *
        ((mobiusLadderQ n * (mobiusLadderQ n)ᵀ).submatrix
          (mobiusVertexEquiv n).symm (mobiusVertexEquiv n).symm) *
        (boolSumDiffMatrix n)ᵀ =
      Matrix.fromBlocks ((2 : ℝ) • cycleStepLap n) 0 0 ((2 : ℝ) • mobiusDiffBlock n) := by
  let Q' : Matrix (Fin n × Bool) (MobiusEdge n) ℝ :=
    (mobiusLadderQ n).submatrix (mobiusVertexEquiv n).symm id
  let Bc : Matrix (Fin n) (Fin n) ℝ := 1 - (cycleShiftMatrix n)ᵀ
  let Bm : Matrix (Fin n) (Fin n) ℝ := 1 - (twistsShiftMatrix n)ᵀ
  have hsub : (mobiusLadderQ n * (mobiusLadderQ n)ᵀ).submatrix
      (mobiusVertexEquiv n).symm (mobiusVertexEquiv n).symm = Q' * Q'ᵀ := by
    ext p q; simp [Q', Matrix.mul_apply]
  have hBc : Bc * Bcᵀ = cycleStepLap n := by
    have hcs : (cycleShiftMatrix n)ᵀ * cycleShiftMatrix n = 1 := by
      have : NeZero n := ⟨by omega⟩
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      have hmod : ∀ a b : Fin n, a.1 = (b.1 + 1) % n ↔ b = a - 1 := fun a b ↦ by
        have hsucc : (b + 1).val = (b.1 + 1) % n := by simp [Fin.val_add]
        rw [← hsucc, ← Fin.ext_iff]
        exact ⟨fun h ↦ eq_sub_of_add_eq h.symm, fun h ↦ by rw [h, sub_add_cancel]⟩
      simp_rw [Matrix.transpose_apply, cycleShiftMatrix_apply, hmod]
      rw [Finset.sum_eq_single (i - 1)
        (fun k _ hk ↦ by simp [hk]) (fun hm ↦ absurd (Finset.mem_univ _) hm)]
      simp only [↓reduceIte, one_mul, eq_comm (a := i - 1)]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : i - 1 ≠ j - 1 := fun h ↦
          hij (by rw [← sub_add_cancel i 1, ← sub_add_cancel j 1, h])
        simp [hij, hne, eq_comm]
    simp only [Bc, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_transpose,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one, hcs, cycleStepLap_def,
      two_smul]
    abel
  have hBm : Bm * Bmᵀ + (2 : ℝ) • 1 = mobiusDiffBlock n := by
    simp only [Bm, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_transpose,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one,
      twistsShiftMatrix_transpose_mul_self hn, mobiusDiffBlock_def]
    ext i j; by_cases hij : i = j <;> simp [hij] <;> ring
  obtain ⟨h1, h2, h3, h4⟩ := mobiusLadderQ_submatrix_mul_sumDiff_entries hn
  have hassoc : boolSumDiffMatrix n * (Q' * Q'ᵀ) * (boolSumDiffMatrix n)ᵀ =
      (boolSumDiffMatrix n * Q') * (boolSumDiffMatrix n * Q')ᵀ := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
  rw [hsub, hassoc]
  dsimp only [Q']
  have hmod_lt : ∀ k : Fin n, (⟨k.1, by omega⟩ : Fin (2 * n)).1 < n := fun k ↦ k.isLt
  have hmod_ge : ∀ k : Fin n, ¬ (⟨k.1 + n, by omega⟩ : Fin (2 * n)).1 < n :=
    fun _ ↦ by dsimp; omega
  have hmod_val1 : ∀ k : Fin n, (⟨(⟨k.1, by omega⟩ : Fin (2 * n)).1 % n,
      Nat.mod_lt _ hn⟩ : Fin n) = k := fun k ↦ Fin.ext (Nat.mod_eq_of_lt k.isLt)
  have hmod_val2 : ∀ k : Fin n, (⟨(⟨k.1 + n, by omega⟩ : Fin (2 * n)).1 % n,
      Nat.mod_lt _ hn⟩ : Fin n) = k := fun k ↦
    Fin.ext (by dsimp; rw [Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt])
  ext r₁ r₂
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  rcases r₁ with i | i <;> rcases r₂ with j | j
  · simp_rw [Matrix.transpose_apply, h1, h2, mul_zero, Finset.sum_const_zero, add_zero,
      sum_fin_two_mul_split, hmod_val1, hmod_val2]
    rw [Matrix.fromBlocks_apply₁₁, Matrix.smul_apply, smul_eq_mul, ← hBc, Matrix.mul_apply]
    simp_rw [Matrix.transpose_apply, ← two_mul, Finset.mul_sum]
    dsimp only [Bc]
  · simp_rw [Matrix.transpose_apply, h1, h2, h3, h4, zero_mul, Finset.sum_const_zero, add_zero,
      sum_fin_two_mul_split, hmod_val1, hmod_val2, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
    simp only [hmod_lt, hmod_ge, ↓reduceIte]
    exact Finset.sum_eq_zero fun k _ ↦ by ring
  · simp_rw [Matrix.transpose_apply, h1, h2, h3, h4, mul_zero, Finset.sum_const_zero, add_zero,
      sum_fin_two_mul_split, hmod_val1, hmod_val2, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    simp only [hmod_lt, hmod_ge, ↓reduceIte]
    exact Finset.sum_eq_zero fun k _ ↦ by ring
  · simp_rw [Matrix.transpose_apply, h3, h4, sum_fin_two_mul_split, hmod_val1, hmod_val2]
    simp only [hmod_lt, hmod_ge, ↓reduceIte]
    have hdiag : (∑ k : Fin n, (if i = k then (2 : ℝ) else 0) * if j = k then 2 else 0) =
        if i = j then 4 else 0 := by
      rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk.symm]) (by simp)]
      simp only [↓reduceIte, eq_comm (a := i)]
      split_ifs <;> norm_num
    rw [hdiag, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, smul_eq_mul, ← hBm,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.mul_apply]
    simp_rw [Matrix.transpose_apply]
    have hsum_eq : (∑ k : Fin n,
          ((1 : ℝ) * Bm i k * ((1 : ℝ) * Bm j k) + (-1 : ℝ) * Bm i k * ((-1 : ℝ) * Bm j k))) =
        2 * ∑ k : Fin n, Bm i k * Bm j k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum_eq]
    by_cases hij : i = j
    · simp [hij]; ring
    · simp [hij]

/-- **Spanning-tree formula (`main.tex:706`, real form)**:
`s(M_n) = (n / 2) * (a_{n + 1} + a_n + 2)` for all `n : ℕ`. -/
theorem mobiusLadder_spanningTreeCount_real (n : ℕ) :
    ((mobiusLadderMultigraph n).spanningTreeCount : ℝ) =
      ((n : ℝ) / 2) * ((seqA (n + 1) + seqA n + 2 : ℤ) : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hnc : ¬ (mobiusLadderMultigraph 0).Connected := fun h ↦ by
      obtain ⟨v, _⟩ := h.nonempty; exact Fin.elim0 v
    rw [mobiusLadderMultigraph_def] at hnc ⊢
    rw [Graph.spanningTreeCount_def, Graph.spanningTreeSets_eq_empty_of_not_connected hnc]
    simp
  · have hne : Nonempty (MobiusVertex n) := ⟨⟨0, by omega⟩⟩
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmt := toMultigraph_det_laplacian_add_inv_card (mlTgt (n := n)) (mlSrc (n := n))
    rw [← mobiusLadderQ_def, ← mobiusLadderMultigraph_def, Fintype.card_fin, Nat.cast_mul,
      Nat.cast_ofNat] at hmt
    let e := (mobiusVertexEquiv n).symm
    let M : Matrix (MobiusVertex n) (MobiusVertex n) ℝ :=
      mobiusLadderQ n * (mobiusLadderQ n)ᵀ + (2 * (n : ℝ))⁻¹ • allOnesMatrix (MobiusVertex n)
    have hMsub : M.submatrix e e =
        (mobiusLadderQ n * (mobiusLadderQ n)ᵀ).submatrix e e +
          (n * 2 : ℝ)⁻¹ • allOnesMatrix (Fin n × Bool) := by
      ext p q
      simp [M, allOnesMatrix_apply, mul_comm]
    have hconj : boolSumDiffMatrix n * (M.submatrix e e) * (boolSumDiffMatrix n)ᵀ =
        Matrix.fromBlocks ((2 : ℝ) • (cycleStepLap n + Matrix.of fun _ _ ↦ (n : ℝ)⁻¹)) 0 0
          ((2 : ℝ) • mobiusDiffBlock n) := by
      rw [hMsub, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        boolSumDiff_conj_mobiusLadderQ hn, boolSumDiff_conj_allOnesMatrix n,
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
    rw [det_boolSumDiff_conj, Matrix.det_submatrix_equiv_self e M] at hdet
    change (2 : ℝ) ^ (2 * n) * M.det = _ at hdet
    rw [hmt, Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul, Matrix.det_smul, Fintype.card_fin,
      det_cycleStepLap_add_inv_card hn, det_mobiusDiffBlock hn] at hdet
    have hpow : (2 : ℝ) ^ n * (n : ℝ) ^ 2 *
          ((2 : ℝ) ^ n * ((seqA (n + 1) + seqA n + 2 : ℤ) : ℝ)) =
        (2 : ℝ) ^ (2 * n) * (2 * (n : ℝ)) *
          (((n : ℝ) / 2) * ((seqA (n + 1) + seqA n + 2 : ℤ) : ℝ)) := by
      calc (2 : ℝ) ^ n * (n : ℝ) ^ 2 *
            ((2 : ℝ) ^ n * ((seqA (n + 1) + seqA n + 2 : ℤ) : ℝ))
          = ((2 : ℝ) ^ n * (2 : ℝ) ^ n) *
              ((n : ℝ) ^ 2 * ((seqA (n + 1) + seqA n + 2 : ℤ) : ℝ)) := by ring
        _ = (2 : ℝ) ^ (2 * n) * (2 * (n : ℝ)) *
              (((n : ℝ) / 2) * ((seqA (n + 1) + seqA n + 2 : ℤ) : ℝ)) := by
            rw [← pow_add, two_mul]; ring
    rw [hpow] at hdet
    have hfac : (2 : ℝ) ^ (2 * n) * (2 * (n : ℝ)) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num)) (mul_ne_zero two_ne_zero hn0)
    exact mul_left_cancel₀ hfac (by linarith)

/-- Cleared-denominator natural-number identity
`2 * s(M_n) = n * (a_{n + 1} + a_n + 2).toNat`. -/
theorem two_mul_mobiusLadder_spanningTreeCount (n : ℕ) :
    2 * (mobiusLadderMultigraph n).spanningTreeCount =
      n * (seqA (n + 1) + seqA n + 2).toNat := by
  have hr : (2 : ℤ) * ((mobiusLadderMultigraph n).spanningTreeCount : ℤ) =
      (n : ℤ) * (seqA (n + 1) + seqA n + 2) := by
    have hreal : (2 : ℝ) * ((mobiusLadderMultigraph n).spanningTreeCount : ℝ) =
        (n : ℝ) * ((seqA (n + 1) + seqA n + 2 : ℤ) : ℝ) := by
      rw [mobiusLadder_spanningTreeCount_real]; ring
    exact_mod_cast hreal
  have h1 := one_le_seqA (n + 1)
  have h2 := one_le_seqA n
  have hnn : 0 ≤ seqA (n + 1) + seqA n + 2 := by omega
  have hcast : ((seqA (n + 1) + seqA n + 2).toNat : ℤ) = seqA (n + 1) + seqA n + 2 :=
    Int.toNat_of_nonneg hnn
  have hz : ((2 * (mobiusLadderMultigraph n).spanningTreeCount : ℕ) : ℤ) =
      ((n * (seqA (n + 1) + seqA n + 2).toNat : ℕ) : ℤ) := by
    push_cast; rw [hcast, hr]
  exact Int.ofNat.inj hz

/-- **Comparison identity (`main.tex:706`)**: `s(M_n) = s(CL_n) + 2n` for all `n : ℕ`. -/
theorem mobiusLadder_spanningTreeCount_eq_circularLadder_add (n : ℕ) :
    (mobiusLadderMultigraph n).spanningTreeCount =
      (circularLadderMultigraph n).spanningTreeCount + 2 * n := by
  have hreal : ((mobiusLadderMultigraph n).spanningTreeCount : ℝ) =
      (((circularLadderMultigraph n).spanningTreeCount + 2 * n : ℕ) : ℝ) := by
    push_cast
    rw [mobiusLadder_spanningTreeCount_real, circularLadder_spanningTreeCount_real]
    push_cast
    ring
  exact_mod_cast hreal

/-- **Spanning-tree count (`main.tex:706`)**:
`s(M_n) = n * (a_{n + 1} + a_n + 2).toNat / 2` for all `n : ℕ`. -/
theorem mobiusLadder_spanningTreeCount (n : ℕ) :
    (mobiusLadderMultigraph n).spanningTreeCount =
      n * (seqA (n + 1) + seqA n + 2).toNat / 2 := by
  have h := two_mul_mobiusLadder_spanningTreeCount n
  omega

/-- Spanning-tree count of `mobiusLadderSimpleGraph n` for `2 ≤ n`. -/
theorem mobiusLadderSimple_spanningTreeCount {n : ℕ} (hn : 2 ≤ n) :
    (mobiusLadderSimpleGraph n).spanningTreeCount =
      n * (seqA (n + 1) + seqA n + 2).toNat / 2 := by
  rw [← mobiusLadderSpanningTreeCount_eq_simple hn, mobiusLadder_spanningTreeCount]

end MobiusLadderSpanningTrees

/-! ### 3. Spoke-Contraction Spanning Trees (`main.tex:705`) -/

section SpokeContraction

/-- **Spoke-contraction spanning-tree formula (`main.tex:705`, real form)**:
`s(M_n / f_i) = n * s_n` for all `1 ≤ n` and `i : Fin n`. -/
theorem mobiusLadder_contract_spoke_spanningTreeCount_real {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    (((mobiusLadderMultigraph n).contractEdges {Sum.inr i}).spanningTreeCount : ℝ) =
      (n : ℝ) * (seqS n : ℝ) := by
  have : NeZero (2 * n) := ⟨by omega⟩
  let G := toMultigraph (mlTgt (n := n)) (mlSrc (n := n))
  have hG_eq : mobiusLadderMultigraph n = G := mobiusLadderMultigraph_def n
  have hconn : G.Connected := by
    rw [← hG_eq]; exact mobiusLadderMultigraph_connected hn
  have hV_fin : Finite V(G) := by
    rw [toMultigraph_vertexSet]; exact Set.finite_univ
  have hE_fin : Finite E(G) := by
    rw [toMultigraph_edgeSet]; exact Set.finite_univ
  let _ : Fintype V(G) := Fintype.ofFinite _
  let u : MobiusVertex n := ⟨i.1, by omega⟩
  let v : MobiusVertex n := ⟨i.1 + n, by omega⟩
  have he : G.IsLink (.inr i) u v := by
    rw [toMultigraph_isLink]; exact .inr ⟨mlTgt_inr i, mlSrc_inr i⟩
  have hne : u ≠ v := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp [u, v] at hv; omega
  have hnloop : ∀ x, ¬ G.IsLoopAt (.inr i) x := fun x hloop ↦ by
    have hlink : G.IsLink (.inr i) x x := hloop
    rw [toMultigraph_isLink] at hlink
    rcases hlink with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [mlTgt_inr] at h1; rw [mlSrc_inr] at h2
      exact hne (h2.trans h1.symm)
    · rw [mlTgt_inr] at h1; rw [mlSrc_inr] at h2
      exact hne (h2.trans h1.symm)
  have hprob := (Graph.effectiveResistance_eq_spanningTreeProb G hconn he hne).trans
    (Graph.spanningTreeProb_eq_div_contract he.edge_mem hnloop)
  have hres_eq : G.effectiveResistance (fun _ ↦ 1) (fun _ _ ↦ zero_le_one)
      ⟨u, he.left_mem⟩ ⟨v, he.right_mem⟩ =
      (mobiusLadderNet n).effectiveResistance u v := by
    rw [mobiusLadderNet_def]
    exact toMultigraph_effectiveResistance_eq_toResistorNetwork mlTgt mlSrc u v
  have hden : ((seqA (n + 1) + seqA n + 2 : ℤ) : ℝ) ≠ 0 := by
    exact_mod_cast seqA_add_add_two_ne_zero n
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hres_val : (mobiusLadderNet n).effectiveResistance u v = mlRatio n := by
    have huv : u + ⟨n % (2 * n), Nat.mod_lt _ (by omega)⟩ = v := Fin.ext (by
      rw [Fin.val_add]
      change (i.1 + n % (2 * n)) % (2 * n) = i.1 + n
      rw [Nat.mod_eq_of_lt (by omega : n < 2 * n),
        Nat.mod_eq_of_lt (by omega : i.1 + n < 2 * n)])
    have h := mobiusLadder_effectiveResistance hn u (le_refl n)
    rw [huv] at h
    rw [h, mlRatio_def]
    push_cast at hden ⊢
    field_simp [hden, hn0]
    ring
  have hdiv : (((G.contractEdges {Sum.inr i}).spanningTreeCount : ℝ) /
      (G.spanningTreeCount : ℝ)) = mlRatio n := by
    rw [← hprob, hres_eq, hres_val]
  have hs_ne : (G.spanningTreeCount : ℝ) ≠ 0 := by
    rw [← hG_eq, mobiusLadder_spanningTreeCount_real]
    exact mul_ne_zero (div_ne_zero hn0 two_ne_zero) hden
  have hmul : ((G.contractEdges {Sum.inr i}).spanningTreeCount : ℝ) =
      mlRatio n * (G.spanningTreeCount : ℝ) := (div_eq_iff hs_ne).mp hdiv
  rw [hG_eq, hmul, ← hG_eq, mobiusLadder_spanningTreeCount_real, mlRatio_def]
  have h2s : (2 : ℝ) * (seqS n : ℝ) = ((seqA (n + 1) - seqA n : ℤ) : ℝ) := by
    exact_mod_cast two_mul_seqS_eq_sub n
  field_simp [hden]
  linarith

/-- **Spoke-contraction spanning-tree count (`main.tex:705`)**:
`s(M_n / f_i) = n * s_n.toNat` for all `1 ≤ n` and `i : Fin n`. -/
theorem mobiusLadder_contract_spoke_spanningTreeCount {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    ((mobiusLadderMultigraph n).contractEdges {Sum.inr i}).spanningTreeCount =
      n * (seqS n).toNat := by
  have hr : (((mobiusLadderMultigraph n).contractEdges {Sum.inr i}).spanningTreeCount : ℤ) =
      (n : ℤ) * seqS n := by
    exact_mod_cast mobiusLadder_contract_spoke_spanningTreeCount_real hn i
  have hcast : ((seqS n).toNat : ℤ) = seqS n := Int.toNat_of_nonneg (seqS_nonneg n)
  have hz : ((((mobiusLadderMultigraph n).contractEdges {Sum.inr i}).spanningTreeCount : ℕ) :
      ℤ) = ((n * (seqS n).toNat : ℕ) : ℤ) := by
    rw [hr]; push_cast; rw [hcast]
  exact Int.ofNat.inj hz

/-- **Spoke-contraction equality (`main.tex:705`)**:
`s(M_n / f_i) = s(CL_n / f_i)` for all `1 ≤ n` and `i : Fin n`. -/
theorem mobiusLadder_contract_spoke_eq_circularLadder {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    ((mobiusLadderMultigraph n).contractEdges {Sum.inr i}).spanningTreeCount =
      ((circularLadderMultigraph n).contractEdges {Sum.inl i}).spanningTreeCount := by
  rw [mobiusLadder_contract_spoke_spanningTreeCount hn i,
    circularLadder_contract_spoke_spanningTreeCount hn i]

end SpokeContraction

end Papers.arxiv_2306_10497
