module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. V. Razumov, "On Poincar\'e-Birkhoff-Witt
   basis of quantum general linear superalgebra", arXiv:2301.08574 (v1),
   https://arxiv.org/abs/2301.08574. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_08574.RootVectors

import Mathlib.Tactic

/-!
# Table 1 Six-Branch Partition and Propositions 4.2, 4.3, and 4.8

This module formalizes the lexicographic order on root index pairs `(i, j)`, the six-branch
partition `\calC_I`–`\calC_{VI}` of Table 1, the `q`-supercommutator reductions
in every branch, and the elementary commutation propositions: Proposition 4.2 (`\calC_{VI}`),
Proposition 4.3 (`\calC_V`) together with the left-step recursion formulas, and Proposition 4.8
(`\calC_V ∪ \calC_{VI}` mixed commutation).

## Main declarations

- `pairLt`, `BranchI`–`BranchVI`, `pairLt_iff_branches`: lexicographic root-pair order and the
  Table 1 six-branch partition.
- `koszul_branchI`–`VI`, `rootBilin_branchI`–`VI`, `qSupercommAt_branchI_{e,f}`–`VI_{e,f}`,
  `qSupercommAt_mixed_pos_neg`: Table 1 parity, bilinear, and `q`-supercommutator identities.
- `comm_rootE_of_gen`, `comm_rootF_of_gen`, `prop4_2_e`, `prop4_2_f`: Proposition 4.2.
- `prop4_3_e_explicit`, `prop4_3_f_explicit`, `prop4_3_e`, `prop4_3_f`, `rootE_left_step`,
  `rootF_left_step`: Proposition 4.3 and left-step formulas.
- `rootE_comm_rootF_of_le`, `rootE_comm_rootF_of_le'`, `prop4_8_branchV_*`, `prop4_8_branchVI_*`:
  Proposition 4.8 (`\calC_V ∪ \calC_{VI}` mixed commutation).

## Source correspondence

- `arXiv.tex`, Section 4 (lines 293–352, 599–613, Table 1).

## Formalization Notes

- None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2301_08574

/-! ### Lexicographic order and the Table 1 six-branch partition `\calC_I`–`\calC_{VI}` -/

/-- Lexicographic order `(i, j) ≺ (m, n)` on index pairs (`arXiv.tex` line 261). -/
def pairLt {M N : ℕ} (p q : Fin (M + N) × Fin (M + N)) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)

theorem pairLt_def {M N : ℕ} (p q : Fin (M + N) × Fin (M + N)) :
    pairLt p q = (p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)) := rfl

/-- Branch `\calC_I` (`i = m < j < n`). -/
def BranchI {M N : ℕ} (i j m n : Fin (M + N)) : Prop := i = m ∧ i < j ∧ j < n

/-- Branch `\calC_{II}` (`i < m < n < j`). -/
def BranchII {M N : ℕ} (i j m n : Fin (M + N)) : Prop := i < m ∧ m < n ∧ n < j

/-- Branch `\calC_{III}` (`i < m < j = n`). -/
def BranchIII {M N : ℕ} (i j m n : Fin (M + N)) : Prop := i < m ∧ m < j ∧ j = n

/-- Branch `\calC_{IV}` (`i < m < j < n`). -/
def BranchIV {M N : ℕ} (i j m n : Fin (M + N)) : Prop := i < m ∧ m < j ∧ j < n

/-- Branch `\calC_V` (`i < j = m < n`). -/
def BranchV {M N : ℕ} (i j m n : Fin (M + N)) : Prop := i < j ∧ j = m ∧ m < n

/-- Branch `\calC_{VI}` (`i < j < m < n`). -/
def BranchVI {M N : ℕ} (i j m n : Fin (M + N)) : Prop := i < j ∧ j < m ∧ m < n

theorem branchI_def {M N : ℕ} (i j m n : Fin (M + N)) :
    BranchI i j m n = (i = m ∧ i < j ∧ j < n) := rfl

theorem branchII_def {M N : ℕ} (i j m n : Fin (M + N)) :
    BranchII i j m n = (i < m ∧ m < n ∧ n < j) := rfl

theorem branchIII_def {M N : ℕ} (i j m n : Fin (M + N)) :
    BranchIII i j m n = (i < m ∧ m < j ∧ j = n) := rfl

theorem branchIV_def {M N : ℕ} (i j m n : Fin (M + N)) :
    BranchIV i j m n = (i < m ∧ m < j ∧ j < n) := rfl

theorem branchV_def {M N : ℕ} (i j m n : Fin (M + N)) :
    BranchV i j m n = (i < j ∧ j = m ∧ m < n) := rfl

theorem branchVI_def {M N : ℕ} (i j m n : Fin (M + N)) :
    BranchVI i j m n = (i < j ∧ j < m ∧ m < n) := rfl

/-- Partition of ordered positive-root pairs `(i, j) ≺ (m, n)` into `\calC_I`–`\calC_{VI}`. -/
theorem pairLt_iff_branches {M N : ℕ} {i j m n : Fin (M + N)} (hij : i < j) (hmn : m < n) :
    pairLt (i, j) (m, n) ↔
      BranchI i j m n ∨ BranchII i j m n ∨ BranchIII i j m n ∨
        BranchIV i j m n ∨ BranchV i j m n ∨ BranchVI i j m n := by
  rw [pairLt_def, branchI_def, branchII_def, branchIII_def, branchIV_def, branchV_def,
    branchVI_def]
  constructor
  · rintro (him | ⟨rfl, hjn⟩)
    · rcases lt_trichotomy j m with hjm | rfl | hmj
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hij, hjm, hmn⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hij, rfl, hmn⟩))))
      · rcases lt_trichotomy j n with hjn | rfl | hnj
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨him, hmj, hjn⟩)))
        · exact Or.inr (Or.inr (Or.inl ⟨him, hmj, rfl⟩))
        · exact Or.inr (Or.inl ⟨him, hmn, hnj⟩)
    · exact Or.inl ⟨rfl, hij, hjn⟩
  · rintro (⟨rfl, _, hjn⟩ | ⟨him, _, _⟩ | ⟨him, _, _⟩ | ⟨him, _, _⟩ | ⟨hij, rfl, _⟩ |
      ⟨hij, hjm, _⟩)
    · exact Or.inr ⟨rfl, hjn⟩
    · exact Or.inl him
    · exact Or.inl him
    · exact Or.inl him
    · exact Or.inl hij
    · exact Or.inl (hij.trans hjm)

/-! ### Table 1 parity products, inner products, and `q`-supercommutator reductions -/

private lemma zmod2_mul_self (a : ZMod 2) : a * a = a := by revert a; decide
private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by revert a; decide

private lemma parityIdx_mono {M N : ℕ} {a b : Fin (M + N)} (hab : a < b) :
    parityIdx M a = 0 ∨ parityIdx M b = 1 := by
  by_cases ha : a.val < M
  · exact Or.inl (parityIdx_of_lt ha)
  · have hb : M ≤ b.val := by have : a.val < b.val := hab; omega
    exact Or.inr (parityIdx_of_le hb)

private lemma parityIdx_mul_of_le {M N : ℕ} {a b c d : Fin (M + N)}
    (hab : a < b) (hbc : b ≤ c) (hcd : c < d) :
    (parityIdx M a + parityIdx M b) * (parityIdx M c + parityIdx M d) = 0 := by
  rcases parityIdx_mono hab with ha | hb
  · by_cases hb' : b.val < M
    · rw [ha, parityIdx_of_lt hb']; simp
    · have hc1 : parityIdx M c = 1 := parityIdx_of_le (by have : b.val ≤ c.val := hbc; omega)
      have hd1 : parityIdx M d = 1 := parityIdx_of_le (by have : c.val < d.val := hcd; omega)
      rw [hc1, hd1, zmod2_add_self, mul_zero]
  · have hc1 : parityIdx M c = 1 := parityIdx_of_le (by
      have : b.val ≤ c.val := hbc
      by_contra hlt
      have := parityIdx_of_lt (by omega : b.val < M)
      rw [this] at hb; revert hb; decide)
    have hd1 : parityIdx M d = 1 := parityIdx_of_le (by
      have : c.val < d.val := hcd
      by_contra hlt
      have := parityIdx_of_lt (by omega : b.val < M)
      rw [this] at hb; revert hb; decide)
    rw [hc1, hd1, zmod2_add_self, mul_zero]

theorem koszul_branchI {M N : ℕ} {i j m n : Fin (M + N)} (h : BranchI i j m n) :
    Superalgebra.koszulSign (rootParity M N (latticePosRoot i j))
      (rootParity M N (latticePosRoot m n)) =
      Superalgebra.koszulSign 1 (parityIdx M i + parityIdx M j) := by
  obtain ⟨rfl, hij, hjn⟩ := h
  rw [rootParity_latticePosRoot_all M N hij, rootParity_latticePosRoot_all M N (hij.trans hjn),
    Superalgebra.koszulSign_def, Superalgebra.koszulSign_def]
  have hp : (parityIdx M i + parityIdx M j) * (parityIdx M i + parityIdx M n) =
      1 * (parityIdx M i + parityIdx M j) := by
    have hsplit : parityIdx M i + parityIdx M n =
        (parityIdx M i + parityIdx M j) + (parityIdx M j + parityIdx M n) := by
      rw [add_assoc, ← add_assoc (parityIdx M j), zmod2_add_self, zero_add]
    rw [hsplit, mul_add, zmod2_mul_self, one_mul,
      parityIdx_mul_of_le hij le_rfl hjn, add_zero]
  rw [hp]

theorem koszul_branchII {M N : ℕ} {i j m n : Fin (M + N)} (h : BranchII i j m n) :
    Superalgebra.koszulSign (rootParity M N (latticePosRoot i j))
      (rootParity M N (latticePosRoot m n)) =
      Superalgebra.koszulSign 1 (parityIdx M m + parityIdx M n) := by
  obtain ⟨him, hmn, hnj⟩ := h
  rw [rootParity_latticePosRoot_all M N (him.trans (hmn.trans hnj)),
    rootParity_latticePosRoot_all M N hmn, Superalgebra.koszulSign_def,
    Superalgebra.koszulSign_def]
  have hsplit : parityIdx M i + parityIdx M j =
      (parityIdx M i + parityIdx M m) + (parityIdx M m + parityIdx M n) +
        (parityIdx M n + parityIdx M j) := by
    ring_nf
    rw [show (2 : ZMod 2) = 0 by decide]
    ring
  have hp : (parityIdx M i + parityIdx M j) * (parityIdx M m + parityIdx M n) =
      1 * (parityIdx M m + parityIdx M n) := by
    rw [hsplit, add_mul, add_mul, parityIdx_mul_of_le him le_rfl hmn, zero_add,
      zmod2_mul_self, mul_comm (parityIdx M n + parityIdx M j),
      parityIdx_mul_of_le hmn le_rfl hnj, add_zero, one_mul]
  rw [hp]

theorem koszul_branchIII {M N : ℕ} {i j m n : Fin (M + N)} (h : BranchIII i j m n) :
    Superalgebra.koszulSign (rootParity M N (latticePosRoot i j))
      (rootParity M N (latticePosRoot m n)) =
      Superalgebra.koszulSign 1 (parityIdx M m + parityIdx M j) := by
  obtain ⟨him, hmj, rfl⟩ := h
  rw [rootParity_latticePosRoot_all M N (him.trans hmj), rootParity_latticePosRoot_all M N hmj,
    Superalgebra.koszulSign_def, Superalgebra.koszulSign_def]
  have hsplit : parityIdx M i + parityIdx M j =
      (parityIdx M i + parityIdx M m) + (parityIdx M m + parityIdx M j) := by
    rw [add_assoc, ← add_assoc (parityIdx M m), zmod2_add_self, zero_add]
  have hp : (parityIdx M i + parityIdx M j) * (parityIdx M m + parityIdx M j) =
      1 * (parityIdx M m + parityIdx M j) := by
    rw [hsplit, add_mul, parityIdx_mul_of_le him le_rfl hmj, zero_add, zmod2_mul_self, one_mul]
  rw [hp]

theorem koszul_branchIV {M N : ℕ} {i j m n : Fin (M + N)} (h : BranchIV i j m n) :
    Superalgebra.koszulSign (rootParity M N (latticePosRoot i j))
      (rootParity M N (latticePosRoot m n)) =
      Superalgebra.koszulSign 1 (parityIdx M m + parityIdx M j) := by
  obtain ⟨him, hmj, hjn⟩ := h
  rw [rootParity_latticePosRoot_all M N (him.trans hmj),
    rootParity_latticePosRoot_all M N (hmj.trans hjn),
    Superalgebra.koszulSign_def, Superalgebra.koszulSign_def]
  have hs1 : parityIdx M i + parityIdx M j =
      (parityIdx M i + parityIdx M m) + (parityIdx M m + parityIdx M j) := by
    rw [add_assoc, ← add_assoc (parityIdx M m), zmod2_add_self, zero_add]
  have hs2 : parityIdx M m + parityIdx M n =
      (parityIdx M m + parityIdx M j) + (parityIdx M j + parityIdx M n) := by
    rw [add_assoc, ← add_assoc (parityIdx M j), zmod2_add_self, zero_add]
  have h01 : (parityIdx M i + parityIdx M m) * (parityIdx M m + parityIdx M n) = 0 :=
    parityIdx_mul_of_le him le_rfl (hmj.trans hjn)
  have h02 : (parityIdx M m + parityIdx M j) * (parityIdx M j + parityIdx M n) = 0 :=
    parityIdx_mul_of_le hmj le_rfl hjn
  have hp : (parityIdx M i + parityIdx M j) * (parityIdx M m + parityIdx M n) =
      1 * (parityIdx M m + parityIdx M j) := by
    rw [hs1, add_mul, h01, zero_add, hs2, mul_add, h02, add_zero, zmod2_mul_self, one_mul]
  rw [hp]

theorem koszul_branchV {M N : ℕ} {i j m n : Fin (M + N)} (h : BranchV i j m n) :
    Superalgebra.koszulSign (rootParity M N (latticePosRoot i j))
      (rootParity M N (latticePosRoot m n)) = 1 := by
  obtain ⟨hij, rfl, hjn⟩ := h
  rw [rootParity_latticePosRoot_all M N hij, rootParity_latticePosRoot_all M N hjn,
    Superalgebra.koszulSign_def, parityIdx_mul_of_le hij le_rfl hjn]
  simp

theorem koszul_branchVI {M N : ℕ} {i j m n : Fin (M + N)} (h : BranchVI i j m n) :
    Superalgebra.koszulSign (rootParity M N (latticePosRoot i j))
      (rootParity M N (latticePosRoot m n)) = 1 := by
  obtain ⟨hij, hjm, hmn⟩ := h
  rw [rootParity_latticePosRoot_all M N hij, rootParity_latticePosRoot_all M N hmn,
    Superalgebra.koszulSign_def, parityIdx_mul_of_le hij hjm.le hmn]
  simp

theorem rootBilin_branchI {M N : ℕ} {i j m n : Fin (M + N)} (h : BranchI i j m n) :
    rootBilin M N (latticePosRoot i j) (latticePosRoot m n) = dIdx M i := by
  obtain ⟨rfl, hij, hjn⟩ := h
  refine (Int.cast_inj (α := ℂ)).mp ?_
  rw [rootBilin_latticePosRoot M N hij (hij.trans hjn)]
  exact bilin_bfb_left M N hij (hij.trans hjn) hjn.ne

theorem rootBilin_branchII {M N : ℕ} {i j m n : Fin (M + N)} (h : BranchII i j m n) :
    rootBilin M N (latticePosRoot i j) (latticePosRoot m n) = 0 := by
  obtain ⟨him, hmn, hnj⟩ := h
  refine (Int.cast_inj (α := ℂ)).mp ?_
  rw [rootBilin_latticePosRoot M N (him.trans (hmn.trans hnj)) hmn, Int.cast_zero]
  exact bilin_eq_zero_of_disjoint M N him.ne (him.trans hmn).ne
    (hmn.trans hnj).ne' hnj.ne'

theorem rootBilin_branchIII {M N : ℕ} {i j m n : Fin (M + N)} (h : BranchIII i j m n) :
    rootBilin M N (latticePosRoot i j) (latticePosRoot m n) = dIdx M j := by
  obtain ⟨him, hmj, rfl⟩ := h
  refine (Int.cast_inj (α := ℂ)).mp ?_
  rw [rootBilin_latticePosRoot M N (him.trans hmj) hmj]
  exact bilin_bfb_right M N (him.trans hmj) hmj him.ne

theorem rootBilin_branchIV {M N : ℕ} {i j m n : Fin (M + N)} (h : BranchIV i j m n) :
    rootBilin M N (latticePosRoot i j) (latticePosRoot m n) = 0 := by
  obtain ⟨him, hmj, hjn⟩ := h
  refine (Int.cast_inj (α := ℂ)).mp ?_
  rw [rootBilin_latticePosRoot M N (him.trans hmj) (hmj.trans hjn), Int.cast_zero]
  exact bilin_eq_zero_of_disjoint M N him.ne (him.trans (hmj.trans hjn)).ne hmj.ne' hjn.ne

theorem rootBilin_branchV {M N : ℕ} {i j m n : Fin (M + N)} (h : BranchV i j m n) :
    rootBilin M N (latticePosRoot i j) (latticePosRoot m n) = -dIdx M j := by
  obtain ⟨hij, rfl, hjn⟩ := h
  refine (Int.cast_inj (α := ℂ)).mp ?_
  rw [rootBilin_latticePosRoot M N hij hjn, Int.cast_neg]
  exact bilin_bfa_left M N hij hjn

theorem rootBilin_branchVI {M N : ℕ} {i j m n : Fin (M + N)} (h : BranchVI i j m n) :
    rootBilin M N (latticePosRoot i j) (latticePosRoot m n) = 0 := by
  obtain ⟨hij, hjm, hmn⟩ := h
  refine (Int.cast_inj (α := ℂ)).mp ?_
  rw [rootBilin_latticePosRoot M N hij hmn, Int.cast_zero]
  exact bilin_eq_zero_of_disjoint M N (hij.trans hjm).ne (hij.trans (hjm.trans hmn)).ne
    hjm.ne (hjm.trans hmn).ne

/-- Explicit `q`-supercommutator formula for `E` in `\calC_I`. -/
theorem qSupercommAt_branchI_e (ħ : ℂ) {M N : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    {i j m n : Fin (M + N)} (h : BranchI i j m n) (x y : A) :
    qSupercommAt ħ M N (latticePosRoot i j) (latticePosRoot m n) x y =
      x * y - (((dIdx M i * dIdx M j : ℤ) : ℂ) * (qParam ħ M i)⁻¹) • (y * x) := by
  have hij : i < j := h.2.1
  have hmn : m < n := h.1 ▸ hij.trans h.2.2
  rw [qSupercommAt_def, qSupercommCoeff_pos_pos ħ (zero_rootLt_latticePosRoot hij)
    (zero_rootLt_latticePosRoot hmn), koszul_branchI h, rootBilin_branchI h, dIdx_mul_dIdx,
    qParam_inv]

/-- Explicit `q`-supercommutator formula for `F` in `\calC_I` (ordered `(F_{mn}, F_{ij})`). -/
theorem qSupercommAt_branchI_f (ħ : ℂ) {M N : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    {i j m n : Fin (M + N)} (h : BranchI i j m n) (x y : A) :
    qSupercommAt ħ M N (-latticePosRoot m n) (-latticePosRoot i j) x y =
      x * y - (((dIdx M i * dIdx M j : ℤ) : ℂ) * qParam ħ M i) • (y * x) := by
  have hij : i < j := h.2.1
  have hmn : m < n := h.1 ▸ hij.trans h.2.2
  rw [qSupercommAt_def, qSupercommCoeff_neg_neg ħ (neg_latticePosRoot_rootLt_zero hmn)
    (neg_latticePosRoot_rootLt_zero hij), rootParity_neg, rootParity_neg, rootBilin_neg_neg,
    rootBilin_comm, Superalgebra.koszulSign_comm, koszul_branchI h, rootBilin_branchI h,
    dIdx_mul_dIdx, qParam_def]

/-- Explicit `q`-supercommutator formula for `E` in `\calC_{II}`. -/
theorem qSupercommAt_branchII_e (ħ : ℂ) {M N : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    {i j m n : Fin (M + N)} (h : BranchII i j m n) (x y : A) :
    qSupercommAt ħ M N (latticePosRoot i j) (latticePosRoot m n) x y =
      x * y - ((dIdx M m * dIdx M n : ℤ) : ℂ) • (y * x) := by
  have hij : i < j := h.1.trans (h.2.1.trans h.2.2)
  have hmn : m < n := h.2.1
  rw [qSupercommAt_def, qSupercommCoeff_pos_pos ħ (zero_rootLt_latticePosRoot hij)
    (zero_rootLt_latticePosRoot hmn), koszul_branchII h, rootBilin_branchII h, dIdx_mul_dIdx]
  simp

/-- Explicit `q`-supercommutator formula for `F` in `\calC_{II}`. -/
theorem qSupercommAt_branchII_f (ħ : ℂ) {M N : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    {i j m n : Fin (M + N)} (h : BranchII i j m n) (x y : A) :
    qSupercommAt ħ M N (-latticePosRoot m n) (-latticePosRoot i j) x y =
      x * y - ((dIdx M m * dIdx M n : ℤ) : ℂ) • (y * x) := by
  have hij : i < j := h.1.trans (h.2.1.trans h.2.2)
  have hmn : m < n := h.2.1
  rw [qSupercommAt_def, qSupercommCoeff_neg_neg ħ (neg_latticePosRoot_rootLt_zero hmn)
    (neg_latticePosRoot_rootLt_zero hij), rootParity_neg, rootParity_neg, rootBilin_neg_neg,
    rootBilin_comm, Superalgebra.koszulSign_comm, koszul_branchII h, rootBilin_branchII h,
    dIdx_mul_dIdx]
  simp

/-- Explicit `q`-supercommutator formula for `E` in `\calC_{III}`. -/
theorem qSupercommAt_branchIII_e (ħ : ℂ) {M N : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    {i j m n : Fin (M + N)} (h : BranchIII i j m n) (x y : A) :
    qSupercommAt ħ M N (latticePosRoot i j) (latticePosRoot m n) x y =
      x * y - (((dIdx M m * dIdx M j : ℤ) : ℂ) * (qParam ħ M j)⁻¹) • (y * x) := by
  have hij : i < j := h.1.trans h.2.1
  have hmn : m < n := h.2.2 ▸ h.2.1
  rw [qSupercommAt_def, qSupercommCoeff_pos_pos ħ (zero_rootLt_latticePosRoot hij)
    (zero_rootLt_latticePosRoot hmn), koszul_branchIII h, rootBilin_branchIII h, dIdx_mul_dIdx,
    qParam_inv]

/-- Explicit `q`-supercommutator formula for `F` in `\calC_{III}`. -/
theorem qSupercommAt_branchIII_f (ħ : ℂ) {M N : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    {i j m n : Fin (M + N)} (h : BranchIII i j m n) (x y : A) :
    qSupercommAt ħ M N (-latticePosRoot m n) (-latticePosRoot i j) x y =
      x * y - (((dIdx M m * dIdx M j : ℤ) : ℂ) * qParam ħ M j) • (y * x) := by
  have hij : i < j := h.1.trans h.2.1
  have hmn : m < n := h.2.2 ▸ h.2.1
  rw [qSupercommAt_def, qSupercommCoeff_neg_neg ħ (neg_latticePosRoot_rootLt_zero hmn)
    (neg_latticePosRoot_rootLt_zero hij), rootParity_neg, rootParity_neg, rootBilin_neg_neg,
    rootBilin_comm, Superalgebra.koszulSign_comm, koszul_branchIII h, rootBilin_branchIII h,
    dIdx_mul_dIdx, qParam_def]

/-- Explicit `q`-supercommutator formula for `E` in `\calC_{IV}`. -/
theorem qSupercommAt_branchIV_e (ħ : ℂ) {M N : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    {i j m n : Fin (M + N)} (h : BranchIV i j m n) (x y : A) :
    qSupercommAt ħ M N (latticePosRoot i j) (latticePosRoot m n) x y =
      x * y - ((dIdx M m * dIdx M j : ℤ) : ℂ) • (y * x) := by
  have hij : i < j := h.1.trans h.2.1
  have hmn : m < n := h.2.1.trans h.2.2
  rw [qSupercommAt_def, qSupercommCoeff_pos_pos ħ (zero_rootLt_latticePosRoot hij)
    (zero_rootLt_latticePosRoot hmn), koszul_branchIV h, rootBilin_branchIV h, dIdx_mul_dIdx]
  simp

/-- Explicit `q`-supercommutator formula for `F` in `\calC_{IV}`. -/
theorem qSupercommAt_branchIV_f (ħ : ℂ) {M N : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    {i j m n : Fin (M + N)} (h : BranchIV i j m n) (x y : A) :
    qSupercommAt ħ M N (-latticePosRoot m n) (-latticePosRoot i j) x y =
      x * y - ((dIdx M m * dIdx M j : ℤ) : ℂ) • (y * x) := by
  have hij : i < j := h.1.trans h.2.1
  have hmn : m < n := h.2.1.trans h.2.2
  rw [qSupercommAt_def, qSupercommCoeff_neg_neg ħ (neg_latticePosRoot_rootLt_zero hmn)
    (neg_latticePosRoot_rootLt_zero hij), rootParity_neg, rootParity_neg, rootBilin_neg_neg,
    rootBilin_comm, Superalgebra.koszulSign_comm, koszul_branchIV h, rootBilin_branchIV h,
    dIdx_mul_dIdx]
  simp

/-- Explicit `q`-supercommutator formula for `E` in `\calC_V`. -/
theorem qSupercommAt_branchV_e (ħ : ℂ) {M N : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    {i j m n : Fin (M + N)} (h : BranchV i j m n) (x y : A) :
    qSupercommAt ħ M N (latticePosRoot i j) (latticePosRoot m n) x y =
      x * y - qParam ħ M j • (y * x) := by
  have hij : i < j := h.1
  have hmn : m < n := h.2.2
  rw [qSupercommAt_def, qSupercommCoeff_pos_pos ħ (zero_rootLt_latticePosRoot hij)
    (zero_rootLt_latticePosRoot hmn), koszul_branchV h, rootBilin_branchV h, Units.val_one,
    Int.cast_one, one_mul, Int.cast_neg, neg_neg, qParam_def]

/-- Explicit `q`-supercommutator formula for `F` in `\calC_V`. -/
theorem qSupercommAt_branchV_f (ħ : ℂ) {M N : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    {i j m n : Fin (M + N)} (h : BranchV i j m n) (x y : A) :
    qSupercommAt ħ M N (-latticePosRoot m n) (-latticePosRoot i j) x y =
      x * y - (qParam ħ M j)⁻¹ • (y * x) := by
  have hij : i < j := h.1
  have hmn : m < n := h.2.2
  rw [qSupercommAt_def, qSupercommCoeff_neg_neg ħ (neg_latticePosRoot_rootLt_zero hmn)
    (neg_latticePosRoot_rootLt_zero hij), rootParity_neg, rootParity_neg, rootBilin_neg_neg,
    rootBilin_comm, Superalgebra.koszulSign_comm, koszul_branchV h, rootBilin_branchV h,
    Units.val_one, Int.cast_one, one_mul, Int.cast_neg, qParam_inv]

/-- Explicit `q`-supercommutator formula for `E` in `\calC_{VI}`. -/
theorem qSupercommAt_branchVI_e (ħ : ℂ) {M N : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    {i j m n : Fin (M + N)} (h : BranchVI i j m n) (x y : A) :
    qSupercommAt ħ M N (latticePosRoot i j) (latticePosRoot m n) x y = x * y - y * x := by
  have hij : i < j := h.1
  have hmn : m < n := h.2.2
  rw [qSupercommAt_def, qSupercommCoeff_pos_pos ħ (zero_rootLt_latticePosRoot hij)
    (zero_rootLt_latticePosRoot hmn), koszul_branchVI h, rootBilin_branchVI h]
  simp

/-- Explicit `q`-supercommutator formula for `F` in `\calC_{VI}`. -/
theorem qSupercommAt_branchVI_f (ħ : ℂ) {M N : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    {i j m n : Fin (M + N)} (h : BranchVI i j m n) (x y : A) :
    qSupercommAt ħ M N (-latticePosRoot m n) (-latticePosRoot i j) x y = x * y - y * x := by
  have hij : i < j := h.1
  have hmn : m < n := h.2.2
  rw [qSupercommAt_def, qSupercommCoeff_neg_neg ħ (neg_latticePosRoot_rootLt_zero hmn)
    (neg_latticePosRoot_rootLt_zero hij), rootParity_neg, rootParity_neg, rootBilin_neg_neg,
    rootBilin_comm, Superalgebra.koszulSign_comm, koszul_branchVI h, rootBilin_branchVI h]
  simp

/-- Explicit mixed `q`-supercommutator `⟦x, y⟧` when `x` has degree `α_{ij}` and `y` has
degree `-α_{mn}` (works identically in all branches). -/
theorem qSupercommAt_mixed_pos_neg (ħ : ℂ) {M N : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    {i j m n : Fin (M + N)} (hij : i < j) (hmn : m < n) (x y : A) :
    qSupercommAt ħ M N (latticePosRoot i j) (-latticePosRoot m n) x y =
      x * y -
        ((Superalgebra.koszulSign (rootParity M N (latticePosRoot i j))
          (rootParity M N (latticePosRoot m n)) : ℤ) : ℂ) • (y * x) := by
  rw [qSupercommAt_def, qSupercommCoeff_pos_neg ħ (zero_rootLt_latticePosRoot hij)
    (neg_latticePosRoot_rootLt_zero hmn), rootParity_neg]

/-! ### Proposition 4.2 (`\calC_{VI}`, `(\ref{e42a})`) -/

theorem comm_rootE_of_gen {ħ : ℂ} {M N : ℕ} {x : UqGlMN ħ M N} {i j : Fin (M + N)}
    (hij : i < j)
    (hbase : ∀ r : Fin (M + N - 1), i.val ≤ r.val → r.val < j.val → eGen ħ r * x = x * eGen ħ r) :
    rootE ħ i j * x = x * rootE ħ i j := by
  have hmain : ∀ a b : Fin (M + N), a < b →
      (∀ r : Fin (M + N - 1), a.val ≤ r.val → r.val < b.val → eGen ħ r * x = x * eGen ħ r) →
      rootE ħ a b * x = x * rootE ħ a b := by
    intro a b hab
    refine fin_pair_right_rec (motive := fun u v ↦
      (∀ r : Fin (M + N - 1), u.val ≤ r.val → r.val < v.val → eGen ħ r * x = x * eGen ħ r) →
      rootE ħ u v * x = x * rootE ħ u v)
      (fun k hgen ↦ ?_) (fun u v huv hv ih hgen ↦ ?_) hab
    · rw [rootE_succ ħ k]
      exact hgen k le_rfl (by simp)
    · have h1 : rootE ħ u v * x = x * rootE ħ u v :=
        ih fun r hr1 hr2 ↦ hgen r hr1 (by dsimp at hr2 ⊢; omega)
      have h2 : eGen ħ ⟨v.val, by omega⟩ * x = x * eGen ħ ⟨v.val, by omega⟩ :=
        hgen ⟨v.val, by omega⟩ (by have : u.val < v.val := huv; exact this.le) (by simp)
      have ht1 : (rootE ħ u v * eGen ħ ⟨v.val, by omega⟩) * x =
          x * (rootE ħ u v * eGen ħ ⟨v.val, by omega⟩) := by
        rw [mul_assoc, h2, ← mul_assoc, h1, mul_assoc]
      have ht2 : (eGen ħ ⟨v.val, by omega⟩ * rootE ħ u v) * x =
          x * (eGen ħ ⟨v.val, by omega⟩ * rootE ħ u v) := by
        rw [mul_assoc, h1, ← mul_assoc, h2, mul_assoc]
      rw [rootE_step_explicit ħ huv hv, sub_mul, mul_sub, mul_smul_comm, smul_mul_assoc,
        ht1, ht2]
  exact hmain i j hij hbase

theorem comm_rootF_of_gen {ħ : ℂ} {M N : ℕ} {x : UqGlMN ħ M N} {i j : Fin (M + N)}
    (hij : i < j)
    (hbase : ∀ r : Fin (M + N - 1), i.val ≤ r.val → r.val < j.val → fGen ħ r * x = x * fGen ħ r) :
    rootF ħ i j * x = x * rootF ħ i j := by
  have hmain : ∀ a b : Fin (M + N), a < b →
      (∀ r : Fin (M + N - 1), a.val ≤ r.val → r.val < b.val → fGen ħ r * x = x * fGen ħ r) →
      rootF ħ a b * x = x * rootF ħ a b := by
    intro a b hab
    refine fin_pair_right_rec (motive := fun u v ↦
      (∀ r : Fin (M + N - 1), u.val ≤ r.val → r.val < v.val → fGen ħ r * x = x * fGen ħ r) →
      rootF ħ u v * x = x * rootF ħ u v)
      (fun k hgen ↦ ?_) (fun u v huv hv ih hgen ↦ ?_) hab
    · rw [rootF_succ ħ k]
      exact hgen k le_rfl (by simp)
    · have h1 : rootF ħ u v * x = x * rootF ħ u v :=
        ih fun r hr1 hr2 ↦ hgen r hr1 (by dsimp at hr2 ⊢; omega)
      have h2 : fGen ħ ⟨v.val, by omega⟩ * x = x * fGen ħ ⟨v.val, by omega⟩ :=
        hgen ⟨v.val, by omega⟩ (by have : u.val < v.val := huv; exact this.le) (by simp)
      have ht1 : (fGen ħ ⟨v.val, by omega⟩ * rootF ħ u v) * x =
          x * (fGen ħ ⟨v.val, by omega⟩ * rootF ħ u v) := by
        rw [mul_assoc, h1, ← mul_assoc, h2, mul_assoc]
      have ht2 : (rootF ħ u v * fGen ħ ⟨v.val, by omega⟩) * x =
          x * (rootF ħ u v * fGen ħ ⟨v.val, by omega⟩) := by
        rw [mul_assoc, h2, ← mul_assoc, h1, mul_assoc]
      rw [rootF_step_explicit ħ huv hv, sub_mul, mul_sub, mul_smul_comm, smul_mul_assoc,
        ht1, ht2]
  exact hmain i j hij hbase

theorem rootE_comm_eGen_of_gt (ħ : ℂ) {M N : ℕ} {i j : Fin (M + N)} (hij : i < j)
    {k : Fin (M + N - 1)} (hjk : j.val < k.val) :
    rootE ħ i j * eGen ħ k = eGen ħ k * rootE ħ i j :=
  comm_rootE_of_gen hij fun r _ hrj ↦ eGen_comm_of_abs_gt_one ħ (by omega)

theorem rootE_comm_eGen_of_lt (ħ : ℂ) {M N : ℕ} {i j : Fin (M + N)} (hij : i < j)
    {k : Fin (M + N - 1)} (hki : k.val + 1 < i.val) :
    rootE ħ i j * eGen ħ k = eGen ħ k * rootE ħ i j :=
  comm_rootE_of_gen hij fun r hir _ ↦ eGen_comm_of_abs_gt_one ħ (by omega)

theorem rootF_comm_fGen_of_gt (ħ : ℂ) {M N : ℕ} {i j : Fin (M + N)} (hij : i < j)
    {k : Fin (M + N - 1)} (hjk : j.val < k.val) :
    rootF ħ i j * fGen ħ k = fGen ħ k * rootF ħ i j :=
  comm_rootF_of_gen hij fun r _ hrj ↦ (fGen_comm_of_abs_gt_one ħ (by omega)).symm

theorem rootF_comm_fGen_of_lt (ħ : ℂ) {M N : ℕ} {i j : Fin (M + N)} (hij : i < j)
    {k : Fin (M + N - 1)} (hki : k.val + 1 < i.val) :
    rootF ħ i j * fGen ħ k = fGen ħ k * rootF ħ i j :=
  comm_rootF_of_gen hij fun r hir _ ↦ (fGen_comm_of_abs_gt_one ħ (by omega)).symm

theorem rootE_comm_of_branchVI (ħ : ℂ) {M N : ℕ} {i j m n : Fin (M + N)} (h : BranchVI i j m n) :
    rootE ħ i j * rootE ħ m n = rootE ħ m n * rootE ħ i j := by
  obtain ⟨hij, hjm, hmn⟩ := h
  have hjm' : j.val < m.val := hjm
  exact (comm_rootE_of_gen hmn fun r hmr _ ↦
    (rootE_comm_eGen_of_gt ħ hij (by omega)).symm).symm

theorem rootF_comm_of_branchVI (ħ : ℂ) {M N : ℕ} {i j m n : Fin (M + N)} (h : BranchVI i j m n) :
    rootF ħ m n * rootF ħ i j = rootF ħ i j * rootF ħ m n := by
  obtain ⟨hij, hjm, hmn⟩ := h
  have hjm' : j.val < m.val := hjm
  exact comm_rootF_of_gen hmn fun r hmr _ ↦
    (rootF_comm_fGen_of_gt ħ hij (by omega)).symm

/-- Proposition 4.2 (`(\ref{e42a})`), raising part: `⟦E_{ij}, E_{mn}⟧ = 0` on `\calC_{VI}`. -/
theorem prop4_2_e (ħ : ℂ) {M N : ℕ} {i j m n : Fin (M + N)} (h : BranchVI i j m n) :
    qSupercommAt ħ M N (latticePosRoot i j) (latticePosRoot m n)
      (rootE ħ i j) (rootE ħ m n) = 0 := by
  rw [qSupercommAt_branchVI_e ħ h, rootE_comm_of_branchVI ħ h, sub_self]

/-- Proposition 4.2 (`(\ref{e42a})`), lowering part: `⟦F_{mn}, F_{ij}⟧ = 0` on `\calC_{VI}`. -/
theorem prop4_2_f (ħ : ℂ) {M N : ℕ} {i j m n : Fin (M + N)} (h : BranchVI i j m n) :
    qSupercommAt ħ M N (-latticePosRoot m n) (-latticePosRoot i j)
      (rootF ħ m n) (rootF ħ i j) = 0 := by
  rw [qSupercommAt_branchVI_f ħ h, rootF_comm_of_branchVI ħ h, sub_self]

/-! ### Proposition 4.3 (`\calC_V`) and left recursion formulas -/

/-- Proposition 4.3, raising part (explicit): `E_{ij} E_{jn} - q_j E_{jn} E_{ij} = E_{in}`. -/
theorem prop4_3_e_explicit (ħ : ℂ) {M N : ℕ} {i j n : Fin (M + N)} (hij : i < j) (hjn : j < n) :
    rootE ħ i j * rootE ħ j n - qParam ħ M j • (rootE ħ j n * rootE ħ i j) = rootE ħ i n := by
  have hmain : ∀ a b : Fin (M + N), a < b → i < a →
      rootE ħ i a * rootE ħ a b - qParam ħ M a • (rootE ħ a b * rootE ħ i a) = rootE ħ i b := by
    intro a b hab
    refine fin_pair_right_rec (motive := fun u v ↦ i < u →
      rootE ħ i u * rootE ħ u v - qParam ħ M u • (rootE ħ u v * rootE ħ i u) = rootE ħ i v)
      (fun k hik ↦ ?_) (fun u v huv hv ih hiu ↦ ?_) hab
    · have hklt : k.val + 1 < M + N := by have := k.isLt; omega
      rw [rootE_succ ħ k, rootE_step_explicit ħ hik hklt]
    · have hcomm : rootE ħ i u * eGen ħ ⟨v.val, by omega⟩ =
          eGen ħ ⟨v.val, by omega⟩ * rootE ħ i u :=
        rootE_comm_eGen_of_gt ħ hiu huv
      rw [rootE_step_explicit ħ huv hv, rootE_step_explicit ħ (hiu.trans huv) hv, ← ih hiu]
      simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_smul, smul_sub, mul_assoc]
      rw [← mul_assoc (rootE ħ i u) (eGen ħ _), hcomm, mul_assoc,
        mul_comm (qParam ħ M u) (qParam ħ M v)]
      abel
  exact hmain j n hjn hij

/-- Proposition 4.3, lowering part (explicit): `F_{jn} F_{ij} - q_j⁻¹ F_{ij} F_{jn} = F_{in}`. -/
theorem prop4_3_f_explicit (ħ : ℂ) {M N : ℕ} {i j n : Fin (M + N)} (hij : i < j) (hjn : j < n) :
    rootF ħ j n * rootF ħ i j - (qParam ħ M j)⁻¹ • (rootF ħ i j * rootF ħ j n) =
      rootF ħ i n := by
  have hmain : ∀ a b : Fin (M + N), a < b → i < a →
      rootF ħ a b * rootF ħ i a - (qParam ħ M a)⁻¹ • (rootF ħ i a * rootF ħ a b) =
        rootF ħ i b := by
    intro a b hab
    refine fin_pair_right_rec (motive := fun u v ↦ i < u →
      rootF ħ u v * rootF ħ i u - (qParam ħ M u)⁻¹ • (rootF ħ i u * rootF ħ u v) =
        rootF ħ i v)
      (fun k hik ↦ ?_) (fun u v huv hv ih hiu ↦ ?_) hab
    · have hklt : k.val + 1 < M + N := by have := k.isLt; omega
      rw [rootF_succ ħ k, rootF_step_explicit ħ hik hklt]
    · have hcomm : rootF ħ i u * fGen ħ ⟨v.val, by omega⟩ =
          fGen ħ ⟨v.val, by omega⟩ * rootF ħ i u :=
        rootF_comm_fGen_of_gt ħ hiu huv
      rw [rootF_step_explicit ħ huv hv, rootF_step_explicit ħ (hiu.trans huv) hv, ← ih hiu]
      simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_smul, smul_sub, mul_assoc]
      rw [← mul_assoc (rootF ħ i u) (fGen ħ _), hcomm, mul_assoc,
        mul_comm (qParam ħ M u)⁻¹ (qParam ħ M v)⁻¹]
      abel
  exact hmain j n hjn hij

/-- Proposition 4.3, raising part: `⟦E_{ij}, E_{mn}⟧ = E_{in}` on `\calC_V`. -/
theorem prop4_3_e (ħ : ℂ) {M N : ℕ} {i j m n : Fin (M + N)} (h : BranchV i j m n) :
    qSupercommAt ħ M N (latticePosRoot i j) (latticePosRoot m n)
      (rootE ħ i j) (rootE ħ m n) = rootE ħ i n := by
  obtain ⟨hij, rfl, hjn⟩ := h
  rw [qSupercommAt_branchV_e ħ ⟨hij, rfl, hjn⟩]
  exact prop4_3_e_explicit ħ hij hjn

/-- Proposition 4.3, lowering part: `⟦F_{mn}, F_{ij}⟧ = F_{in}` on `\calC_V`. -/
theorem prop4_3_f (ħ : ℂ) {M N : ℕ} {i j m n : Fin (M + N)} (h : BranchV i j m n) :
    qSupercommAt ħ M N (-latticePosRoot m n) (-latticePosRoot i j)
      (rootF ħ m n) (rootF ħ i j) = rootF ħ i n := by
  obtain ⟨hij, rfl, hjn⟩ := h
  rw [qSupercommAt_branchV_f ħ ⟨hij, rfl, hjn⟩]
  exact prop4_3_f_explicit ħ hij hjn

/-- Left-step recursion formula for `E_{ij}`:
`E_{ij} = E_i E_{i+1, j} - q_{i+1} E_{i+1, j} E_i` for `i.val + 1 < j.val`. -/
theorem rootE_left_step (ħ : ℂ) {M N : ℕ} {i : Fin (M + N - 1)} {j : Fin (M + N)}
    (hij : i.val + 1 < j.val) :
    rootE ħ ⟨i.val, by omega⟩ j =
      eGen ħ i * rootE ħ ⟨i.val + 1, by omega⟩ j -
        qParam ħ M (⟨i.val + 1, by omega⟩ : Fin (M + N)) •
          (rootE ħ ⟨i.val + 1, by omega⟩ j * eGen ħ i) := by
  rw [← rootE_succ ħ i]
  exact (prop4_3_e_explicit ħ (i := ⟨i.val, by omega⟩) (j := ⟨i.val + 1, by omega⟩) (n := j)
    (by simp [Fin.lt_def]) (by simp [Fin.lt_def, hij])).symm

/-- Left-step recursion formula for `F_{ij}`:
`F_{ij} = F_{i+1, j} F_i - q_{i+1}⁻¹ F_i F_{i+1, j}` for `i.val + 1 < j.val`. -/
theorem rootF_left_step (ħ : ℂ) {M N : ℕ} {i : Fin (M + N - 1)} {j : Fin (M + N)}
    (hij : i.val + 1 < j.val) :
    rootF ħ ⟨i.val, by omega⟩ j =
      rootF ħ ⟨i.val + 1, by omega⟩ j * fGen ħ i -
        (qParam ħ M (⟨i.val + 1, by omega⟩ : Fin (M + N)))⁻¹ •
          (fGen ħ i * rootF ħ ⟨i.val + 1, by omega⟩ j) := by
  rw [← rootF_succ ħ i]
  exact (prop4_3_f_explicit ħ (i := ⟨i.val, by omega⟩) (j := ⟨i.val + 1, by omega⟩) (n := j)
    (by simp [Fin.lt_def]) (by simp [Fin.lt_def, hij])).symm

/-! ### Proposition 4.8 (`\calC_V ∪ \calC_{VI}` mixed commutation) -/

theorem rootE_comm_fGen_of_outside (ħ : ℂ) {M N : ℕ} {i j : Fin (M + N)} (hij : i < j)
    {k : Fin (M + N - 1)} (hk : k.val < i.val ∨ j.val ≤ k.val) :
    rootE ħ i j * fGen ħ k = fGen ħ k * rootE ħ i j :=
  comm_rootE_of_gen hij fun r hir hrj ↦
    eGen_fGen_comm_of_ne ħ fun h ↦ by
      have hv := congrArg Fin.val h; omega

theorem rootF_comm_eGen_of_outside (ħ : ℂ) {M N : ℕ} {i j : Fin (M + N)} (hij : i < j)
    {k : Fin (M + N - 1)} (hk : k.val < i.val ∨ j.val ≤ k.val) :
    eGen ħ k * rootF ħ i j = rootF ħ i j * eGen ħ k :=
  (comm_rootF_of_gen hij fun r hir hrj ↦
    (eGen_fGen_comm_of_ne ħ fun h ↦ by
      have hv := congrArg Fin.val h; omega).symm).symm

/-- General mixed commutation for disjoint root intervals `j ≤ m` (`\calC_V ∪ \calC_{VI}`). -/
theorem rootE_comm_rootF_of_le (ħ : ℂ) {M N : ℕ} {i j m n : Fin (M + N)}
    (hij : i < j) (hmn : m < n) (hjm : j ≤ m) :
    rootE ħ i j * rootF ħ m n = rootF ħ m n * rootE ħ i j := by
  have hjm' : j.val ≤ m.val := hjm
  exact (comm_rootF_of_gen hmn fun r hmr _ ↦
    (rootE_comm_fGen_of_outside ħ hij (Or.inr (by omega))).symm).symm

/-- General mixed commutation `E_{mn} F_{ij} = F_{ij} E_{mn}` for `j ≤ m`. -/
theorem rootE_comm_rootF_of_le' (ħ : ℂ) {M N : ℕ} {i j m n : Fin (M + N)}
    (hij : i < j) (hmn : m < n) (hjm : j ≤ m) :
    rootE ħ m n * rootF ħ i j = rootF ħ i j * rootE ħ m n := by
  have hjm' : j.val ≤ m.val := hjm
  exact comm_rootE_of_gen hmn fun r hmr _ ↦
    rootF_comm_eGen_of_outside ħ hij (Or.inr (by omega))

/-- Proposition 4.8 (`\calC_V`), part 1: `⟦E_{ij}, F_{mn}⟧ = E_{ij} F_{mn} - F_{mn} E_{ij} = 0`. -/
theorem prop4_8_branchV_ef (ħ : ℂ) {M N : ℕ} {i j m n : Fin (M + N)} (h : BranchV i j m n) :
    qSupercommAt ħ M N (latticePosRoot i j) (-latticePosRoot m n)
      (rootE ħ i j) (rootF ħ m n) = 0 := by
  have hij : i < j := h.1
  have hmn : m < n := h.2.2
  rw [qSupercommAt_mixed_pos_neg ħ hij hmn, koszul_branchV h, Units.val_one, Int.cast_one,
    one_smul, rootE_comm_rootF_of_le ħ hij hmn h.2.1.le, sub_self]

/-- Proposition 4.8 (`\calC_V`), part 2: `⟦E_{mn}, F_{ij}⟧ = E_{mn} F_{ij} - F_{ij} E_{mn} = 0`. -/
theorem prop4_8_branchV_fe (ħ : ℂ) {M N : ℕ} {i j m n : Fin (M + N)} (h : BranchV i j m n) :
    qSupercommAt ħ M N (latticePosRoot m n) (-latticePosRoot i j)
      (rootE ħ m n) (rootF ħ i j) = 0 := by
  have hij : i < j := h.1
  have hmn : m < n := h.2.2
  rw [qSupercommAt_mixed_pos_neg ħ hmn hij, Superalgebra.koszulSign_comm, koszul_branchV h,
    Units.val_one, Int.cast_one, one_smul, rootE_comm_rootF_of_le' ħ hij hmn h.2.1.le, sub_self]

/-- Proposition 4.8 (`\calC_{VI}`), part 1:
`⟦E_{ij}, F_{mn}⟧ = E_{ij} F_{mn} - F_{mn} E_{ij} = 0`. -/
theorem prop4_8_branchVI_ef (ħ : ℂ) {M N : ℕ} {i j m n : Fin (M + N)} (h : BranchVI i j m n) :
    qSupercommAt ħ M N (latticePosRoot i j) (-latticePosRoot m n)
      (rootE ħ i j) (rootF ħ m n) = 0 := by
  have hij : i < j := h.1
  have hmn : m < n := h.2.2
  rw [qSupercommAt_mixed_pos_neg ħ hij hmn, koszul_branchVI h, Units.val_one, Int.cast_one,
    one_smul, rootE_comm_rootF_of_le ħ hij hmn h.2.1.le, sub_self]

/-- Proposition 4.8 (`\calC_{VI}`), part 2:
`⟦E_{mn}, F_{ij}⟧ = E_{mn} F_{ij} - F_{ij} E_{mn} = 0`. -/
theorem prop4_8_branchVI_fe (ħ : ℂ) {M N : ℕ} {i j m n : Fin (M + N)} (h : BranchVI i j m n) :
    qSupercommAt ħ M N (latticePosRoot m n) (-latticePosRoot i j)
      (rootE ħ m n) (rootF ħ i j) = 0 := by
  have hij : i < j := h.1
  have hmn : m < n := h.2.2
  rw [qSupercommAt_mixed_pos_neg ħ hmn hij, Superalgebra.koszulSign_comm, koszul_branchVI h,
    Units.val_one, Int.cast_one, one_smul, rootE_comm_rootF_of_le' ħ hij hmn h.2.1.le, sub_self]

end Papers.arxiv_2301_08574
