module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hexiang Huang and Qing Xiang, "Construction
   of storage codes of rate approaching one on triangle-free graphs", arXiv:2301.01668v1,
   https://arxiv.org/abs/2301.01668v1. Original paper copyright (c) 2023 Hexiang Huang and Qing
   Xiang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical definitions, theorems, and proofs translated and formalized in
   Lean 4; no endorsement by the original authors or licensors is implied. See
   Papers/arxiv-2301.01668/README.md.
-/

public import Papers.arxiv_2301_01668.PolySupport

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Barg–Zémor Hamming Family and Short-Term Remarks (`arxiv-2301.01668`)

Formalizes Barg and Zémor's Hamming family of binary linear storage codes on triangle-free Cayley
graphs over $\mathbb{F}_2^{r+1}$ (`\label{hammingRate}`), its explicit $M_4$ instance, its
group-algebra polynomial representation `f_r`, and the Section 2 Remarks on short-term triangles.

## Main declarations

* `Papers.«arxiv-2301.01668».hammingFamilyCol`, `Papers.«arxiv-2301.01668».hammingFamilyMatrix`,
  `Papers.«arxiv-2301.01668».hammingFamilyMatrix4`,
  `Papers.«arxiv-2301.01668».hammingFamilyMatrix_four_eq`,
  `Papers.«arxiv-2301.01668».hammingFamilyAugMatrix`,
  `Papers.«arxiv-2301.01668».hammingFamilySet`:
  the $(r+1) \times (2^{r-1} + 1)$ matrix $M_r$, its $M_4$ instance, its zero-augmented matrix
  $M_r'$, and its column set $S$.
* `Papers.«arxiv-2301.01668».zero_notMem_hammingFamilySet`,
  `Papers.«arxiv-2301.01668».linearIndependent_three_hammingFamilySet`,
  `Papers.«arxiv-2301.01668».cliqueFree_three_hammingFamily`,
  `Papers.«arxiv-2301.01668».isStorageCode_hammingFamily`:
  triangle-freeness and storage-code property of the Hamming family.
* `Papers.«arxiv-2301.01668».ParityPolyRing.hammingFamilyPoly`,
  `Papers.«arxiv-2301.01668».ParityPolyRing.polyOfSubset_hammingFamilySet`,
  `Papers.«arxiv-2301.01668».checkedByHammingFamilyEquivAnnIdeal`:
  polynomial description $f_r$ and linear equivalence with `annIdeal (hammingFamilyPoly r)`.
* `Papers.«arxiv-2301.01668».hammingFamily_rate_bounds`,
  `Papers.«arxiv-2301.01668».tendsto_codeRate_hammingFamily`:
  rate bounds $\frac{3}{4}(1 - 2^{-(r-1)}) \le R \le \frac{3}{4}$ and limit $R \to 3/4$.
* `Papers.«arxiv-2301.01668».ParityPolyRing.shortTerm2_rate_ge_and_not_cliqueFree`,
  `Papers.«arxiv-2301.01668».ParityPolyRing.shortTerm3_rate_ge_and_not_cliqueFree`:
  Section 2 Remarks showing high rates of unperturbed short terms fail triangle-freeness.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2301.01668`):
* Section 1 (lines 105–116) and Section 2 (`\label{hammingRate}`, lines 255–294):
  Barg–Zémor Hamming family, $M_4$, algebraic inclusion, and asymptotic rate $3/4$.
* Section 2 Remarks (lines 296–302): short-term rate vs. triangle obstructions.

-/

@[expose] public section

namespace Papers.arxiv_2301_01668

open scoped Matrix Topology
open Filter
open SimpleGraph (addCayley)

section HammingFamily

/-- Parity-check matrix column generator for the Hamming family `M_r` of size
`(r + 1) × (2^(r-1) + 1)`:
- for `j < 2^(r-1)`, column `j` has upper `r - 1` bits equal to the binary expansion of `j`
  (with row `0` the MSB `r - 2` down to row `r - 2` the LSB `0`), row `r - 1` equal to `1`,
  and row `r` equal to `1` iff `j = 0`;
- column `2^(r-1)` is the last weight-1 column `(0, …, 0, 1)`. -/
def hammingFamilyCol (r : ℕ) (j : Fin (2 ^ (r - 1) + 1)) : Fin (r + 1) → ZMod 2 :=
  fun i ↦
    if j.1 < 2 ^ (r - 1) then
      if i.1 < r - 1 then
        if Nat.testBit j.1 (r - 2 - i.1) then 1 else 0
      else if i.1 = r - 1 then 1
      else if j.1 = 0 then 1 else 0
    else
      if i.1 = r then 1 else 0

/-- The `(r + 1) × (2^(r-1) + 1)` binary matrix `M_r` of Barg and Zémor's Hamming family. -/
def hammingFamilyMatrix (r : ℕ) : Matrix (Fin (r + 1)) (Fin (2 ^ (r - 1) + 1)) (ZMod 2) :=
  Matrix.of fun i j ↦ hammingFamilyCol r j i

theorem hammingFamilyMatrix_def (r : ℕ) :
    hammingFamilyMatrix r = Matrix.of (fun i j ↦ hammingFamilyCol r j i) := rfl

@[simp, grind =]
theorem hammingFamilyMatrix_apply (r : ℕ) (i : Fin (r + 1)) (j : Fin (2 ^ (r - 1) + 1)) :
    hammingFamilyMatrix r i j = hammingFamilyCol r j i := rfl

/-- Explicit `5 × 9` matrix `M_4` displayed in Section 1 (lines 107–115) and
Section 2 (lines 265–273). -/
def hammingFamilyMatrix4 : Matrix (Fin 5) (Fin 9) (ZMod 2) :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 | 0, 1 | 0, 2 | 0, 3 => 0
    | 0, 4 | 0, 5 | 0, 6 | 0, 7 => 1
    | 1, 2 | 1, 3 | 1, 6 | 1, 7 => 1
    | 2, 1 | 2, 3 | 2, 5 | 2, 7 => 1
    | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4 | 3, 5 | 3, 6 | 3, 7 => 1
    | 4, 0 | 4, 8 => 1
    | _, _ => 0

/-- `hammingFamilyMatrix 4` matches the displayed matrix `M_4` entry-for-entry. -/
theorem hammingFamilyMatrix_four_eq : hammingFamilyMatrix 4 = hammingFamilyMatrix4 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- The augmented matrix `M_r'` obtained by adjoining the all-zero column to `M_r`. -/
def hammingFamilyAugMatrix (r : ℕ) :
    Matrix (Fin (r + 1)) (Fin (2 ^ (r - 1) + 2)) (ZMod 2) :=
  Matrix.of fun i j ↦
    if h : j.1 < 2 ^ (r - 1) + 1 then hammingFamilyMatrix r i ⟨j.1, h⟩ else 0

theorem hammingFamilyAugMatrix_def (r : ℕ) :
    hammingFamilyAugMatrix r = Matrix.of (fun i j ↦
      if h : j.1 < 2 ^ (r - 1) + 1 then hammingFamilyMatrix r i ⟨j.1, h⟩ else 0) := rfl

@[simp, grind =]
theorem hammingFamilyAugMatrix_apply (r : ℕ) (i : Fin (r + 1)) (j : Fin (2 ^ (r - 1) + 2)) :
    hammingFamilyAugMatrix r i j =
      if h : j.1 < 2 ^ (r - 1) + 1 then hammingFamilyMatrix r i ⟨j.1, h⟩ else 0 := rfl

/-- The column set `S` of `hammingFamilyMatrix r`. -/
def hammingFamilySet (r : ℕ) : Finset (Fin (r + 1) → ZMod 2) :=
  Finset.univ.image (hammingFamilyCol r)

theorem hammingFamilySet_def (r : ℕ) :
    hammingFamilySet r = Finset.univ.image (hammingFamilyCol r) := rfl

/-- The set of columns of the zero-augmented matrix `hammingFamilyAugMatrix r` equals
`insert 0 (hammingFamilySet r)`. -/
theorem image_col_hammingFamilyAugMatrix (r : ℕ) :
    Finset.univ.image (fun j : Fin (2 ^ (r - 1) + 2) ↦ (hammingFamilyAugMatrix r).col j) =
      insert 0 (hammingFamilySet r) := by
  ext v
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, hammingFamilySet_def]
  constructor
  · rintro ⟨j, rfl⟩
    by_cases hj : j.1 < 2 ^ (r - 1) + 1
    · right
      refine ⟨⟨j.1, hj⟩, ?_⟩
      ext i
      simp [hj]
    · left
      ext i
      simp [hj]
  · rintro (rfl | ⟨j, rfl⟩)
    · refine ⟨⟨2 ^ (r - 1) + 1, Nat.lt_succ_self _⟩, ?_⟩
      ext i
      simp
    · refine ⟨⟨j.1, Nat.lt_succ_of_lt j.isLt⟩, ?_⟩
      ext i
      simp [j.isLt]

theorem hammingFamilyCol_injective {r : ℕ} (hr : 1 ≤ r) :
    Function.Injective (hammingFamilyCol r) := by
  intro j₁ j₂ heq
  rcases Nat.lt_or_ge j₁.1 (2 ^ (r - 1)) with h1 | h1 <;>
    rcases Nat.lt_or_ge j₂.1 (2 ^ (r - 1)) with h2 | h2
  · have hr1 : 1 ≤ r - 1 ∨ r = 1 := by omega
    rcases hr1 with hrm | rfl
    · ext
      refine Nat.eq_of_testBit_eq fun k ↦ ?_
      by_cases hk : k < r - 1
      · let i : Fin (r + 1) := ⟨r - 2 - k, by omega⟩
        have hcol := congrFun heq i
        have hi1 : i.1 < r - 1 := by simp only [i]; omega
        have hi_eq : r - 2 - i.1 = k := by simp only [i]; omega
        simp only [hammingFamilyCol, h1, h2, hi1, ite_true, hi_eq] at hcol
        have hbit : Nat.testBit j₁.1 k = Nat.testBit j₂.1 k := by
          revert hcol
          cases Nat.testBit j₁.1 k <;> cases Nat.testBit j₂.1 k <;> decide
        exact hbit
      · rw [Nat.testBit_lt_two_pow (h1.trans_le (Nat.pow_le_pow_right (by decide) (by omega))),
          Nat.testBit_lt_two_pow (h2.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
    · simp at h1 h2; ext; omega
  · have hcol := congrFun heq ⟨r - 1, by omega⟩
    have hlt1 : ¬ (r - 1 < r - 1) := lt_irrefl _
    have hne : r - 1 ≠ r := by omega
    simp only [hammingFamilyCol, h1, hlt1, hne, ite_true, ite_false,
      show ¬ j₂.1 < 2 ^ (r - 1) from not_lt.mpr h2] at hcol
    exact absurd hcol one_ne_zero
  · have hcol := congrFun heq ⟨r - 1, by omega⟩
    have hlt1 : ¬ (r - 1 < r - 1) := lt_irrefl _
    have hne : r - 1 ≠ r := by omega
    simp only [hammingFamilyCol, h2, hlt1, hne, ite_true, ite_false,
      show ¬ j₁.1 < 2 ^ (r - 1) from not_lt.mpr h1] at hcol
    exact absurd hcol zero_ne_one
  · ext; omega

theorem zero_notMem_hammingFamilySet {r : ℕ} (hr : 1 ≤ r) :
    (0 : Fin (r + 1) → ZMod 2) ∉ hammingFamilySet r := by
  rw [hammingFamilySet_def, Finset.mem_image]
  rintro ⟨j, _, hj⟩
  rcases Nat.lt_or_ge j.1 (2 ^ (r - 1)) with hlt | hge
  · have hv := congrFun hj ⟨r - 1, by omega⟩
    simp [hammingFamilyCol, hlt] at hv
  · have hv := congrFun hj ⟨r, by omega⟩
    have hnot : ¬ j.1 < 2 ^ (r - 1) := not_lt.mpr hge
    simp [hammingFamilyCol, hnot] at hv

private lemma nat_sum_bits_lt_two_pow (n : ℕ) (f : Fin n → ZMod 2) :
    (∑ i : Fin n, if f i = 1 then 2 ^ (n - 1 - i.1) else 0) < 2 ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, pow_succ']
    have hcast : ∑ i : Fin m, (if f i.castSucc = 1 then 2 ^ (m + 1 - 1 - i.castSucc.1) else 0) =
        2 * ∑ i : Fin m, (if f i.castSucc = 1 then 2 ^ (m - 1 - i.1) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fin.val_castSucc, show m + 1 - 1 - i.1 = (m - 1 - i.1) + 1 by omega, pow_succ']
      split_ifs <;> ring
    have hlast : (if f (Fin.last m) = 1 then 2 ^ (m + 1 - 1 - (Fin.last m).1) else 0) ≤ 1 := by
      rw [Fin.val_last, show m + 1 - 1 - m = 0 by omega, pow_zero]
      split_ifs <;> omega
    rw [hcast]
    have ih' := ih (fun i ↦ f i.castSucc)
    omega

private lemma nat_testBit_sum_bits (n : ℕ) (f : Fin n → ZMod 2) (k : Fin n) :
    Nat.testBit (∑ a : Fin n, if f a = 1 then 2 ^ (n - 1 - a.1) else 0) (n - 1 - k.1) =
      decide (f k = 1) := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    let bit0 : ℕ := if f (Fin.last m) = 1 then 1 else 0
    have hcast : (∑ a : Fin m, if f a.castSucc = 1 then 2 ^ (m + 1 - 1 - a.castSucc.1) else 0) =
        2 * ∑ a : Fin m, if f a.castSucc = 1 then 2 ^ (m - 1 - a.1) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Fin.val_castSucc, show m + 1 - 1 - a.1 = (m - 1 - a.1) + 1 by omega, pow_succ']
      split_ifs <;> ring
    have hbit0 : (if f (Fin.last m) = 1 then 2 ^ (m + 1 - 1 - (Fin.last m).1) else 0) =
        bit0 := by
      rw [Fin.val_last, show m + 1 - 1 - m = 0 by omega, pow_zero]
    rw [hcast, hbit0]
    cases k using Fin.lastCases with
    | last =>
      rw [Fin.val_last, show m + 1 - 1 - m = 0 by omega, Nat.testBit_zero]
      dsimp only [bit0]
      split_ifs with hf <;> simp [hf, Nat.add_mod]
    | cast k' =>
      rw [Fin.val_castSucc, show m + 1 - 1 - k'.1 = (m - 1 - k'.1) + 1 by omega,
        Nat.testBit_succ, Nat.mul_add_div (by decide : 0 < 2)]
      have hdiv0 : bit0 / 2 = 0 := by dsimp only [bit0]; split_ifs <;> decide
      rw [hdiv0, add_zero]
      exact ih (fun a ↦ f a.castSucc) k'

private lemma mem_hammingFamilySet_iff {r : ℕ} (hr : 1 ≤ r) (v : Fin (r + 1) → ZMod 2) :
    v ∈ hammingFamilySet r ↔
      (v = fun i ↦ if i.1 = r then 1 else 0) ∨
      (v ⟨r - 1, by omega⟩ = 1 ∧ v ⟨r, by omega⟩ =
        if ∀ i : Fin (r - 1), v ⟨i.1, by omega⟩ = 0 then 1 else 0) := by
  constructor
  · intro hv
    rw [hammingFamilySet_def, Finset.mem_image] at hv
    obtain ⟨j, _, rfl⟩ := hv
    rcases Nat.lt_or_ge j.1 (2 ^ (r - 1)) with hlt | hge
    · right
      have hnot2 : ¬ r < r - 1 := by omega
      have hne : r ≠ r - 1 := by omega
      have hzero : (∀ i : Fin (r - 1),
          (if Nat.testBit j.1 (r - 2 - i.1) then (1 : ZMod 2) else 0) = 0) ↔ j.1 = 0 := by
        constructor
        · intro hall
          refine Nat.eq_of_testBit_eq fun k ↦ ?_
          rw [Nat.zero_testBit]
          by_cases hk : k < r - 1
          · have hi := hall ⟨r - 2 - k, by omega⟩
            rw [show r - 2 - (r - 2 - k) = k by omega] at hi
            revert hi; cases Nat.testBit j.1 k <;> decide
          · exact Nat.testBit_lt_two_pow (hlt.trans_le
              (Nat.pow_le_pow_right (by decide) (by omega)))
        · intro hj0 i
          simp [hj0]
      have hcond : (∀ i : Fin (r - 1), hammingFamilyCol r j ⟨i.1, by omega⟩ = 0) ↔ j.1 = 0 := by
        simpa [hammingFamilyCol, hlt, Fin.is_lt] using hzero
      refine ⟨by simp [hammingFamilyCol, hlt], ?_⟩
      by_cases hj0 : j.1 = 0
      · rw [ite_eq_left (hcond.mpr hj0)]
        simp [hammingFamilyCol, hnot2, hne, hj0]
      · rw [ite_eq_right (mt hcond.mp hj0)]
        simp [hammingFamilyCol, hlt, hnot2, hne, hj0]
    · left
      ext i
      have hnot : ¬ j.1 < 2 ^ (r - 1) := not_lt.mpr hge
      simp [hammingFamilyCol, hnot]
  · rintro (rfl | ⟨h1, h2⟩)
    · rw [hammingFamilySet_def, Finset.mem_image]
      refine ⟨⟨2 ^ (r - 1), Nat.lt_succ_self _⟩, Finset.mem_univ _, ?_⟩
      ext i
      simp [hammingFamilyCol]
    · rw [hammingFamilySet_def, Finset.mem_image]
      let j : ℕ := ∑ i : Fin (r - 1), if v ⟨i.1, by omega⟩ = 1 then 2 ^ (r - 2 - i.1) else 0
      have hj_lt : j < 2 ^ (r - 1) := by
        simpa [j, Nat.sub_sub] using nat_sum_bits_lt_two_pow (r - 1) (fun i ↦ v ⟨i.1, by omega⟩)
      refine ⟨⟨j, by omega⟩, Finset.mem_univ _, ?_⟩
      ext i
      rcases lt_trichotomy i.1 (r - 1) with hi | hi | hi
      · have hbit : Nat.testBit j (r - 2 - i.1) = decide (v i = 1) := by
          have hb := nat_testBit_sum_bits (r - 1) (fun a : Fin (r - 1) ↦ v ⟨a.1, by omega⟩)
            ⟨i.1, hi⟩
          simpa only [j, show (r - 1) - 1 - i.1 = r - 2 - i.1 by omega,
            show ∀ a : Fin (r - 1), (r - 1) - 1 - a.1 = r - 2 - a.1 by intro a; omega] using hb
        simp only [hammingFamilyCol, hj_lt, hi, ite_true, hbit]
        by_cases hvi : v i = 1
        · simp [hvi]
        · simp [ParityPolyRing.zmod2_eq_zero_of_ne_one hvi]
      · have hi_eq : i = ⟨r - 1, by omega⟩ := Fin.ext hi
        rw [hi_eq, h1]
        simp [hammingFamilyCol, hj_lt]
      · have hilt := i.isLt
        have hi_eq : i.1 = r := by omega
        have hfin : i = ⟨r, by omega⟩ := Fin.ext hi_eq
        have hnot1 : ¬ i.1 < r - 1 := by omega
        have hnot2 : i.1 ≠ r - 1 := by omega
        have hj0 : j = 0 ↔ ∀ a : Fin (r - 1), v ⟨a.1, by omega⟩ = 0 := by
          constructor
          · intro h0 a
            have hle : (if v ⟨a.1, by omega⟩ = 1 then 2 ^ (r - 2 - a.1) else 0) ≤ j :=
              Finset.single_le_sum (f := fun a : Fin (r - 1) ↦
                if v ⟨a.1, by omega⟩ = 1 then 2 ^ (r - 2 - a.1) else 0)
                (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)
            rw [h0] at hle
            by_cases hva : v ⟨a.1, by omega⟩ = 1
            · rw [ite_eq_left hva] at hle
              exact absurd hle (Nat.not_le_of_gt (Nat.two_pow_pos _))
            · exact ParityPolyRing.zmod2_eq_zero_of_ne_one hva
          · intro hall
            refine Finset.sum_eq_zero fun a _ ↦ ?_
            simp [hall a]
        simp only [hammingFamilyCol, hj_lt, hnot1, hnot2, ite_false, ite_true]
        rw [hfin, h2]
        by_cases hjz : j = 0
        · rw [ite_eq_left hjz, ite_eq_left (hj0.mp hjz)]
        · rw [ite_eq_right hjz, ite_eq_right (mt hj0.mpr hjz)]

private lemma eq_zero_iff_of_add_eq_zero_of_eq_zero {r : ℕ}
    {w₁ w₂ w₃ : Fin (r + 1) → ZMod 2} (hsum : w₁ + w₂ + w₃ = 0)
    (hw1 : ∀ i : Fin (r - 1), w₁ ⟨i.1, by omega⟩ = 0) :
    (∀ i : Fin (r - 1), w₂ ⟨i.1, by omega⟩ = 0) ↔
      (∀ i : Fin (r - 1), w₃ ⟨i.1, by omega⟩ = 0) := by
  refine forall_congr' fun i ↦ ?_
  have hsi := congrFun hsum ⟨i.1, by omega⟩
  simp only [Pi.add_apply, Pi.zero_apply, hw1 i, zero_add] at hsi
  rw [← CharTwo.sub_eq_add, sub_eq_zero] at hsi
  rw [hsi]

/-- No three vectors in `hammingFamilySet r` sum to zero (`1 ≤ r`). -/
theorem hammingFamilySet_sum_ne_zero {r : ℕ} (hr : 1 ≤ r) :
    ∀ w₁ ∈ hammingFamilySet r, ∀ w₂ ∈ hammingFamilySet r, ∀ w₃ ∈ hammingFamilySet r,
      w₁ + w₂ + w₃ ≠ 0 := by
  intro w₁ hw₁ w₂ hw₂ w₃ hw₃ hsum
  have h1 := (mem_hammingFamilySet_iff hr w₁).mp hw₁
  have h2 := (mem_hammingFamilySet_iff hr w₂).mp hw₂
  have h3 := (mem_hammingFamilySet_iff hr w₃).mp hw₃
  let iRm1 : Fin (r + 1) := ⟨r - 1, by omega⟩
  let iR : Fin (r + 1) := ⟨r, by omega⟩
  have hsumRm1 : w₁ iRm1 + w₂ iRm1 + w₃ iRm1 = 0 := congrFun hsum iRm1
  have hsumR : w₁ iR + w₂ iR + w₃ iR = 0 := congrFun hsum iR
  have hlast_eq : ∀ w, (w = fun i : Fin (r + 1) ↦ if i.1 = r then (1 : ZMod 2) else 0) →
      w iRm1 = 0 ∧ w iR = 1 := fun w hw ↦ by
    subst hw; simp [iRm1, iR, show r - 1 ≠ r by omega]
  rcases h1 with h1 | ⟨h1m, h1r⟩ <;> rcases h2 with h2 | ⟨h2m, h2r⟩ <;>
    rcases h3 with h3 | ⟨h3m, h3r⟩
  · have a1 := hlast_eq w₁ h1; have a2 := hlast_eq w₂ h2; have a3 := hlast_eq w₃ h3
    rw [a1.2, a2.2, a3.2] at hsumR; revert hsumR; decide
  · have a1 := hlast_eq w₁ h1; have a2 := hlast_eq w₂ h2
    rw [a1.1, a2.1, h3m] at hsumRm1; revert hsumRm1; decide
  · have a1 := hlast_eq w₁ h1; have a3 := hlast_eq w₃ h3
    rw [a1.1, h2m, a3.1] at hsumRm1; revert hsumRm1; decide
  · have a1 := hlast_eq w₁ h1
    rw [a1.2, h2r, h3r] at hsumR
    have heq := eq_zero_iff_of_add_eq_zero_of_eq_zero hsum fun i ↦ by
      rw [h1]; simp [show i.1 ≠ r by omega]
    by_cases hw2 : ∀ i : Fin (r - 1), w₂ ⟨i.1, by omega⟩ = 0
    · rw [ite_eq_left hw2, ite_eq_left (heq.mp hw2)] at hsumR; revert hsumR; decide
    · rw [ite_eq_right hw2, ite_eq_right (mt heq.mpr hw2)] at hsumR; revert hsumR; decide
  · have a2 := hlast_eq w₂ h2; have a3 := hlast_eq w₃ h3
    rw [h1m, a2.1, a3.1] at hsumRm1; revert hsumRm1; decide
  · have a2 := hlast_eq w₂ h2
    rw [h1r, a2.2, h3r] at hsumR
    have heq := eq_zero_iff_of_add_eq_zero_of_eq_zero
      (show w₂ + w₁ + w₃ = 0 by rw [← hsum]; abel) fun i ↦ by
        rw [h2]; simp [show i.1 ≠ r by omega]
    by_cases hw1 : ∀ i : Fin (r - 1), w₁ ⟨i.1, by omega⟩ = 0
    · rw [ite_eq_left hw1, ite_eq_left (heq.mp hw1)] at hsumR; revert hsumR; decide
    · rw [ite_eq_right hw1, ite_eq_right (mt heq.mpr hw1)] at hsumR; revert hsumR; decide
  · have a3 := hlast_eq w₃ h3
    rw [h1r, h2r, a3.2] at hsumR
    have heq := eq_zero_iff_of_add_eq_zero_of_eq_zero
      (show w₃ + w₁ + w₂ = 0 by rw [← hsum]; abel) fun i ↦ by
        rw [h3]; simp [show i.1 ≠ r by omega]
    by_cases hw1 : ∀ i : Fin (r - 1), w₁ ⟨i.1, by omega⟩ = 0
    · rw [ite_eq_left hw1, ite_eq_left (heq.mp hw1)] at hsumR; revert hsumR; decide
    · rw [ite_eq_right hw1, ite_eq_right (mt heq.mpr hw1)] at hsumR; revert hsumR; decide
  · rw [h1m, h2m, h3m] at hsumRm1; revert hsumRm1; decide

/-- Any three distinct vectors in `hammingFamilySet r` are linearly independent over `ZMod 2`. -/
theorem linearIndependent_three_hammingFamilySet {r : ℕ} (hr : 1 ≤ r)
    {w₁ w₂ w₃ : Fin (r + 1) → ZMod 2}
    (hw₁ : w₁ ∈ hammingFamilySet r) (hw₂ : w₂ ∈ hammingFamilySet r)
    (hw₃ : w₃ ∈ hammingFamilySet r) (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃) (h23 : w₂ ≠ w₃) :
    LinearIndependent (ZMod 2) ![w₁, w₂, w₃] :=
  linearIndependent_three_of_sum_ne_zero (zero_notMem_hammingFamilySet hr)
    (hammingFamilySet_sum_ne_zero hr) hw₁ hw₂ hw₃ h12 h13 h23

/-- The Cayley graph `SimpleGraph.addCayley (hammingFamilySet r)` is triangle-free for `1 ≤ r`. -/
theorem cliqueFree_three_hammingFamily {r : ℕ} (hr : 1 ≤ r) :
    (addCayley (hammingFamilySet r : Set (Fin (r + 1) → ZMod 2))).CliqueFree 3 :=
  cliqueFree_three_addCayley_of_linearIndep (zero_notMem_hammingFamilySet hr)
    fun _ _ _ hw₁ hw₂ hw₃ h12 h13 h23 ↦
      linearIndependent_three_hammingFamilySet hr hw₁ hw₂ hw₃ h12 h13 h23

/-- The linear code checked by `cosetParityMatrix (addCayley (hammingFamilySet r))` is a binary
storage code on `addCayley (hammingFamilySet r)`. -/
theorem isStorageCode_hammingFamily (r : ℕ) :
    IsStorageCode (addCayley (hammingFamilySet r : Set (Fin (r + 1) → ZMod 2)))
      ((cosetParityMatrix (addCayley (hammingFamilySet r :
        Set (Fin (r + 1) → ZMod 2)))).checkedBy : Set ((Fin (r + 1) → ZMod 2) → ZMod 2)) :=
  isStorageCode_checkedBy_cosetParityMatrix _

namespace ParityPolyRing

/-- The polynomial `f_r = (x_r + 1)(x_{r+1} + 1) + x_r ∏_{i=1}^{r-1} (x_i + 1)` in `P_{r+1}`
(0-indexed coordinates `⟨0, _⟩, ..., ⟨r, _⟩`). -/
noncomputable def hammingFamilyPoly (r : ℕ) : ParityPolyRing (Fin (r + 1)) :=
  (genX ⟨r - 1, by omega⟩ + 1) * (genX ⟨r, by omega⟩ + 1) +
    genX ⟨r - 1, by omega⟩ * ∏ i : Fin (r - 1), (genX ⟨i.1, by omega⟩ + 1)

theorem hammingFamilyPoly_def (r : ℕ) :
    hammingFamilyPoly r =
      (genX ⟨r - 1, by omega⟩ + 1) * (genX ⟨r, by omega⟩ + 1) +
        genX ⟨r - 1, by omega⟩ * ∏ i : Fin (r - 1), (genX ⟨i.1, by omega⟩ + 1) := rfl

private lemma coeff_hammingFamilyPoly_iff {r : ℕ} (hr : 1 ≤ r) (v : Fin (r + 1) → ZMod 2) :
    (wordSpaceEquiv (Fin (r + 1))).symm (hammingFamilyPoly r) v = 1 ↔
      v = 0 ∨ v ∈ hammingFamilySet r := by
  let iRm1 : Fin (r + 1) := ⟨r - 1, by omega⟩
  let iR : Fin (r + 1) := ⟨r, by omega⟩
  let bShort : Finset (Fin (r + 1)) := {iRm1, iR}
  let bLong : Finset (Fin (r + 1)) := Finset.univ.image fun i : Fin (r - 1) ↦ ⟨i.1, by omega⟩
  have hdisj : Disjoint ({iRm1} : Finset (Fin (r + 1))) bLong := by
    rw [Finset.disjoint_left]
    intro x hx hxL
    rw [Finset.mem_singleton.mp hx] at hxL
    rcases Finset.mem_image.mp hxL with ⟨i, _, hi⟩
    have hi_lt := i.isLt
    have hval := congrArg Fin.val hi
    dsimp only [iRm1] at hval
    omega
  have hshort_eq : (genX iRm1 + 1 : ParityPolyRing (Fin (r + 1))) * (genX iR + 1) =
      shiftedMonom bShort := by
    have hne : iRm1 ≠ iR := by simp [iRm1, iR, Fin.ext_iff]; omega
    rw [shiftedMonom_def, Finset.prod_pair hne]
  have hlong_eq : genX iRm1 * (∏ i : Fin (r - 1), (genX ⟨i.1, by omega⟩ + 1 :
      ParityPolyRing (Fin (r + 1)))) = monom {iRm1} * shiftedMonom bLong := by
    rw [monom_singleton, shiftedMonom_def]
    congr 1
    symm
    exact Finset.prod_image fun a _ b _ hab ↦ Fin.ext (congrArg (Fin.val (n := r + 1)) hab)
  have hpoly : hammingFamilyPoly r = shiftedMonom bShort + monom {iRm1} * shiftedMonom bLong := by
    rw [hammingFamilyPoly_def, hshort_eq, hlong_eq]
  rw [hpoly, map_add, Pi.add_apply, coeff_shiftedMonom_eq,
    coeff_shiftedMonom_mul_monom {iRm1} bLong hdisj]
  have hcond1 : (∀ i, v i = 1 → i ∈ bShort) ↔ ∀ i : Fin (r - 1), v ⟨i.1, by omega⟩ = 0 := by
    constructor
    · intro hall i
      by_contra hnz
      have hi := hall ⟨i.1, by omega⟩ (zmod2_eq_one_of_ne_zero hnz)
      have hi_lt := i.isLt
      simp only [bShort, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, iRm1, iR] at hi
      omega
    · intro hlow i hi1
      rcases Nat.lt_or_ge i.1 (r - 1) with hlt | hge
      · have h0 := hlow ⟨i.1, hlt⟩
        have hie : (⟨i.1, by omega⟩ : Fin (r + 1)) = i := Fin.ext rfl
        rw [hie, hi1] at h0
        exact absurd h0 one_ne_zero
      · have hilt := i.isLt
        rcases (by omega : i.1 = r - 1 ∨ i.1 = r) with heq | heq
        · simp [bShort, Fin.ext_iff, iRm1, heq]
        · simp [bShort, Fin.ext_iff, iR, heq]
  have hcond2 : ((∀ i ∈ ({iRm1} : Finset _), v i = 1) ∧
      (∀ i ∉ ({iRm1} : Finset _), v i = 1 → i ∈ bLong)) ↔
      v iRm1 = 1 ∧ v iR = 0 := by
    simp only [Finset.mem_singleton, forall_eq]
    constructor
    · rintro ⟨hm, hr0⟩
      refine ⟨hm, ?_⟩
      by_contra hnz
      have hi := hr0 iR (by simp [iRm1, iR, Fin.ext_iff]; omega) (zmod2_eq_one_of_ne_zero hnz)
      rcases Finset.mem_image.mp hi with ⟨k, _, hk⟩
      have hklt := k.isLt
      have hval := congrArg Fin.val hk
      dsimp only [iR] at hval
      omega
    · rintro ⟨hm, hr0⟩
      refine ⟨hm, fun i hne hi1 ↦ ?_⟩
      rcases Nat.lt_or_ge i.1 (r - 1) with hlt | hge
      · exact Finset.mem_image.mpr ⟨⟨i.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · have hilt := i.isLt
        rcases (by omega : i.1 = r - 1 ∨ i.1 = r) with heq | heq
        · exact absurd (Fin.ext heq) hne
        · have hie : i = iR := Fin.ext heq
          rw [← hie, hi1] at hr0
          exact absurd hr0 one_ne_zero
  rw [ite_congr (propext hcond1) (fun _ ↦ rfl) (fun _ ↦ rfl),
    ite_congr (propext hcond2) (fun _ ↦ rfl) (fun _ ↦ rfl),
    mem_hammingFamilySet_iff hr v]
  by_cases hlow : ∀ i : Fin (r - 1), v ⟨i.1, by omega⟩ = 0
  · have hzero_iff : v = 0 ↔ v iRm1 = 0 ∧ v iR = 0 := by
      constructor
      · intro h; subst h; exact ⟨rfl, rfl⟩
      · rintro ⟨hm, hr0⟩
        ext i
        rcases Nat.lt_or_ge i.1 (r - 1) with hlt | hge
        · exact hlow ⟨i.1, hlt⟩
        · have hilt := i.isLt
          rcases (by omega : i.1 = r - 1 ∨ i.1 = r) with heq | heq
          · exact (Fin.ext heq : i = iRm1) ▸ hm
          · exact (Fin.ext heq : i = iR) ▸ hr0
    have hlast_iff : (v = fun i ↦ if i.1 = r then 1 else 0) ↔ v iRm1 = 0 ∧ v iR = 1 := by
      constructor
      · intro h; rw [h]; simp [iRm1, iR, show r - 1 ≠ r by omega]
      · rintro ⟨hm, hr0⟩
        ext i
        rcases Nat.lt_or_ge i.1 (r - 1) with hlt | hge
        · rw [ite_eq_right (by omega)]; exact hlow ⟨i.1, hlt⟩
        · have hilt := i.isLt
          rcases (by omega : i.1 = r - 1 ∨ i.1 = r) with heq | heq
          · rw [ite_eq_right (by omega)]; exact (Fin.ext heq : i = iRm1) ▸ hm
          · rw [ite_eq_left heq]; exact (Fin.ext heq : i = iR) ▸ hr0
    rw [ite_eq_left hlow]
    rcases zmod2_eq_zero_or_one (v iRm1) with hm | hm <;>
      rcases zmod2_eq_zero_or_one (v iR) with hr0 | hr0
    · simp [hzero_iff.mpr ⟨hm, hr0⟩]
    · have hl := hlast_iff.mpr ⟨hm, hr0⟩
      simp [hl, iRm1, iR, show r - 1 ≠ r by omega]
    · have hz : v ≠ 0 := fun h ↦ by rw [h] at hm; exact zero_ne_one hm
      have hl : v ≠ fun i ↦ if i.1 = r then 1 else 0 := fun h ↦ by
        have h' := congrFun h iRm1
        simp [iRm1, show r - 1 ≠ r by omega, hm] at h'
      simp [hm, hr0, hz, hl, iRm1, iR, CharTwo.add_self_eq_zero]
    · have hz : v ≠ 0 := fun h ↦ by rw [h] at hm; exact zero_ne_one hm
      have hl : v ≠ fun i ↦ if i.1 = r then 1 else 0 := fun h ↦ by
        have h' := congrFun h iRm1
        simp [iRm1, show r - 1 ≠ r by omega, hm] at h'
      simp [hm, hr0, hz, hl, iRm1, iR]
  · have hz : v ≠ 0 := fun h ↦ hlow fun i ↦ by rw [h]; rfl
    have hl : v ≠ fun i ↦ if i.1 = r then 1 else 0 := fun h ↦ by
      apply hlow; intro i; rw [h]; simp [show i.1 ≠ r by omega]
    rw [ite_eq_right hlow, zero_add]
    rcases zmod2_eq_zero_or_one (v iRm1) with hm | hm <;>
      rcases zmod2_eq_zero_or_one (v iR) with hr0 | hr0 <;>
      simp [hz, hl, hm, hr0, iRm1, iR]

/-- `polyOfSubset (insert 0 (hammingFamilySet r)) = hammingFamilyPoly r` for `1 ≤ r`. -/
theorem polyOfSubset_hammingFamilySet {r : ℕ} (hr : 1 ≤ r) :
    polyOfSubset (insert 0 (hammingFamilySet r)) = hammingFamilyPoly r := by
  apply (wordSpaceEquiv (Fin (r + 1))).symm.injective
  ext v
  rw [coeff_polyOfSubset_eq]
  by_cases hv : v ∈ insert 0 (hammingFamilySet r)
  · have hv' : v = 0 ∨ v ∈ hammingFamilySet r := Finset.mem_insert.mp hv
    rw [ite_eq_left hv, ((coeff_hammingFamilyPoly_iff hr v).mpr hv').symm]
  · have hv' : ¬ (v = 0 ∨ v ∈ hammingFamilySet r) := mt Finset.mem_insert.mpr hv
    have hnz : (wordSpaceEquiv (Fin (r + 1))).symm (hammingFamilyPoly r) v ≠ 1 :=
      mt (coeff_hammingFamilyPoly_iff hr v).mp hv'
    rw [ite_eq_right hv, (zmod2_eq_zero_of_ne_one hnz).symm]

/-- Ideal inclusion for `hammingFamilyPoly r`:
`(⟨x_r + 1⟩ + ⟨x_{r+1} + 1⟩) * ∑_{i=1}^{r-1} ⟨x_i + 1⟩ ≤ annIdeal (hammingFamilyPoly r)`. -/
theorem hammingFamily_ideal_inclusion {r : ℕ} (hr : 1 ≤ r) :
    (Ideal.span {genX ⟨r - 1, by omega⟩ + 1} + Ideal.span {genX ⟨r, by omega⟩ + 1}) *
      ∑ i : Fin (r - 1), Ideal.span {genX ⟨i.1, by omega⟩ + 1} ≤
      annIdeal (hammingFamilyPoly r) := by
  let bShort : Finset (Fin (r + 1)) := {⟨r - 1, by omega⟩, ⟨r, by omega⟩}
  let bLong : Finset (Fin (r + 1)) := Finset.univ.image fun i : Fin (r - 1) ↦ ⟨i.1, by omega⟩
  have h1 : Ideal.span {genX ⟨r - 1, by omega⟩ + 1} + Ideal.span {genX ⟨r, by omega⟩ + 1} =
      ∑ j ∈ bShort, Ideal.span {genX j + 1} := by
    have hne : (⟨r - 1, by omega⟩ : Fin (r + 1)) ≠ ⟨r, by omega⟩ := by
      simp [Fin.ext_iff]; omega
    rw [Finset.sum_pair hne]
  have h2 : (∑ i : Fin (r - 1), Ideal.span {genX ⟨i.1, by omega⟩ + 1} :
      Ideal (ParityPolyRing (Fin (r + 1)))) = ∑ j ∈ bLong, Ideal.span {genX j + 1} :=
    sum_span_genX_add_one_image (fun i : Fin (r - 1) ↦ (⟨i.1, by omega⟩ : Fin (r + 1)))
  rw [h1, h2]
  let vars : Bool → Finset (Fin (r + 1)) := fun b ↦ if b then bShort else bLong
  have hprod_eq : (∑ j ∈ bShort, Ideal.span {genX j + 1}) *
      (∑ j ∈ bLong, Ideal.span {genX j + 1}) =
      ∏ b ∈ (Finset.univ : Finset Bool), ∑ j ∈ vars b, Ideal.span {genX j + 1} := by
    rw [Fintype.prod_bool]
    rfl
  rw [hprod_eq]
  refine prod_sum_span_le_annIdeal Finset.univ vars (hammingFamilyPoly r) fun g hg ↦ ?_
  have hT : g true ∈ bShort := hg true (Finset.mem_univ true)
  have hF : g false ∈ bLong := hg false (Finset.mem_univ false)
  rw [Fintype.prod_bool]
  let aT : ParityPolyRing (Fin (r + 1)) := genX (g true) + 1
  let aF : ParityPolyRing (Fin (r + 1)) := genX (g false) + 1
  let pShort : ParityPolyRing (Fin (r + 1)) :=
    (genX ⟨r - 1, by omega⟩ + 1) * (genX ⟨r, by omega⟩ + 1)
  let pLong : ParityPolyRing (Fin (r + 1)) :=
    genX ⟨r - 1, by omega⟩ * ∏ i : Fin (r - 1), (genX ⟨i.1, by omega⟩ + 1)
  have hshort_ann : aT * pShort = 0 := by
    dsimp only [aT, pShort]
    rcases Finset.mem_insert.mp hT with htm | htr
    · rw [htm, ← mul_assoc, ← sq, genX_add_one_sq, zero_mul]
    · rw [Finset.mem_singleton.mp htr, mul_left_comm, ← sq, genX_add_one_sq, mul_zero]
  have hlong_ann : aF * pLong = 0 := by
    dsimp only [aF, pLong]
    rcases Finset.mem_image.mp hF with ⟨i, _, hi⟩
    have hprod := (Finset.mul_prod_erase Finset.univ
      (fun k : Fin (r - 1) ↦ (genX ⟨k.1, by omega⟩ + 1 : ParityPolyRing (Fin (r + 1))))
      (Finset.mem_univ i)).symm
    rw [← hi, hprod]
    calc (genX (⟨i.1, by omega⟩ : Fin (r + 1)) + 1) *
          (genX (⟨r - 1, by omega⟩ : Fin (r + 1)) *
            ((genX (⟨i.1, by omega⟩ : Fin (r + 1)) + 1) *
              ∏ x ∈ Finset.univ.erase i, (genX (⟨x.1, by omega⟩ : Fin (r + 1)) + 1)))
        = (genX (⟨i.1, by omega⟩ : Fin (r + 1)) + 1) ^ 2 *
            (genX (⟨r - 1, by omega⟩ : Fin (r + 1)) *
              ∏ x ∈ Finset.univ.erase i, (genX (⟨x.1, by omega⟩ : Fin (r + 1)) + 1)) := by ring
      _ = 0 := by rw [genX_add_one_sq, zero_mul]
  rw [hammingFamilyPoly_def]
  have hgoal : (aT * aF) * (pShort + pLong) = 0 := by
    rw [mul_add, mul_comm aT aF, mul_assoc aF aT pShort, hshort_ann, mul_zero, zero_add,
      mul_assoc aF aT pLong, mul_comm aT pLong, ← mul_assoc aF pLong aT, hlong_ann, zero_mul]
  exact hgoal

end ParityPolyRing

/-- Linear equivalence between the Hamming-family storage code and
`annIdeal (hammingFamilyPoly r)` for `1 ≤ r`. -/
noncomputable def checkedByHammingFamilyEquivAnnIdeal {r : ℕ} (hr : 1 ≤ r) :
    (cosetParityMatrix
      (addCayley (hammingFamilySet r : Set (Fin (r + 1) → ZMod 2)))).checkedBy ≃ₗ[ZMod 2]
      (ParityPolyRing.annIdeal (ParityPolyRing.hammingFamilyPoly r) :
        Ideal (ParityPolyRing (Fin (r + 1)))) :=
  checkedByAddCayleyEquivAnnIdeal (zero_notMem_hammingFamilySet hr)
    (ParityPolyRing.polyOfSubset_hammingFamilySet hr)

/-- Theorem `hammingRate` (rate bounds): for `1 ≤ r`, the Hamming-family storage code satisfies
`3/4 * (1 - 2^(-(r - 1))) ≤ R ≤ 3/4`. -/
theorem hammingFamily_rate_bounds {r : ℕ} (hr : 1 ≤ r) :
    (3 / 4 : ℝ) * (1 - 1 / (2 : ℝ) ^ (r - 1)) ≤
      codeRate (ZMod 2)
        (cosetParityMatrix
          (addCayley (hammingFamilySet r : Set (Fin (r + 1) → ZMod 2)))).checkedBy ∧
    codeRate (ZMod 2)
        (cosetParityMatrix
          (addCayley (hammingFamilySet r : Set (Fin (r + 1) → ZMod 2)))).checkedBy ≤ 3 / 4 := by
  rw [codeRate_checkedBy_addCayley_eq_idealRate_annIdeal (zero_notMem_hammingFamilySet hr)
    (ParityPolyRing.polyOfSubset_hammingFamilySet hr)]
  constructor
  · have hrate :
        ParityPolyRing.idealRate
          ((Ideal.span {ParityPolyRing.genX (⟨r - 1, by omega⟩ : Fin (r + 1)) + 1} +
              Ideal.span {ParityPolyRing.genX ⟨r, by omega⟩ + 1}) *
            ∑ i : Fin (r - 1), Ideal.span {ParityPolyRing.genX ⟨i.1, by omega⟩ + 1}) =
          (3 / 4 : ℝ) * (1 - 1 / (2 : ℝ) ^ (r - 1)) := by
      let bShort : Finset (Fin (r + 1)) := {⟨r - 1, by omega⟩, ⟨r, by omega⟩}
      let bLong : Finset (Fin (r + 1)) := Finset.univ.image fun i : Fin (r - 1) ↦ ⟨i.1, by omega⟩
      have hne : (⟨r - 1, by omega⟩ : Fin (r + 1)) ≠ ⟨r, by omega⟩ := by
        simp [Fin.ext_iff]; omega
      have h1 : Ideal.span {ParityPolyRing.genX (⟨r - 1, by omega⟩ : Fin (r + 1)) + 1} +
          Ideal.span {ParityPolyRing.genX ⟨r, by omega⟩ + 1} =
          ∑ j ∈ bShort, Ideal.span {ParityPolyRing.genX j + 1} := by
        rw [Finset.sum_pair hne]
      have h2 : (∑ i : Fin (r - 1),
          Ideal.span {ParityPolyRing.genX (⟨i.1, by omega⟩ : Fin (r + 1)) + 1}) =
          ∑ j ∈ bLong, Ideal.span {ParityPolyRing.genX j + 1} :=
        ParityPolyRing.sum_span_genX_add_one_image
          (fun i : Fin (r - 1) ↦ (⟨i.1, by omega⟩ : Fin (r + 1)))
      let vars : Bool → Finset (Fin (r + 1)) := fun b ↦ if b then bShort else bLong
      have hdisj : ((Finset.univ : Finset Bool) : Set Bool).Pairwise
          (Function.onFun Disjoint vars) := by
        intro a _ b _ hab
        rw [Function.onFun, Finset.disjoint_left]
        intro x hxa hxb
        cases a <;> cases b
        · exact hab rfl
        · dsimp only [vars] at hxa hxb
          rcases Finset.mem_image.mp hxa with ⟨i, _, rfl⟩
          have hilt := i.isLt
          rcases Finset.mem_insert.mp hxb with h | h
          · simp only [Fin.ext_iff] at h; omega
          · rw [Finset.mem_singleton] at h; simp only [Fin.ext_iff] at h; omega
        · dsimp only [vars] at hxa hxb
          rcases Finset.mem_image.mp hxb with ⟨i, _, rfl⟩
          have hilt := i.isLt
          rcases Finset.mem_insert.mp hxa with h | h
          · simp only [Fin.ext_iff] at h; omega
          · rw [Finset.mem_singleton] at h; simp only [Fin.ext_iff] at h; omega
        · exact hab rfl
      have hcardS : bShort.card = 2 := Finset.card_pair hne
      have hcardL : bLong.card = r - 1 := by
        dsimp only [bLong]
        rw [Finset.card_image_of_injective _
            (show Function.Injective (fun i : Fin (r - 1) ↦ (⟨i.1, by omega⟩ : Fin (r + 1)))
              from fun a b h ↦ Fin.ext (congrArg (Fin.val (n := r + 1)) h)),
          Finset.card_fin]
      rw [h1, h2, show (∑ j ∈ bShort, Ideal.span {ParityPolyRing.genX j + 1}) *
          (∑ j ∈ bLong, Ideal.span {ParityPolyRing.genX j + 1}) =
          ∏ b ∈ Finset.univ, ∑ j ∈ vars b, Ideal.span {ParityPolyRing.genX j + 1} by
            rw [Fintype.prod_bool]; rfl,
        ParityPolyRing.idealRate_prod_sum_span_genX_add_one_eq Finset.univ vars hdisj,
        Fintype.prod_bool]
      dsimp only [vars]
      rw [ite_eq_left rfl, ite_eq_right (by decide), hcardS, hcardL]
      norm_num
    rw [← hrate]
    exact ParityPolyRing.idealRate_mono (ParityPolyRing.hammingFamily_ideal_inclusion hr)
  · rw [← ParityPolyRing.polyOfSubset_hammingFamilySet hr]
    let T : Finset (Fin (r + 1)) := {⟨r - 1, by omega⟩, ⟨r, by omega⟩}
    have hT_card : T.card = 2 := by
      apply Finset.card_pair
      simp [Fin.ext_iff]; omega
    have hfilt : ((insert 0 (hammingFamilySet r)).filter fun w ↦ ∀ i ∈ T, w i = 1) =
        {hammingFamilyCol r ⟨0, Nat.succ_pos _⟩} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | hw, hT⟩
        · have h0 := hT ⟨r, by omega⟩ (by simp [T]); simp at h0
        · have hm1 := hT ⟨r - 1, by omega⟩ (by simp [T])
          have hmR := hT ⟨r, by omega⟩ (by simp [T])
          rcases (mem_hammingFamilySet_iff hr w).mp hw with hlast | ⟨_, hr2⟩
          · rw [hlast] at hm1
            simp [show r - 1 ≠ r by omega] at hm1
          · rw [hr2] at hmR
            have hall : ∀ i : Fin (r - 1), w ⟨i.1, by omega⟩ = 0 := by
              by_contra hne
              rw [ite_eq_right hne] at hmR
              exact zero_ne_one hmR
            ext i
            rcases lt_trichotomy i.1 (r - 1) with hlt | heq | hgt
            · simp [hammingFamilyCol, hlt, hall ⟨i.1, hlt⟩]
            · have hi_eq : i = ⟨r - 1, by omega⟩ := Fin.ext heq
              rw [hi_eq, hm1]
              simp [hammingFamilyCol]
            · have hilt := i.isLt
              have hi_eq : i = ⟨r, by omega⟩ := Fin.ext (show i.1 = r by omega)
              rw [hi_eq, hr2, ite_eq_left hall]
              simp [hammingFamilyCol, show ¬ r < r - 1 by omega, show r ≠ r - 1 by omega]
      · rintro rfl
        refine ⟨Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ _)), ?_⟩
        intro i hi
        rcases Finset.mem_insert.mp hi with h | h
        · rw [h]; simp [hammingFamilyCol]
        · rw [Finset.mem_singleton.mp h]
          simp [hammingFamilyCol, show ¬ r < r - 1 by omega, show r ≠ r - 1 by omega]
    have hodd :
        Odd (((insert 0 (hammingFamilySet r)).filter fun w ↦ ∀ i ∈ T, w i = 1).card) := by
      rw [hfilt, Finset.card_singleton]; exact odd_one
    have hle :=
      ParityPolyRing.codeRate_annIdeal_le_of_odd_inter (insert 0 (hammingFamilySet r)) T hodd
    rw [← ParityPolyRing.idealRate_def, hT_card] at hle
    linarith

/-- Theorem `hammingRate` (asymptotic rate): `R(C_r) → 3/4` as `r → ∞`. -/
theorem tendsto_codeRate_hammingFamily :
    Tendsto
      (fun r ↦ codeRate (ZMod 2)
        (cosetParityMatrix
          (addCayley (hammingFamilySet r : Set (Fin (r + 1) → ZMod 2)))).checkedBy)
      atTop (𝓝 (3 / 4 : ℝ)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun r ↦ (3 / 4 : ℝ) * (1 - (1 / 2 : ℝ) ^ (r - 1)))
    (h := fun _ ↦ (3 / 4 : ℝ)) ?_ tendsto_const_nhds ?_ ?_
  · have hhalf : Tendsto (fun r : ℕ ↦ ((1 / 2 : ℝ) ^ (r - 1))) atTop (𝓝 0) := by
      refine (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp ?_
      exact Filter.tendsto_sub_atTop_nat 1
    have hmul : Tendsto (fun r : ℕ ↦ (3 / 4 : ℝ) * (1 - (1 / 2 : ℝ) ^ (r - 1))) atTop
        (𝓝 ((3 / 4 : ℝ) * ((1 : ℝ) - 0))) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hhalf).const_mul (3 / 4 : ℝ)
    simpa only [sub_zero, mul_one] using hmul
  · filter_upwards [Filter.eventually_ge_atTop 1] with r hr
    simpa [one_div] using (hammingFamily_rate_bounds hr).1
  · filter_upwards [Filter.eventually_ge_atTop 1] with r hr
    exact (hammingFamily_rate_bounds hr).2

section ShortTermRemarks

/-- Section 2 Remark 1 (lines 296–299): for `(x_r + 1)(x_{r+1} + 1)` in `P_{r+1}` (`1 ≤ r`),
the annihilator ideal has rate at least `3/4`, yet its nonzero support contains the three linearly
dependent vectors `{x_r, x_{r+1}, x_r x_{r+1}}` and fails triangle-freeness. -/
theorem ParityPolyRing.shortTerm2_rate_ge_and_not_cliqueFree {r : ℕ} (hr : 1 ≤ r) :
    let f : ParityPolyRing (Fin (r + 1)) :=
      (ParityPolyRing.genX ⟨r - 1, by omega⟩ + 1) * (ParityPolyRing.genX ⟨r, by omega⟩ + 1)
    (3 / 4 : ℝ) ≤ ParityPolyRing.idealRate (ParityPolyRing.annIdeal f) ∧
      ¬ (addCayley (SetLike.coe (ParityPolyRing.polySupport f \ {0}) :
        Set (Fin (r + 1) → ZMod 2))).CliqueFree 3 := by
  intro f
  let s : Finset (Fin (r + 1)) := {⟨r - 1, by omega⟩, ⟨r, by omega⟩}
  have hne : (⟨r - 1, by omega⟩ : Fin (r + 1)) ≠ ⟨r, by omega⟩ := by
    simp [Fin.ext_iff]; omega
  have hf_eq : f = ParityPolyRing.shiftedMonom s := by
    rw [ParityPolyRing.shiftedMonom_def, Finset.prod_pair hne]
  constructor
  · have hle : ∑ i ∈ s, Ideal.span {ParityPolyRing.genX i + 1} ≤ ParityPolyRing.annIdeal f := by
      rw [ParityPolyRing.sum_span_genX_add_one_eq_iSup, iSup_le_iff]
      intro i
      rw [iSup_le_iff]
      intro hi
      rw [Ideal.span_le, Set.singleton_subset_iff]
      change ParityPolyRing.genX i + 1 ∈ ParityPolyRing.annIdeal f
      rw [ParityPolyRing.mem_annIdeal_iff]
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · calc (ParityPolyRing.genX ⟨r - 1, by omega⟩ + 1) * f
            = (ParityPolyRing.genX ⟨r - 1, by omega⟩ + 1) ^ 2 *
                (ParityPolyRing.genX ⟨r, by omega⟩ + 1) := by dsimp only [f]; ring
          _ = 0 := by rw [ParityPolyRing.genX_add_one_sq, zero_mul]
      · rw [Finset.mem_singleton.mp hi']
        calc (ParityPolyRing.genX ⟨r, by omega⟩ + 1) * f
            = (ParityPolyRing.genX ⟨r, by omega⟩ + 1) ^ 2 *
                (ParityPolyRing.genX ⟨r - 1, by omega⟩ + 1) := by dsimp only [f]; ring
          _ = 0 := by rw [ParityPolyRing.genX_add_one_sq, zero_mul]
    have hrate : ParityPolyRing.idealRate (∑ i ∈ s, Ideal.span {ParityPolyRing.genX i + 1}) =
        3 / 4 := by
      rw [ParityPolyRing.idealRate_sum_span_genX_add_one, Finset.card_pair hne]
      norm_num
    rw [← hrate]
    exact ParityPolyRing.idealRate_mono hle
  · intro hcf
    let S := ParityPolyRing.polySupport f \ {0}
    have h0 : (0 : Fin (r + 1) → ZMod 2) ∉ (S : Set (Fin (r + 1) → ZMod 2)) := by simp [S]
    rw [cliqueFree_three_addCayley_iff h0] at hcf
    let v1 : Fin (r + 1) → ZMod 2 := fun i ↦ if i.1 = r - 1 then 1 else 0
    let v2 : Fin (r + 1) → ZMod 2 := fun i ↦ if i.1 = r then 1 else 0
    let v3 : Fin (r + 1) → ZMod 2 := fun i ↦ if i.1 = r - 1 ∨ i.1 = r then 1 else 0
    have hv_mem : ∀ v, (∀ i, v i = 1 → i ∈ s) → v ≠ 0 →
        v ∈ (S : Set (Fin (r + 1) → ZMod 2)) := by
      intro v hv hv0
      simp only [S, Finset.coe_sdiff, Finset.coe_singleton, Set.mem_sdiff, Set.mem_singleton_iff,
        Finset.mem_coe, ParityPolyRing.mem_polySupport_iff, hf_eq,
        ParityPolyRing.coeff_shiftedMonom_eq]
      exact ⟨ite_eq_left hv, hv0⟩
    have hv1 : v1 ∈ (S : Set (Fin (r + 1) → ZMod 2)) :=
      hv_mem v1 (fun i hi ↦ by
        dsimp only [v1] at hi
        by_cases h : i.1 = r - 1
        · simp [s, Fin.ext_iff, h]
        · simp [h] at hi)
        (fun h ↦ by have := congrFun h ⟨r - 1, by omega⟩; simp [v1] at this)
    have hv2 : v2 ∈ (S : Set (Fin (r + 1) → ZMod 2)) :=
      hv_mem v2 (fun i hi ↦ by
        dsimp only [v2] at hi
        by_cases h : i.1 = r
        · simp [s, Fin.ext_iff, h]
        · simp [h] at hi)
        (fun h ↦ by have := congrFun h ⟨r, by omega⟩; simp [v2] at this)
    have hv3 : v3 ∈ (S : Set (Fin (r + 1) → ZMod 2)) :=
      hv_mem v3 (fun i hi ↦ by
        dsimp only [v3] at hi
        by_cases h : i.1 = r - 1 ∨ i.1 = r
        · rcases h with h | h <;> simp [s, Fin.ext_iff, h]
        · simp [h] at hi)
        (fun h ↦ by have := congrFun h ⟨r, by omega⟩; simp [v3] at this)
    refine hcf v1 hv1 v2 hv2 v3 hv3 ?_
    ext i
    simp only [v1, v2, v3, Pi.add_apply, Pi.zero_apply]
    rcases (by omega : i.1 = r - 1 ∨ i.1 = r ∨ (i.1 ≠ r - 1 ∧ i.1 ≠ r)) with h | h | ⟨ha, hb⟩
    · simp only [h, show r - 1 ≠ r by omega, ite_true, ite_false, or_false]; decide
    · simp only [h, show r ≠ r - 1 by omega, ite_true, ite_false, false_or]; decide
    · simp [ha, hb]

/-- Section 2 Remark 2 (lines 301–302): for `f = (x₁ + 1)(x₂ + 1)(x₃ + 1) ∈ P_3`,
`annIdeal f` has rate at least `7/8`, yet its Cayley graph contains triangles (e.g.
`{x₁, x₂, x₁ x₂}`). -/
theorem ParityPolyRing.shortTerm3_rate_ge_and_not_cliqueFree :
    let f : ParityPolyRing (Fin 3) :=
      (ParityPolyRing.genX 0 + 1) * (ParityPolyRing.genX 1 + 1) * (ParityPolyRing.genX 2 + 1)
    (7 / 8 : ℝ) ≤ ParityPolyRing.idealRate (ParityPolyRing.annIdeal f) ∧
      ¬ (addCayley (SetLike.coe (ParityPolyRing.polySupport f \ {0}) :
        Set (Fin 3 → ZMod 2))).CliqueFree 3 := by
  intro f
  have hf_eq : f = ParityPolyRing.shiftedMonom Finset.univ := by
    rw [ParityPolyRing.shiftedMonom_def, Fin.prod_univ_three]
  constructor
  · have hle : ∑ i : Fin 3, Ideal.span {ParityPolyRing.genX i + 1} ≤ ParityPolyRing.annIdeal f := by
      rw [ParityPolyRing.sum_span_genX_add_one_eq_iSup]
      refine iSup₂_le fun i _ ↦ ?_
      rw [Ideal.span_le, Set.singleton_subset_iff]
      change ParityPolyRing.genX i + 1 ∈ ParityPolyRing.annIdeal f
      rw [ParityPolyRing.mem_annIdeal_iff]
      fin_cases i
      · calc (ParityPolyRing.genX 0 + 1) * f
            = (ParityPolyRing.genX 0 + 1) ^ 2 *
                ((ParityPolyRing.genX 1 + 1) * (ParityPolyRing.genX 2 + 1)) := by
              dsimp only [f]; ring
          _ = 0 := by rw [ParityPolyRing.genX_add_one_sq, zero_mul]
      · calc (ParityPolyRing.genX 1 + 1) * f
            = (ParityPolyRing.genX 1 + 1) ^ 2 *
                ((ParityPolyRing.genX 0 + 1) * (ParityPolyRing.genX 2 + 1)) := by
              dsimp only [f]; ring
          _ = 0 := by rw [ParityPolyRing.genX_add_one_sq, zero_mul]
      · calc (ParityPolyRing.genX 2 + 1) * f
            = (ParityPolyRing.genX 2 + 1) ^ 2 *
                ((ParityPolyRing.genX 0 + 1) * (ParityPolyRing.genX 1 + 1)) := by
              dsimp only [f]; ring
          _ = 0 := by rw [ParityPolyRing.genX_add_one_sq, zero_mul]
    have hrate : ParityPolyRing.idealRate
        (∑ i : Fin 3, Ideal.span {ParityPolyRing.genX i + 1}) = 7 / 8 := by
      rw [ParityPolyRing.idealRate_sum_span_genX_add_one, Finset.card_univ, Fintype.card_fin]
      norm_num
    rw [← hrate]
    exact ParityPolyRing.idealRate_mono hle
  · intro hcf
    let S := ParityPolyRing.polySupport f \ {0}
    have h0 : (0 : Fin 3 → ZMod 2) ∉ (S : Set (Fin 3 → ZMod 2)) := by simp [S]
    rw [cliqueFree_three_addCayley_iff h0] at hcf
    have hv_mem : ∀ v : Fin 3 → ZMod 2, v ≠ 0 → v ∈ (S : Set (Fin 3 → ZMod 2)) := by
      intro v hv0
      simp only [S, Finset.coe_sdiff, Finset.coe_singleton, Set.mem_sdiff, Set.mem_singleton_iff,
        Finset.mem_coe, ParityPolyRing.mem_polySupport_iff, hf_eq,
        ParityPolyRing.coeff_shiftedMonom_eq]
      exact ⟨by simp, hv0⟩
    exact hcf ![1, 0, 0] (hv_mem _ (by decide)) ![0, 1, 0] (hv_mem _ (by decide))
      ![1, 1, 0] (hv_mem _ (by decide)) (by decide)

end ShortTermRemarks

end HammingFamily

end Papers.arxiv_2301_01668
