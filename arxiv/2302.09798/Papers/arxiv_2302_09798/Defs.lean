module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zuo Ye, Xin Liu, Xiande Zhang, Gennian Ge,
   "Reconstruction of Sequences Distorted by Two Insertions", arXiv:2302.09798v1,
   https://arxiv.org/abs/2302.09798v1, DOI: https://doi.org/10.1109/tit.2023.3260872. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.BoundedPeriodFree
public import PaperLib.Combinatorics.Words.InversionCount
public import PaperLib.Combinatorics.Words.Period
public import PaperLib.InformationTheory.Coding.AlonDeletionCode
public import PaperLib.InformationTheory.Coding.CaiInsertionCode
public import PaperLib.InformationTheory.Coding.InsertionBall
public import PaperLib.InformationTheory.Coding.InsertionReconstruction
public import PaperLib.InformationTheory.Coding.TwoDeletionCode
public import PaperLib.InformationTheory.Coding.VarshamovTenengolts

import Mathlib.Tactic.Ring

/-!
# Shared Definitions and Canonical Carrier Bridges for `arXiv:2302.09798`

This module sets up the shared binary-sequence conventions (`ZMod 2`) and canonical carrier
bridges for Zuo Ye, Xin Liu, Xiande Zhang, and Gennian Ge, *Reconstruction of Sequences Distorted
by Two Insertions* (`arXiv:2302.09798`, IEEE Trans. Info. Theory 2023).

## Main declarations

* `Papers.«arxiv-2302.09798».compBit`, `compWord`, `wordPow`, `startsWithSet`, `endsWithSet`,
  `startsEndsWithSet`, `consSet`, `snocSet`: Section 2 sequence/set notations.
* `Papers.«arxiv-2302.09798».IsAlternating`, `TypeBConfusable`, `bitLinearOrder`, `invCount`,
  `hammingWeight`, `vtSum`, `ballCardFormula`: Section 2–3 predicates and counters.
* `Papers.«arxiv-2302.09798».rsvCondition`, `tableC1Pred`, `np4Code`, `np5Code`: Section 4
  structural conditions and `(n, n + 4)` / `(n, n + 5)` code constructions.
* `Papers.«arxiv-2302.09798».segSubword`, `fBlock`, `hBlockLiteral`, `hBlockRepaired`,
  `sumEvenF`, `sumOddF`, `sumEvenH`, `sumOddH`, `n5Code`, `n5CodeLiteral`, `padZeroVec`,
  `n5CodeExt`: Section 5 segment parity checks and `(n, 5)`-insertion reconstruction codes.

## Source correspondence

* `RC_2insertion.tex`: Section 2 (`\label{sec_preliminary}`),
  Section 3 (`\label{df_typB}`), Section 4 (`\label{eq_rsv}`, `\label{tb_thmC1}`,
  `\label{thm_construction1}`, L848), Section 5 (`\label{eq:fh}`, L1002–L1026,
  `\label{rmk_extension}`).

## Formalization notes

* Captures both the literal `m^{(0)}` definition `hBlockLiteral` (L1009) and the repaired
  `m^{(1)}` definition `hBlockRepaired` matching `\label{eq:fh}` (L878) and L1013.
-/

public section

namespace Papers.arxiv_2302_09798

/-! ### 1. Binary bits, complements, powers, and set operations -/

/-- Bit complement `1 - a` on `ZMod 2`. -/
def compBit (a : ZMod 2) : ZMod 2 := 1 - a

theorem compBit_def (a : ZMod 2) : compBit a = 1 - a := by rfl

@[simp]
theorem compBit_zero : compBit 0 = 1 := by decide

@[simp]
theorem compBit_one : compBit 1 = 0 := by decide

@[simp]
theorem compBit_compBit (a : ZMod 2) : compBit (compBit a) = a := by
  simp only [compBit]; ring

theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have h : a.val < 2 := ZMod.val_lt a
  rcases hval : a.val with _ | _ | k
  · left; exact ZMod.val_injective 2 (by simp [hval])
  · right; exact ZMod.val_injective 2 (by simp [hval, ZMod.val_one])
  · omega

@[simp]
theorem compBit_ne (a : ZMod 2) : compBit a ≠ a := by
  rcases zmod2_cases a with rfl | rfl
  · rw [compBit_zero]; exact one_ne_zero
  · rw [compBit_one]; exact zero_ne_one

@[simp]
theorem ne_compBit (a : ZMod 2) : a ≠ compBit a :=
  (compBit_ne a).symm

theorem zmod2_eq_or_eq_compBit (a b : ZMod 2) : b = a ∨ b = compBit a := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> simp

theorem zmod2_ne_iff_eq_compBit {a b : ZMod 2} : a ≠ b ↔ b = compBit a := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> simp

theorem compBit_eq_iff {a b : ZMod 2} : compBit a = b ↔ a = compBit b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> simp

/-- Bitwise complement of a binary word. -/
def compWord (w : List (ZMod 2)) : List (ZMod 2) :=
  w.map compBit

theorem compWord_def (w : List (ZMod 2)) : compWord w = w.map compBit := by rfl

@[simp]
theorem compWord_nil : compWord [] = [] := by rfl

@[simp]
theorem compWord_cons (a : ZMod 2) (w : List (ZMod 2)) :
    compWord (a :: w) = compBit a :: compWord w := by rfl

@[simp]
theorem compWord_append (u v : List (ZMod 2)) :
    compWord (u ++ v) = compWord u ++ compWord v := by
  simp [compWord]

@[simp]
theorem compWord_compWord (w : List (ZMod 2)) : compWord (compWord w) = w := by
  simp [compWord, Function.comp_def]

@[simp]
theorem length_compWord (w : List (ZMod 2)) : (compWord w).length = w.length := by
  simp [compWord]

@[simp]
theorem compWord_altWord (a b : ZMod 2) (k : ℕ) :
    compWord (List.altWord a b k) = List.altWord (compBit a) (compBit b) k := by
  induction k generalizing a b with
  | zero => simp
  | succ k ih => simp [List.altWord_succ, ih]

/-- Concatenation power `w^k` of a finite word. -/
def wordPow {α : Type*} (w : List α) : ℕ → List α
  | 0 => []
  | k + 1 => wordPow w k ++ w

@[simp]
theorem wordPow_zero {α : Type*} (w : List α) : wordPow w 0 = [] := by rfl

@[simp]
theorem wordPow_succ {α : Type*} (w : List α) (k : ℕ) :
    wordPow w (k + 1) = wordPow w k ++ w := by rfl

theorem wordPow_succ_left {α : Type*} (w : List α) :
    ∀ k : ℕ, wordPow w (k + 1) = w ++ wordPow w k
  | 0 => by simp
  | k + 1 => by
    nth_rw 1 [wordPow_succ, wordPow_succ_left w k]
    rw [List.append_assoc, ← wordPow_succ]

theorem wordPow_add {α : Type*} (w : List α) (i : ℕ) :
    ∀ j : ℕ, wordPow w (i + j) = wordPow w i ++ wordPow w j
  | 0 => by simp
  | j + 1 => by
    rw [← Nat.add_assoc, wordPow_succ, wordPow_add w i j, wordPow_succ, List.append_assoc]

@[simp]
theorem length_wordPow {α : Type*} (w : List α) :
    ∀ k : ℕ, (wordPow w k).length = k * w.length
  | 0 => by simp
  | k + 1 => by simp [length_wordPow w k, Nat.succ_mul]

@[simp]
theorem wordPow_pair_eq_altWord {α : Type*} (a b : α) :
    ∀ k : ℕ, wordPow [a, b] k = List.altWord a b (2 * k)
  | 0 => by simp
  | k + 1 => by
    rw [wordPow_succ_left, wordPow_pair_eq_altWord a b k,
      show 2 * (k + 1) = 2 * k + 1 + 1 by omega, List.altWord_succ, List.altWord_succ]
    rfl

@[simp]
theorem compWord_wordPow (w : List (ZMod 2)) :
    ∀ k : ℕ, compWord (wordPow w k) = wordPow (compWord w) k
  | 0 => by simp
  | k + 1 => by simp [compWord_wordPow w k]

/-- Subset `S^a` of words in `S` beginning with `a`. -/
def startsWithSet {α : Type*} [DecidableEq α] (S : Finset (List α)) (a : α) : Finset (List α) :=
  S.filter fun w ↦ w.head? = some a

/-- Subset `S_b` of words in `S` ending with `b`. -/
def endsWithSet {α : Type*} [DecidableEq α] (S : Finset (List α)) (b : α) : Finset (List α) :=
  S.filter fun w ↦ w.getLast? = some b

/-- Subset `S_b^a` of words in `S` beginning with `a` and ending with `b`. -/
def startsEndsWithSet {α : Type*} [DecidableEq α] (S : Finset (List α)) (a b : α) :
    Finset (List α) :=
  S.filter fun w ↦ w.head? = some a ∧ w.getLast? = some b

/-- Left-prepended set `a S = {a :: w | w ∈ S}`. -/
def consSet {α : Type*} [DecidableEq α] (a : α) (S : Finset (List α)) : Finset (List α) :=
  S.image (a :: ·)

/-- Right-appended set `S b = {w ++ [b] | w ∈ S}`. -/
def snocSet {α : Type*} [DecidableEq α] (S : Finset (List α)) (b : α) : Finset (List α) :=
  S.image (· ++ [b])

@[simp]
theorem mem_startsWithSet {α : Type*} [DecidableEq α] {S : Finset (List α)} {a : α}
    {w : List α} : w ∈ startsWithSet S a ↔ w ∈ S ∧ w.head? = some a := by
  simp [startsWithSet]

@[simp]
theorem mem_endsWithSet {α : Type*} [DecidableEq α] {S : Finset (List α)} {b : α}
    {w : List α} : w ∈ endsWithSet S b ↔ w ∈ S ∧ w.getLast? = some b := by
  simp [endsWithSet]

@[simp]
theorem mem_startsEndsWithSet {α : Type*} [DecidableEq α] {S : Finset (List α)} {a b : α}
    {w : List α} :
    w ∈ startsEndsWithSet S a b ↔ w ∈ S ∧ w.head? = some a ∧ w.getLast? = some b := by
  simp [startsEndsWithSet]

@[simp]
theorem mem_consSet {α : Type*} [DecidableEq α] {a : α} {S : Finset (List α)}
    {w : List α} : w ∈ consSet a S ↔ ∃ y ∈ S, a :: y = w := by
  simp [consSet]

@[simp]
theorem mem_snocSet {α : Type*} [DecidableEq α] {S : Finset (List α)} {b : α}
    {w : List α} : w ∈ snocSet S b ↔ ∃ y ∈ S, y ++ [b] = w := by
  simp [snocSet]

/-! ### 2. Alternating words, Type-B confusability, inversion counts, and Hamming/VT maps -/

/-- A binary sequence is *alternating* if it is empty, length 1, or has period 2
(`List.altWord a (compBit a) w.length`). -/
def IsAlternating (w : List (ZMod 2)) : Prop :=
  ∃ a : ZMod 2, w = List.altWord a (compBit a) w.length

theorem isAlternating_def (w : List (ZMod 2)) :
    IsAlternating w ↔ ∃ a : ZMod 2, w = List.altWord a (compBit a) w.length := by rfl

@[simp]
theorem isAlternating_nil : IsAlternating [] := ⟨0, by simp⟩

@[simp]
theorem isAlternating_singleton (a : ZMod 2) : IsAlternating [a] :=
  ⟨a, by simp [List.altWord_succ]⟩

@[simp]
theorem isAlternating_altWord (a : ZMod 2) (k : ℕ) :
    IsAlternating (List.altWord a (compBit a) k) :=
  ⟨a, by simp⟩

/-- **Type-B confusability** (`\label{df_typB}`): two distinct equal-length binary words `x ≠ y`
of length `≥ 3` satisfying `{x, y} = {u a (1-a) v b w, u (1-a) v b (1-b) w}`. -/
def TypeBConfusable (x y : List (ZMod 2)) : Prop :=
  x ≠ y ∧ x.length = y.length ∧ 3 ≤ x.length ∧
    ∃ u v w : List (ZMod 2), ∃ a b : ZMod 2,
      (x = u ++ [a, compBit a] ++ v ++ [b] ++ w ∧
        y = u ++ [compBit a] ++ v ++ [b, compBit b] ++ w) ∨
      (y = u ++ [a, compBit a] ++ v ++ [b] ++ w ∧
        x = u ++ [compBit a] ++ v ++ [b, compBit b] ++ w)

theorem typeBConfusable_def (x y : List (ZMod 2)) :
    TypeBConfusable x y ↔
      x ≠ y ∧ x.length = y.length ∧ 3 ≤ x.length ∧
        ∃ u v w : List (ZMod 2), ∃ a b : ZMod 2,
          (x = u ++ [a, compBit a] ++ v ++ [b] ++ w ∧
            y = u ++ [compBit a] ++ v ++ [b, compBit b] ++ w) ∨
          (y = u ++ [a, compBit a] ++ v ++ [b] ++ w ∧
            x = u ++ [compBit a] ++ v ++ [b, compBit b] ++ w) := by rfl

theorem TypeBConfusable.symm {x y : List (ZMod 2)} (h : TypeBConfusable x y) :
    TypeBConfusable y x := by
  rcases h with ⟨hne, hlen, h3, u, v, w, a, b, hxy | hyx⟩
  · exact ⟨hne.symm, hlen.symm, hlen ▸ h3, u, v, w, a, b, Or.inr hxy⟩
  · exact ⟨hne.symm, hlen.symm, hlen ▸ h3, u, v, w, a, b, Or.inl hyx⟩

/-- Canonical linear order `0 < 1` on `ZMod 2` lifted from `ZMod.val`. -/
@[instance_reducible]
def bitLinearOrder : LinearOrder (ZMod 2) :=
  LinearOrder.lift' ZMod.val (ZMod.val_injective 2)

@[simp]
theorem bitLinearOrder_lt_iff {a b : ZMod 2} :
    bitLinearOrder.lt a b ↔ a.val < b.val := by rfl

/-- Word inversion count `Inv(w) = #{(i, j) | i < j ∧ w[j] < w[i]}` on `List (ZMod 2)`
with `0 < 1`. -/
def invCount (w : List (ZMod 2)) : ℕ :=
  @List.inversionCount (ZMod 2) bitLinearOrder w

theorem invCount_def (w : List (ZMod 2)) :
    invCount w = @List.inversionCount (ZMod 2) bitLinearOrder w := by rfl

theorem invCount_typeA_diff (u v : List (ZMod 2)) {a b : ZMod 2} (hab : a ≠ b) (k : ℕ) :
    Int.natAbs ((invCount (u ++ List.altWord a b (2 * k) ++ v) : ℤ) -
      (invCount (u ++ List.altWord b a (2 * k) ++ v) : ℤ)) = k :=
  @List.inversionCount_typeA_diff (ZMod 2) bitLinearOrder u v a b hab k

theorem invCount_shift_diff (u v w : List (ZMod 2)) (a : ZMod 2) :
    Int.natAbs ((invCount (u ++ [a, compBit a] ++ v ++ [compBit a] ++ w) : ℤ) -
      (invCount (u ++ [compBit a] ++ v ++ [compBit a, a] ++ w) : ℤ)) =
      v.count (compBit a) + 2 :=
  @List.inversionCount_shift_diff (ZMod 2) bitLinearOrder u v w a (compBit a)
    (ne_compBit a) (fun z _ ↦ zmod2_eq_or_eq_compBit a z)

/-- Insertion ball cardinality formula `I(n, t) = ∑_{i=0}^{t} C(n + t, i)`. -/
def ballCardFormula (n t : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (t + 1), (n + t).choose i

theorem ballCardFormula_def (n t : ℕ) :
    ballCardFormula n t = ∑ i ∈ Finset.range (t + 1), (n + t).choose i := by rfl

/-- Hamming weight `wt_H(x)` of a binary vector `Fin n → ZMod 2`. -/
def hammingWeight {n : ℕ} (x : Fin n → ZMod 2) : ℕ :=
  (Finset.univ.filter fun i ↦ x i = 1).card

theorem hammingWeight_def {n : ℕ} (x : Fin n → ZMod 2) :
    hammingWeight x = (Finset.univ.filter fun i ↦ x i = 1).card := by rfl

theorem hammingWeight_eq_hammingNorm {n : ℕ} (x : Fin n → ZMod 2) :
    hammingWeight x = hammingNorm x := by
  simp only [hammingWeight, hammingNorm]
  congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rcases zmod2_eq_or_eq_compBit 0 (x i) with h | h <;> simp [h]

theorem hammingWeight_eq_count_one {n : ℕ} (x : Fin n → ZMod 2) :
    hammingWeight x = (List.ofFn x).count 1 := by
  induction n with
  | zero => simp [hammingWeight]
  | succ n ih =>
    simp only [hammingWeight, Finset.card_filter, Fin.sum_univ_succ, List.ofFn_succ,
      List.count_cons]
    have ih' := ih (fun j ↦ x j.succ)
    rw [hammingWeight, Finset.card_filter] at ih'
    rw [ih']; by_cases h : x 0 = 1 <;> simp [h, Nat.add_comm]

theorem hammingWeight_eq_nonMin {n : ℕ} (x : Fin n → ZMod 2) :
    hammingWeight x =
      (Finset.univ.filter fun i ↦ ∃ u : ZMod 2, bitLinearOrder.lt u (x i)).card := by
  simp only [hammingWeight, bitLinearOrder_lt_iff]
  congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rcases zmod2_eq_or_eq_compBit 0 (x i) with h | h
  · simp [h]
  · simp only [h, compBit_zero, ZMod.val_one, true_iff]; exact ⟨0, by simp⟩

/-- Varshamov–Tenengolts syndrome sum `∑_{i=1}^n i x_i`. -/
def vtSum {n : ℕ} (x : Fin n → ZMod 2) : ℕ :=
  ∑ i : Fin n, (i.val + 1) * (x i).val

theorem vtSum_def {n : ℕ} (x : Fin n → ZMod 2) :
    vtSum x = ∑ i : Fin n, (i.val + 1) * (x i).val := by rfl

theorem vtSum_eq_vtSyndrome {n : ℕ} (x : Fin n → ZMod 2) :
    vtSum x = TauCeti.vtSyndrome 1 x :=
  (TauCeti.vtSyndrome_one_eq x).symm

/-! ### 3. Section 4 structural predicates and code constructions (`N ∈ {n + 4, n + 5}`) -/

/-- Excluded conditions `\label{eq_rsv}` for Theorem `thm_classification1`. -/
def rsvCondition (a b : ZMod 2) (v : List (ZMod 2)) : Prop :=
  (a = b ∧ ∃ m : ℕ, v = wordPow [a, compBit a] m) ∨
    (a = compBit b ∧ ∃ m : ℕ, v = wordPow [a, compBit a] m ++ [a])

theorem rsvCondition_def (a b : ZMod 2) (v : List (ZMod 2)) :
    rsvCondition a b v ↔
      (a = b ∧ ∃ m : ℕ, v = wordPow [a, compBit a] m) ∨
        (a = compBit b ∧ ∃ m : ℕ, v = wordPow [a, compBit a] m ++ [a]) := by rfl

/-- The 8-row structural classification condition from Table 1 (`\label{tb_thmC1}`). -/
def tableC1Pred (a b : ZMod 2) (v : List (ZMod 2)) : Prop :=
  (a = b ∧ ∃ i j k : ℕ,
    (2 ≤ j ∧ v = wordPow [a, compBit a] i ++ List.replicate j (compBit a) ++
        wordPow [a, compBit a] k) ∨
    (2 ≤ j ∧ v = wordPow [a, compBit a] i ++ List.replicate j a ++
        wordPow [a, compBit a] k) ∨
    (1 ≤ j ∧ v = wordPow [a, compBit a] i ++ wordPow [compBit a, a, compBit a] j ++
        wordPow [compBit a, a] k ++ [compBit a]) ∨
    (1 ≤ j ∧ v = wordPow [a, compBit a] i ++ [a] ++ wordPow [a, compBit a, a] j ++
        wordPow [a, compBit a] k)) ∨
  (a = compBit b ∧ ∃ i j k : ℕ,
    (1 ≤ j ∧ v = wordPow [a, compBit a] i ++ List.replicate j (compBit a) ++
        wordPow [compBit a, a] k) ∨
    (3 ≤ j ∧ v = wordPow [a, compBit a] i ++ List.replicate j a ++
        wordPow [compBit a, a] k) ∨
    (1 ≤ j ∧ v = wordPow [a, compBit a] i ++ wordPow [compBit a, a, compBit a] j ++
        wordPow [compBit a, a] k) ∨
    (1 ≤ j ∧ v = wordPow [a, compBit a] i ++ [a] ++ wordPow [a, compBit a, a] j ++
        wordPow [a, compBit a] k ++ [a]))

theorem tableC1Pred_def (a b : ZMod 2) (v : List (ZMod 2)) :
    tableC1Pred a b v ↔
      (a = b ∧ ∃ i j k : ℕ,
        (2 ≤ j ∧ v = wordPow [a, compBit a] i ++ List.replicate j (compBit a) ++
            wordPow [a, compBit a] k) ∨
        (2 ≤ j ∧ v = wordPow [a, compBit a] i ++ List.replicate j a ++
            wordPow [a, compBit a] k) ∨
        (1 ≤ j ∧ v = wordPow [a, compBit a] i ++ wordPow [compBit a, a, compBit a] j ++
            wordPow [compBit a, a] k ++ [compBit a]) ∨
        (1 ≤ j ∧ v = wordPow [a, compBit a] i ++ [a] ++ wordPow [a, compBit a, a] j ++
            wordPow [a, compBit a] k)) ∨
      (a = compBit b ∧ ∃ i j k : ℕ,
        (1 ≤ j ∧ v = wordPow [a, compBit a] i ++ List.replicate j (compBit a) ++
            wordPow [compBit a, a] k) ∨
        (3 ≤ j ∧ v = wordPow [a, compBit a] i ++ List.replicate j a ++
            wordPow [compBit a, a] k) ∨
        (1 ≤ j ∧ v = wordPow [a, compBit a] i ++ wordPow [compBit a, a, compBit a] j ++
            wordPow [compBit a, a] k) ∨
        (1 ≤ j ∧ v = wordPow [a, compBit a] i ++ [a] ++ wordPow [a, compBit a, a] j ++
            wordPow [a, compBit a] k ++ [a])) := by rfl

/-- The `(n, n + 4)`-insertion reconstruction code `\mathcal{C}(n; c, d)`
(`\label{thm_construction1}`). -/
def np4Code (n P : ℕ) (c : ZMod (1 + P)) (d : ZMod 2) : Set (Fin n → ZMod 2) :=
  {x | x ∈ Set.boundedPeriodFreeSet (ZMod 2) n 3 (P / 3) ∧
    (invCount (List.ofFn x) : ZMod (1 + P)) = c ∧ (hammingWeight x : ZMod 2) = d}

@[simp, grind =]
theorem mem_np4Code_iff {n P : ℕ} {c : ZMod (1 + P)} {d : ZMod 2} {x : Fin n → ZMod 2} :
    x ∈ np4Code n P c d ↔
      x ∈ Set.boundedPeriodFreeSet (ZMod 2) n 3 (P / 3) ∧
        (invCount (List.ofFn x) : ZMod (1 + P)) = c ∧ (hammingWeight x : ZMod 2) = d := by rfl

/-- The `(n, n + 5)`-insertion reconstruction code `\mathcal{C}_2(n; c, d)` (L848). -/
def np5Code (n P : ℕ) (c : ZMod (1 + P)) (d : ZMod 2) : Set (Fin n → ZMod 2) :=
  {x | x ∈ Set.boundedPeriodFreeSet (ZMod 2) n 2 (2 * P / 3) ∧
    (invCount (List.ofFn x) : ZMod (1 + P)) = c ∧ (hammingWeight x : ZMod 2) = d}

@[simp, grind =]
theorem mem_np5Code_iff {n P : ℕ} {c : ZMod (1 + P)} {d : ZMod 2} {x : Fin n → ZMod 2} :
    x ∈ np5Code n P c d ↔
      x ∈ Set.boundedPeriodFreeSet (ZMod 2) n 2 (2 * P / 3) ∧
        (invCount (List.ofFn x) : ZMod (1 + P)) = c ∧ (hammingWeight x : ZMod 2) = d := by rfl

/-! ### 4. Section 5 segment parity checks and `(n, 5)`/`(n, 6)` code constructions -/

/-- Two-segment window `x[km .. (k+2)m)` of length `2m`, returning `0` if out of bounds. -/
def segSubword {n : ℕ} (m k : ℕ) (x : Fin n → ZMod 2) : Fin (2 * m) → ZMod 2 :=
  fun i ↦ if h : k * m + i.val < n then x ⟨k * m + i.val, h⟩ else 0

@[simp]
theorem segSubword_apply {n m k : ℕ} (hk : (k + 2) * m ≤ n) (x : Fin n → ZMod 2)
    (i : Fin (2 * m)) :
    segSubword m k x i = x ⟨k * m + i.val, by have := i.isLt; nlinarith⟩ := by
  simp only [segSubword]
  split_ifs with h
  · rfl
  · exfalso; have := i.isLt; nlinarith

/-- Higher-order `10`-indicator syndrome `f_k(x) ∈ Z_{4m} × Z_{4m^2} × Z_{8m^3}` on segment `k`. -/
def fBlock {n : ℕ} (m k : ℕ) (x : Fin n → ZMod 2) :
    ZMod (4 * m) × ZMod (4 * m ^ 2) × ZMod (8 * m ^ 3) :=
  let z := segSubword m k x
  let u := InformationTheory.adjTransitionInd 1 0 z
  ((TauCeti.vtSyndrome 1 u : ZMod (4 * m)),
   (TauCeti.vtSyndrome 2 u : ZMod (4 * m ^ 2)),
   (TauCeti.vtSyndrome 3 u : ZMod (8 * m ^ 3)))

/-- Literal paper formula `h_k(x)` at L1009 using `m^{(0)}` (`TauCeti.vtSyndrome 1`). -/
def hBlockLiteral {n : ℕ} (m k : ℕ) (x : Fin n → ZMod 2) : ZMod 3 × ZMod (4 * m) :=
  let z := segSubword m k x
  let u := InformationTheory.adjTransitionInd 0 1 z
  ((hammingNorm u : ZMod 3), (TauCeti.vtSyndrome 1 u : ZMod (4 * m)))

/-- Repaired formula `h_k(x) = h(x[km+1 : km+2m])` matching `\label{eq:fh}` (L878) and L1013
using `m^{(1)}` (`TauCeti.vtSyndrome 2`). -/
def hBlockRepaired {n : ℕ} (m k : ℕ) (x : Fin n → ZMod 2) : ZMod 3 × ZMod (4 * m) :=
  let z := segSubword m k x
  let u := InformationTheory.adjTransitionInd 0 1 z
  ((hammingNorm u : ZMod 3), (TauCeti.vtSyndrome 2 u : ZMod (4 * m)))

theorem fBlock_def {n : ℕ} (m k : ℕ) (x : Fin n → ZMod 2) :
    fBlock m k x =
      ((TauCeti.vtSyndrome 1 (InformationTheory.adjTransitionInd 1 0 (segSubword m k x)) :
          ZMod (4 * m)),
       (TauCeti.vtSyndrome 2 (InformationTheory.adjTransitionInd 1 0 (segSubword m k x)) :
          ZMod (4 * m ^ 2)),
       (TauCeti.vtSyndrome 3 (InformationTheory.adjTransitionInd 1 0 (segSubword m k x)) :
          ZMod (8 * m ^ 3))) := by rfl

theorem hBlockLiteral_def {n : ℕ} (m k : ℕ) (x : Fin n → ZMod 2) :
    hBlockLiteral m k x =
      ((hammingNorm (InformationTheory.adjTransitionInd 0 1 (segSubword m k x)) : ZMod 3),
       (TauCeti.vtSyndrome 1 (InformationTheory.adjTransitionInd 0 1 (segSubword m k x)) :
          ZMod (4 * m))) := by rfl

theorem hBlockRepaired_def {n : ℕ} (m k : ℕ) (x : Fin n → ZMod 2) :
    hBlockRepaired m k x =
      ((hammingNorm (InformationTheory.adjTransitionInd 0 1 (segSubword m k x)) : ZMod 3),
       (TauCeti.vtSyndrome 2 (InformationTheory.adjTransitionInd 0 1 (segSubword m k x)) :
          ZMod (4 * m))) := by rfl

/-- Sum of `f_k` over even indices `k ∈ {0, ..., n/m - 2}`. -/
def sumEvenF {n : ℕ} (m : ℕ) (x : Fin n → ZMod 2) :
    ZMod (4 * m) × ZMod (4 * m ^ 2) × ZMod (8 * m ^ 3) :=
  ∑ k ∈ (Finset.range (n / m - 1)).filter Even, fBlock m k x

/-- Sum of `f_k` over odd indices `k ∈ {0, ..., n/m - 2}`. -/
def sumOddF {n : ℕ} (m : ℕ) (x : Fin n → ZMod 2) :
    ZMod (4 * m) × ZMod (4 * m ^ 2) × ZMod (8 * m ^ 3) :=
  ∑ k ∈ (Finset.range (n / m - 1)).filter Odd, fBlock m k x

/-- Sum of repaired `h_k` over even indices `k ∈ {0, ..., n/m - 2}`. -/
def sumEvenH {n : ℕ} (m : ℕ) (x : Fin n → ZMod 2) : ZMod 3 × ZMod (4 * m) :=
  ∑ k ∈ (Finset.range (n / m - 1)).filter Even, hBlockRepaired m k x

/-- Sum of repaired `h_k` over odd indices `k ∈ {0, ..., n/m - 2}`. -/
def sumOddH {n : ℕ} (m : ℕ) (x : Fin n → ZMod 2) : ZMod 3 × ZMod (4 * m) :=
  ∑ k ∈ (Finset.range (n / m - 1)).filter Odd, hBlockRepaired m k x

/-- Sum of literal `m^{(0)}` `h_k` over even indices `k ∈ {0, ..., n/m - 2}`. -/
def sumEvenHLit {n : ℕ} (m : ℕ) (x : Fin n → ZMod 2) : ZMod 3 × ZMod (4 * m) :=
  ∑ k ∈ (Finset.range (n / m - 1)).filter Even, hBlockLiteral m k x

/-- Sum of literal `m^{(0)}` `h_k` over odd indices `k ∈ {0, ..., n/m - 2}`. -/
def sumOddHLit {n : ℕ} (m : ℕ) (x : Fin n → ZMod 2) : ZMod 3 × ZMod (4 * m) :=
  ∑ k ∈ (Finset.range (n / m - 1)).filter Odd, hBlockLiteral m k x

/-- Definitional expansion of `segSubword`. -/
theorem segSubword_def {n : ℕ} (m k : ℕ) (x : Fin n → ZMod 2) :
    segSubword m k x = fun i ↦ if h : k * m + i.val < n then x ⟨k * m + i.val, h⟩ else 0 := by
  rfl

/-- Definitional expansion of `sumEvenF`. -/
theorem sumEvenF_def {n : ℕ} (m : ℕ) (x : Fin n → ZMod 2) :
    sumEvenF m x = ∑ k ∈ (Finset.range (n / m - 1)).filter Even, fBlock m k x := by rfl

/-- Definitional expansion of `sumOddF`. -/
theorem sumOddF_def {n : ℕ} (m : ℕ) (x : Fin n → ZMod 2) :
    sumOddF m x = ∑ k ∈ (Finset.range (n / m - 1)).filter Odd, fBlock m k x := by rfl

/-- Definitional expansion of `sumEvenH`. -/
theorem sumEvenH_def {n : ℕ} (m : ℕ) (x : Fin n → ZMod 2) :
    sumEvenH m x = ∑ k ∈ (Finset.range (n / m - 1)).filter Even, hBlockRepaired m k x := by rfl

/-- Definitional expansion of `sumOddH`. -/
theorem sumOddH_def {n : ℕ} (m : ℕ) (x : Fin n → ZMod 2) :
    sumOddH m x = ∑ k ∈ (Finset.range (n / m - 1)).filter Odd, hBlockRepaired m k x := by rfl

/-- Definitional expansion of `sumEvenHLit`. -/
theorem sumEvenHLit_def {n : ℕ} (m : ℕ) (x : Fin n → ZMod 2) :
    sumEvenHLit m x = ∑ k ∈ (Finset.range (n / m - 1)).filter Even, hBlockLiteral m k x := by
  rfl

/-- Definitional expansion of `sumOddHLit`. -/
theorem sumOddHLit_def {n : ℕ} (m : ℕ) (x : Fin n → ZMod 2) :
    sumOddHLit m x = ∑ k ∈ (Finset.range (n / m - 1)).filter Odd, hBlockLiteral m k x := by
  rfl

/-- Section 5 reconstruction code `\mathcal{E}(n; a, \bm{a}, \bm{b})` (`\label{thm_construction4}`)
using repaired `h_k` (matching `\label{eq:fh}` and L1013). -/
def n5Code (n l P : ℕ) (m : ℕ) (a : ZMod (n + 1))
    (α₀ β₀ : (ZMod (4 * m) × ZMod (4 * m ^ 2) × ZMod (8 * m ^ 3)) × (ZMod 3 × ZMod (4 * m))) :
    Set (Fin n → ZMod 2) :=
  {x | (vtSum x : ZMod (n + 1)) = a ∧
    (sumEvenF m x, sumEvenH m x) = α₀ ∧
    (sumOddF m x, sumOddH m x) = β₀ ∧
    x ∈ Set.boundedPeriodFreeSet (ZMod 2) n l P}

@[simp, grind =]
theorem mem_n5Code_iff {n l P m : ℕ} {a : ZMod (n + 1)}
    {α₀ β₀ : (ZMod (4 * m) × ZMod (4 * m ^ 2) × ZMod (8 * m ^ 3)) × (ZMod 3 × ZMod (4 * m))}
    {x : Fin n → ZMod 2} :
    x ∈ n5Code n l P m a α₀ β₀ ↔
      (vtSum x : ZMod (n + 1)) = a ∧ (sumEvenF m x, sumEvenH m x) = α₀ ∧
        (sumOddF m x, sumOddH m x) = β₀ ∧ x ∈ Set.boundedPeriodFreeSet (ZMod 2) n l P := by rfl

/-- Literal-L1009 version of `\mathcal{E}(n; a, \bm{a}, \bm{b})` using `hBlockLiteral`
(`m^{(0)}`). -/
def n5CodeLiteral (n l P : ℕ) (m : ℕ) (a : ZMod (n + 1))
    (α₀ β₀ : (ZMod (4 * m) × ZMod (4 * m ^ 2) × ZMod (8 * m ^ 3)) × (ZMod 3 × ZMod (4 * m))) :
    Set (Fin n → ZMod 2) :=
  {x | (vtSum x : ZMod (n + 1)) = a ∧
    (sumEvenF m x, sumEvenHLit m x) = α₀ ∧
    (sumOddF m x, sumOddHLit m x) = β₀ ∧
    x ∈ Set.boundedPeriodFreeSet (ZMod 2) n l P}

@[simp, grind =]
theorem mem_n5CodeLiteral_iff {n l P m : ℕ} {a : ZMod (n + 1)}
    {α₀ β₀ : (ZMod (4 * m) × ZMod (4 * m ^ 2) × ZMod (8 * m ^ 3)) × (ZMod 3 × ZMod (4 * m))}
    {x : Fin n → ZMod 2} :
    x ∈ n5CodeLiteral n l P m a α₀ β₀ ↔
      (vtSum x : ZMod (n + 1)) = a ∧ (sumEvenF m x, sumEvenHLit m x) = α₀ ∧
        (sumOddF m x, sumOddHLit m x) = β₀ ∧ x ∈ Set.boundedPeriodFreeSet (ZMod 2) n l P := by rfl

/-- Zero-padding extension `\bar{x}` of length `nbar` (`\label{rmk_extension}`). -/
def padZeroVec (n nbar : ℕ) (x : Fin n → ZMod 2) : Fin nbar → ZMod 2 :=
  fun i ↦ if h : i.val < n then x ⟨i.val, h⟩ else 0

@[simp]
theorem padZeroVec_apply_lt {n nbar : ℕ} (x : Fin n → ZMod 2) {i : Fin nbar} (hi : i.val < n) :
    padZeroVec n nbar x i = x ⟨i.val, hi⟩ := by
  simp [padZeroVec, hi]

@[simp]
theorem padZeroVec_apply_ge {n nbar : ℕ} (x : Fin n → ZMod 2) {i : Fin nbar} (hi : n ≤ i.val) :
    padZeroVec n nbar x i = 0 := by
  simp [padZeroVec, show ¬ i.val < n by omega]

/-- Extended Section 5 code for `m ∤ n` via zero-padding to `nbar` (`\label{rmk_extension}`). -/
def n5CodeExt (n nbar l P m : ℕ) (a : ZMod (n + 1))
    (α₀ β₀ : (ZMod (4 * m) × ZMod (4 * m ^ 2) × ZMod (8 * m ^ 3)) × (ZMod 3 × ZMod (4 * m))) :
    Set (Fin n → ZMod 2) :=
  {x | (vtSum x : ZMod (n + 1)) = a ∧
    (sumEvenF m (padZeroVec n nbar x), sumEvenH m (padZeroVec n nbar x)) = α₀ ∧
    (sumOddF m (padZeroVec n nbar x), sumOddH m (padZeroVec n nbar x)) = β₀ ∧
    x ∈ Set.boundedPeriodFreeSet (ZMod 2) n l P}

@[simp, grind =]
theorem mem_n5CodeExt_iff {n nbar l P m : ℕ} {a : ZMod (n + 1)}
    {α₀ β₀ : (ZMod (4 * m) × ZMod (4 * m ^ 2) × ZMod (8 * m ^ 3)) × (ZMod 3 × ZMod (4 * m))}
    {x : Fin n → ZMod 2} :
    x ∈ n5CodeExt n nbar l P m a α₀ β₀ ↔
      (vtSum x : ZMod (n + 1)) = a ∧
        (sumEvenF m (padZeroVec n nbar x), sumEvenH m (padZeroVec n nbar x)) = α₀ ∧
        (sumOddF m (padZeroVec n nbar x), sumOddH m (padZeroVec n nbar x)) = β₀ ∧
        x ∈ Set.boundedPeriodFreeSet (ZMod 2) n l P := by rfl

end Papers.arxiv_2302_09798
