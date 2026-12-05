module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristina Ballantine, Mircea Merca,
   "$6$-regular partitions: new combinatorial properties, congruences, and linear inequalities",
   arXiv:2302.01253 (v1), https://arxiv.org/abs/2302.01253. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_01253.Defs

import PaperLib.Combinatorics.Partition.PartMultiplicity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Enumerative.Partition.Basic

/-!
# Franklin's Involution and Euler's Pentagonal Number Theorem

This module constructs, in Lean with standard axioms, Franklin's sign-reversing involution on
partitions into distinct parts (`Nat.Partition.distincts n`) and deduces the combinatorial proof
of Euler's pentagonal number theorem used in Section 7.3 of Cristina Ballantine and Mircea Merca,
"$6$-regular partitions: new combinatorial properties, congruences, and linear inequalities"
(`arXiv:2302.01253v1`).

## Main declarations

- **Pentagonal partitions**: `IsPentagonalPartition`, `pentagonalPartitions`,
  `mem_pentagonalPartitions`, `pentagonalPartitionEquiv`, `card_parts_pentagonalPartitionEquiv`,
  `neg_one_pow_card_parts_pentagonalPartitionEquiv`.
- **Franklin's involution on distinct partitions**: `franklinInvolution`,
  `franklinInvolution_mem_distincts`, `involutive_franklinInvolution`,
  `franklinInvolution_eq_self_iff_mem_pentagonalPartitions`,
  `even_card_parts_franklinInvolution_iff`, `neg_one_pow_card_parts_franklinInvolution`,
  `sum_neg_one_pow_distincts_eq_pentagonal`.
- **Concrete witnesses**: `franklinInvolution_six_witness`, `franklinInvolution_ten_witness`,
  `franklinInvolution_five_fixed_witness`, `franklinInvolution_seven_fixed_witness`.

## Source correspondence

Source file: `main.tex` (`arXiv:2302.01253v1`):

- Lines 853–855 (Section 7.3, pentagonal partitions and Franklin involution $\varphi_F$):
  `IsPentagonalPartition`, `isPentagonalPartition_def`, `pentagonalPartitions`,
  `pentagonalPartitions_def`, `mem_pentagonalPartitions`, `pentagonalPartitionEquiv`,
  `card_parts_pentagonalPartitionEquiv`, `franklinInvolution`,
  `franklinInvolution_mem_distincts`, `involutive_franklinInvolution`,
  `franklinInvolution_eq_self_iff_mem_pentagonalPartitions`,
  `even_card_parts_franklinInvolution_iff`, `sum_neg_one_pow_distincts_eq_pentagonal`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2302_01253

/-! ### 1. Pentagonal Partitions and Explicit Bijection to Pentagonal Indices -/

/-- Predicate characterizing pentagonal partitions: either the empty partition `0`, or the
consecutive-part intervals `{i + 1, ..., 2i}` (`pentagonal (-i)`) and `{i, ..., 2i - 1}`
(`pentagonal i`) for some `i > 0`. -/
def IsPentagonalPartition {n : ℕ} (p : n.Partition) : Prop :=
  p.parts = 0 ∨
    ∃ i : ℕ, 0 < i ∧
      (p.parts = Multiset.Ico (i + 1) (2 * i + 1) ∨ p.parts = Multiset.Ico i (2 * i))

/-- Definitional unfolding of `IsPentagonalPartition`. -/
theorem isPentagonalPartition_def {n : ℕ} (p : n.Partition) :
    IsPentagonalPartition p ↔
      p.parts = 0 ∨
        ∃ i : ℕ, 0 < i ∧
          (p.parts = Multiset.Ico (i + 1) (2 * i + 1) ∨ p.parts = Multiset.Ico i (2 * i)) := by
  rfl

private lemma two_mul_choose_two_int (i : ℕ) :
    2 * ((i * (i - 1) / 2 : ℕ) : ℤ) = (i : ℤ) * ((i : ℤ) - 1) := by
  have h2 : 2 * (i * (i - 1) / 2) = i * (i - 1) := by
    refine Nat.mul_div_cancel' (even_iff_two_dvd.mp ?_)
    cases i with
    | zero => simp
    | succ m => rw [Nat.add_sub_cancel, Nat.mul_comm]; exact Nat.even_mul_succ_self m
  have h2z : 2 * ((i * (i - 1) / 2 : ℕ) : ℤ) = ((i * (i - 1) : ℕ) : ℤ) := by
    exact_mod_cast h2
  rw [h2z]
  cases i with
  | zero => simp
  | succ m => simp only [Nat.add_sub_cancel]; push_cast; ring

private lemma multiset_sum_Ico_add (a i : ℕ) :
    (Multiset.Ico a (a + i)).sum = i * a + i * (i - 1) / 2 := by
  have h1 : (Multiset.Ico a (a + i)).sum = ∑ x ∈ Finset.Ico a (a + i), x := by
    rw [Finset.sum_eq_multiset_sum]
    change _ = (Multiset.map id (Multiset.Ico a (a + i))).sum
    rw [Multiset.map_id]
  have h2 : ∑ x ∈ Finset.Ico a (a + i), x = ∑ x ∈ Finset.Ico 0 i, (a + x) := by
    rw [Finset.sum_Ico_add (fun x : ℕ ↦ x) 0 i a, Nat.zero_add, Nat.add_comm i a]
  have hIco : Finset.Ico 0 i = Finset.range i := by
    ext x; simp [Finset.mem_range]
  rw [h1, h2, hIco, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    smul_eq_mul, Finset.sum_range_id]

private lemma sum_Ico_pentagonal_neg (i : ℕ) :
    (Multiset.Ico (i + 1) (2 * i + 1)).sum = pentagonal (-(i : ℤ)) := by
  rw [show 2 * i + 1 = i + 1 + i by omega, multiset_sum_Ico_add]
  have h2z := two_mul_choose_two_int i
  have htwo : (2 : ℤ) * ((i * (i + 1) + i * (i - 1) / 2 : ℕ) : ℤ) =
      (2 : ℤ) * (pentagonal (-(i : ℤ)) : ℤ) := by
    rw [two_mul_natCast_pentagonal_neg, Nat.cast_add, mul_add, h2z,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring
  exact Int.ofNat.inj (mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) htwo)

private lemma sum_Ico_pentagonal_pos (i : ℕ) :
    (Multiset.Ico i (2 * i)).sum = pentagonal (i : ℤ) := by
  rw [show 2 * i = i + i by omega, multiset_sum_Ico_add]
  have h2z := two_mul_choose_two_int i
  have htwo : (2 : ℤ) * ((i * i + i * (i - 1) / 2 : ℕ) : ℤ) =
      (2 : ℤ) * (pentagonal (i : ℤ) : ℤ) := by
    rw [two_mul_natCast_pentagonal, Nat.cast_add, mul_add, h2z, Nat.cast_mul]
    ring
  exact Int.ofNat.inj (mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) htwo)

/-- Decidability of `IsPentagonalPartition`. -/
instance instDecidablePredIsPentagonalPartition (n : ℕ) :
    DecidablePred (IsPentagonalPartition (n := n)) :=
  fun p ↦ decidable_of_iff
    (p.parts = 0 ∨
      ((List.range (n + 1)).any fun i ↦
        decide (0 < i ∧
          (p.parts = Multiset.Ico (i + 1) (2 * i + 1) ∨ p.parts = Multiset.Ico i (2 * i)))) =
        true)
    (by
      rw [isPentagonalPartition_def, List.any_eq_true]
      simp only [List.mem_range, decide_eq_true_eq]
      constructor
      · rintro (h0 | ⟨i, _, hi, hp⟩)
        · exact Or.inl h0
        · exact Or.inr ⟨i, hi, hp⟩
      · rintro (h0 | ⟨i, hi, hp⟩)
        · exact Or.inl h0
        · refine Or.inr ⟨i, Nat.lt_succ_of_le ?_, hi, hp⟩
          rcases hp with hp | hp
          · have hmem : i + 1 ∈ p.parts := by rw [hp, Multiset.mem_Ico]; omega
            exact Nat.le_of_lt (lt_of_lt_of_le (by omega) (p.le_of_mem_parts hmem))
          · have hmem : i ∈ p.parts := by rw [hp, Multiset.mem_Ico]; omega
            exact p.le_of_mem_parts hmem)

/-- The finite set of pentagonal partitions of `n` inside `Nat.Partition.distincts n`. -/
def pentagonalPartitions (n : ℕ) : Finset n.Partition :=
  (Nat.Partition.distincts n).filter IsPentagonalPartition

/-- Definitional unfolding of `pentagonalPartitions`. -/
theorem pentagonalPartitions_def (n : ℕ) :
    pentagonalPartitions n = (Nat.Partition.distincts n).filter IsPentagonalPartition := by
  rfl

/-- Membership characterization for `pentagonalPartitions n`. -/
@[simp, grind =] theorem mem_pentagonalPartitions {n : ℕ} {p : n.Partition} :
    p ∈ pentagonalPartitions n ↔ p.parts.Nodup ∧ IsPentagonalPartition p := by
  simp [pentagonalPartitions_def, Nat.Partition.distincts]

private def mkPentagonalParts (k : ℤ) : Multiset ℕ :=
  if k = 0 then 0
  else if 0 < k then Multiset.Ico k.toNat (2 * k.toNat)
  else Multiset.Ico ((-k).toNat + 1) (2 * (-k).toNat + 1)

private lemma mkPentagonalParts_sum (k : ℤ) : (mkPentagonalParts k).sum = pentagonal k := by
  dsimp only [mkPentagonalParts]; split_ifs with h0 hpos
  · simp [h0, pentagonal_def]
  · rw [sum_Ico_pentagonal_pos, Int.toNat_of_nonneg hpos.le]
  · rw [sum_Ico_pentagonal_neg, show -((-k).toNat : ℤ) = k by omega]

private lemma mkPentagonalParts_pos (k : ℤ) : ∀ a ∈ mkPentagonalParts k, 0 < a := by
  intro a ha; dsimp only [mkPentagonalParts] at ha; split_ifs at ha with h0 hpos
  · simp at ha
  · rw [Multiset.mem_Ico] at ha; omega
  · rw [Multiset.mem_Ico] at ha; omega

private lemma mkPentagonalParts_nodup (k : ℤ) : (mkPentagonalParts k).Nodup := by
  dsimp only [mkPentagonalParts]; split_ifs
  · exact Multiset.nodup_zero
  · exact Multiset.nodup_Ico
  · exact Multiset.nodup_Ico

private lemma mkPentagonalParts_card (k : ℤ) : (mkPentagonalParts k).card = k.natAbs := by
  dsimp only [mkPentagonalParts]; split_ifs with h0 hpos
  · simp [h0]
  · rw [Multiset.Ico, Finset.card_val, Nat.card_Ico]; omega
  · rw [Multiset.Ico, Finset.card_val, Nat.card_Ico]; omega

private lemma mkPentagonalParts_isPent (k : ℤ) :
    mkPentagonalParts k = 0 ∨
      ∃ i : ℕ, 0 < i ∧
        (mkPentagonalParts k = Multiset.Ico (i + 1) (2 * i + 1) ∨
          mkPentagonalParts k = Multiset.Ico i (2 * i)) := by
  dsimp only [mkPentagonalParts]; split_ifs with h0 hpos
  · exact Or.inl rfl
  · exact Or.inr ⟨k.toNat, by omega, Or.inr rfl⟩
  · exact Or.inr ⟨(-k).toNat, by omega, Or.inl rfl⟩

private def mkPentagonalPartition (n : ℕ) (k : ℤ) (hk : pentagonal k = n) :
    {p : n.Partition // p ∈ pentagonalPartitions n} :=
  ⟨⟨mkPentagonalParts k, fun ha ↦ mkPentagonalParts_pos k _ ha,
      (mkPentagonalParts_sum k).trans hk⟩,
    mem_pentagonalPartitions.mpr ⟨mkPentagonalParts_nodup k, mkPentagonalParts_isPent k⟩⟩

private def findPentagonalVal {n : ℕ} (p : n.Partition) : ℤ :=
  if p.parts = 0 then 0
  else if p.parts.card ∈ p.parts then (p.parts.card : ℤ) else -(p.parts.card : ℤ)

private lemma findPentagonalVal_spec {n : ℕ}
    (p : {p : n.Partition // p ∈ pentagonalPartitions n}) :
    pentagonal (findPentagonalVal p.1) = n ∧
      mkPentagonalParts (findPentagonalVal p.1) = p.1.parts := by
  rcases (mem_pentagonalPartitions.mp p.2).2 with h0 | ⟨i, hi, hp | hp⟩
  · have hn : n = 0 := by rw [← p.1.parts_sum, h0, Multiset.sum_zero]
    have hv : findPentagonalVal p.1 = 0 := by simp [findPentagonalVal, h0]
    rw [hv]; exact ⟨by rw [hn, pentagonal_def]; rfl, by simp [mkPentagonalParts, h0]⟩
  · have hne0 : p.1.parts ≠ 0 := fun h ↦ by
      have hm : i + 1 ∈ Multiset.Ico (i + 1) (2 * i + 1) := by rw [Multiset.mem_Ico]; omega
      rw [← hp, h] at hm; simp at hm
    have hc : p.1.parts.card = i := by
      rw [hp, Multiset.Ico, Finset.card_val, Nat.card_Ico]; omega
    have hnot : i ∉ p.1.parts := by rw [hp, Multiset.mem_Ico]; omega
    have hv : findPentagonalVal p.1 = -(i : ℤ) := by simp [findPentagonalVal, hne0, hc, hnot]
    rw [hv]; refine ⟨?_, ?_⟩
    · rw [← sum_Ico_pentagonal_neg, ← hp, p.1.parts_sum]
    · simp only [mkPentagonalParts, show -(i : ℤ) ≠ 0 by omega, ↓reduceIte,
        show ¬ 0 < -(i : ℤ) by omega, Int.toNat_natCast, neg_neg, hp]
  · have hne0 : p.1.parts ≠ 0 := fun h ↦ by
      have hm : i ∈ Multiset.Ico i (2 * i) := by rw [Multiset.mem_Ico]; omega
      rw [← hp, h] at hm; simp at hm
    have hc : p.1.parts.card = i := by
      rw [hp, Multiset.Ico, Finset.card_val, Nat.card_Ico]; omega
    have hmem : i ∈ p.1.parts := by rw [hp, Multiset.mem_Ico]; omega
    have hv : findPentagonalVal p.1 = (i : ℤ) := by simp [findPentagonalVal, hne0, hc, hmem]
    rw [hv]; refine ⟨?_, ?_⟩
    · rw [← sum_Ico_pentagonal_pos, ← hp, p.1.parts_sum]
    · simp only [mkPentagonalParts, Int.natCast_eq_zero.not.mpr hi.ne', ↓reduceIte,
        Int.natCast_pos.mpr hi, Int.toNat_natCast, hp]

/-- Explicit equivalence between pentagonal partitions of `n` and integers `k` with
`pentagonal k = n`. -/
def pentagonalPartitionEquiv (n : ℕ) :
    {p : n.Partition // p ∈ pentagonalPartitions n} ≃ {k : ℤ // pentagonal k = n} where
  toFun p := ⟨findPentagonalVal p.1, (findPentagonalVal_spec p).1⟩
  invFun k := mkPentagonalPartition n k.1 k.2
  left_inv p := by
    apply Subtype.ext; apply Nat.Partition.ext
    exact (findPentagonalVal_spec p).2
  right_inv k := by
    apply Subtype.ext
    exact pentagonal_injective ((findPentagonalVal_spec (mkPentagonalPartition n k.1 k.2)).1.trans
      k.2.symm)

/-- Under `pentagonalPartitionEquiv`, the number of parts equals `k.natAbs`. -/
theorem card_parts_pentagonalPartitionEquiv (n : ℕ)
    (p : {p : n.Partition // p ∈ pentagonalPartitions n}) :
    p.1.parts.card = (pentagonalPartitionEquiv n p).1.natAbs := by
  have hp : p = mkPentagonalPartition n (pentagonalPartitionEquiv n p).1
      (pentagonalPartitionEquiv n p).2 :=
    ((pentagonalPartitionEquiv n).left_inv p).symm
  conv_lhs => rw [hp]
  exact mkPentagonalParts_card _

/-- The sign `(-1 : ℤ) ^ p.parts.card` of a pentagonal partition equals `k.negOnePow`. -/
theorem neg_one_pow_card_parts_pentagonalPartitionEquiv (n : ℕ)
    (p : {p : n.Partition // p ∈ pentagonalPartitions n}) :
    (-1 : ℤ) ^ p.1.parts.card = (pentagonalPartitionEquiv n p).1.negOnePow := by
  rw [card_parts_pentagonalPartitionEquiv n p]
  generalize (pentagonalPartitionEquiv n p).1 = k
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have he : Even (m + m).natAbs := by
      rw [show m + m = 2 * m by ring, Int.natAbs_mul]; simp
    rw [he.neg_one_pow, Int.negOnePow_even _ ⟨m, rfl⟩]; rfl
  · have ho : Odd (2 * m + 1).natAbs := by
      rw [Nat.odd_iff]
      rcases le_or_gt 0 (2 * m + 1) with hm | hm <;> omega
    rw [ho.neg_one_pow, Int.negOnePow_two_mul_add_one]; rfl

/-! ### 2. Franklin's Involution on Strictly Decreasing Positive Lists -/

private def stairPrefixLen : List ℕ → ℕ
  | [] => 0
  | [_] => 1
  | a :: b :: t => if a = b + 1 then stairPrefixLen (b :: t) + 1 else 1

private lemma stairPrefixLen_pos {l : List ℕ} (hl : l ≠ []) : 1 ≤ stairPrefixLen l := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a t => cases t with
    | nil => simp [stairPrefixLen]
    | cons b u => dsimp [stairPrefixLen]; split_ifs <;> omega

private lemma stairPrefixLen_le_length (l : List ℕ) : stairPrefixLen l ≤ l.length := by
  induction l with
  | nil => simp [stairPrefixLen]
  | cons a t ih => cases t with
    | nil => simp [stairPrefixLen]
    | cons b u =>
      dsimp [stairPrefixLen] at ih ⊢; split_ifs <;> [simpa using Nat.succ_le_succ ih; simp]

private lemma stairPrefixLen_append_singleton {l : List ℕ} (hl : l ≠ []) (x : ℕ) :
    stairPrefixLen l ≤ stairPrefixLen (l ++ [x]) := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a t ih => cases t with
    | nil => exact stairPrefixLen_pos (by simp)
    | cons b u =>
      dsimp only [List.cons_append, stairPrefixLen]; split_ifs with h
      · exact Nat.succ_le_succ (ih (by simp))
      · exact le_rfl

private lemma stairPrefixLen_dropLast_of_lt {l : List ℕ} (hlt : stairPrefixLen l < l.length) :
    stairPrefixLen l.dropLast = stairPrefixLen l := by
  induction l with
  | nil => simp at hlt
  | cons a t ih => cases t with
    | nil => simp [stairPrefixLen] at hlt
    | cons b u =>
      dsimp only [stairPrefixLen] at hlt; split_ifs at hlt with h
      · cases u with
        | nil => simp [stairPrefixLen] at hlt
        | cons c v =>
          have hih := ih (by simp only [List.length_cons] at hlt ⊢; omega)
          dsimp only [List.dropLast] at hih
          calc stairPrefixLen (a :: b :: c :: v).dropLast
              = if a = b + 1 then stairPrefixLen (b :: (c :: v).dropLast) + 1 else 1 := rfl
            _ = if a = b + 1 then stairPrefixLen (b :: c :: v) + 1 else 1 := by rw [hih]
            _ = stairPrefixLen (a :: b :: c :: v) := rfl
      · cases u <;> simp [List.dropLast, stairPrefixLen, h]

private lemma stairPrefixLen_dropLast_of_eq {l : List ℕ} (hl : l ≠ [])
    (heq : stairPrefixLen l = l.length) :
    stairPrefixLen l.dropLast = l.length - 1 := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a t ih => cases t with
    | nil => simp [stairPrefixLen]
    | cons b u =>
      dsimp only [stairPrefixLen] at heq ⊢; split_ifs at heq with h
      · cases u with
        | nil => simp [List.dropLast, stairPrefixLen]
        | cons c v =>
          have hih := ih (by simp) (by simpa using heq)
          dsimp only [List.dropLast] at hih
          change stairPrefixLen (a :: b :: (c :: v).dropLast) = (b :: c :: v).length
          dsimp only [stairPrefixLen]; rw [ite_eq_left_iff.mpr fun hne ↦ absurd h hne]
          have hlen : (b :: c :: v).length ≥ 2 := by simp
          omega
      · simp only [List.length_cons] at heq; omega

private lemma stairPrefixLen_dropLast_le {l : List ℕ} (hl : l ≠ []) (k : ℕ)
    (hk : k ≤ stairPrefixLen l) (hnot : ¬ (stairPrefixLen l = l.length ∧ k = stairPrefixLen l)) :
    k ≤ stairPrefixLen l.dropLast := by
  rcases lt_or_eq_of_le (stairPrefixLen_le_length l) with hlt | heq
  · rwa [stairPrefixLen_dropLast_of_lt hlt]
  · rw [stairPrefixLen_dropLast_of_eq hl heq]
    have hne : k ≠ stairPrefixLen l := fun h ↦ hnot ⟨heq, h⟩
    omega

private def addOnePrefix : ℕ → List ℕ → List ℕ
  | 0, l => l
  | _ + 1, [] => []
  | k + 1, a :: t => (a + 1) :: addOnePrefix k t

private def subOnePrefix : ℕ → List ℕ → List ℕ
  | 0, l => l
  | _ + 1, [] => []
  | k + 1, a :: t => (a - 1) :: subOnePrefix k t

@[simp] private lemma addOnePrefix_zero (l : List ℕ) : addOnePrefix 0 l = l := rfl
@[simp] private lemma subOnePrefix_zero (l : List ℕ) : subOnePrefix 0 l = l := rfl

private lemma length_addOnePrefix :
    ∀ {k : ℕ} {l : List ℕ}, k ≤ l.length → (addOnePrefix k l).length = l.length
  | 0, _, _ => rfl
  | _ + 1, [], hk => by simp at hk
  | k + 1, _ :: t, hk => by
    simp only [addOnePrefix, List.length_cons] at hk ⊢
    exact congrArg (· + 1) (length_addOnePrefix (by omega))

private lemma length_subOnePrefix :
    ∀ {k : ℕ} {l : List ℕ}, k ≤ l.length → (subOnePrefix k l).length = l.length
  | 0, _, _ => rfl
  | _ + 1, [], hk => by simp at hk
  | k + 1, _ :: t, hk => by
    simp only [subOnePrefix, List.length_cons] at hk ⊢
    exact congrArg (· + 1) (length_subOnePrefix (by omega))

private lemma sum_addOnePrefix :
    ∀ {k : ℕ} {l : List ℕ}, k ≤ l.length → (addOnePrefix k l).sum = l.sum + k
  | 0, _, _ => by simp
  | _ + 1, [], hk => by simp at hk
  | k + 1, a :: t, hk => by
    simp only [addOnePrefix, List.sum_cons, List.length_cons] at hk ⊢
    rw [sum_addOnePrefix (by omega)]; ring

private lemma sum_subOnePrefix :
    ∀ {k : ℕ} {l : List ℕ}, k ≤ l.length → (∀ x ∈ l, 0 < x) →
      (subOnePrefix k l).sum + k = l.sum
  | 0, _, _, _ => by simp
  | _ + 1, [], hk, _ => by simp at hk
  | k + 1, a :: t, hk, hpos => by
    simp only [subOnePrefix, List.sum_cons, List.length_cons] at hk ⊢
    have ha : 0 < a := hpos a List.mem_cons_self
    have ih := sum_subOnePrefix (k := k) (l := t) (by omega)
      (fun x hx ↦ hpos x (List.mem_cons_of_mem _ hx))
    omega

private lemma subOnePrefix_addOnePrefix :
    ∀ (k : ℕ) (l : List ℕ), subOnePrefix k (addOnePrefix k l) = l
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | k + 1, _ :: t => by
    simp only [addOnePrefix, subOnePrefix, Nat.add_sub_cancel]
    exact congrArg (_ :: ·) (subOnePrefix_addOnePrefix k t)

private lemma addOnePrefix_subOnePrefix :
    ∀ {k : ℕ} {l : List ℕ}, k ≤ l.length → (∀ x ∈ l, 0 < x) →
      addOnePrefix k (subOnePrefix k l) = l
  | 0, _, _, _ => rfl
  | _ + 1, [], hk, _ => by simp at hk
  | k + 1, a :: t, hk, hpos => by
    have ha : 0 < a := hpos a List.mem_cons_self
    simp only [subOnePrefix, addOnePrefix, Nat.sub_add_cancel ha]
    exact congrArg (_ :: ·) (addOnePrefix_subOnePrefix (by simpa using hk)
      (fun x hx ↦ hpos x (List.mem_cons_of_mem _ hx)))

private lemma mem_addOnePrefix {k : ℕ} {l : List ℕ} {y : ℕ} (hy : y ∈ addOnePrefix k l) :
    ∃ x ∈ l, y = x ∨ y = x + 1 := by
  induction k generalizing l with
  | zero => exact ⟨y, hy, Or.inl rfl⟩
  | succ k ih => cases l with
    | nil => simp [addOnePrefix] at hy
    | cons a t =>
      simp only [addOnePrefix, List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact ⟨a, List.mem_cons_self, Or.inr rfl⟩
      · obtain ⟨x, hx, hxy⟩ := ih hy; exact ⟨x, List.mem_cons_of_mem _ hx, hxy⟩

private lemma pairwise_gt_addOnePrefix :
    ∀ {k : ℕ} {l : List ℕ}, l.Pairwise (· > ·) → k ≤ stairPrefixLen l →
      (addOnePrefix k l).Pairwise (· > ·)
  | 0, _, hl, _ => hl
  | _ + 1, [], _, _ => by simp [addOnePrefix]
  | k + 1, a :: t, hl, hk => by
    rw [List.pairwise_cons] at hl
    cases k with
    | zero =>
      simp only [addOnePrefix, List.pairwise_cons]
      exact ⟨fun b hb ↦ lt_trans (hl.1 b hb) (Nat.lt_succ_self a), hl.2⟩
    | succ k' => cases t with
      | nil => simp [stairPrefixLen] at hk
      | cons c u =>
        dsimp only [stairPrefixLen] at hk; split_ifs at hk with hac
        · have ih := pairwise_gt_addOnePrefix hl.2 (by omega : k' + 1 ≤ stairPrefixLen (c :: u))
          change ((a + 1) :: addOnePrefix (k' + 1) (c :: u)).Pairwise (· > ·)
          rw [List.pairwise_cons]
          refine ⟨fun b hb ↦ ?_, ih⟩
          obtain ⟨x, hx, hbx⟩ := mem_addOnePrefix hb
          have hx_le : x ≤ c := by
            rcases List.mem_cons.mp hx with rfl | hxu
            · exact le_rfl
            · exact ((List.pairwise_cons.mp hl.2).1 x hxu).le
          rcases hbx with rfl | rfl <;> omega
        · omega

private lemma stairPrefixLen_addOnePrefix :
    ∀ {k : ℕ} {l : List ℕ}, l.Pairwise (· > ·) → 1 ≤ k → k ≤ stairPrefixLen l →
      stairPrefixLen (addOnePrefix k l) = k
  | 0, _, _, hk1, _ => absurd hk1 (by omega)
  | _ + 1, [], _, _, hk => by simp [stairPrefixLen] at hk
  | k + 1, a :: t, hl, _, hk => by
    cases k with
    | zero => cases t with
      | nil => simp [addOnePrefix, stairPrefixLen]
      | cons b u =>
        have hab : b < a := (List.pairwise_cons.mp hl).1 b List.mem_cons_self
        dsimp only [addOnePrefix, addOnePrefix_zero, stairPrefixLen]
        rw [ite_eq_right_iff.mpr (by omega)]
    | succ k' => cases t with
      | nil => simp [stairPrefixLen] at hk
      | cons b u =>
        dsimp only [stairPrefixLen] at hk; split_ifs at hk with hab
        · have ih := stairPrefixLen_addOnePrefix (List.pairwise_cons.mp hl).2
            (Nat.succ_pos k') (by omega : k' + 1 ≤ stairPrefixLen (b :: u))
          simp only [addOnePrefix] at ih ⊢; dsimp only [stairPrefixLen]
          rw [ite_eq_left_iff.mpr (fun hne ↦ absurd (by omega) hne), ih]
        · omega

private lemma getLast_addOnePrefix_of_lt {k : ℕ} {l : List ℕ} (hl : l ≠ []) (hkl : k < l.length) :
    (addOnePrefix k l).getLast (by
      intro h; have := congrArg List.length h
      rw [length_addOnePrefix hkl.le] at this; exact hl (List.eq_nil_of_length_eq_zero this)) =
      l.getLast hl := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih => cases l with
    | nil => exact absurd rfl hl
    | cons a t => cases t with
      | nil => simp at hkl
      | cons b u =>
        have hkl' : k < (b :: u).length := by simpa using hkl
        have hne' : addOnePrefix k (b :: u) ≠ [] := fun h ↦ by
          have := congrArg List.length h; rw [length_addOnePrefix hkl'.le] at this; simp at this
        simp only [addOnePrefix]
        rw [List.getLast_cons hne', List.getLast_cons (by simp)]
        exact ih (by simp) hkl'

private lemma getLast_addOnePrefix_of_eq {k : ℕ} {l : List ℕ} (hl : l ≠ []) (hkl : k = l.length) :
    (addOnePrefix k l).getLast (by
      intro h; have := congrArg List.length h
      rw [length_addOnePrefix hkl.le] at this; exact hl (List.eq_nil_of_length_eq_zero this)) =
      l.getLast hl + 1 := by
  induction k generalizing l with
  | zero => cases l with
    | nil => exact absurd rfl hl
    | cons _ _ => simp at hkl
  | succ k ih => cases l with
    | nil => exact absurd rfl hl
    | cons a t => cases t with
      | nil =>
        have hk0 : k = 0 := by simpa using hkl
        subst hk0; simp [addOnePrefix]
      | cons b u =>
        have hlen' : k = (b :: u).length := by simpa using hkl
        have hne' : addOnePrefix k (b :: u) ≠ [] := fun h ↦ by
          have := congrArg List.length h; rw [length_addOnePrefix hlen'.le] at this; simp at this
        simp only [addOnePrefix]
        rw [List.getLast_cons hne', List.getLast_cons (by simp)]
        exact ih (by simp) hlen'

private lemma pairwise_gt_subOnePrefix {l : List ℕ} (hl : l.Pairwise (· > ·))
    (hpos : ∀ x ∈ l, 0 < x) :
    (subOnePrefix (stairPrefixLen l) l).Pairwise (· > ·) := by
  induction l with
  | nil => simp [stairPrefixLen]
  | cons a t ih => cases t with
    | nil => simp [stairPrefixLen, subOnePrefix]
    | cons b u =>
      have hl_cons := List.pairwise_cons.mp hl
      have hb0 : 0 < b := hpos b (List.mem_cons_of_mem _ List.mem_cons_self)
      dsimp only [stairPrefixLen]; split_ifs with hab
      · have ih' := ih hl_cons.2 (fun x hx ↦ hpos x (List.mem_cons_of_mem _ hx))
        have hlen : 1 ≤ stairPrefixLen (b :: u) := stairPrefixLen_pos (by simp)
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : stairPrefixLen (b :: u) ≠ 0)
        rw [hk] at ih' ⊢
        simp only [subOnePrefix, List.pairwise_cons] at ih' ⊢
        refine ⟨fun y hy ↦ ?_, ih'⟩
        rcases List.mem_cons.mp hy with rfl | hyu
        · omega
        · exact lt_trans (ih'.1 y hyu) (by omega)
      · dsimp only [subOnePrefix]; rw [List.pairwise_cons]
        have hab_gt : b < a := hl_cons.1 b List.mem_cons_self
        refine ⟨fun y hy ↦ ?_, hl_cons.2⟩
        rcases List.mem_cons.mp hy with rfl | hyu
        · omega
        · have hyb := (List.pairwise_cons.mp hl_cons.2).1 y hyu; omega

private lemma stairPrefixLen_le_subOnePrefix {l : List ℕ} (hpos : ∀ x ∈ l, 0 < x) :
    stairPrefixLen l ≤ stairPrefixLen (subOnePrefix (stairPrefixLen l) l) := by
  induction l with
  | nil => simp [stairPrefixLen]
  | cons a t ih => cases t with
    | nil => simp [stairPrefixLen, subOnePrefix]
    | cons b u =>
      have hb0 : 0 < b := hpos b (List.mem_cons_of_mem _ List.mem_cons_self)
      dsimp only [stairPrefixLen]; split_ifs with hab
      · have hlen : 1 ≤ stairPrefixLen (b :: u) := stairPrefixLen_pos (by simp)
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : stairPrefixLen (b :: u) ≠ 0)
        have ih' := ih (fun x hx ↦ hpos x (List.mem_cons_of_mem _ hx))
        rw [hk] at ih' ⊢; simp only [subOnePrefix, stairPrefixLen] at ih' ⊢
        rw [ite_eq_left_iff.mpr (fun hne ↦ absurd (by omega) hne)]; omega
      · exact stairPrefixLen_pos (by simp [subOnePrefix])

private lemma getLast_lt_of_dropLast {l : List ℕ} (hl : l.Pairwise (· > ·))
    (hd : l.dropLast ≠ []) :
    l.getLast (by intro h; simp [h] at hd) < l.dropLast.getLast hd := by
  have hne : l ≠ [] := fun h ↦ by simp [h] at hd
  rw [← List.dropLast_append_getLast hne] at hl
  exact (List.pairwise_append.mp hl).2.2 _ (List.getLast_mem hd) _ List.mem_cons_self

private lemma dropLast_pairwise_gt {l : List ℕ} (hl : l.Pairwise (· > ·)) :
    l.dropLast.Pairwise (· > ·) := by
  by_cases h : l = []
  · simp [h]
  · rw [← List.dropLast_append_getLast h] at hl; exact (List.pairwise_append.mp hl).1

private lemma getLast_le_of_mem {l : List ℕ} (hl : l.Pairwise (· > ·)) (hn : l ≠ [])
    {x : ℕ} (hx : x ∈ l) : l.getLast hn ≤ x := by
  induction l with
  | nil => exact absurd rfl hn
  | cons a t ih => cases t with
    | nil => rw [List.mem_singleton.mp hx]; simp
    | cons b u =>
      rw [List.getLast_cons (by simp)]
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ((List.pairwise_cons.mp hl).1 _ (List.getLast_mem (by simp))).le
      · exact ih (List.pairwise_cons.mp hl).2 (by simp) hx'

private lemma getLast_lt_getElem {l : List ℕ} (hl : l.Pairwise (· > ·)) (hn : l ≠ [])
    {i : ℕ} (hi : i + 1 < l.length) : l.getLast hn < l[i] := by
  induction l generalizing i with
  | nil => exact absurd rfl hn
  | cons a t ih => cases t with
    | nil => simp at hi
    | cons b u =>
      have hl' := List.pairwise_cons.mp hl; rw [List.getLast_cons (by simp)]
      cases i with
      | zero => exact hl'.1 _ (List.getLast_mem (by simp))
      | succ i => exact ih hl'.2 (by simp) (by simpa using hi)

private lemma mem_subOnePrefix_gt {l : List ℕ} (hl : l.Pairwise (· > ·)) (hn : l ≠ [])
    (hgt : stairPrefixLen l < l.getLast hn)
    (hne2 : ¬ (stairPrefixLen l = l.length ∧ l.getLast hn = stairPrefixLen l + 1)) :
    ∀ x ∈ subOnePrefix (stairPrefixLen l) l, stairPrefixLen l < x := by
  set b := stairPrefixLen l
  have hb_le : b ≤ l.length := stairPrefixLen_le_length l
  have haux : ∀ (k : ℕ) (u : List ℕ), k ≤ u.length →
      (∀ i (hi : i < u.length), i < k → b + 2 ≤ u[i]) →
      (∀ i (hi : i < u.length), k ≤ i → b + 1 ≤ u[i]) →
      ∀ x ∈ subOnePrefix k u, b < x := by
    intro k u hkl hk1 hk2 x hx
    induction k generalizing u with
    | zero =>
      rw [subOnePrefix_zero] at hx; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      have h := hk2 i hi (Nat.zero_le i); omega
    | succ k ih => cases u with
      | nil => simp at hkl
      | cons a v =>
        simp only [subOnePrefix, List.mem_cons] at hx
        rcases hx with rfl | hx
        · have h0 := hk1 0 (by simp) (Nat.zero_lt_succ k)
          simp only [List.getElem_cons_zero] at h0; omega
        · refine ih v (by simpa using hkl) ?_ ?_ hx
          · intro i hi hik
            have h := hk1 (i + 1) (by simpa using hi) (Nat.succ_lt_succ hik)
            simpa only [List.getElem_cons_succ] using h
          · intro i hi hik
            have h := hk2 (i + 1) (by simpa using hi) (Nat.succ_le_succ hik)
            simpa only [List.getElem_cons_succ] using h
  refine haux b l hb_le ?_ ?_
  · intro i hi hib
    rcases lt_or_eq_of_le hb_le with hbl | hbl
    · have hlt := getLast_lt_getElem hl hn (by omega : i + 1 < l.length); omega
    · have hs : b + 2 ≤ l.getLast hn := by
        have hne' : l.getLast hn ≠ b + 1 := fun h ↦ hne2 ⟨hbl, h⟩; omega
      have hle := getLast_le_of_mem hl hn (List.getElem_mem hi); omega
  · intro i hi _; have hle := getLast_le_of_mem hl hn (List.getElem_mem hi); omega

private def isPentList (l : List ℕ) : Bool :=
  if h : l = [] then true
  else decide (stairPrefixLen l = l.length ∧
    (l.getLast h = stairPrefixLen l ∨ l.getLast h = stairPrefixLen l + 1))

private lemma isPentList_eq_true_iff {l : List ℕ} :
    isPentList l = true ↔
      l = [] ∨ ∃ h : l ≠ [], stairPrefixLen l = l.length ∧
        (l.getLast h = stairPrefixLen l ∨ l.getLast h = stairPrefixLen l + 1) := by
  by_cases h : l = [] <;> simp [isPentList, h]

private lemma isPentList_eq_false_iff {l : List ℕ} :
    isPentList l = false ↔
      ∃ h : l ≠ [], ¬ (stairPrefixLen l = l.length ∧
        (l.getLast h = stairPrefixLen l ∨ l.getLast h = stairPrefixLen l + 1)) := by
  rw [Bool.eq_false_iff, ne_eq, isPentList_eq_true_iff]; push Not
  exact ⟨fun ⟨h, h2⟩ ↦ ⟨h, h2 h⟩, fun ⟨h, h2⟩ ↦ ⟨h, fun _ ↦ h2⟩⟩

private def franklinList (l : List ℕ) : List ℕ :=
  if h : l = [] then []
  else if isPentList l then l
  else if l.getLast h ≤ stairPrefixLen l then addOnePrefix (l.getLast h) l.dropLast
  else subOnePrefix (stairPrefixLen l) l ++ [stairPrefixLen l]

private lemma franklinList_of_isPentList {l : List ℕ} (hp : isPentList l = true) :
    franklinList l = l := by
  by_cases h : l = [] <;> simp [franklinList, h, hp]

private lemma franklinList_of_le {l : List ℕ} (hl : l ≠ []) (hp : isPentList l = false)
    (hsb : l.getLast hl ≤ stairPrefixLen l) :
    franklinList l = addOnePrefix (l.getLast hl) l.dropLast := by
  dsimp only [franklinList]; split_ifs <;> simp_all

private lemma franklinList_of_gt {l : List ℕ} (hl : l ≠ []) (hp : isPentList l = false)
    (hsb : stairPrefixLen l < l.getLast hl) :
    franklinList l = subOnePrefix (stairPrefixLen l) l ++ [stairPrefixLen l] := by
  dsimp only [franklinList]; split_ifs <;> simp_all; omega

private lemma franklinList_pairwise_gt {l : List ℕ} (hl : l.Pairwise (· > ·))
    (hpos : ∀ x ∈ l, 0 < x) :
    (franklinList l).Pairwise (· > ·) := by
  rcases eq_or_ne l [] with rfl | h
  · simp [franklinList]
  · cases hp : isPentList l with
    | true => rw [franklinList_of_isPentList hp]; exact hl
    | false =>
      obtain ⟨_, hnot⟩ := isPentList_eq_false_iff.mp hp
      rcases le_or_gt (l.getLast h) (stairPrefixLen l) with hsb | hgt
      · rw [franklinList_of_le h hp hsb]
        exact pairwise_gt_addOnePrefix (dropLast_pairwise_gt hl)
          (stairPrefixLen_dropLast_le h _ hsb (fun ⟨hbl, hs⟩ ↦ hnot ⟨hbl, Or.inl hs⟩))
      · rw [franklinList_of_gt h hp hgt, List.pairwise_append]
        have hne2 : ¬ (stairPrefixLen l = l.length ∧ l.getLast h = stairPrefixLen l + 1) :=
          fun ⟨hbl, hs⟩ ↦ hnot ⟨hbl, Or.inr hs⟩
        refine ⟨pairwise_gt_subOnePrefix hl hpos, List.pairwise_singleton _ _, fun x hx y hy ↦ ?_⟩
        rw [List.mem_singleton.mp hy]; exact mem_subOnePrefix_gt hl h hgt hne2 x hx

private lemma franklinList_pos {l : List ℕ} (hl : l.Pairwise (· > ·)) (hpos : ∀ x ∈ l, 0 < x) :
    ∀ x ∈ franklinList l, 0 < x := by
  rcases eq_or_ne l [] with rfl | h
  · simp [franklinList]
  · cases hp : isPentList l with
    | true => rw [franklinList_of_isPentList hp]; exact hpos
    | false =>
      obtain ⟨_, hnot⟩ := isPentList_eq_false_iff.mp hp
      rcases le_or_gt (l.getLast h) (stairPrefixLen l) with hsb | hgt
      · rw [franklinList_of_le h hp hsb]; intro y hy
        obtain ⟨x, hx, rfl | rfl⟩ := mem_addOnePrefix hy
        · exact hpos y (List.dropLast_subset l hx)
        · exact Nat.succ_pos x
      · rw [franklinList_of_gt h hp hgt]; intro y hy
        have hne2 : ¬ (stairPrefixLen l = l.length ∧ l.getLast h = stairPrefixLen l + 1) :=
          fun ⟨hbl, hs⟩ ↦ hnot ⟨hbl, Or.inr hs⟩
        rcases List.mem_append.mp hy with hy | hy
        · exact lt_trans (stairPrefixLen_pos h) (mem_subOnePrefix_gt hl h hgt hne2 y hy)
        · rw [List.mem_singleton.mp hy]; exact stairPrefixLen_pos h

private lemma franklinList_sum {l : List ℕ} (hl : l.Pairwise (· > ·)) (hpos : ∀ x ∈ l, 0 < x) :
    (franklinList l).sum = l.sum := by
  rcases eq_or_ne l [] with rfl | h
  · simp [franklinList]
  · cases hp : isPentList l with
    | true => rw [franklinList_of_isPentList hp]
    | false =>
      obtain ⟨_, hnot⟩ := isPentList_eq_false_iff.mp hp
      rcases le_or_gt (l.getLast h) (stairPrefixLen l) with hsb | hgt
      · have hle : l.getLast h ≤ l.dropLast.length :=
          (stairPrefixLen_dropLast_le h _ hsb (fun ⟨hbl, hs⟩ ↦ hnot ⟨hbl, Or.inl hs⟩)).trans
            (stairPrefixLen_le_length l.dropLast)
        rw [franklinList_of_le h hp hsb, sum_addOnePrefix hle]
        simpa using congrArg List.sum (List.dropLast_append_getLast h)
      · rw [franklinList_of_gt h hp hgt, List.sum_append, List.sum_singleton]
        exact sum_subOnePrefix (stairPrefixLen_le_length l) hpos

private lemma franklinList_length_of_not_pent {l : List ℕ} (hp : isPentList l = false) :
    (franklinList l).length + 1 = l.length ∨ (franklinList l).length = l.length + 1 := by
  obtain ⟨h, hnot⟩ := isPentList_eq_false_iff.mp hp
  rcases le_or_gt (l.getLast h) (stairPrefixLen l) with hsb | hgt
  · left
    have hle : l.getLast h ≤ l.dropLast.length :=
      (stairPrefixLen_dropLast_le h _ hsb (fun ⟨hbl, hs⟩ ↦ hnot ⟨hbl, Or.inl hs⟩)).trans
        (stairPrefixLen_le_length l.dropLast)
    rw [franklinList_of_le h hp hsb, length_addOnePrefix hle]
    simpa using congrArg List.length (List.dropLast_append_getLast h)
  · right
    rw [franklinList_of_gt h hp hgt, List.length_append, List.length_singleton,
      length_subOnePrefix (stairPrefixLen_le_length l)]

private lemma franklinList_involutive {l : List ℕ} (hl : l.Pairwise (· > ·))
    (hpos : ∀ x ∈ l, 0 < x) :
    franklinList (franklinList l) = l := by
  rcases eq_or_ne l [] with rfl | h
  · simp [franklinList]
  · cases hp : isPentList l with
    | true => rw [franklinList_of_isPentList hp, franklinList_of_isPentList hp]
    | false =>
      obtain ⟨_, hnot⟩ := isPentList_eq_false_iff.mp hp
      set b := stairPrefixLen l; set s := l.getLast h
      have hs0 : 0 < s := hpos s (List.getLast_mem h)
      have hb0 : 0 < b := stairPrefixLen_pos h
      have hbl_le : b ≤ l.length := stairPrefixLen_le_length l
      rcases le_or_gt s b with hsb | hgt
      · have hfl : franklinList l = addOnePrefix s l.dropLast := franklinList_of_le h hp hsb
        have hdrop_ne : l.dropLast ≠ [] := fun hd ↦ by
          have hlen := congrArg List.length (List.dropLast_append_getLast h)
          rw [hd] at hlen; simp only [List.nil_append, List.length_singleton] at hlen
          have hbl : b = 1 := by omega
          exact hnot ⟨hbl.trans hlen, Or.inl (by omega)⟩
        have hb_drop : s ≤ stairPrefixLen l.dropLast :=
          stairPrefixLen_dropLast_le h s hsb (fun ⟨hbl, hs⟩ ↦ hnot ⟨hbl, Or.inl hs⟩)
        have hle_drop : s ≤ l.dropLast.length := hb_drop.trans (stairPrefixLen_le_length l.dropLast)
        have hl'_ne : addOnePrefix s l.dropLast ≠ [] := fun he ↦ by
          have := congrArg List.length he; rw [length_addOnePrefix hle_drop] at this
          exact hdrop_ne (List.eq_nil_of_length_eq_zero this)
        have hb' : stairPrefixLen (addOnePrefix s l.dropLast) = s :=
          stairPrefixLen_addOnePrefix (dropLast_pairwise_gt hl) hs0 hb_drop
        have hs' : s < (addOnePrefix s l.dropLast).getLast hl'_ne ∧
            (stairPrefixLen (addOnePrefix s l.dropLast) = (addOnePrefix s l.dropLast).length →
              s + 2 ≤ (addOnePrefix s l.dropLast).getLast hl'_ne) := by
          have hlast_gt : s < l.dropLast.getLast hdrop_ne := getLast_lt_of_dropLast hl hdrop_ne
          rcases lt_or_eq_of_le hle_drop with hlt_d | heq_d
          · rw [getLast_addOnePrefix_of_lt hdrop_ne hlt_d]
            exact ⟨hlast_gt, fun hlen' ↦ by
              rw [hb', length_addOnePrefix hle_drop] at hlen'; omega⟩
          · rw [getLast_addOnePrefix_of_eq hdrop_ne heq_d]; exact ⟨by omega, fun _ ↦ by omega⟩
        have hp' : isPentList (addOnePrefix s l.dropLast) = false := by
          rw [isPentList_eq_false_iff]; refine ⟨hl'_ne, ?_⟩
          rintro ⟨hlen', hseq | hseq⟩
          · have := hs'.1; rw [hb'] at hseq; omega
          · have := hs'.2 hlen'; rw [hb'] at hseq; omega
        rw [hfl, franklinList_of_gt hl'_ne hp' (by rw [hb']; exact hs'.1), hb',
          subOnePrefix_addOnePrefix s l.dropLast]
        exact List.dropLast_append_getLast h
      · have hfl : franklinList l = subOnePrefix b l ++ [b] := franklinList_of_gt h hp hgt
        have hl'_ne : subOnePrefix b l ++ [b] ≠ [] := by simp
        have hs' : (subOnePrefix b l ++ [b]).getLast hl'_ne = b :=
          List.getLast_append_singleton _
        have hb' : b ≤ stairPrefixLen (subOnePrefix b l ++ [b]) := by
          have hsub_ne : subOnePrefix b l ≠ [] := fun he ↦ by
            have := congrArg List.length he; rw [length_subOnePrefix hbl_le] at this
            exact h (List.eq_nil_of_length_eq_zero this)
          exact (stairPrefixLen_le_subOnePrefix hpos).trans
            (stairPrefixLen_append_singleton hsub_ne b)
        have hlen' : (subOnePrefix b l ++ [b]).length = l.length + 1 := by
          rw [List.length_append, List.length_singleton, length_subOnePrefix hbl_le]
        have hp' : isPentList (subOnePrefix b l ++ [b]) = false := by
          rw [isPentList_eq_false_iff]; refine ⟨hl'_ne, ?_⟩
          rintro ⟨hlen_eq, hseq | hseq⟩ <;> rw [hlen_eq, hlen', hs'] at hseq <;> omega
        rw [hfl, franklinList_of_le hl'_ne hp' (by rw [hs']; exact hb'), hs',
          List.dropLast_append_of_ne_nil (by simp : ([b] : List ℕ) ≠ [])]
        simp only [List.dropLast_singleton, List.append_nil]
        exact addOnePrefix_subOnePrefix hbl_le hpos

private lemma pairwise_gt_of_ge_nodup :
    ∀ {l : List ℕ}, l.Pairwise (· ≥ ·) → l.Nodup → l.Pairwise (· > ·)
  | [], _, _ => List.Pairwise.nil
  | a :: _, hge, hnd => by
    rw [List.pairwise_cons] at hge ⊢; rw [List.nodup_cons] at hnd
    exact ⟨fun b hb ↦ lt_of_le_of_ne (hge.1 b hb) fun (h : b = a) ↦ hnd.1 (h ▸ hb),
      pairwise_gt_of_ge_nodup hge.2 hnd.2⟩

private lemma nodup_of_pairwise_gt {l : List ℕ} (hl : l.Pairwise (· > ·)) : l.Nodup :=
  hl.imp fun h ↦ h.ne'

private lemma sort_ge_of_pairwise_gt {l : List ℕ} (hl : l.Pairwise (· > ·)) :
    (l : Multiset ℕ).sort (· ≥ ·) = l := by
  rw [Multiset.coe_sort]; exact List.mergeSort_eq_self _ (hl.imp fun h ↦ h.le)

private def descIco (s : ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 => (s + k) :: descIco s k

@[simp] private lemma length_descIco (s k : ℕ) : (descIco s k).length = k := by
  induction k <;> simp [descIco, *]

private lemma mem_descIco {s k x : ℕ} : x ∈ descIco s k ↔ s ≤ x ∧ x < s + k := by
  induction k with
  | zero => simp [descIco]
  | succ k ih => simp only [descIco, List.mem_cons, ih]; omega

private lemma pairwise_gt_descIco (s k : ℕ) : (descIco s k).Pairwise (· > ·) := by
  induction k with
  | zero => simp [descIco]
  | succ k ih => rw [descIco, List.pairwise_cons]; exact ⟨fun _ hx ↦ (mem_descIco.mp hx).2, ih⟩

private lemma getLast_descIco {s k : ℕ} (hk : k ≠ 0) :
    (descIco s k).getLast (fun h ↦ hk (by
      have := congrArg List.length h; rwa [length_descIco] at this)) = s := by
  induction k with
  | zero => exact absurd rfl hk
  | succ k ih => cases k with
    | zero => simp [descIco]
    | succ k =>
      dsimp only [descIco]
      rw [List.getLast_cons (fun h ↦ by have := congrArg List.length h; simp at this)]
      exact ih (Nat.succ_ne_zero k)

private lemma coe_descIco (s k : ℕ) : (descIco s k : Multiset ℕ) = Multiset.Ico s (s + k) := by
  refine (Multiset.Nodup.ext (Multiset.coe_nodup.mpr (nodup_of_pairwise_gt
    (pairwise_gt_descIco s k))) Multiset.nodup_Ico).mpr fun x ↦ ?_
  rw [Multiset.mem_coe, mem_descIco, Multiset.mem_Ico]

private lemma eq_descIco_of_stairPrefixLen_eq :
    ∀ {l : List ℕ} (hl : l ≠ []), stairPrefixLen l = l.length →
      l = descIco (l.getLast hl) l.length
  | [], hl, _ => absurd rfl hl
  | [a], _, _ => by simp [descIco]
  | a :: b :: t, _, heq => by
    dsimp only [stairPrefixLen] at heq; split_ifs at heq with hab
    · have ih := eq_descIco_of_stairPrefixLen_eq (l := b :: t) (by simp) (by simpa using heq)
      have hne : b :: t ≠ [] := by simp
      have hs : (a :: b :: t).getLast (by simp) = (b :: t).getLast hne := List.getLast_cons hne
      obtain ⟨m, hm⟩ : ∃ m, (b :: t).length = m + 1 := ⟨t.length, rfl⟩
      have hhead : b = (b :: t).getLast hne + m := by
        have hcon := congrArg List.head? (hm ▸ ih)
        simpa [descIco] using hcon
      rw [List.length_cons, hs, descIco]
      exact congrArg₂ List.cons (by omega) ih
    · simp only [List.length_cons] at heq; omega

private lemma stairPrefixLen_descIco (s k : ℕ) : stairPrefixLen (descIco s k) = k := by
  induction k with
  | zero => simp [descIco, stairPrefixLen]
  | succ k ih => cases k with
    | zero => simp [descIco, stairPrefixLen]
    | succ k =>
      simp only [descIco, stairPrefixLen] at ih ⊢
      rw [ite_eq_left_iff.mpr (fun hne ↦ absurd (by omega) hne), ih]

private lemma isPentList_descIco_of_pos (s i : ℕ) (hi0 : 0 < i) (hs : s = i ∨ s = i + 1) :
    isPentList (descIco s i) = true := by
  have hne : descIco s i ≠ [] := fun h ↦
    hi0.ne' (by have := congrArg List.length h; rwa [length_descIco] at this)
  have hlast : (descIco s i).getLast hne = s := getLast_descIco hi0.ne'
  rw [isPentList_eq_true_iff]
  refine Or.inr ⟨hne, by rw [stairPrefixLen_descIco, length_descIco], ?_⟩
  rcases hs with rfl | rfl <;> simp [hlast, stairPrefixLen_descIco]

private lemma isPentList_sort_iff {n : ℕ} {p : n.Partition} (hp : p ∈ Nat.Partition.distincts n) :
    isPentList (p.parts.sort (· ≥ ·)) = true ↔ IsPentagonalPartition p := by
  set l := p.parts.sort (· ≥ ·)
  have hnodup : p.parts.Nodup := by simpa [Nat.Partition.distincts] using hp
  have hl_coe : (l : Multiset ℕ) = p.parts := Multiset.sort_eq p.parts (· ≥ ·)
  rw [isPentagonalPartition_def, isPentList_eq_true_iff]
  constructor
  · rintro (hl_nil | ⟨hne, hbl, hs⟩)
    · left; rw [← hl_coe, hl_nil]; rfl
    · right
      have heq_desc := eq_descIco_of_stairPrefixLen_eq hne hbl
      have hi0 : 0 < l.length := List.length_pos_iff.mpr hne
      have hparts : p.parts = Multiset.Ico (l.getLast hne) (l.getLast hne + l.length) := by
        rw [← hl_coe]; conv_lhs => rw [heq_desc]; rw [coe_descIco]
      refine ⟨l.length, hi0, ?_⟩
      rcases hs with hs_eq | hs_eq
      · right; rw [hparts, hs_eq, hbl]; congr 1; omega
      · left; rw [hparts, hs_eq, hbl]; congr 1; omega
  · rintro (h0 | ⟨i, hi0, hico | hico⟩)
    · left; rw [show l = p.parts.sort (· ≥ ·) from rfl, h0]; simp
    · have hl_eq : l = descIco (i + 1) i := by
        have hp_coe : p.parts = (descIco (i + 1) i : Multiset ℕ) := by
          rw [hico, show 2 * i + 1 = i + 1 + i by omega, coe_descIco]
        rw [show l = p.parts.sort (· ≥ ·) from rfl, hp_coe,
          sort_ge_of_pairwise_gt (pairwise_gt_descIco (i + 1) i)]
      rw [← isPentList_eq_true_iff, hl_eq]
      exact isPentList_descIco_of_pos (i + 1) i hi0 (Or.inr rfl)
    · have hl_eq : l = descIco i i := by
        have hp_coe : p.parts = (descIco i i : Multiset ℕ) := by
          rw [hico, show 2 * i = i + i by omega, coe_descIco]
        rw [show l = p.parts.sort (· ≥ ·) from rfl, hp_coe,
          sort_ge_of_pairwise_gt (pairwise_gt_descIco i i)]
      rw [← isPentList_eq_true_iff, hl_eq]
      exact isPentList_descIco_of_pos i i hi0 (Or.inl rfl)

/-! ### 3. Franklin's Involution on `Nat.Partition.distincts` and Pentagonal Theorem -/

private lemma sort_pairwise_gt {n : ℕ} {p : n.Partition} (hp : p ∈ Nat.Partition.distincts n) :
    (p.parts.sort (· ≥ ·)).Pairwise (· > ·) :=
  pairwise_gt_of_ge_nodup (Multiset.pairwise_sort p.parts (· ≥ ·))
    (Multiset.coe_nodup.mp (by rw [Multiset.sort_eq]; simpa [Nat.Partition.distincts] using hp))

private lemma sort_pos {n : ℕ} (p : n.Partition) :
    ∀ x ∈ p.parts.sort (· ≥ ·), 0 < x := fun _ hx ↦
  p.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp hx)

/-- Franklin's involution $\varphi_F$ on `n.Partition`, acting on `Nat.Partition.distincts n` via
the sorted decreasing list representation `franklinList` (and extending by the identity outside
`distincts n`). -/
def franklinInvolution (n : ℕ) (p : n.Partition) : n.Partition :=
  if hp : p ∈ Nat.Partition.distincts n then
    ⟨(franklinList (p.parts.sort (· ≥ ·)) : Multiset ℕ),
      fun hx ↦ franklinList_pos (sort_pairwise_gt hp) (sort_pos p) _ (Multiset.mem_coe.mp hx),
      by
        rw [Multiset.sum_coe, franklinList_sum (sort_pairwise_gt hp) (sort_pos p),
          ← Multiset.sum_coe, Multiset.sort_eq, p.parts_sum]⟩
  else p

private lemma franklinInvolution_parts_of_mem {n : ℕ} {p : n.Partition}
    (hp : p ∈ Nat.Partition.distincts n) :
    (franklinInvolution n p).parts = (franklinList (p.parts.sort (· ≥ ·)) : Multiset ℕ) := by
  simp [franklinInvolution, hp]

/-- Outside `Nat.Partition.distincts n`, `franklinInvolution` acts as the identity. -/
@[simp] theorem franklinInvolution_of_notMem {n : ℕ} {p : n.Partition}
    (hp : p ∉ Nat.Partition.distincts n) :
    franklinInvolution n p = p := by
  simp [franklinInvolution, hp]

/-- `franklinInvolution` preserves membership in `Nat.Partition.distincts n`. -/
theorem franklinInvolution_mem_distincts {n : ℕ} {p : n.Partition}
    (hp : p ∈ Nat.Partition.distincts n) :
    franklinInvolution n p ∈ Nat.Partition.distincts n := by
  have hmem : (franklinInvolution n p).parts.Nodup := by
    rw [franklinInvolution_parts_of_mem hp, Multiset.coe_nodup]
    exact nodup_of_pairwise_gt (franklinList_pairwise_gt (sort_pairwise_gt hp) (sort_pos p))
  simpa [Nat.Partition.distincts] using hmem

/-- `franklinInvolution n` is an involution on all of `n.Partition`. -/
theorem involutive_franklinInvolution (n : ℕ) :
    Function.Involutive (franklinInvolution n) := by
  intro p
  by_cases hp : p ∈ Nat.Partition.distincts n
  · have hp' := franklinInvolution_mem_distincts hp
    apply Nat.Partition.ext
    have hsort' : (franklinInvolution n p).parts.sort (· ≥ ·) =
        franklinList (p.parts.sort (· ≥ ·)) := by
      rw [franklinInvolution_parts_of_mem hp]
      exact sort_ge_of_pairwise_gt (franklinList_pairwise_gt (sort_pairwise_gt hp) (sort_pos p))
    rw [franklinInvolution_parts_of_mem hp', hsort',
      franklinList_involutive (sort_pairwise_gt hp) (sort_pos p), Multiset.sort_eq]
  · simp [hp]

/-- For `p ∈ Nat.Partition.distincts n`, `franklinInvolution n p = p` if and only if `p` is a
pentagonal partition. -/
theorem franklinInvolution_eq_self_iff_mem_pentagonalPartitions {n : ℕ} {p : n.Partition}
    (hp : p ∈ Nat.Partition.distincts n) :
    franklinInvolution n p = p ↔ p ∈ pentagonalPartitions n := by
  have hnodup : p.parts.Nodup := by simpa [Nat.Partition.distincts] using hp
  rw [mem_pentagonalPartitions, and_iff_right hnodup, ← isPentList_sort_iff hp]
  constructor
  · intro hfix
    have hcard : (franklinInvolution n p).parts.card = p.parts.card := by rw [hfix]
    rw [franklinInvolution_parts_of_mem hp, Multiset.coe_card,
      ← Multiset.length_sort (r := (· ≥ ·))] at hcard
    by_contra hnot
    rcases franklinList_length_of_not_pent (Bool.eq_false_iff.mpr hnot) with h1 | h2 <;> omega
  · intro hpent
    apply Nat.Partition.ext
    rw [franklinInvolution_parts_of_mem hp, franklinList_of_isPentList hpent, Multiset.sort_eq]

/-- On non-pentagonal distinct partitions, `franklinInvolution` reverses the parity of the number
of parts. -/
theorem even_card_parts_franklinInvolution_iff {n : ℕ} {p : n.Partition}
    (hp : p ∈ Nat.Partition.distincts n) (hnp : p ∉ pentagonalPartitions n) :
    Even (franklinInvolution n p).parts.card ↔ ¬ Even p.parts.card := by
  have hnodup : p.parts.Nodup := by simpa [Nat.Partition.distincts] using hp
  have hp_false : isPentList (p.parts.sort (· ≥ ·)) = false := by
    rw [Bool.eq_false_iff]; intro htrue
    exact hnp (mem_pentagonalPartitions.mpr ⟨hnodup, (isPentList_sort_iff hp).mp htrue⟩)
  rw [franklinInvolution_parts_of_mem hp, Multiset.coe_card,
    ← Multiset.length_sort (r := (· ≥ ·))]
  rcases franklinList_length_of_not_pent hp_false with h | h <;>
    [rw [← h]; rw [h]] <;> simp [Nat.even_add_one]

/-- On non-pentagonal distinct partitions, `franklinInvolution` negates `(-1 : ℤ) ^ p.parts.card`.
-/
theorem neg_one_pow_card_parts_franklinInvolution {n : ℕ} {p : n.Partition}
    (hp : p ∈ Nat.Partition.distincts n) (hnp : p ∉ pentagonalPartitions n) :
    (-1 : ℤ) ^ (franklinInvolution n p).parts.card = -((-1 : ℤ) ^ p.parts.card) := by
  have hev := even_card_parts_franklinInvolution_iff hp hnp
  by_cases hp_ev : Even p.parts.card
  · have hodd : Odd (franklinInvolution n p).parts.card :=
      Nat.not_even_iff_odd.mp (fun h ↦ (hev.mp h) hp_ev)
    rw [hp_ev.neg_one_pow, hodd.neg_one_pow]
  · have hev' : Even (franklinInvolution n p).parts.card := hev.mpr hp_ev
    have hodd : Odd p.parts.card := Nat.not_even_iff_odd.mp hp_ev
    rw [hev'.neg_one_pow, hodd.neg_one_pow, neg_neg]

/-- **Euler's pentagonal number theorem (combinatorial cancellation via Franklin's involution)**:
summing `(-1) ^ p.parts.card` over `Nat.Partition.distincts n` leaves only the pentagonal
partitions, yielding `∑ j ∈ [-n, n], if pentagonal j = n then j.negOnePow else 0`. -/
theorem sum_neg_one_pow_distincts_eq_pentagonal (n : ℕ) :
    ∑ p ∈ Nat.Partition.distincts n, (-1 : ℤ) ^ p.parts.card =
      ∑ j ∈ Finset.Icc (-(n : ℤ)) n, if pentagonal j = n then (j.negOnePow : ℤ) else 0 := by
  have hsub : pentagonalPartitions n ⊆ Nat.Partition.distincts n :=
    pentagonalPartitions_def n ▸ Finset.filter_subset _ _
  rw [← Finset.sum_sdiff hsub]
  have hcancel :
      ∑ p ∈ Nat.Partition.distincts n \ pentagonalPartitions n, (-1 : ℤ) ^ p.parts.card = 0 := by
    refine Finset.sum_eq_zero_of_fixedPointFree_signReversing
      (Nat.Partition.distincts n \ pentagonalPartitions n)
      (fun p ↦ (-1 : ℤ) ^ p.parts.card) (franklinInvolution n) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hp_dist, hp_np⟩ := Finset.mem_sdiff.mp hp
      refine Finset.mem_sdiff.mpr ⟨franklinInvolution_mem_distincts hp_dist, fun hpent ↦ hp_np ?_⟩
      have hfix := (franklinInvolution_eq_self_iff_mem_pentagonalPartitions
        (franklinInvolution_mem_distincts hp_dist)).mpr hpent
      rw [involutive_franklinInvolution n p] at hfix
      exact (franklinInvolution_eq_self_iff_mem_pentagonalPartitions hp_dist).mp hfix.symm
    · intro p _; exact involutive_franklinInvolution n p
    · intro p hp hfix
      obtain ⟨hp_dist, hp_np⟩ := Finset.mem_sdiff.mp hp
      exact hp_np ((franklinInvolution_eq_self_iff_mem_pentagonalPartitions hp_dist).mp hfix)
    · intro p hp
      obtain ⟨hp_dist, hp_np⟩ := Finset.mem_sdiff.mp hp
      exact neg_one_pow_card_parts_franklinInvolution hp_dist hp_np
  rw [hcancel, zero_add]
  have hpent_sum :
      ∑ p ∈ pentagonalPartitions n, (-1 : ℤ) ^ p.parts.card =
        ∑ j ∈ (Finset.Icc (-(n : ℤ)) n).filter (fun j ↦ pentagonal j = n),
          (j.negOnePow : ℤ) := by
    refine Finset.sum_bij (fun p hp ↦ (pentagonalPartitionEquiv n ⟨p, hp⟩).1) ?_ ?_ ?_ ?_
    · intro p hp
      have hpeq := (pentagonalPartitionEquiv n ⟨p, hp⟩).2
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr (neg_le_and_le_of_pentagonal_le hpeq.le), hpeq⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      exact congrArg Subtype.val ((pentagonalPartitionEquiv n).injective (Subtype.ext heq))
    · intro j hj
      have hj_eq := (Finset.mem_filter.mp hj).2
      exact ⟨((pentagonalPartitionEquiv n).symm ⟨j, hj_eq⟩).1,
        ((pentagonalPartitionEquiv n).symm ⟨j, hj_eq⟩).2,
        congrArg Subtype.val ((pentagonalPartitionEquiv n).apply_symm_apply ⟨j, hj_eq⟩)⟩
    · intro p hp; exact neg_one_pow_card_parts_pentagonalPartitionEquiv n ⟨p, hp⟩
  rw [hpent_sum, Finset.sum_filter]

/-! ### 4. Concrete Non-Vacuity Witnesses for `franklinInvolution` -/

private lemma franklinInvolution_eq_of_list {n : ℕ} {p q : n.Partition} {l₁ l₂ : List ℕ}
    (hp : p.parts = (l₁ : Multiset ℕ)) (hq : q.parts = (l₂ : Multiset ℕ))
    (hgt : l₁.Pairwise (· > ·)) (hfl : franklinList l₁ = l₂) :
    p ∈ Nat.Partition.distincts n ∧ franklinInvolution n p = q := by
  have hp_dist : p ∈ Nat.Partition.distincts n := by
    simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and, hp,
      Multiset.coe_nodup]
    exact nodup_of_pairwise_gt hgt
  refine ⟨hp_dist, Nat.Partition.ext ?_⟩
  rw [franklinInvolution_parts_of_mem hp_dist, hp, sort_ge_of_pairwise_gt hgt, hfl, hq]

/-- Concrete witness on $n = 6$: `(4, 2)` is a non-pentagonal distinct partition whose image
under `franklinInvolution 6` is `(3, 2, 1)`. -/
theorem franklinInvolution_six_witness :
    let p : Nat.Partition 6 := Nat.Partition.ofSums 6 {4, 2} (by decide)
    let q : Nat.Partition 6 := Nat.Partition.ofSums 6 {3, 2, 1} (by decide)
    p ∈ Nat.Partition.distincts 6 ∧ p ∉ pentagonalPartitions 6 ∧
      franklinInvolution 6 p = q := by
  let p : Nat.Partition 6 := Nat.Partition.ofSums 6 {4, 2} (by decide)
  let q : Nat.Partition 6 := Nat.Partition.ofSums 6 {3, 2, 1} (by decide)
  have hp : p.parts = ([4, 2] : List ℕ) := by simp [p]; rfl
  have hq : q.parts = ([3, 2, 1] : List ℕ) := by simp [q]; rfl
  obtain ⟨hdist, hfp⟩ := franklinInvolution_eq_of_list hp hq (by decide) (by decide)
  refine ⟨hdist, fun hmem ↦ ?_, hfp⟩
  have hfix := (franklinInvolution_eq_self_iff_mem_pentagonalPartitions hdist).mpr hmem
  rw [hfp] at hfix
  have hc := congrArg (fun x : Nat.Partition 6 ↦ x.parts.card) hfix
  rw [hp, hq] at hc; simp at hc

/-- Concrete witness on $n = 10$: `(5, 3, 2)` maps to `(4, 3, 2, 1)` under
`franklinInvolution 10`, and `(6, 4)` maps to `(5, 4, 1)`. -/
theorem franklinInvolution_ten_witness :
    let p₁ : Nat.Partition 10 := Nat.Partition.ofSums 10 {5, 3, 2} (by decide)
    let q₁ : Nat.Partition 10 := Nat.Partition.ofSums 10 {4, 3, 2, 1} (by decide)
    let p₂ : Nat.Partition 10 := Nat.Partition.ofSums 10 {6, 4} (by decide)
    let q₂ : Nat.Partition 10 := Nat.Partition.ofSums 10 {5, 4, 1} (by decide)
    franklinInvolution 10 p₁ = q₁ ∧ franklinInvolution 10 p₂ = q₂ := by
  let p₁ : Nat.Partition 10 := Nat.Partition.ofSums 10 {5, 3, 2} (by decide)
  let q₁ : Nat.Partition 10 := Nat.Partition.ofSums 10 {4, 3, 2, 1} (by decide)
  let p₂ : Nat.Partition 10 := Nat.Partition.ofSums 10 {6, 4} (by decide)
  let q₂ : Nat.Partition 10 := Nat.Partition.ofSums 10 {5, 4, 1} (by decide)
  have hp₁ : p₁.parts = ([5, 3, 2] : List ℕ) := by simp [p₁]; rfl
  have hq₁ : q₁.parts = ([4, 3, 2, 1] : List ℕ) := by simp [q₁]; rfl
  have hp₂ : p₂.parts = ([6, 4] : List ℕ) := by simp [p₂]; rfl
  have hq₂ : q₂.parts = ([5, 4, 1] : List ℕ) := by simp [q₂]; rfl
  exact ⟨(franklinInvolution_eq_of_list hp₁ hq₁ (by decide) (by decide)).2,
    (franklinInvolution_eq_of_list hp₂ hq₂ (by decide) (by decide)).2⟩

/-- Concrete fixed-point witness on $n = 5 = \text{pentagonal}(2)$: `(3, 2)` is pentagonal and
fixed by `franklinInvolution 5`. -/
theorem franklinInvolution_five_fixed_witness :
    let p : Nat.Partition 5 := Nat.Partition.ofSums 5 {3, 2} (by decide)
    p ∈ pentagonalPartitions 5 ∧ franklinInvolution 5 p = p := by
  let p : Nat.Partition 5 := Nat.Partition.ofSums 5 {3, 2} (by decide)
  have hp : p.parts = (descIco 2 2 : Multiset ℕ) := by
    simp [p, descIco]; rfl
  have hdist : p ∈ Nat.Partition.distincts 5 := by
    simp [Nat.Partition.distincts, hp, nodup_of_pairwise_gt (pairwise_gt_descIco 2 2)]
  have hpent : p ∈ pentagonalPartitions 5 := by
    rw [mem_pentagonalPartitions, isPentagonalPartition_def]
    exact ⟨by simp [hp, nodup_of_pairwise_gt (pairwise_gt_descIco 2 2)],
      Or.inr ⟨2, by decide, Or.inr (by rw [hp, coe_descIco])⟩⟩
  exact ⟨hpent, (franklinInvolution_eq_self_iff_mem_pentagonalPartitions hdist).mpr hpent⟩

/-- Concrete fixed-point witness on $n = 7 = \text{pentagonal}(-2)$: `(4, 3)` is pentagonal and
fixed by `franklinInvolution 7`. -/
theorem franklinInvolution_seven_fixed_witness :
    let p : Nat.Partition 7 := Nat.Partition.ofSums 7 {4, 3} (by decide)
    p ∈ pentagonalPartitions 7 ∧ franklinInvolution 7 p = p := by
  let p : Nat.Partition 7 := Nat.Partition.ofSums 7 {4, 3} (by decide)
  have hp : p.parts = (descIco 3 2 : Multiset ℕ) := by
    simp [p, descIco]; rfl
  have hdist : p ∈ Nat.Partition.distincts 7 := by
    simp [Nat.Partition.distincts, hp, nodup_of_pairwise_gt (pairwise_gt_descIco 3 2)]
  have hpent : p ∈ pentagonalPartitions 7 := by
    rw [mem_pentagonalPartitions, isPentagonalPartition_def]
    exact ⟨by simp [hp, nodup_of_pairwise_gt (pairwise_gt_descIco 3 2)],
      Or.inr ⟨2, by decide, Or.inl (by rw [hp, coe_descIco])⟩⟩
  exact ⟨hpent, (franklinInvolution_eq_self_iff_mem_pentagonalPartitions hdist).mpr hpent⟩

end Papers.arxiv_2302_01253
