module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Bille, Inge Li Gørtz, Tord
   Stordalen, "Rank and Select on Degenerate Strings", arXiv:2310.19702,
   https://arxiv.org/abs/2310.19702. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.WordRAM.Structured
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Rank and Select on Degenerate Strings

This module defines the fundamental mathematical objects and Word-RAM static data structure
interfaces for Philip Bille, Inge Li Gørtz, and Tord Stordalen, *"Rank and Select on Degenerate
Strings"* (`arXiv:2310.19702`, Sections 1–4):

* Regular string rank and select (`strRank`, `strSelect`) over a finite alphabet `Fin σ`.
* Bitstring rank and select (`bitRank`, `bitSelect`) on `Cslib.BitString ℓ`.
* Degenerate strings (`DegenerateString n σ := Fin n → Finset (Fin σ)`), their length `n`,
  total size `N = ∑ i, |X_i|`, empty-set count `n₀`, and subset rank/select queries
  (`DegenerateString.subsetRank`, `DegenerateString.subsetSelect`).
* Exact instance recovery theorems showing that a degenerate string is uniquely determined by
  either its `subsetRank` or its `subsetSelect` query table.
* Genuine static `w`-bit Word-RAM data structure interfaces on `Cslib.WordRAM` (`Basis.standard`)
  whose preprocessed state occupies a contiguous memory block `[base, base + words)` of
  `words * w` bits with zero hidden state in registers.

## Conventions

Prefix rank queries `rank(i, c)` count occurrences among the first `i` positions (`0 ≤ i ≤ len`),
and select queries `select(i, c)` are 1-indexed (`1 ≤ i ≤ total`), returning the 1-based index
`j ∈ {1, ..., len}` of the `i`-th occurrence (`0` when out of range), matching the paper's
formulas verbatim.
-/

public section

namespace Papers.arxiv_2310_19702

open Finset

/-! ## Bitstring Rank and Select -/

/-- Number of occurrences of bit `b` among the first `i` positions (`j.val < i`) of bitstring
`B : Cslib.BitString ℓ`. -/
@[expose] def bitRank {ℓ : ℕ} (B : Cslib.BitString ℓ) (i : ℕ) (b : Bool) : ℕ :=
  (Finset.univ.filter fun j : Fin ℓ ↦ j.val < i ∧ B j = b).card

/-- Sorted list of 0-based positions `j < ℓ` where `B j = b`. -/
@[expose] def bitPositions {ℓ : ℕ} (B : Cslib.BitString ℓ) (b : Bool) : List ℕ :=
  ((List.finRange ℓ).filter fun j ↦ decide (B j = b)).map Fin.val

/-- 1-based index of the `i`-th occurrence of bit `b` in `B : Cslib.BitString ℓ` for
`1 ≤ i ≤ bitRank B ℓ b`, and `0` when out of range. -/
@[expose] def bitSelect {ℓ : ℕ} (B : Cslib.BitString ℓ) (i : ℕ) (b : Bool) : ℕ :=
  if h : 1 ≤ i ∧ i ≤ (bitPositions B b).length then
    (bitPositions B b)[i - 1]'(by omega) + 1
  else
    0

/-- `bitPositions B b` is strictly increasing. -/
theorem bitPositions_pairwise_lt {ℓ : ℕ} (B : Cslib.BitString ℓ) (b : Bool) :
    (bitPositions B b).Pairwise (· < ·) := by
  unfold bitPositions
  rw [List.pairwise_map]
  exact ((List.pairwise_lt_finRange ℓ).filter _).imp (fun h ↦ h)

/-- `bitPositions B b` has no duplicates. -/
theorem bitPositions_nodup {ℓ : ℕ} (B : Cslib.BitString ℓ) (b : Bool) :
    (bitPositions B b).Nodup :=
  (bitPositions_pairwise_lt B b).imp Nat.ne_of_lt

/-- Membership characterization for `bitPositions B b`. -/
theorem mem_bitPositions_iff {ℓ : ℕ} (B : Cslib.BitString ℓ) (b : Bool) {p : ℕ} :
    p ∈ bitPositions B b ↔ ∃ hp : p < ℓ, B ⟨p, hp⟩ = b := by
  unfold bitPositions
  simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j.isLt, hj⟩
  · rintro ⟨hp, hb⟩
    exact ⟨⟨p, hp⟩, hb, rfl⟩

/-- Characterization of `bitRank B i b` as the filtered cardinality on `Fin ℓ`. -/
theorem bitRank_eq_card {ℓ : ℕ} (B : Cslib.BitString ℓ) (i : ℕ) (b : Bool) :
    bitRank B i b = (Finset.univ.filter fun j : Fin ℓ ↦ j.val < i ∧ B j = b).card := rfl

/-- Total count `bitRank B ℓ b` equals the cardinality of indices `j` with `B j = b`. -/
theorem bitRank_total_eq_card {ℓ : ℕ} (B : Cslib.BitString ℓ) (b : Bool) :
    bitRank B ℓ b = (Finset.univ.filter fun j : Fin ℓ ↦ B j = b).card := by
  unfold bitRank
  congr 1; ext j; simp

/-- `bitSelect B i b` equals the `(i - 1)`-th entry of `bitPositions B b` plus `1` in range. -/
theorem bitSelect_eq_getElem {ℓ : ℕ} (B : Cslib.BitString ℓ) (b : Bool) {i : ℕ}
    (h1 : 1 ≤ i) (h2 : i ≤ (bitPositions B b).length) :
    bitSelect B i b = (bitPositions B b)[i - 1]'(by omega) + 1 := by
  unfold bitSelect
  simp only [h1, h2, and_self, ↓reduceDIte]

/-- `bitSelect B i b` is always at most `ℓ` (even out of range, where it returns `0`). -/
theorem bitSelect_le_len {ℓ : ℕ} (B : Cslib.BitString ℓ) (i : ℕ) (b : Bool) :
    bitSelect B i b ≤ ℓ := by
  unfold bitSelect
  split_ifs with h
  · have hmem := List.getElem_mem (l := bitPositions B b) (n := i - 1) (by omega)
    obtain ⟨hlt, _⟩ := (mem_bitPositions_iff B b).mp hmem
    omega
  · exact Nat.zero_le ℓ

/-- Congruence of `bitSelect` under equality of sorted position lists. -/
theorem bitSelect_congr_positions {ℓ₁ ℓ₂ : ℕ} {B₁ : Cslib.BitString ℓ₁}
    {B₂ : Cslib.BitString ℓ₂} {i : ℕ} {b : Bool}
    (hpos : bitPositions B₁ b = bitPositions B₂ b) :
    bitSelect B₁ i b = bitSelect B₂ i b := by
  unfold bitSelect
  have haux : ∀ L₁ L₂ : List ℕ, L₁ = L₂ →
      (if h : 1 ≤ i ∧ i ≤ L₁.length then L₁[i - 1]'(by omega) + 1 else 0) =
      (if h : 1 ≤ i ∧ i ≤ L₂.length then L₂[i - 1]'(by omega) + 1 else 0) := by
    rintro _ _ rfl; rfl
  exact haux _ _ hpos

/-- `bitRank B i b` equals the number of entries in `bitPositions B b` strictly less than `i`. -/
theorem bitRank_eq_countP_bitPositions {ℓ : ℕ} (B : Cslib.BitString ℓ) (i : ℕ) (b : Bool) :
    bitRank B i b = (bitPositions B b).countP (fun p ↦ decide (p < i)) := by
  unfold bitRank bitPositions
  rw [List.countP_map, List.countP_filter, List.countP_eq_length_filter]
  have hnodup_f : ((List.finRange ℓ).filter
      (fun a : Fin ℓ ↦ ((fun p ↦ decide (p < i)) ∘ Fin.val) a && decide (B a = b))).Nodup :=
    (List.nodup_finRange ℓ).filter _
  rw [← List.toFinset_card_of_nodup hnodup_f]
  congr 1
  ext j
  simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
    Function.comp_apply, decide_eq_true_eq, Finset.mem_filter, Finset.mem_univ]

/-- The length of `bitPositions B b` equals the total count `bitRank B ℓ b`. -/
theorem length_bitPositions {ℓ : ℕ} (B : Cslib.BitString ℓ) (b : Bool) :
    (bitPositions B b).length = bitRank B ℓ b := by
  rw [bitRank_eq_countP_bitPositions]
  symm
  rw [List.countP_eq_length]
  intro p hp
  obtain ⟨hpl, _⟩ := (mem_bitPositions_iff B b).mp hp
  exact decide_eq_true hpl

/-- `bitSelect B i b = 0` whenever `i` exceeds the total count `bitRank B ℓ b`. -/
theorem bitSelect_of_gt {ℓ : ℕ} (B : Cslib.BitString ℓ) (b : Bool) {i : ℕ}
    (h : bitRank B ℓ b < i) :
    bitSelect B i b = 0 := by
  unfold bitSelect
  have hlen := length_bitPositions B b
  have hneg : ¬ (1 ≤ i ∧ i ≤ (bitPositions B b).length) := by omega
  simp only [hneg, ↓reduceDIte]

/-- Helper: in any strictly increasing list `L`, the count of entries strictly less than `p` is
at least `i` (`1 ≤ i ≤ L.length`) iff `L[i - 1] < p`. -/
private theorem le_countP_lt_iff_getElem_lt {L : List ℕ} (hL : L.Pairwise (· < ·))
    {i p : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ L.length) :
    i ≤ L.countP (fun x ↦ decide (x < p)) ↔ L[i - 1]'(by omega) < p := by
  induction L generalizing i with
  | nil => simp at hi2; omega
  | cons a t ih =>
    have ha_lt : ∀ x ∈ t, a < x := (List.pairwise_cons.mp hL).1
    have ht : t.Pairwise (· < ·) := (List.pairwise_cons.mp hL).2
    rcases Nat.eq_or_lt_of_le hi1 with rfl | hgt
    · simp only [Nat.sub_self, List.getElem_cons_zero, List.countP_cons]
      by_cases hap : a < p
      · simp [hap]
      · have hnone : t.countP (fun x ↦ decide (x < p)) = 0 := by
          rw [List.countP_eq_zero]
          intro x hx
          have hax := ha_lt x hx
          simp only [decide_eq_true_eq]
          omega
        simp [hap, hnone]
    · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      have hk1 : 1 ≤ k := by omega
      have hk2 : k ≤ t.length := by simp at hi2; omega
      have hidx : (a :: t)[k + 1 - 1]'(by simp; omega) = t[k - 1]'(by omega) := by
        have hkeq : k + 1 - 1 = (k - 1) + 1 := by omega
        simp [hkeq]
      rw [hidx, List.countP_cons]
      by_cases hap : a < p
      · simp only [hap, decide_true, ↓reduceIte]
        have := ih ht hk1 hk2
        omega
      · have htk : ¬ t[k - 1]'(by omega) < p := by
          have hmem : t[k - 1]'(by omega) ∈ t := List.getElem_mem _
          have hax := ha_lt _ hmem
          omega
        have hnone : t.countP (fun x ↦ decide (x < p)) = 0 := by
          rw [List.countP_eq_zero]
          intro x hx
          have hax := ha_lt x hx
          simp only [decide_eq_true_eq]
          omega
        simp [hap, htk, hnone]

/-- Fundamental Galois-connection equivalence between `bitRank` and `bitSelect`:
for `1 ≤ i ≤ bitRank B ℓ b`, the prefix of length `p` contains at least `i` copies of `b`
if and only if `bitSelect B i b ≤ p`. -/
theorem le_bitRank_iff_bitSelect_le {ℓ : ℕ} (B : Cslib.BitString ℓ) {i : ℕ} (b : Bool)
    (hi1 : 1 ≤ i) (hi2 : i ≤ bitRank B ℓ b) (p : ℕ) :
    i ≤ bitRank B p b ↔ bitSelect B i b ≤ p := by
  rw [bitRank_eq_countP_bitPositions]
  have hlen : (bitPositions B b).length = bitRank B ℓ b := length_bitPositions B b
  have hi2' : i ≤ (bitPositions B b).length := by omega
  rw [bitSelect]
  simp only [hi1, hi2', and_self, ↓reduceDIte]
  rw [le_countP_lt_iff_getElem_lt (bitPositions_pairwise_lt B b) hi1 hi2']
  omega

/-- Strictly complementary form of `le_bitRank_iff_bitSelect_le`. -/
theorem bitRank_lt_iff_lt_bitSelect {ℓ : ℕ} (B : Cslib.BitString ℓ) {i : ℕ} (b : Bool)
    (hi1 : 1 ≤ i) (hi2 : i ≤ bitRank B ℓ b) (p : ℕ) :
    bitRank B p b < i ↔ p < bitSelect B i b := by
  have h := le_bitRank_iff_bitSelect_le B b hi1 hi2 p
  omega

/-- Range bounds for a valid `bitSelect` query: `1 ≤ bitSelect B i b ≤ ℓ`. -/
theorem bitSelect_bounds {ℓ : ℕ} (B : Cslib.BitString ℓ) {i : ℕ} (b : Bool)
    (hi1 : 1 ≤ i) (hi2 : i ≤ bitRank B ℓ b) :
    1 ≤ bitSelect B i b ∧ bitSelect B i b ≤ ℓ := by
  have hlen : (bitPositions B b).length = bitRank B ℓ b := length_bitPositions B b
  have hi2' : i ≤ (bitPositions B b).length := by omega
  rw [bitSelect]
  simp only [hi1, hi2', and_self, ↓reduceDIte]
  have hmem : (bitPositions B b)[i - 1]'(by omega) ∈ bitPositions B b := List.getElem_mem _
  obtain ⟨hlt, _⟩ := (mem_bitPositions_iff B b).mp hmem
  omega

/-- The position returned by a valid `bitSelect B i b` holds the bit `b`. -/
theorem bitSelect_spec {ℓ : ℕ} (B : Cslib.BitString ℓ) {i : ℕ} (b : Bool)
    (hi1 : 1 ≤ i) (hi2 : i ≤ bitRank B ℓ b) :
    B ⟨bitSelect B i b - 1, by
      have := bitSelect_bounds B b hi1 hi2; omega⟩ = b := by
  have hlen : (bitPositions B b).length = bitRank B ℓ b := length_bitPositions B b
  have hi2' : i ≤ (bitPositions B b).length := by omega
  have hmem : (bitPositions B b)[i - 1]'(by omega) ∈ bitPositions B b := List.getElem_mem _
  obtain ⟨hlt, hb⟩ := (mem_bitPositions_iff B b).mp hmem
  have hval : bitSelect B i b - 1 = (bitPositions B b)[i - 1]'(by omega) := by
    rw [bitSelect]
    simp only [hi1, hi2', and_self, ↓reduceDIte]
    omega
  convert hb using 2
  exact Fin.ext hval

/-- `bitRank B 0 b = 0`. -/
@[simp] theorem bitRank_zero {ℓ : ℕ} (B : Cslib.BitString ℓ) (b : Bool) :
    bitRank B 0 b = 0 := by
  simp [bitRank]

/-- `bitRank B i b` is at most `min i ℓ`. -/
theorem bitRank_le_min {ℓ : ℕ} (B : Cslib.BitString ℓ) (i : ℕ) (b : Bool) :
    bitRank B i b ≤ min i ℓ := by
  unfold bitRank
  rw [le_min_iff]
  constructor
  · have hsub : (Finset.univ.filter fun j : Fin ℓ ↦ j.val < i ∧ B j = b) ⊆
        (Finset.univ.filter fun j : Fin ℓ ↦ j.val < i) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hj.1
    calc (Finset.univ.filter fun j : Fin ℓ ↦ j.val < i ∧ B j = b).card
        ≤ (Finset.univ.filter fun j : Fin ℓ ↦ j.val < i).card := Finset.card_le_card hsub
      _ ≤ (Finset.range i).card := by
          refine Finset.card_le_card_of_injOn Fin.val ?_ ?_
          · intro j hj
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact Finset.mem_coe.mpr (Finset.mem_range.mpr hj)
          · intro j₁ _ j₂ _ heq
            exact Fin.ext heq
      _ = i := Finset.card_range i
  · exact (Finset.card_filter_le _ _).trans (by simp)

/-- `bitRank B i b ≤ i`. -/
theorem bitRank_le_self {ℓ : ℕ} (B : Cslib.BitString ℓ) (i : ℕ) (b : Bool) :
    bitRank B i b ≤ i :=
  (bitRank_le_min B i b).trans (min_le_left _ _)

/-- `bitRank B i b ≤ ℓ`. -/
theorem bitRank_le_len {ℓ : ℕ} (B : Cslib.BitString ℓ) (i : ℕ) (b : Bool) :
    bitRank B i b ≤ ℓ :=
  (bitRank_le_min B i b).trans (min_le_right _ _)

/-- `bitRank B · b` is monotone in the prefix length. -/
theorem bitRank_mono {ℓ : ℕ} (B : Cslib.BitString ℓ) (b : Bool) {i₁ i₂ : ℕ} (h : i₁ ≤ i₂) :
    bitRank B i₁ b ≤ bitRank B i₂ b := by
  unfold bitRank
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact ⟨lt_of_lt_of_le hj.1 h, hj.2⟩

/-- Step recurrence for `bitRank B (i + 1) b` when `i < ℓ`. -/
theorem bitRank_succ {ℓ : ℕ} (B : Cslib.BitString ℓ) {i : ℕ} (hi : i < ℓ) (b : Bool) :
    bitRank B (i + 1) b = bitRank B i b + if B ⟨i, hi⟩ = b then 1 else 0 := by
  unfold bitRank
  have hsplit : (Finset.univ.filter fun j : Fin ℓ ↦ j.val < i + 1 ∧ B j = b) =
      (Finset.univ.filter fun j : Fin ℓ ↦ j.val < i ∧ B j = b) ∪
      (if B ⟨i, hi⟩ = b then {⟨i, hi⟩} else ∅) := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hb : B ⟨i, hi⟩ = b
    · simp only [hb, ↓reduceIte, Finset.mem_singleton]
      constructor
      · rintro ⟨hj, hjb⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · exact Or.inl ⟨hlt, hjb⟩
        · exact Or.inr (Fin.ext heq)
      · rintro (⟨hlt, hjb⟩ | rfl)
        · exact ⟨Nat.lt_succ_of_lt hlt, hjb⟩
        · exact ⟨Nat.lt_succ_self _, hb⟩
    · simp only [hb, ↓reduceIte, Finset.notMem_empty, or_false]
      constructor
      · rintro ⟨hj, hjb⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · exact ⟨hlt, hjb⟩
        · exfalso; apply hb; rw [← hjb]; congr 1; exact Fin.ext heq.symm
      · rintro ⟨hlt, hjb⟩
        exact ⟨Nat.lt_succ_of_lt hlt, hjb⟩
  rw [hsplit, Finset.card_union_of_disjoint]
  · split_ifs <;> simp
  · split_ifs
    · simp only [Finset.disjoint_singleton_right, Finset.mem_filter, Finset.mem_univ, true_and]
      intro h; omega
    · exact Finset.disjoint_empty_right _

/-- `bitRank` saturates at `ℓ`: for `ℓ ≤ i`, `bitRank B i b = bitRank B ℓ b`. -/
theorem bitRank_of_len_le {ℓ : ℕ} (B : Cslib.BitString ℓ) {i : ℕ} (hi : ℓ ≤ i) (b : Bool) :
    bitRank B i b = bitRank B ℓ b := by
  unfold bitRank
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨_, hb⟩ ↦ ⟨j.isLt, hb⟩, fun ⟨hjl, hb⟩ ↦ ⟨lt_of_lt_of_le hjl hi, hb⟩⟩

/-- Complementary `1`-rank and `0`-rank sum to `min i ℓ`. -/
theorem bitRank_true_add_false {ℓ : ℕ} (B : Cslib.BitString ℓ) (i : ℕ) :
    bitRank B i true + bitRank B i false = min i ℓ := by
  unfold bitRank
  rw [← Finset.card_union_of_disjoint]
  · have hunion : (Finset.univ.filter fun j : Fin ℓ ↦ j.val < i ∧ B j = true) ∪
        (Finset.univ.filter fun j : Fin ℓ ↦ j.val < i ∧ B j = false) =
        (Finset.univ.filter fun j : Fin ℓ ↦ j.val < i) := by
      ext j
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases B j <;> simp
    rw [hunion]
    have hbij : (Finset.univ.filter fun j : Fin ℓ ↦ j.val < i).card =
        (Finset.range (min i ℓ)).card := by
      refine Finset.card_bij (fun j _ ↦ j.val) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Finset.mem_range.mpr (lt_min hj j.isLt)
      · intro j₁ _ j₂ _ h; exact Fin.ext h
      · intro k hk
        rw [Finset.mem_range, lt_min_iff] at hk
        exact ⟨⟨k, hk.2⟩, by simp [hk.1], rfl⟩
    rw [hbij, Finset.card_range]
  · rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
    rw [hj1.2] at hj2
    exact Bool.noConfusion hj2.2

/-- Exact prefix rank at `bitSelect B i b`: `bitRank B (bitSelect B i b) b = i`. -/
theorem bitRank_bitSelect {ℓ : ℕ} (B : Cslib.BitString ℓ) {i : ℕ} (b : Bool)
    (hi1 : 1 ≤ i) (hi2 : i ≤ bitRank B ℓ b) :
    bitRank B (bitSelect B i b) b = i := by
  have hbnd := bitSelect_bounds B b hi1 hi2
  have hge : i ≤ bitRank B (bitSelect B i b) b :=
    (le_bitRank_iff_bitSelect_le B b hi1 hi2 _).mpr le_rfl
  have hlt : bitRank B (bitSelect B i b - 1) b < i :=
    (bitRank_lt_iff_lt_bitSelect B b hi1 hi2 _).mpr (by omega)
  have hstep := bitRank_succ B (i := bitSelect B i b - 1) (by omega) b
  rw [show bitSelect B i b - 1 + 1 = bitSelect B i b by omega] at hstep
  split_ifs at hstep <;> omega

/-- Exact prefix rank just before `bitSelect B i b`: `bitRank B (bitSelect B i b - 1) b = i - 1`. -/
theorem bitRank_bitSelect_pred {ℓ : ℕ} (B : Cslib.BitString ℓ) {i : ℕ} (b : Bool)
    (hi1 : 1 ≤ i) (hi2 : i ≤ bitRank B ℓ b) :
    bitRank B (bitSelect B i b - 1) b = i - 1 := by
  have hbnd := bitSelect_bounds B b hi1 hi2
  have hspec := bitSelect_spec B b hi1 hi2
  have hrank := bitRank_bitSelect B b hi1 hi2
  have hstep := bitRank_succ B (i := bitSelect B i b - 1) (by omega) b
  rw [show bitSelect B i b - 1 + 1 = bitSelect B i b by omega] at hstep
  simp only [hspec, ↓reduceIte] at hstep
  omega

/-- Uniqueness characterization of `bitSelect`: the unique 1-based position `j ∈ [1, ℓ]` with
`B (j - 1) = b` and `bitRank B j b = i`. -/
theorem bitSelect_eq_of_spec {ℓ : ℕ} (B : Cslib.BitString ℓ) {i j : ℕ} (b : Bool)
    (hi1 : 1 ≤ i) (hi2 : i ≤ bitRank B ℓ b)
    (hj1 : 1 ≤ j) (hj2 : j ≤ ℓ)
    (hb : B ⟨j - 1, by omega⟩ = b) (hr : bitRank B j b = i) :
    bitSelect B i b = j := by
  have hle : bitSelect B i b ≤ j :=
    (le_bitRank_iff_bitSelect_le B b hi1 hi2 j).mp (by omega)
  have hstep := bitRank_succ B (i := j - 1) (by omega) b
  rw [show j - 1 + 1 = j by omega] at hstep
  simp only [hb, ↓reduceIte] at hstep
  have hlt : j - 1 < bitSelect B i b :=
    (bitRank_lt_iff_lt_bitSelect B b hi1 hi2 (j - 1)).mp (by omega)
  omega

/-- Section 2 sparse-bitvector identity (`main.tex:97`): if `p = bitSelect B i true` is the
1-based position of the `i`-th `1`-bit, there are `p - i` zeroes in the prefix ending at `p`. -/
theorem bitRank_false_bitSelect_true {ℓ : ℕ} (B : Cslib.BitString ℓ) {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ bitRank B ℓ true) :
    bitRank B (bitSelect B i true) false = bitSelect B i true - i := by
  have hbnd := bitSelect_bounds B true hi1 hi2
  have hsum := bitRank_true_add_false B (bitSelect B i true)
  have hr := bitRank_bitSelect B true hi1 hi2
  rw [min_eq_left hbnd.2, hr] at hsum
  omega

/-- `bitSelect` is strictly increasing on valid indices. -/
theorem bitSelect_strictMono {ℓ : ℕ} (B : Cslib.BitString ℓ) (b : Bool) {i₁ i₂ : ℕ}
    (h1 : 1 ≤ i₁) (h12 : i₁ < i₂) (h2 : i₂ ≤ bitRank B ℓ b) :
    bitSelect B i₁ b < bitSelect B i₂ b := by
  have hr1 := bitRank_bitSelect B b h1 (by omega)
  exact (bitRank_lt_iff_lt_bitSelect B b (by omega) h2 (bitSelect B i₁ b)).mp (by omega)

/-- Two bitstrings of the same length with equal `bitRank · · true` are equal. -/
theorem bitString_ext_of_bitRank {ℓ : ℕ} {B₁ B₂ : Cslib.BitString ℓ}
    (h : ∀ i ≤ ℓ, bitRank B₁ i true = bitRank B₂ i true) : B₁ = B₂ := by
  funext j
  have h1 := bitRank_succ B₁ j.isLt true
  have h2 := bitRank_succ B₂ j.isLt true
  have heq1 := h (j.val + 1) (Nat.succ_le_of_lt j.isLt)
  have heq0 := h j.val (Nat.le_of_lt j.isLt)
  cases hb1 : B₁ j <;> cases hb2 : B₂ j <;> simp_all

/-- Two bitstrings of the same length with equal total `1`-count and equal `bitSelect · · true`
are equal. -/
theorem bitString_ext_of_bitSelect {ℓ : ℕ} {B₁ B₂ : Cslib.BitString ℓ}
    (htot : bitRank B₁ ℓ true = bitRank B₂ ℓ true)
    (hsel : ∀ i, 1 ≤ i → i ≤ bitRank B₁ ℓ true → bitSelect B₁ i true = bitSelect B₂ i true) :
    B₁ = B₂ := by
  apply bitString_ext_of_bitRank
  intro p hp
  by_contra hne
  wlog hlt : bitRank B₁ p true < bitRank B₂ p true generalizing B₁ B₂
  · exact this htot.symm (fun i h1 h2 ↦ (hsel i h1 (by omega)).symm) (Ne.symm hne) (by omega)
  set i := bitRank B₁ p true + 1
  have hi1 : 1 ≤ i := by omega
  have hi2 : i ≤ bitRank B₂ ℓ true := by
    have := bitRank_mono B₂ true hp
    omega
  have hle2 : bitSelect B₂ i true ≤ p :=
    (le_bitRank_iff_bitSelect_le B₂ true hi1 hi2 p).mp (by omega)
  have hlt1 : p < bitSelect B₁ i true :=
    (bitRank_lt_iff_lt_bitSelect B₁ true hi1 (by omega) p).mp (by omega)
  have heq := hsel i hi1 (by omega)
  omega

/-! ## Regular String Rank and Select -/

/-- Number of occurrences of character `c : Fin σ` in the prefix `S[1..i]` (`j.val < i`). -/
@[expose] def strRank {ℓ σ : ℕ} (S : Fin ℓ → Fin σ) (i : ℕ) (c : Fin σ) : ℕ :=
  bitRank (fun j ↦ decide (S j = c)) i true

/-- 1-based index of the `i`-th occurrence of `c` in `S : Fin ℓ → Fin σ`, and `0` out of range. -/
@[expose] def strSelect {ℓ σ : ℕ} (S : Fin ℓ → Fin σ) (i : ℕ) (c : Fin σ) : ℕ :=
  bitSelect (fun j ↦ decide (S j = c)) i true

/-- `strRank` equals the filtered cardinality of positions `j < i` with `S j = c`. -/
theorem strRank_eq_card {ℓ σ : ℕ} (S : Fin ℓ → Fin σ) (i : ℕ) (c : Fin σ) :
    strRank S i c = (Finset.univ.filter fun j : Fin ℓ ↦ j.val < i ∧ S j = c).card := by
  simp [strRank, bitRank]

/-- Galois-connection equivalence for regular strings. -/
theorem le_strRank_iff_strSelect_le {ℓ σ : ℕ} (S : Fin ℓ → Fin σ) {i : ℕ} (c : Fin σ)
    (hi1 : 1 ≤ i) (hi2 : i ≤ strRank S ℓ c) (p : ℕ) :
    i ≤ strRank S p c ↔ strSelect S i c ≤ p :=
  le_bitRank_iff_bitSelect_le (fun j ↦ decide (S j = c)) true hi1 hi2 p

/-- Bounds `1 ≤ strSelect S i c ≤ ℓ` for valid queries. -/
theorem strSelect_bounds {ℓ σ : ℕ} (S : Fin ℓ → Fin σ) {i : ℕ} (c : Fin σ)
    (hi1 : 1 ≤ i) (hi2 : i ≤ strRank S ℓ c) :
    1 ≤ strSelect S i c ∧ strSelect S i c ≤ ℓ :=
  bitSelect_bounds (fun j ↦ decide (S j = c)) true hi1 hi2

/-- The selected position in `S` holds character `c`. -/
theorem strSelect_spec {ℓ σ : ℕ} (S : Fin ℓ → Fin σ) {i : ℕ} (c : Fin σ)
    (hi1 : 1 ≤ i) (hi2 : i ≤ strRank S ℓ c) :
    S ⟨strSelect S i c - 1, by have := strSelect_bounds S c hi1 hi2; omega⟩ = c := by
  have h := bitSelect_spec (fun j ↦ decide (S j = c)) true hi1 hi2
  simpa [strSelect] using h

/-- `strRank S (strSelect S i c) c = i`. -/
theorem strRank_strSelect {ℓ σ : ℕ} (S : Fin ℓ → Fin σ) {i : ℕ} (c : Fin σ)
    (hi1 : 1 ≤ i) (hi2 : i ≤ strRank S ℓ c) :
    strRank S (strSelect S i c) c = i :=
  bitRank_bitSelect (fun j ↦ decide (S j = c)) true hi1 hi2

/-- Uniqueness characterization of `strSelect`. -/
theorem strSelect_eq_of_spec {ℓ σ : ℕ} (S : Fin ℓ → Fin σ) {i j : ℕ} (c : Fin σ)
    (hi1 : 1 ≤ i) (hi2 : i ≤ strRank S ℓ c) (hj1 : 1 ≤ j) (hj2 : j ≤ ℓ)
    (hc : S ⟨j - 1, by omega⟩ = c) (hr : strRank S j c = i) :
    strSelect S i c = j :=
  bitSelect_eq_of_spec (fun k ↦ decide (S k = c)) true hi1 hi2 hj1 hj2 (by simp [hc]) hr

/-- `strRank` is bounded by `min i ℓ`. -/
theorem strRank_le_min {ℓ σ : ℕ} (S : Fin ℓ → Fin σ) (i : ℕ) (c : Fin σ) :
    strRank S i c ≤ min i ℓ :=
  bitRank_le_min _ i true

/-- `strRank S 0 c = 0`. -/
@[simp] theorem strRank_zero {ℓ σ : ℕ} (S : Fin ℓ → Fin σ) (c : Fin σ) :
    strRank S 0 c = 0 :=
  bitRank_zero _ true

/-- `strSelect S i c` is always at most `ℓ` (even out of range, where it returns `0`). -/
theorem strSelect_le_len {ℓ σ : ℕ} (S : Fin ℓ → Fin σ) (i : ℕ) (c : Fin σ) :
    strSelect S i c ≤ ℓ :=
  bitSelect_le_len _ i true

/-! ## Degenerate Strings and Subset Rank-Select -/

/-- A degenerate string of length `n` over an alphabet of size `σ` is a sequence `X₁, ..., Xₙ`
of subsets of `Fin σ` (Section 1, `main.tex:58`). -/
abbrev DegenerateString (n σ : ℕ) : Type :=
  Fin n → Finset (Fin σ)

namespace DegenerateString

/-- The total size `N = ∑ᵢ |Xᵢ|` of a degenerate string `X` (Section 1, `main.tex:58`). -/
@[expose] def size {n σ : ℕ} (X : DegenerateString n σ) : ℕ :=
  ∑ i : Fin n, (X i).card

/-- The number `n₀` of empty sets among `X₁, ..., Xₙ` (Section 1, `main.tex:58`). -/
@[expose] def emptyCount {n σ : ℕ} (X : DegenerateString n σ) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ X i = ∅).card

/-- `subset-rank_X(i, c)`: number of sets among `X₁, ..., Xᵢ` containing `c`
(Section 1, `main.tex:62`). -/
@[expose] def subsetRank {n σ : ℕ} (X : DegenerateString n σ) (i : ℕ) (c : Fin σ) : ℕ :=
  bitRank (fun j ↦ decide (c ∈ X j)) i true

/-- `subset-select_X(i, c)`: 1-based index of the `i`-th set in `X` containing `c`, and `0` out
of range (Section 1, `main.tex:63`). -/
@[expose] def subsetSelect {n σ : ℕ} (X : DegenerateString n σ) (i : ℕ) (c : Fin σ) : ℕ :=
  bitSelect (fun j ↦ decide (c ∈ X j)) i true

/-- `X.size` as the sum of set cardinalities over `Fin n`. -/
theorem size_eq_sum {n σ : ℕ} (X : DegenerateString n σ) :
    X.size = ∑ i : Fin n, (X i).card := rfl

/-- `X.emptyCount` as the cardinality of empty-set positions in `Fin n`. -/
theorem emptyCount_eq_card {n σ : ℕ} (X : DegenerateString n σ) :
    X.emptyCount = (Finset.univ.filter fun i : Fin n ↦ X i = ∅).card := rfl

/-- `subsetRank` equals the filtered cardinality of indices `j < i` with `c ∈ X j`. -/
theorem subsetRank_eq_card {n σ : ℕ} (X : DegenerateString n σ) (i : ℕ) (c : Fin σ) :
    X.subsetRank i c = (Finset.univ.filter fun j : Fin n ↦ j.val < i ∧ c ∈ X j).card := by
  simp [subsetRank, bitRank]

/-- Step recurrence for `subsetRank`: extending from `i` to `i + 1` adds `1` iff `c ∈ X i`. -/
theorem subsetRank_succ {n σ : ℕ} (X : DegenerateString n σ) {i : ℕ} (hi : i < n) (c : Fin σ) :
    X.subsetRank (i + 1) c = X.subsetRank i c + if c ∈ X ⟨i, hi⟩ then 1 else 0 := by
  have h := bitRank_succ (fun j : Fin n ↦ decide (c ∈ X j)) hi true
  simpa [subsetRank] using h

/-- Congruence of `subsetRank` under pointwise membership equivalence. -/
theorem subsetRank_congr {n σ₁ σ₂ : ℕ} {X₁ : DegenerateString n σ₁} {X₂ : DegenerateString n σ₂}
    {c₁ : Fin σ₁} {c₂ : Fin σ₂} (h : ∀ j : Fin n, c₁ ∈ X₁ j ↔ c₂ ∈ X₂ j) (i : ℕ) :
    X₁.subsetRank i c₁ = X₂.subsetRank i c₂ := by
  simp only [subsetRank_eq_card, h]

/-- Congruence of `subsetSelect` under pointwise membership equivalence. -/
theorem subsetSelect_congr {n σ₁ σ₂ : ℕ} {X₁ : DegenerateString n σ₁} {X₂ : DegenerateString n σ₂}
    {c₁ : Fin σ₁} {c₂ : Fin σ₂} (h : ∀ j : Fin n, c₁ ∈ X₁ j ↔ c₂ ∈ X₂ j) (i : ℕ) :
    X₁.subsetSelect i c₁ = X₂.subsetSelect i c₂ := by
  have hfun : (fun j : Fin n ↦ decide (c₁ ∈ X₁ j)) = (fun j : Fin n ↦ decide (c₂ ∈ X₂ j)) := by
    funext j; simp [h j]
  unfold subsetSelect
  rw [hfun]

/-- Congruence of `subsetSelect` under equality of indicator position lists. -/
theorem subsetSelect_congr_positions {n₁ n₂ σ : ℕ} {X₁ : DegenerateString n₁ σ}
    {X₂ : DegenerateString n₂ σ} {c : Fin σ} {i : ℕ}
    (hpos : bitPositions (fun j : Fin n₁ ↦ decide (c ∈ X₁ j)) true =
      bitPositions (fun j : Fin n₂ ↦ decide (c ∈ X₂ j)) true) :
    X₁.subsetSelect i c = X₂.subsetSelect i c :=
  bitSelect_congr_positions hpos

/-- `X.subsetSelect i c` is always at most `n`. -/
theorem subsetSelect_le_len {n σ : ℕ} (X : DegenerateString n σ) (i : ℕ) (c : Fin σ) :
    X.subsetSelect i c ≤ n :=
  bitSelect_le_len _ i true

/-- `X.subsetSelect i c = 0` whenever `i` exceeds `n`. -/
theorem subsetSelect_of_gt_len {n σ : ℕ} (X : DegenerateString n σ) {i : ℕ} (c : Fin σ)
    (hi : n < i) :
    X.subsetSelect i c = 0 := by
  have hle : bitRank (fun j : Fin n ↦ decide (c ∈ X j)) n true ≤ n := bitRank_le_len _ n true
  exact bitSelect_of_gt _ true (by omega)

/-- `subsetRank` is bounded by `min i n`. -/
theorem subsetRank_le_min {n σ : ℕ} (X : DegenerateString n σ) (i : ℕ) (c : Fin σ) :
    X.subsetRank i c ≤ min i n :=
  bitRank_le_min _ i true

/-- `subsetRank X 0 c = 0`. -/
@[simp] theorem subsetRank_zero {n σ : ℕ} (X : DegenerateString n σ) (c : Fin σ) :
    X.subsetRank 0 c = 0 :=
  bitRank_zero _ true

/-- The sum of total `subsetRank` across all characters `c : Fin σ` equals `X.size`. -/
theorem sum_subsetRank_eq_size {n σ : ℕ} (X : DegenerateString n σ) :
    ∑ c : Fin σ, X.subsetRank n c = X.size := by
  unfold size
  simp_rw [subsetRank_eq_card]
  have h1 : ∀ c : Fin σ, (Finset.univ.filter fun j : Fin n ↦ j.val < n ∧ c ∈ X j).card =
      ∑ j : Fin n, if c ∈ X j then 1 else 0 := by
    intro c
    rw [Finset.card_filter]
    congr 1; ext j; simp [j.isLt]
  simp_rw [h1]
  rw [Finset.sum_comm]
  congr 1; ext j
  rw [← Finset.card_filter]
  congr 1; ext c; simp

/-- `X.emptyCount = 0` iff every set `X i` is nonempty. -/
theorem emptyCount_eq_zero_iff {n σ : ℕ} (X : DegenerateString n σ) :
    X.emptyCount = 0 ↔ ∀ i : Fin n, (X i).Nonempty := by
  unfold emptyCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp only [Finset.mem_univ, true_imp_iff, Finset.nonempty_iff_ne_empty]

/-- `emptyCount X ≤ n`. -/
theorem emptyCount_le_len {n σ : ℕ} (X : DegenerateString n σ) : X.emptyCount ≤ n :=
  (Finset.card_filter_le _ _).trans (by simp)

/-- Galois-connection equivalence for `subsetRank` and `subsetSelect`. -/
theorem le_subsetRank_iff_subsetSelect_le {n σ : ℕ} (X : DegenerateString n σ) {i : ℕ}
    (c : Fin σ) (hi1 : 1 ≤ i) (hi2 : i ≤ X.subsetRank n c) (p : ℕ) :
    i ≤ X.subsetRank p c ↔ X.subsetSelect i c ≤ p :=
  le_bitRank_iff_bitSelect_le (fun j ↦ decide (c ∈ X j)) true hi1 hi2 p

/-- Bounds `1 ≤ X.subsetSelect i c ≤ n` for valid queries. -/
theorem subsetSelect_bounds {n σ : ℕ} (X : DegenerateString n σ) {i : ℕ} (c : Fin σ)
    (hi1 : 1 ≤ i) (hi2 : i ≤ X.subsetRank n c) :
    1 ≤ X.subsetSelect i c ∧ X.subsetSelect i c ≤ n :=
  bitSelect_bounds (fun j ↦ decide (c ∈ X j)) true hi1 hi2

/-- The set at the selected index contains `c`. -/
theorem subsetSelect_mem {n σ : ℕ} (X : DegenerateString n σ) {i : ℕ} (c : Fin σ)
    (hi1 : 1 ≤ i) (hi2 : i ≤ X.subsetRank n c) :
    c ∈ X ⟨X.subsetSelect i c - 1, by have := X.subsetSelect_bounds c hi1 hi2; omega⟩ := by
  have h := bitSelect_spec (fun j ↦ decide (c ∈ X j)) true hi1 hi2
  simpa [subsetSelect] using h

/-- `X.subsetRank (X.subsetSelect i c) c = i`. -/
theorem subsetRank_subsetSelect {n σ : ℕ} (X : DegenerateString n σ) {i : ℕ} (c : Fin σ)
    (hi1 : 1 ≤ i) (hi2 : i ≤ X.subsetRank n c) :
    X.subsetRank (X.subsetSelect i c) c = i :=
  bitRank_bitSelect (fun j ↦ decide (c ∈ X j)) true hi1 hi2

/-- Uniqueness characterization of `subsetSelect`. -/
theorem subsetSelect_eq_of_spec {n σ : ℕ} (X : DegenerateString n σ) {i j : ℕ} (c : Fin σ)
    (hi1 : 1 ≤ i) (hi2 : i ≤ X.subsetRank n c) (hj1 : 1 ≤ j) (hj2 : j ≤ n)
    (hc : c ∈ X ⟨j - 1, by omega⟩) (hr : X.subsetRank j c = i) :
    X.subsetSelect i c = j :=
  bitSelect_eq_of_spec (fun k ↦ decide (c ∈ X k)) true hi1 hi2 hj1 hj2 (by simp [hc]) hr

/-- Embedding a regular string `S : Fin n → Fin σ` as a degenerate string of singletons
(Section 2, `main.tex:74`). -/
@[expose] def ofString {n σ : ℕ} (S : Fin n → Fin σ) : DegenerateString n σ :=
  fun i ↦ {S i}

/-- The size of an embedded regular string equals its length. -/
theorem size_ofString {n σ : ℕ} (S : Fin n → Fin σ) : (ofString S).size = n := by
  simp [size, ofString]

/-- An embedded regular string has zero empty sets. -/
theorem emptyCount_ofString {n σ : ℕ} (S : Fin n → Fin σ) : (ofString S).emptyCount = 0 := by
  rw [emptyCount_eq_zero_iff]
  intro i
  exact ⟨S i, by simp [ofString]⟩

/-- `subsetRank` on an embedded regular string equals `strRank`. -/
theorem subsetRank_ofString {n σ : ℕ} (S : Fin n → Fin σ) (i : ℕ) (c : Fin σ) :
    (ofString S).subsetRank i c = strRank S i c := by
  simp only [subsetRank, strRank, ofString, Finset.mem_singleton, eq_comm]

/-- `subsetSelect` on an embedded regular string equals `strSelect`. -/
theorem subsetSelect_ofString {n σ : ℕ} (S : Fin n → Fin σ) (i : ℕ) (c : Fin σ) :
    (ofString S).subsetSelect i c = strSelect S i c := by
  simp only [subsetSelect, strSelect, ofString, Finset.mem_singleton, eq_comm]

/-- `ofString` is injective. -/
theorem ofString_injective (n σ : ℕ) : Function.Injective (@ofString n σ) := by
  intro S₁ S₂ h
  funext i
  have hi := congr_fun h i
  simpa [ofString] using hi

/-- Recovery from `subsetRank` (Section 4, `main.tex:143`): two degenerate strings of length `n`
with identical `subsetRank` query answers are equal. -/
theorem ext_of_subsetRank {n σ : ℕ} {X₁ X₂ : DegenerateString n σ}
    (h : ∀ i ≤ n, ∀ c : Fin σ, X₁.subsetRank i c = X₂.subsetRank i c) : X₁ = X₂ := by
  funext j
  ext c
  have hbit := bitString_ext_of_bitRank
    (B₁ := fun k ↦ decide (c ∈ X₁ k)) (B₂ := fun k ↦ decide (c ∈ X₂ k))
    (fun i hi ↦ h i hi c)
  have hj := congr_fun hbit j
  simpa using hj

/-- Recovery from `subsetSelect` (Section 4, `main.tex:143`): two degenerate strings of length `n`
with identical `subsetSelect` query answers (on all positive indices `i ≥ 1`) are equal. -/
theorem ext_of_subsetSelect {n σ : ℕ} {X₁ X₂ : DegenerateString n σ}
    (h : ∀ i : ℕ, ∀ c : Fin σ, 1 ≤ i → X₁.subsetSelect i c = X₂.subsetSelect i c) : X₁ = X₂ := by
  funext j
  ext c
  have htot : X₁.subsetRank n c = X₂.subsetRank n c := by
    by_contra hne
    wlog hlt : X₁.subsetRank n c < X₂.subsetRank n c generalizing X₁ X₂
    · exact this (fun i c' hi ↦ (h i c' hi).symm) (Ne.symm hne) (by omega)
    set i := X₁.subsetRank n c + 1
    have hi1 : 1 ≤ i := by omega
    have h1 : X₁.subsetSelect i c = 0 := by
      unfold subsetSelect bitSelect
      have hlen := length_bitPositions (fun j : Fin n ↦ decide (c ∈ X₁ j)) true
      split_ifs with hc
      · exfalso
        have : i ≤ X₁.subsetRank n c := by simpa [subsetRank, hlen] using hc.2
        omega
      · rfl
    have h2 := (X₂.subsetSelect_bounds c hi1 (by omega)).1
    have heq := h i c hi1
    omega
  have hbit := bitString_ext_of_bitSelect
    (B₁ := fun k ↦ decide (c ∈ X₁ k)) (B₂ := fun k ↦ decide (c ∈ X₂ k))
    htot (fun i hi _ ↦ h i c hi)
  have hj := congr_fun hbit j
  simpa using hj

end DegenerateString

/-! ## Static Word-RAM Data Structure Interfaces (`Cslib.WordRAM`) -/

/-- Canonical initial Word-RAM machine state for a read-only static query:
register `0` holds query argument `arg0`, register `1` holds `arg1`, register `2` holds the
structure's memory base address `base`, and all remaining scratch registers start at `0`.
Zero instance-specific data is hidden in registers. -/
@[expose] def queryData {r : ℕ} (_hr : 3 ≤ r) (arg0 arg1 base : ℕ) (M : ℕ → ℕ) :
    Cslib.WordRAM.Data r where
  regs j :=
    if j.val = 0 then arg0
    else if j.val = 1 then arg1
    else if j.val = 2 then base
    else 0
  mem := M

/-- Reading register `0` of `queryData`. -/
@[simp] theorem queryData_regs_zero {r : ℕ} (hr : 3 ≤ r) (a0 a1 base : ℕ) (M : ℕ → ℕ) :
    (queryData hr a0 a1 base M).regs ⟨0, by omega⟩ = a0 := rfl

/-- Reading register `1` of `queryData`. -/
@[simp] theorem queryData_regs_one {r : ℕ} (hr : 3 ≤ r) (a0 a1 base : ℕ) (M : ℕ → ℕ) :
    (queryData hr a0 a1 base M).regs ⟨1, by omega⟩ = a1 := rfl

/-- Reading register `2` of `queryData`. -/
@[simp] theorem queryData_regs_two {r : ℕ} (hr : 3 ≤ r) (a0 a1 base : ℕ) (M : ℕ → ℕ) :
    (queryData hr a0 a1 base M).regs ⟨2, by omega⟩ = base := rfl

/-- Reading any scratch register `j ≥ 3` of `queryData`. -/
theorem queryData_regs_of_three_le {r : ℕ} (hr : 3 ≤ r) (a0 a1 base : ℕ) (M : ℕ → ℕ)
    {j : Fin r} (hj : 3 ≤ j.val) :
    (queryData hr a0 a1 base M).regs j = 0 := by
  simp only [queryData]
  split_ifs <;> omega

/-- `queryData` is word-bounded whenever its three inputs and ambient memory fit in `w` bits. -/
theorem queryData_bounded {r w : ℕ} (hr : 3 ≤ r) {a0 a1 base : ℕ} {M : ℕ → ℕ}
    (h0 : Cslib.WordRAM.Fits w a0) (h1 : Cslib.WordRAM.Fits w a1)
    (hb : Cslib.WordRAM.Fits w base) (hM : ∀ a, Cslib.WordRAM.Fits w (M a)) :
    (queryData hr a0 a1 base M).Bounded w := by
  refine ⟨fun j ↦ ?_, hM⟩
  simp only [queryData]
  split_ifs
  · exact h0
  · exact h1
  · exact hb
  · exact Cslib.WordRAM.fits_zero w

/-- A static `w`-bit Word-RAM rank-select data structure for a regular string `S : Fin ℓ → Fin σ`
occupying the contiguous read-only memory region `[base, base + words)` (`words * w` bits). -/
structure WordRAMRankSelect {ℓ σ : ℕ} (S : Fin ℓ → Fin σ) (w base : ℕ) where
  /-- Number of `w`-bit words allocated in `[base, base + words)`. -/
  words : ℕ
  /-- Preprocessed memory image stored at `[base, base + words)`. -/
  mem : ℕ → ℕ
  /-- Every allocated cell holds a valid `w`-bit word. -/
  mem_bounded : ∀ a, base ≤ a → a < base + words → Cslib.WordRAM.Fits w (mem a)
  /-- Register count of the query programs (`≥ 3`). -/
  regs : ℕ
  /-- At least three registers for the calling convention `(i, c, base)`. -/
  three_le_regs : 3 ≤ regs
  /-- Word-RAM program answering `strRank S i c`. -/
  rankCode : Cslib.WordRAM.Code .standard regs
  /-- Worst-case instruction bound for `rankCode`. -/
  rankTime : ℕ
  /-- Word-RAM program answering `strSelect S i c`. -/
  selectCode : Cslib.WordRAM.Code .standard regs
  /-- Worst-case instruction bound for `selectCode`. -/
  selectTime : ℕ
  /-- Frame-independent Word-RAM execution certificate for `rankCode`. -/
  rank_exec : ∀ (M : ℕ → ℕ), (∀ a, Cslib.WordRAM.Fits w (M a)) →
    (∀ a, base ≤ a → a < base + words → M a = mem a) →
    ∀ (i : ℕ) (c : Fin σ), i ≤ ℓ →
    ∃ y, Cslib.WordRAM.ExecWithin w rankCode (queryData three_le_regs i c.val base M) y rankTime ∧
      y.mem = M ∧ y.regs ⟨0, by omega⟩ = strRank S i c
  /-- Frame-independent Word-RAM execution certificate for `selectCode`. -/
  select_exec : ∀ (M : ℕ → ℕ), (∀ a, Cslib.WordRAM.Fits w (M a)) →
    (∀ a, base ≤ a → a < base + words → M a = mem a) →
    ∀ (i : ℕ) (c : Fin σ), 1 ≤ i → i ≤ strRank S ℓ c →
    ∃ y, Cslib.WordRAM.ExecWithin w selectCode
        (queryData three_le_regs i c.val base M) y selectTime ∧
      y.mem = M ∧ y.regs ⟨0, by omega⟩ = strSelect S i c

/-- Physical bit space occupied by a `WordRAMRankSelect` structure (`words * w` bits). -/
@[expose] def WordRAMRankSelect.spaceBits {ℓ σ w base : ℕ} {S : Fin ℓ → Fin σ}
    (D : WordRAMRankSelect S w base) : ℕ :=
  D.words * w

/-- A static `w`-bit Word-RAM bitvector structure supporting `rank(·, 1)` and `select(·, 0)` on
`B : Cslib.BitString ℓ`, matching structure `ℬ` in Theorem 1(iii) (`main.tex:83`). -/
structure WordRAMBitRank1Select0 {ℓ : ℕ} (B : Cslib.BitString ℓ) (w base : ℕ) where
  /-- Number of `w`-bit words allocated in `[base, base + words)`. -/
  words : ℕ
  /-- Preprocessed memory image stored at `[base, base + words)`. -/
  mem : ℕ → ℕ
  /-- Every allocated cell holds a valid `w`-bit word. -/
  mem_bounded : ∀ a, base ≤ a → a < base + words → Cslib.WordRAM.Fits w (mem a)
  /-- Register count of the query programs (`≥ 3`). -/
  regs : ℕ
  /-- At least three registers for the calling convention `(i, 0, base)`. -/
  three_le_regs : 3 ≤ regs
  /-- Word-RAM program answering `bitRank B i true`. -/
  rank1Code : Cslib.WordRAM.Code .standard regs
  /-- Worst-case instruction bound for `rank1Code`. -/
  rank1Time : ℕ
  /-- Word-RAM program answering `bitSelect B i false`. -/
  select0Code : Cslib.WordRAM.Code .standard regs
  /-- Worst-case instruction bound for `select0Code`. -/
  select0Time : ℕ
  /-- Frame-independent Word-RAM execution certificate for `rank1Code`. -/
  rank1_exec : ∀ (M : ℕ → ℕ), (∀ a, Cslib.WordRAM.Fits w (M a)) →
    (∀ a, base ≤ a → a < base + words → M a = mem a) →
    ∀ (i : ℕ), i ≤ ℓ →
    ∃ y, Cslib.WordRAM.ExecWithin w rank1Code (queryData three_le_regs i 0 base M) y rank1Time ∧
      y.mem = M ∧ y.regs ⟨0, by omega⟩ = bitRank B i true
  /-- Frame-independent Word-RAM execution certificate for `select0Code`. -/
  select0_exec : ∀ (M : ℕ → ℕ), (∀ a, Cslib.WordRAM.Fits w (M a)) →
    (∀ a, base ≤ a → a < base + words → M a = mem a) →
    ∀ (i : ℕ), 1 ≤ i → i ≤ bitRank B ℓ false →
    ∃ y, Cslib.WordRAM.ExecWithin w select0Code
        (queryData three_le_regs i 0 base M) y select0Time ∧
      y.mem = M ∧ y.regs ⟨0, by omega⟩ = bitSelect B i false

/-- Physical bit space occupied by a `WordRAMBitRank1Select0` structure (`words * w` bits). -/
@[expose] def WordRAMBitRank1Select0.spaceBits {ℓ w base : ℕ} {B : Cslib.BitString ℓ}
    (D : WordRAMBitRank1Select0 B w base) : ℕ :=
  D.words * w

/-- A static `w`-bit Word-RAM bitvector structure supporting all four queries `rank(·, 1)`,
`rank(·, 0)`, `select(·, 1)`, and `select(·, 0)` on `B : Cslib.BitString ℓ` (instantiated by
our Jacobson–Clark succinct bitvector `𝒱`). -/
structure WordRAMBitRankSelect {ℓ : ℕ} (B : Cslib.BitString ℓ) (w base : ℕ) where
  /-- Number of `w`-bit words allocated in `[base, base + words)`. -/
  words : ℕ
  /-- Preprocessed memory image stored at `[base, base + words)`. -/
  mem : ℕ → ℕ
  /-- Every allocated cell holds a valid `w`-bit word. -/
  mem_bounded : ∀ a, base ≤ a → a < base + words → Cslib.WordRAM.Fits w (mem a)
  /-- Register count of the query programs (`≥ 3`). -/
  regs : ℕ
  /-- At least three registers for the calling convention `(i, 0, base)`. -/
  three_le_regs : 3 ≤ regs
  /-- Word-RAM program answering `bitRank B i true`. -/
  rank1Code : Cslib.WordRAM.Code .standard regs
  /-- Worst-case instruction bound for `rank1Code`. -/
  rank1Time : ℕ
  /-- Word-RAM program answering `bitRank B i false`. -/
  rank0Code : Cslib.WordRAM.Code .standard regs
  /-- Worst-case instruction bound for `rank0Code`. -/
  rank0Time : ℕ
  /-- Word-RAM program answering `bitSelect B i true`. -/
  select1Code : Cslib.WordRAM.Code .standard regs
  /-- Worst-case instruction bound for `select1Code`. -/
  select1Time : ℕ
  /-- Word-RAM program answering `bitSelect B i false`. -/
  select0Code : Cslib.WordRAM.Code .standard regs
  /-- Worst-case instruction bound for `select0Code`. -/
  select0Time : ℕ
  /-- Frame-independent execution certificate for `rank1Code`. -/
  rank1_exec : ∀ (M : ℕ → ℕ), (∀ a, Cslib.WordRAM.Fits w (M a)) →
    (∀ a, base ≤ a → a < base + words → M a = mem a) →
    ∀ (i : ℕ), i ≤ ℓ →
    ∃ y, Cslib.WordRAM.ExecWithin w rank1Code (queryData three_le_regs i 0 base M) y rank1Time ∧
      y.mem = M ∧ y.regs ⟨0, by omega⟩ = bitRank B i true
  /-- Frame-independent execution certificate for `rank0Code`. -/
  rank0_exec : ∀ (M : ℕ → ℕ), (∀ a, Cslib.WordRAM.Fits w (M a)) →
    (∀ a, base ≤ a → a < base + words → M a = mem a) →
    ∀ (i : ℕ), i ≤ ℓ →
    ∃ y, Cslib.WordRAM.ExecWithin w rank0Code (queryData three_le_regs i 0 base M) y rank0Time ∧
      y.mem = M ∧ y.regs ⟨0, by omega⟩ = bitRank B i false
  /-- Frame-independent execution certificate for `select1Code`. -/
  select1_exec : ∀ (M : ℕ → ℕ), (∀ a, Cslib.WordRAM.Fits w (M a)) →
    (∀ a, base ≤ a → a < base + words → M a = mem a) →
    ∀ (i : ℕ), 1 ≤ i → i ≤ bitRank B ℓ true →
    ∃ y, Cslib.WordRAM.ExecWithin w select1Code
        (queryData three_le_regs i 0 base M) y select1Time ∧
      y.mem = M ∧ y.regs ⟨0, by omega⟩ = bitSelect B i true
  /-- Frame-independent execution certificate for `select0Code`. -/
  select0_exec : ∀ (M : ℕ → ℕ), (∀ a, Cslib.WordRAM.Fits w (M a)) →
    (∀ a, base ≤ a → a < base + words → M a = mem a) →
    ∀ (i : ℕ), 1 ≤ i → i ≤ bitRank B ℓ false →
    ∃ y, Cslib.WordRAM.ExecWithin w select0Code
        (queryData three_le_regs i 0 base M) y select0Time ∧
      y.mem = M ∧ y.regs ⟨0, by omega⟩ = bitSelect B i false

/-- Physical bit space occupied by a `WordRAMBitRankSelect` structure (`words * w` bits). -/
@[expose] def WordRAMBitRankSelect.spaceBits {ℓ w base : ℕ} {B : Cslib.BitString ℓ}
    (V : WordRAMBitRankSelect B w base) : ℕ :=
  V.words * w

/-- Forget `rank0` and `select1` to obtain a `WordRAMBitRank1Select0` structure. -/
def WordRAMBitRankSelect.toBitRank1Select0 {ℓ w base : ℕ} {B : Cslib.BitString ℓ}
    (V : WordRAMBitRankSelect B w base) : WordRAMBitRank1Select0 B w base where
  words := V.words
  mem := V.mem
  mem_bounded := V.mem_bounded
  regs := V.regs
  three_le_regs := V.three_le_regs
  rank1Code := V.rank1Code
  rank1Time := V.rank1Time
  select0Code := V.select0Code
  select0Time := V.select0Time
  rank1_exec := V.rank1_exec
  select0_exec := V.select0_exec

/-- A static `w`-bit Word-RAM subset rank-select data structure for a degenerate string
`X : DegenerateString n σ`, occupying `[base, base + words)` (`words * w` bits). -/
structure WordRAMSubsetRankSelect {n σ : ℕ} (X : DegenerateString n σ) (w base : ℕ) where
  /-- Number of `w`-bit words allocated in `[base, base + words)`. -/
  words : ℕ
  /-- Preprocessed memory image stored at `[base, base + words)`. -/
  mem : ℕ → ℕ
  /-- Every allocated cell holds a valid `w`-bit word. -/
  mem_bounded : ∀ a, base ≤ a → a < base + words → Cslib.WordRAM.Fits w (mem a)
  /-- Register count of the query programs (`≥ 3`). -/
  regs : ℕ
  /-- At least three registers for the calling convention `(i, c, base)`. -/
  three_le_regs : 3 ≤ regs
  /-- Word-RAM program answering `X.subsetRank i c`. -/
  rankCode : Cslib.WordRAM.Code .standard regs
  /-- Worst-case instruction bound for `rankCode`. -/
  rankTime : ℕ
  /-- Word-RAM program answering `X.subsetSelect i c`. -/
  selectCode : Cslib.WordRAM.Code .standard regs
  /-- Worst-case instruction bound for `selectCode`. -/
  selectTime : ℕ
  /-- Frame-independent Word-RAM execution certificate for `rankCode`. -/
  rank_exec : ∀ (M : ℕ → ℕ), (∀ a, Cslib.WordRAM.Fits w (M a)) →
    (∀ a, base ≤ a → a < base + words → M a = mem a) →
    ∀ (i : ℕ) (c : Fin σ), i ≤ n →
    ∃ y, Cslib.WordRAM.ExecWithin w rankCode (queryData three_le_regs i c.val base M) y rankTime ∧
      y.mem = M ∧ y.regs ⟨0, by omega⟩ = X.subsetRank i c
  /-- Frame-independent Word-RAM execution certificate for `selectCode`. -/
  select_exec : ∀ (M : ℕ → ℕ), (∀ a, Cslib.WordRAM.Fits w (M a)) →
    (∀ a, base ≤ a → a < base + words → M a = mem a) →
    ∀ (i : ℕ) (c : Fin σ), 1 ≤ i → i ≤ X.subsetRank n c →
    ∃ y, Cslib.WordRAM.ExecWithin w selectCode
        (queryData three_le_regs i c.val base M) y selectTime ∧
      y.mem = M ∧ y.regs ⟨0, by omega⟩ = X.subsetSelect i c

/-- Physical bit space occupied by a `WordRAMSubsetRankSelect` structure (`words * w` bits). -/
@[expose] def WordRAMSubsetRankSelect.spaceBits {n σ w base : ℕ} {X : DegenerateString n σ}
    (D : WordRAMSubsetRankSelect X w base) : ℕ :=
  D.words * w

end Papers.arxiv_2310_19702
