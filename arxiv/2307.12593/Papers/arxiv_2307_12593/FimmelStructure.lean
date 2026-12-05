module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lidija Stanovnik, Miha Moškon, Miha Mraz,
   "In search of maximum non-overlapping codes", arXiv:2307.12593 (v1),
   https://arxiv.org/abs/2307.12593, DOI: https://doi.org/10.1007/s10623-023-01344-z. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_12593.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Tactic.IntervalCases

/-!
# Iterative Partition Construction and Cardinality Formula for $\mathcal{M}_{q,n}$

This module formalizes Section 3 (`\label{construction}`, through Subsection 3.1) of Stanovnik,
Moškon, and Mraz (`arXiv:2307.12593v1`), covering the iterative partition family
$\mathcal{M}_{q,n}$, its non-overlapping property, the word decomposition sequence
$\{p_k(w)\}_{k \ge 0}$, and the exact cardinality formula
$\lvert C \rvert = \sum_{i=1}^{n-1} \lvert L_i \rvert \lvert R_{n-i} \rvert$.

## Main declarations

- `Papers.arxiv_2307_12593.IsFimmelPartitionSeq`, `Papers.arxiv_2307_12593.fimmelCode`,
  `Papers.arxiv_2307_12593.InFimmelClass`: Construction 6 defining $\mathcal{M}_{q,n}$.
- `Papers.arxiv_2307_12593.fimmelCode_non_injective_n4`: Example 2 showing two distinct
  partition families for $n = 4, q = 2$ yield the same code.
- `Papers.arxiv_2307_12593.no_proper_prefix_eq_proper_suffix_fimmelExtendedSet`: Proposition 2
  showing no nonempty proper prefix in $X$ occurs as a nonempty proper suffix in $X$.
- `Papers.arxiv_2307_12593.isNonOverlappingCode_fimmelCode`: Theorem 1 showing every
  $C \in \mathcal{M}_{q,n}$ is a non-overlapping code.
- `Papers.arxiv_2307_12593.isNonOverlappingCode_left_union_right`,
  `Papers.arxiv_2307_12593.first_mem_left_one_and_last_mem_right_one`: Corollary 1.
- `Papers.arxiv_2307_12593.decompStep`, `Papers.arxiv_2307_12593.decompIter`,
  `Papers.arxiv_2307_12593.exists_decomp_terminates`: Definition 8, Proposition 3, Proposition 4,
  and Corollary 2 on the decomposition sequence $\{p_k(w)\}_{k \ge 0}$.
- `Papers.arxiv_2307_12593.card_fimmelCode`: Theorem 2 establishing
  $\lvert \bigcup_{i=1}^{n-1} (L_i R_{n-i}) \rvert =
  \sum_{i=1}^{n-1} \lvert L_i \rvert \lvert R_{n-i} \rvert$.

## Source correspondence

- `main.tex`:
  - Construction 6 (`lines 249–255`) — `IsFimmelPartitionSeq`, `fimmelCode`, `InFimmelClass`.
  - Example 2 (`lines 258–265`) — `fimmelCode_non_injective_n4`.
  - Proposition 2 (`lines 267–277`) —
    `fimmelExtendedSet`, `no_proper_prefix_eq_proper_suffix_fimmelExtendedSet`.
  - Theorem 1 (`lines 296–299`) — `isNonOverlappingCode_fimmelCode`.
  - Corollary 1 (`lines 305–309`) —
    `isNonOverlappingCode_left_union_right`, `first_mem_left_one_and_last_mem_right_one`.
  - Definition 8 (`lines 319–326`) & Proposition 3 (`lines 328–331`) —
    `mem_left_union_right_of_mem_concat`, `initDecomp`, `decompStep`, `decompIter`.
  - Proposition 4 (`lines 340–344`) & Corollary 2
    (`lines 358–361`) — `exists_decomp_terminates`.
  - Theorem 2 (`lines 366–368`) — `card_fimmelCode`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_12593

open List (NonOverlappingWords nonOverlappingWords_iff_no_proper_prefix_suffix
  nonOverlappingWords_self_iff_isBifixFree IsNonOverlappingCode isNonOverlappingCode_def
  IsMaximalNonOverlappingCode isMaximalNonOverlappingCode_def
  isMaximalNonOverlappingCode_iff_forall_insert IsMaximumNonOverlappingCode
  wordConcat wordConcat_def mem_wordConcat_iff card_wordConcat_of_length_eq
  wordSetPow wordSetPow_zero wordSetPow_succ card_wordSetPow_of_length_eq)

section ConstructionSix

variable {α : Type*} [DecidableEq α]

/-- Construction 6: `(L, R)` is a Fimmel partition sequence of
order `n ≥ 3` over `α` if `(L 1, R 1)` partitions `α` into two nonempty parts and for every
`2 ≤ i ≤ n - 1`, `(L i, R i)` partitions `⋃_{j=1}^{i-1} (L j R_{i-j})`. -/
def IsFimmelPartitionSeq [Fintype α] (n : ℕ) (L R : ℕ → Finset (List α)) : Prop :=
  3 ≤ n ∧
  (L 1 ∪ R 1 = List.wordsOfLength α 1 ∧ Disjoint (L 1) (R 1) ∧
    (L 1).Nonempty ∧ (R 1).Nonempty) ∧
  ∀ i ∈ Finset.Icc 2 (n - 1),
    L i ∪ R i = (Finset.Icc 1 (i - 1)).biUnion (fun j ↦ wordConcat (L j) (R (i - j))) ∧
    Disjoint (L i) (R i)

lemma isFimmelPartitionSeq_def [Fintype α] (n : ℕ) (L R : ℕ → Finset (List α)) :
    IsFimmelPartitionSeq n L R =
      (3 ≤ n ∧
      (L 1 ∪ R 1 = List.wordsOfLength α 1 ∧ Disjoint (L 1) (R 1) ∧
        (L 1).Nonempty ∧ (R 1).Nonempty) ∧
      ∀ i ∈ Finset.Icc 2 (n - 1),
        L i ∪ R i = (Finset.Icc 1 (i - 1)).biUnion (fun j ↦ wordConcat (L j) (R (i - j))) ∧
        Disjoint (L i) (R i)) := rfl

/-- The code `C = ⋃_{i=1}^{n-1} (L_i R_{n-i})` generated by a partition sequence `(L, R)`. -/
def fimmelCode (n : ℕ) (L R : ℕ → Finset (List α)) : Finset (List α) :=
  (Finset.Icc 1 (n - 1)).biUnion (fun i ↦ wordConcat (L i) (R (n - i)))

lemma fimmelCode_def (n : ℕ) (L R : ℕ → Finset (List α)) :
    fimmelCode n L R =
      (Finset.Icc 1 (n - 1)).biUnion (fun i ↦ wordConcat (L i) (R (n - i))) := rfl

@[simp, grind =] lemma mem_fimmelCode_iff {n : ℕ} {L R : ℕ → Finset (List α)} {w : List α} :
    w ∈ fimmelCode n L R ↔
      ∃ i ∈ Finset.Icc 1 (n - 1), w ∈ wordConcat (L i) (R (n - i)) := by
  simp only [fimmelCode_def, Finset.mem_biUnion]

/-- Membership `C ∈ M_{q,n}`: `C` is generated by some Fimmel partition sequence of order `n`. -/
def InFimmelClass [Fintype α] (n : ℕ) (C : Finset (List α)) : Prop :=
  ∃ L R : ℕ → Finset (List α), IsFimmelPartitionSeq n L R ∧ fimmelCode n L R = C

lemma inFimmelClass_def [Fintype α] (n : ℕ) (C : Finset (List α)) :
    InFimmelClass n C =
      (∃ L R : ℕ → Finset (List α), IsFimmelPartitionSeq n L R ∧ fimmelCode n L R = C) := rfl

/-- Every word in `L i ∪ R i` (`1 ≤ i ≤ n - 1`) has exact length `i`. -/
lemma length_eq_of_mem_left_union_right [Fintype α] {n : ℕ} {L R : ℕ → Finset (List α)}
    (hLR : IsFimmelPartitionSeq n L R) {i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n - 1)
    {w : List α} (hw : w ∈ L i ∪ R i) : w.length = i := by
  induction i using Nat.strong_induction_on generalizing w with
  | ind i ih =>
    rcases eq_or_lt_of_le hi1 with rfl | hi2
    · rw [hLR.2.1.1, List.mem_wordsOfLength] at hw
      exact hw
    · have himem : i ∈ Finset.Icc 2 (n - 1) := Finset.mem_Icc.mpr ⟨hi2, hin⟩
      rw [(hLR.2.2 i himem).1, Finset.mem_biUnion] at hw
      rcases hw with ⟨j, hj, hwj⟩
      rw [Finset.mem_Icc] at hj
      rw [mem_wordConcat_iff] at hwj
      rcases hwj with ⟨l, hl, r, hr, rfl⟩
      have hllen : l.length = j :=
        ih j (by omega) hj.1 (by omega) (Finset.mem_union_left _ hl)
      have hrlen : r.length = i - j :=
        ih (i - j) (by omega) (by omega) (by omega) (Finset.mem_union_right _ hr)
      rw [List.length_append, hllen, hrlen]
      omega

lemma length_eq_of_mem_left [Fintype α] {n : ℕ} {L R : ℕ → Finset (List α)}
    (hLR : IsFimmelPartitionSeq n L R) {i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n - 1)
    {w : List α} (hw : w ∈ L i) : w.length = i :=
  length_eq_of_mem_left_union_right hLR hi1 hin (Finset.mem_union_left _ hw)

lemma length_eq_of_mem_right [Fintype α] {n : ℕ} {L R : ℕ → Finset (List α)}
    (hLR : IsFimmelPartitionSeq n L R) {i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n - 1)
    {w : List α} (hw : w ∈ R i) : w.length = i :=
  length_eq_of_mem_left_union_right hLR hi1 hin (Finset.mem_union_right _ hw)

lemma disjoint_left_right [Fintype α] {n : ℕ} {L R : ℕ → Finset (List α)}
    (hLR : IsFimmelPartitionSeq n L R) {i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n - 1) :
    Disjoint (L i) (R i) := by
  rcases eq_or_lt_of_le hi1 with rfl | hi2
  · exact hLR.2.1.2.1
  · exact (hLR.2.2 i (Finset.mem_Icc.mpr ⟨hi2, hin⟩)).2

lemma length_eq_of_mem_fimmelCode [Fintype α] {n : ℕ} {L R : ℕ → Finset (List α)}
    (hLR : IsFimmelPartitionSeq n L R) {w : List α} (hw : w ∈ fimmelCode n L R) :
    w.length = n := by
  rw [mem_fimmelCode_iff] at hw
  rcases hw with ⟨i, hi, hwi⟩
  rw [Finset.mem_Icc] at hi
  rw [mem_wordConcat_iff] at hwi
  rcases hwi with ⟨l, hl, r, hr, rfl⟩
  rw [List.length_append, length_eq_of_mem_left hLR hi.1 hi.2 hl,
    length_eq_of_mem_right hLR (by omega) (by omega) hr]
  omega

/-- Proposition 3: if `x ∈ L i` and `y ∈ R j` with `1 ≤ i`, `1 ≤ j`, and
`i + j ≤ n - 1`, then `x ++ y ∈ L (i + j) ∪ R (i + j)`. -/
lemma mem_left_union_right_of_mem_concat [Fintype α] {n : ℕ} {L R : ℕ → Finset (List α)}
    (hLR : IsFimmelPartitionSeq n L R) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hij : i + j ≤ n - 1) {x y : List α} (hx : x ∈ L i) (hy : y ∈ R j) :
    x ++ y ∈ L (i + j) ∪ R (i + j) := by
  have himem : i + j ∈ Finset.Icc 2 (n - 1) := Finset.mem_Icc.mpr ⟨by omega, hij⟩
  rw [(hLR.2.2 (i + j) himem).1, Finset.mem_biUnion]
  refine ⟨i, Finset.mem_Icc.mpr ⟨hi, by omega⟩, ?_⟩
  rw [mem_wordConcat_iff]
  have hy' : y ∈ R (i + j - i) := by convert hy using 2; omega
  exact ⟨x, hx, y, hy', rfl⟩

/-- Example 2: for `n = 4` and `α = Fin 2`, two distinct partition
families `(L, R)` and `(L', R')` generate the exact same code `{[0, 0, 1, 1]}`. -/
lemma fimmelCode_non_injective_n4 :
    ∃ L R L' R' : ℕ → Finset (List (Fin 2)),
      IsFimmelPartitionSeq 4 L R ∧ IsFimmelPartitionSeq 4 L' R' ∧
      L 2 ≠ L' 2 ∧ fimmelCode 4 L R = fimmelCode 4 L' R' := by
  let L : ℕ → Finset (List (Fin 2))
    | 1 => {[0]}
    | 2 => {[0, 1]}
    | 3 => ∅
    | _ => ∅
  let R : ℕ → Finset (List (Fin 2))
    | 1 => {[1]}
    | 2 => ∅
    | 3 => {[0, 1, 1]}
    | _ => ∅
  let L' : ℕ → Finset (List (Fin 2))
    | 1 => {[0]}
    | 2 => ∅
    | 3 => {[0, 0, 1]}
    | _ => ∅
  let R' : ℕ → Finset (List (Fin 2))
    | 1 => {[1]}
    | 2 => {[0, 1]}
    | 3 => ∅
    | _ => ∅
  refine ⟨L, R, L', R', ?_, ?_, by decide, by decide⟩
  · refine ⟨by decide, ⟨by decide, by decide, by decide, by decide⟩, fun i hi ↦ ?_⟩
    rcases Finset.mem_Icc.mp hi with ⟨hi1, hi2⟩
    interval_cases i <;> decide
  · refine ⟨by decide, ⟨by decide, by decide, by decide, by decide⟩, fun i hi ↦ ?_⟩
    rcases Finset.mem_Icc.mp hi with ⟨hi1, hi2⟩
    interval_cases i <;> decide

end ConstructionSix

section PropositionZ

variable {α : Type*} [DecidableEq α]

/-- The indexed family `X_1, ..., X_{2n-1}` from Proposition 2:
`X_{2i-1} = L_i`, `X_{2i} = R_i` for `1 ≤ i ≤ n - 1`, and `X_{2n-1} = fimmelCode n L R`. -/
def fimmelLevel (n : ℕ) (L R : ℕ → Finset (List α)) (m : ℕ) : Finset (List α) :=
  if m = 2 * n - 1 then fimmelCode n L R
  else if m % 2 = 1 then L ((m + 1) / 2)
  else R (m / 2)

/-- The union `X = C ∪ ⋃_{i=1}^{n-1} (L_i ∪ R_i)` of all levels `X_1, ..., X_{2n-1}`. -/
def fimmelExtendedSet (n : ℕ) (L R : ℕ → Finset (List α)) : Finset (List α) :=
  (Finset.Icc 1 (2 * n - 1)).biUnion (fimmelLevel n L R)

lemma mem_fimmelExtendedSet_of_mem_level {n : ℕ} {L R : ℕ → Finset (List α)}
    {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ 2 * n - 1) {w : List α} (hw : w ∈ fimmelLevel n L R m) :
    w ∈ fimmelExtendedSet n L R := by
  rw [fimmelExtendedSet, Finset.mem_biUnion]
  exact ⟨m, Finset.mem_Icc.mpr ⟨hm1, hmn⟩, hw⟩

lemma length_eq_of_mem_fimmelLevel [Fintype α] {n : ℕ} {L R : ℕ → Finset (List α)}
    (hLR : IsFimmelPartitionSeq n L R) {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ 2 * n - 1)
    {w : List α} (hw : w ∈ fimmelLevel n L R m) :
    w.length = (m + 1) / 2 := by
  have hn3 := hLR.1
  unfold fimmelLevel at hw
  split_ifs at hw with htop hodd
  · rw [htop, show (2 * n - 1 + 1) / 2 = n by omega]
    exact length_eq_of_mem_fimmelCode hLR hw
  · exact length_eq_of_mem_left hLR (by omega) (by omega) hw
  · have heq : (m + 1) / 2 = m / 2 := by omega
    rw [heq]
    exact length_eq_of_mem_right hLR (by omega) (by omega) hw

lemma mem_fimmelLevel_of_mem_left [Fintype α] {n : ℕ} {L R : ℕ → Finset (List α)}
    (hLR : IsFimmelPartitionSeq n L R) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1)
    {w : List α} (hw : w ∈ L k) :
    w ∈ fimmelLevel n L R (2 * k - 1) := by
  have hn3 := hLR.1
  unfold fimmelLevel
  rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
  have heq : (2 * k - 1 + 1) / 2 = k := by omega
  rwa [heq]

lemma mem_fimmelLevel_of_mem_right [Fintype α] {n : ℕ} {L R : ℕ → Finset (List α)}
    (hLR : IsFimmelPartitionSeq n L R) {k : ℕ}
    {w : List α} (hw : w ∈ R k) :
    w ∈ fimmelLevel n L R (2 * k) := by
  have hn3 := hLR.1
  unfold fimmelLevel
  rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
  have heq : 2 * k / 2 = k := by omega
  rwa [heq]

lemma mem_fimmelExtendedSet_of_mem_left [Fintype α] {n : ℕ} {L R : ℕ → Finset (List α)}
    (hLR : IsFimmelPartitionSeq n L R) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1)
    {w : List α} (hw : w ∈ L k) :
    w ∈ fimmelExtendedSet n L R := by
  have hn3 := hLR.1
  exact mem_fimmelExtendedSet_of_mem_level (by omega) (by omega)
    (mem_fimmelLevel_of_mem_left hLR hk1 hkn hw)

lemma mem_fimmelExtendedSet_of_mem_right [Fintype α] {n : ℕ} {L R : ℕ → Finset (List α)}
    (hLR : IsFimmelPartitionSeq n L R) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1)
    {w : List α} (hw : w ∈ R k) :
    w ∈ fimmelExtendedSet n L R := by
  have hn3 := hLR.1
  exact mem_fimmelExtendedSet_of_mem_level (by omega) (by omega)
    (mem_fimmelLevel_of_mem_right hLR hw)

lemma mem_fimmelExtendedSet_of_mem_fimmelCode [Fintype α] {n : ℕ} {L R : ℕ → Finset (List α)}
    (hLR : IsFimmelPartitionSeq n L R) {w : List α} (hw : w ∈ fimmelCode n L R) :
    w ∈ fimmelExtendedSet n L R := by
  have hn3 := hLR.1
  refine mem_fimmelExtendedSet_of_mem_level (by omega) le_rfl ?_
  unfold fimmelLevel
  rwa [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

private lemma fimmelLevel_decomp [Fintype α] {n : ℕ} {L R : ℕ → Finset (List α)}
    (hLR : IsFimmelPartitionSeq n L R) {m : ℕ} (hm3 : 3 ≤ m) (hmn : m ≤ 2 * n - 1)
    {w : List α} (hw : w ∈ fimmelLevel n L R m) :
    ∃ k ∈ Finset.Icc 1 ((m + 1) / 2 - 1),
      w ∈ wordConcat (L k) (R ((m + 1) / 2 - k)) := by
  have hn3 := hLR.1
  unfold fimmelLevel at hw
  split_ifs at hw with htop hodd
  · rw [htop, show (2 * n - 1 + 1) / 2 = n by omega]
    rwa [mem_fimmelCode_iff] at hw
  · set ℓ := (m + 1) / 2
    have hℓ2 : 2 ≤ ℓ := by omega
    have hℓn : ℓ ≤ n - 1 := by omega
    have hmem := Finset.mem_union_left (R ℓ) hw
    rw [(hLR.2.2 ℓ (Finset.mem_Icc.mpr ⟨hℓ2, hℓn⟩)).1, Finset.mem_biUnion] at hmem
    exact hmem
  · set ℓ := (m + 1) / 2
    have heq : m / 2 = ℓ := by omega
    rw [heq] at hw
    have hℓ2 : 2 ≤ ℓ := by omega
    have hℓn : ℓ ≤ n - 1 := by omega
    have hmem := Finset.mem_union_right (L ℓ) hw
    rw [(hLR.2.2 ℓ (Finset.mem_Icc.mpr ⟨hℓ2, hℓn⟩)).1, Finset.mem_biUnion] at hmem
    exact hmem

/-- Proposition 2: no nonempty proper prefix of any word in
`X = fimmelExtendedSet n L R` occurs as a nonempty proper suffix of any word in `X`. -/
theorem no_proper_prefix_eq_proper_suffix_fimmelExtendedSet [Fintype α] {n : ℕ}
    {L R : ℕ → Finset (List α)} (hLR : IsFimmelPartitionSeq n L R) :
    ∀ p : ℕ, 1 ≤ p →
      ∀ w ∈ fimmelExtendedSet n L R, ∀ w' ∈ fimmelExtendedSet n L R,
        p < w.length → p < w'.length →
        ∀ u : List α, u.length = p → u <+: w → u <:+ w' → False := by
  have hn3 := hLR.1
  intro p hp
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    let P_pref (m : ℕ) : Prop :=
      1 ≤ m ∧ m ≤ 2 * n - 1 ∧
      ∃ w ∈ fimmelLevel n L R m, ∃ u : List α, u.length = p ∧ p < w.length ∧
        u <+: w ∧ ∃ w' ∈ fimmelExtendedSet n L R, p < w'.length ∧ u <:+ w'
    intro w hw w' hw' hpw hpw' u hup hpref hsuff
    have hex_pref : ∃ m, P_pref m := by
      rw [fimmelExtendedSet, Finset.mem_biUnion] at hw
      rcases hw with ⟨m, hm, hwm⟩
      rcases Finset.mem_Icc.mp hm with ⟨hm1, hmn⟩
      exact ⟨m, hm1, hmn, w, hwm, u, hup, hpw, hpref, w', hw', hpw', hsuff⟩
    classical
    let m := Nat.find hex_pref
    have hm_spec : P_pref m := Nat.find_spec hex_pref
    have hm_min : ∀ m₀ < m, ¬ P_pref m₀ := fun m₀ hm₀ ↦ Nat.find_min hex_pref hm₀
    rcases hm_spec with ⟨hm1, hmn, w₁, hw₁, u₁, hu₁p, hpw₁, hpref₁, w₂, hw₂, hpw₂, hsuff₂⟩
    have hw₁len := length_eq_of_mem_fimmelLevel hLR hm1 hmn hw₁
    have hm3 : 3 ≤ m := by omega
    rcases fimmelLevel_decomp hLR hm3 hmn hw₁ with ⟨k, hk, hwk⟩
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkℓ⟩
    rcases mem_wordConcat_iff.mp hwk with ⟨a, ha, b, hb, hw₁_eq⟩
    subst hw₁_eq
    set ℓ := (m + 1) / 2
    have halen : a.length = k := length_eq_of_mem_left hLR hk1 (by omega) ha
    have hblen : b.length = ℓ - k := length_eq_of_mem_right hLR (by omega) (by omega) hb
    have hu₁_eq_left : u₁ = a := by
      by_cases hkp : k < p
      · have hdrop_pref : u₁.drop k <+: b := by
          rcases hpref₁ with ⟨t, ht⟩
          have htake_a : (a ++ b).take k = a := by rw [← halen, List.take_left]
          have htake_u : u₁.take k = a := by
            rw [← htake_a, ← ht, List.take_append_of_le_length (by omega)]
          refine ⟨t, ?_⟩
          have h1 : (u₁.take k ++ u₁.drop k) ++ t = a ++ b := by
            rw [List.take_append_drop, ht]
          rw [htake_u, List.append_assoc] at h1
          exact List.append_cancel_left h1
        have hdrop_suff : u₁.drop k <:+ w₂ := (List.drop_suffix k u₁).trans hsuff₂
        have hb_ext : b ∈ fimmelExtendedSet n L R :=
          mem_fimmelExtendedSet_of_mem_right hLR (by omega) (by omega) hb
        exact False.elim (ih (p - k) (by omega) (by omega) b hb_ext w₂ hw₂
          (by omega) (by omega) (u₁.drop k) (by simp [hu₁p]) hdrop_pref hdrop_suff)
      · by_cases hpk : p < k
        · have hu₁_pref_a : u₁ <+: a := by
            rcases hpref₁ with ⟨t, ht⟩
            have h1 : u₁ = (a ++ b).take p := by
              rw [← hu₁p, ← ht, List.take_left]
            rw [h1, List.take_append_of_le_length (by omega)]
            exact List.take_prefix p a
          have ha_lev : a ∈ fimmelLevel n L R (2 * k - 1) :=
            mem_fimmelLevel_of_mem_left hLR hk1 (by omega) ha
          exact False.elim (hm_min (2 * k - 1) (by omega)
            ⟨by omega, by omega, a, ha_lev, u₁, hu₁p, by omega, hu₁_pref_a, w₂, hw₂, hpw₂, hsuff₂⟩)
        · have hpk_eq : p = k := by omega
          rcases hpref₁ with ⟨t, ht⟩
          have h1 : u₁ = (a ++ b).take k := by rw [← hpk_eq, ← hu₁p, ← ht, List.take_left]
          rw [h1, ← halen, List.take_left]
    have hu₁_in_R : u₁ ∈ R p := by
      have hex_suff₁ : ∃ m', 1 ≤ m' ∧ m' ≤ 2 * n - 1 ∧
          ∃ w' ∈ fimmelLevel n L R m', p < w'.length ∧ u₁ <:+ w' := by
        rw [fimmelExtendedSet, Finset.mem_biUnion] at hw₂
        rcases hw₂ with ⟨m₀, hm₀, hw₂m₀⟩
        rcases Finset.mem_Icc.mp hm₀ with ⟨hm₀1, hm₀n⟩
        exact ⟨m₀, hm₀1, hm₀n, w₂, hw₂m₀, hpw₂, hsuff₂⟩
      let m'' := Nat.find hex_suff₁
      have hm''_spec := Nat.find_spec hex_suff₁
      have hm''_min : ∀ m₀ < m'', ¬ (1 ≤ m₀ ∧ m₀ ≤ 2 * n - 1 ∧
          ∃ w' ∈ fimmelLevel n L R m₀, p < w'.length ∧ u₁ <:+ w') :=
        fun m₀ hm₀ ↦ Nat.find_min hex_suff₁ hm₀
      rcases hm''_spec with ⟨hm''1, hm''n, w₃, hw₃, hpw₃, hsuff₃⟩
      have hw₃len := length_eq_of_mem_fimmelLevel hLR hm''1 hm''n hw₃
      rcases fimmelLevel_decomp hLR (by omega) hm''n hw₃ with ⟨k'', hk'', hw₃k⟩
      rcases Finset.mem_Icc.mp hk'' with ⟨hk''1, hk''ℓ⟩
      rcases mem_wordConcat_iff.mp hw₃k with ⟨a'', ha'', b'', hb'', hw₃_eq⟩
      subst hw₃_eq
      set ℓ'' := (m'' + 1) / 2
      have ha''len : a''.length = k'' := length_eq_of_mem_left hLR hk''1 (by omega) ha''
      have hb''len : b''.length = ℓ'' - k'' := length_eq_of_mem_right hLR (by omega) (by omega) hb''
      set r'' := ℓ'' - k''
      by_cases hrp : r'' < p
      · have htake_suff : u₁.take (p - r'') <:+ a'' := by
          rcases hsuff₃ with ⟨s, hs⟩
          have hlen_s : s.length = ℓ'' - p := by
            have := congrArg List.length hs
            simp only [List.length_append, ha''len, hb''len, hu₁p] at this
            omega
          have hsplit : s ++ u₁.take (p - r'') = a'' := by
            have h1 : (s ++ u₁.take (p - r'')) ++ u₁.drop (p - r'') = a'' ++ b'' := by
              rw [List.append_assoc, List.take_append_drop, hs]
            have hlen_eq : (s ++ u₁.take (p - r'')).length = a''.length := by
              simp only [List.length_append, List.length_take, hu₁p, hlen_s, ha''len]
              omega
            exact (List.append_inj h1 hlen_eq).1
          exact ⟨s, hsplit⟩
        have htake_pref : u₁.take (p - r'') <+: a ++ b :=
          (List.take_prefix (p - r'') u₁).trans hpref₁
        have ha''_ext : a'' ∈ fimmelExtendedSet n L R :=
          mem_fimmelExtendedSet_of_mem_left hLR hk''1 (by omega) ha''
        exact False.elim (ih (p - r'') (by omega) (by omega)
          (a ++ b) (mem_fimmelExtendedSet_of_mem_level hm1 hmn hw₁) a'' ha''_ext
          (by omega) (by omega) (u₁.take (p - r'')) (by simp [hu₁p]) htake_pref htake_suff)
      · by_cases hpr : p < r''
        · have hu₁_suff_b'' : u₁ <:+ b'' := by
            rcases hsuff₃ with ⟨s, hs⟩
            have hlen_s : s.length = ℓ'' - p := by
              have := congrArg List.length hs
              simp only [List.length_append, ha''len, hb''len, hu₁p] at this
              omega
            have h1 : (a'' ++ b'').drop (ℓ'' - p) = u₁ := by
              rw [← hs, ← hlen_s, List.drop_left]
            have hle_a : a''.length ≤ ℓ'' - p := by
              simp only [List.length_append, ha''len, hb''len] at hw₃len
              omega
            rw [List.drop_append, List.drop_eq_nil_of_le hle_a, List.nil_append, ha''len] at h1
            exact h1 ▸ List.drop_suffix (ℓ'' - p - k'') b''
          have hb''_lev : b'' ∈ fimmelLevel n L R (2 * r'') :=
            mem_fimmelLevel_of_mem_right hLR hb''
          exact False.elim (hm''_min (2 * r'') (by omega)
            ⟨by omega, by omega, b'', hb''_lev, by omega, hu₁_suff_b''⟩)
        · have hpr_eq : p = r'' := by omega
          rcases hsuff₃ with ⟨s, hs⟩
          have hlen_s : s.length = k'' := by
            have := congrArg List.length hs
            simp only [List.length_append, ha''len, hb''len, hu₁p] at this
            omega
          have heq_b : u₁ = b'' := (List.append_inj hs (hlen_s.trans ha''len.symm)).2
          rw [heq_b, hpr_eq]
          exact hb''
    have hpk_eq : p = k := by rw [← halen, ← hu₁_eq_left, hu₁p]
    have hu₁_in_L : u₁ ∈ L p := by
      rw [hu₁_eq_left]
      convert ha using 2
    exact Finset.disjoint_left.mp (disjoint_left_right hLR hp (by omega)) hu₁_in_L hu₁_in_R

/-- Theorem 1: every code `C ∈ M_{q,n}` is a non-overlapping code. -/
theorem isNonOverlappingCode_fimmelCode [Fintype α] {n : ℕ} {L R : ℕ → Finset (List α)}
    (hLR : IsFimmelPartitionSeq n L R) :
    IsNonOverlappingCode n (fimmelCode n L R) := by
  refine ⟨fun c hc ↦ length_eq_of_mem_fimmelCode hLR hc, fun c₁ h₁ c₂ h₂ ↦ ?_⟩
  rw [nonOverlappingWords_iff_no_proper_prefix_suffix
    (length_eq_of_mem_fimmelCode hLR h₁) (length_eq_of_mem_fimmelCode hLR h₂)]
  intro u hu hlt
  have hpos : 0 < u.length := List.length_pos_of_ne_nil hu
  have hc₁ := mem_fimmelExtendedSet_of_mem_fimmelCode hLR h₁
  have hc₂ := mem_fimmelExtendedSet_of_mem_fimmelCode hLR h₂
  exact ⟨fun ⟨hp, hs⟩ ↦
      no_proper_prefix_eq_proper_suffix_fimmelExtendedSet hLR u.length hpos c₂ hc₂ c₁ hc₁
        (by rw [length_eq_of_mem_fimmelCode hLR h₂]; exact hlt)
        (by rw [length_eq_of_mem_fimmelCode hLR h₁]; exact hlt) u rfl hp hs,
    fun ⟨hp, hs⟩ ↦
      no_proper_prefix_eq_proper_suffix_fimmelExtendedSet hLR u.length hpos c₁ hc₁ c₂ hc₂
        (by rw [length_eq_of_mem_fimmelCode hLR h₁]; exact hlt)
        (by rw [length_eq_of_mem_fimmelCode hLR h₂]; exact hlt) u rfl hp hs⟩

/-- Corollary 1(i): `L k ∪ R k` is a non-overlapping code of length `k`
for all `1 ≤ k ≤ n - 1`. -/
theorem isNonOverlappingCode_left_union_right [Fintype α] {n : ℕ} {L R : ℕ → Finset (List α)}
    (hLR : IsFimmelPartitionSeq n L R) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    IsNonOverlappingCode k (L k ∪ R k) := by
  refine ⟨fun c hc ↦ length_eq_of_mem_left_union_right hLR hk1 hkn hc, fun c₁ h₁ c₂ h₂ ↦ ?_⟩
  have hc₁ : c₁ ∈ fimmelExtendedSet n L R := by
    rcases Finset.mem_union.mp h₁ with h1L | h1R
    · exact mem_fimmelExtendedSet_of_mem_left hLR hk1 hkn h1L
    · exact mem_fimmelExtendedSet_of_mem_right hLR hk1 hkn h1R
  have hc₂ : c₂ ∈ fimmelExtendedSet n L R := by
    rcases Finset.mem_union.mp h₂ with h2L | h2R
    · exact mem_fimmelExtendedSet_of_mem_left hLR hk1 hkn h2L
    · exact mem_fimmelExtendedSet_of_mem_right hLR hk1 hkn h2R
  rw [nonOverlappingWords_iff_no_proper_prefix_suffix
    (length_eq_of_mem_left_union_right hLR hk1 hkn h₁)
    (length_eq_of_mem_left_union_right hLR hk1 hkn h₂)]
  intro u hu hlt
  have hpos : 0 < u.length := List.length_pos_of_ne_nil hu
  exact ⟨fun ⟨hp, hs⟩ ↦
      no_proper_prefix_eq_proper_suffix_fimmelExtendedSet hLR u.length hpos c₂ hc₂ c₁ hc₁
        (by rw [length_eq_of_mem_left_union_right hLR hk1 hkn h₂]; exact hlt)
        (by rw [length_eq_of_mem_left_union_right hLR hk1 hkn h₁]; exact hlt) u rfl hp hs,
    fun ⟨hp, hs⟩ ↦
      no_proper_prefix_eq_proper_suffix_fimmelExtendedSet hLR u.length hpos c₁ hc₁ c₂ hc₂
        (by rw [length_eq_of_mem_left_union_right hLR hk1 hkn h₁]; exact hlt)
        (by rw [length_eq_of_mem_left_union_right hLR hk1 hkn h₂]; exact hlt) u rfl hp hs⟩

/-- Corollary 1(ii): if `w ∈ L k ∪ R k` for `1 < k ≤ n - 1`, then its
first letter lies in `L 1` and its last letter lies in `R 1`. -/
theorem first_mem_left_one_and_last_mem_right_one [Fintype α] {n : ℕ} {L R : ℕ → Finset (List α)}
    (hLR : IsFimmelPartitionSeq n L R) {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n - 1)
    {w : List α} (hw : w ∈ L k ∪ R k) :
    [w[0]'(by rw [length_eq_of_mem_left_union_right hLR (by omega) hkn hw]; omega)] ∈ L 1 ∧
    [w[k - 1]'(by rw [length_eq_of_mem_left_union_right hLR (by omega) hkn hw]; omega)] ∈ R 1 := by
  induction k using Nat.strong_induction_on generalizing w with
  | ind k ih =>
    rw [(hLR.2.2 k (Finset.mem_Icc.mpr ⟨hk2, hkn⟩)).1, Finset.mem_biUnion] at hw
    rcases hw with ⟨j, hj, hwj⟩
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjk⟩
    rcases mem_wordConcat_iff.mp hwj with ⟨a, ha, b, hb, rfl⟩
    have halen : a.length = j := length_eq_of_mem_left hLR hj1 (by omega) ha
    have hblen : b.length = k - j := length_eq_of_mem_right hLR (by omega) (by omega) hb
    refine ⟨?_, ?_⟩
    · have h0 : (a ++ b)[0]'(by simp [halen, hblen]; omega) = a[0]'(by omega) :=
        List.getElem_append_left (by omega)
      simp only [h0]
      rcases eq_or_lt_of_le hj1 with rfl | hj2
      · have heq : [a[0]'(by omega)] = a := by
          cases a with
          | nil => simp at halen
          | cons x xs =>
            simp only [List.length_cons] at halen
            have : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
            subst this; rfl
        rwa [heq]
      · exact (ih j (by omega) hj2 (by omega) (Finset.mem_union_left _ ha)).1
    · have hlast : (a ++ b)[k - 1]'(by simp [halen, hblen]; omega) =
          b[k - j - 1]'(by omega) := by
        rw [List.getElem_append_right (by omega)]
        congr 1; omega
      simp only [hlast]
      rcases eq_or_lt_of_le (show 1 ≤ k - j by omega) with hkj1 | hkj2
      · have heq : [b[k - j - 1]'(by omega)] = b := by
          cases b with
          | nil => simp at hblen; omega
          | cons x xs =>
            simp only [List.length_cons] at hblen
            have : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
            subst this
            have hidx : k - j - 1 = 0 := by omega
            simp [hidx]
        rw [heq]
        convert hb using 2
      · exact (ih (k - j) (by omega) hkj2 (by omega) (Finset.mem_union_right _ hb)).2

end PropositionZ

section DecompositionAndSize

variable {α : Type*} [DecidableEq α]

/-- Tagged word decomposition state representing `{p_k(w)}_{k ≥ 0}` from Definition 8:
each pair `(isLeft, seg)` records a label `l` (`true`) or `r` (`false`) together with its
corresponding subword `seg` of `w`. -/
def ValidDecomp (n : ℕ) (L R : ℕ → Finset (List α)) (d : List (Bool × List α)) : Prop :=
  ∀ p ∈ d, 1 ≤ p.2.length ∧ p.2.length ≤ n - 1 ∧
    (if p.1 then p.2 ∈ L p.2.length else p.2 ∈ R p.2.length)

/-- Initial decomposition `p_0(w)` of a word `w` into single letters tagged by `L_1` vs `R_1`. -/
def initDecomp (L : ℕ → Finset (List α)) (w : List α) : List (Bool × List α) :=
  w.map (fun a ↦ (decide ([a] ∈ L 1), [a]))

lemma initDecomp_def (L : ℕ → Finset (List α)) (w : List α) :
    initDecomp L w = w.map (fun a ↦ (decide ([a] ∈ L 1), [a])) := rfl

@[simp] lemma initDecomp_nil (L : ℕ → Finset (List α)) :
    initDecomp L [] = [] := rfl

@[simp] lemma initDecomp_cons (L : ℕ → Finset (List α)) (a : α) (ws : List α) :
    initDecomp L (a :: ws) = (decide ([a] ∈ L 1), [a]) :: initDecomp L ws := rfl

/-- One reduction step `p_k(w) ↦ p_{k+1}(w)` replacing adjacent `(l, u), (r, v)` pairs by
`(l, u ++ v)` when `u ++ v ∈ L_{u.length + v.length}` and `(r, u ++ v)` otherwise. -/
def decompStep (L : ℕ → Finset (List α)) :
    List (Bool × List α) → List (Bool × List α)
  | [] => []
  | [p] => [p]
  | (true, u) :: (false, v) :: rest =>
      (decide ((u ++ v) ∈ L (u.length + v.length)), u ++ v) :: decompStep L rest
  | p :: q :: rest => p :: decompStep L (q :: rest)

@[simp] lemma decompStep_nil (L : ℕ → Finset (List α)) :
    decompStep L [] = [] := rfl

@[simp] lemma decompStep_singleton (L : ℕ → Finset (List α)) (p : Bool × List α) :
    decompStep L [p] = [p] := rfl

@[simp] lemma decompStep_cons_true_false (L : ℕ → Finset (List α)) (u v : List α)
    (rest : List (Bool × List α)) :
    decompStep L ((true, u) :: (false, v) :: rest) =
      (decide ((u ++ v) ∈ L (u.length + v.length)), u ++ v) :: decompStep L rest := rfl

@[simp] lemma decompStep_cons_true_true (L : ℕ → Finset (List α)) (u v : List α)
    (rest : List (Bool × List α)) :
    decompStep L ((true, u) :: (true, v) :: rest) =
      (true, u) :: decompStep L ((true, v) :: rest) := rfl

@[simp] lemma decompStep_cons_false_cons (L : ℕ → Finset (List α)) (u : List α)
    (q : Bool × List α) (rest : List (Bool × List α)) :
    decompStep L ((false, u) :: q :: rest) =
      (false, u) :: decompStep L (q :: rest) := by
  rcases q with ⟨bq, v⟩; cases bq <;> rfl

lemma decompStep_def (L : ℕ → Finset (List α)) (d : List (Bool × List α)) :
    decompStep L d =
      match d with
      | [] => []
      | [p] => [p]
      | (true, u) :: (false, v) :: rest =>
          (decide ((u ++ v) ∈ L (u.length + v.length)), u ++ v) :: decompStep L rest
      | p :: q :: rest => p :: decompStep L (q :: rest) := by
  cases d with
  | nil => rfl
  | cons p rest =>
      cases rest with
      | nil => rfl
      | cons q rest' =>
          rcases p with ⟨bp, u⟩
          rcases q with ⟨bq, v⟩
          cases bp <;> cases bq <;> rfl

/-- Iterated decomposition `p_k(w)` after `k` reduction steps. -/
def decompIter (L : ℕ → Finset (List α)) (w : List α) : ℕ → List (Bool × List α)
  | 0 => initDecomp L w
  | k + 1 => decompStep L (decompIter L w k)

@[simp] lemma decompIter_zero (L : ℕ → Finset (List α)) (w : List α) :
    decompIter L w 0 = initDecomp L w := rfl

@[simp] lemma decompIter_succ (L : ℕ → Finset (List α)) (w : List α) (k : ℕ) :
    decompIter L w (k + 1) = decompStep L (decompIter L w k) := rfl

lemma decompIter_def (L : ℕ → Finset (List α)) (w : List α) (k : ℕ) :
    decompIter L w k =
      match k with
      | 0 => initDecomp L w
      | m + 1 => decompStep L (decompIter L w m) := by
  cases k <;> rfl

lemma flatMap_initDecomp (L : ℕ → Finset (List α)) (w : List α) :
    (initDecomp L w).flatMap Prod.snd = w := by
  induction w with
  | nil => rfl
  | cons a ws ih =>
      simp only [initDecomp, List.map_cons, List.flatMap_cons, List.singleton_append]
      exact congrArg (a :: ·) ih

lemma flatMap_decompStep (L : ℕ → Finset (List α)) (d : List (Bool × List α)) :
    (decompStep L d).flatMap Prod.snd = d.flatMap Prod.snd := by
  match d with
  | [] => rfl
  | [p] => rfl
  | (true, u) :: (false, v) :: rest =>
      simp only [decompStep, List.flatMap_cons, List.append_assoc]
      rw [flatMap_decompStep L rest]
  | (true, u) :: (true, v) :: rest =>
      simp only [decompStep, List.flatMap_cons]
      have ih := flatMap_decompStep L ((true, v) :: rest)
      simpa only [List.flatMap_cons, List.append_assoc] using congrArg (u ++ ·) ih
  | (false, u) :: q :: rest =>
      simp only [decompStep, List.flatMap_cons]
      have ih := flatMap_decompStep L (q :: rest)
      simpa only [List.flatMap_cons, List.append_assoc] using congrArg (u ++ ·) ih

lemma validDecomp_initDecomp [Fintype α] {n : ℕ} {L R : ℕ → Finset (List α)}
    (hLR : IsFimmelPartitionSeq n L R) {w : List α} :
    ValidDecomp n L R (initDecomp L w) := by
  have hn3 := hLR.1
  intro p hp
  simp only [initDecomp, List.mem_map] at hp
  rcases hp with ⟨a, _, rfl⟩
  refine ⟨le_rfl, by simp; omega, ?_⟩
  simp only [List.length_singleton, decide_eq_true_eq]
  split_ifs with hL1
  · exact hL1
  · have ha : [a] ∈ List.wordsOfLength α 1 := List.mem_wordsOfLength.mpr rfl
    rw [← hLR.2.1.1, Finset.mem_union] at ha
    exact ha.resolve_left hL1

lemma validDecomp_decompStep [Fintype α] {n : ℕ} {L R : ℕ → Finset (List α)}
    (hLR : IsFimmelPartitionSeq n L R) {d : List (Bool × List α)}
    (hd : ValidDecomp n L R d) (hlen : (d.flatMap Prod.snd).length ≤ n)
    (h3 : 3 ≤ d.length) :
    ValidDecomp n L R (decompStep L d) := by
  match d with
  | [] => simp at h3
  | [p] => simp at h3
  | (true, u) :: (false, v) :: rest =>
      have hn3 := hLR.1
      have hu := hd (true, u) (by simp)
      have hv := hd (false, v) (by simp)
      simp only [ite_true, Bool.false_eq_true, ite_false] at hu hv
      have hflat_len : u.length + v.length + (rest.flatMap Prod.snd).length ≤ n := by
        simpa only [List.flatMap_cons, List.length_append, Nat.add_assoc] using hlen
      have hrest_pos : 1 ≤ (rest.flatMap Prod.snd).length := by
        cases rest with
        | nil => simp at h3
        | cons r0 rs0 =>
            have hr0 := hd r0 (by simp)
            simp only [List.flatMap_cons, List.length_append]
            omega
      have huv_len : (u ++ v).length ≤ n - 1 := by
        simp only [List.length_append]
        omega
      have huv_mem : u ++ v ∈ L (u.length + v.length) ∪ R (u.length + v.length) :=
        mem_left_union_right_of_mem_concat hLR hu.1 hv.1 (by simpa using huv_len) hu.2.2 hv.2.2
      have hrest : ValidDecomp n L R (decompStep L rest) := by
        cases rest with
        | nil => simp at h3
        | cons r0 rs0 =>
            cases rs0 with
            | nil =>
                intro p hp
                simp only [decompStep, List.mem_singleton] at hp
                rcases hp with rfl
                exact hd _ (by simp)
            | cons r1 rs1 =>
                cases rs1 with
                | nil =>
                    intro p hp
                    have hp_mem : p ∈ decompStep L [r0, r1] := hp
                    rcases r0 with ⟨b0, u0⟩
                    rcases r1 with ⟨b1, u1⟩
                    cases b0 <;> cases b1
                    · simp only [decompStep, List.mem_cons, List.not_mem_nil, or_false] at hp_mem
                      rcases hp_mem with rfl | rfl <;> exact hd _ (by simp)
                    · simp only [decompStep, List.mem_cons, List.not_mem_nil, or_false] at hp_mem
                      rcases hp_mem with rfl | rfl <;> exact hd _ (by simp)
                    · simp only [decompStep, List.mem_singleton] at hp_mem
                      subst hp_mem
                      have h0 := hd (true, u0) (by simp)
                      have h1 := hd (false, u1) (by simp)
                      simp only [ite_true, Bool.false_eq_true, ite_false] at h0 h1
                      have hu01_len : (u0 ++ u1).length ≤ n - 1 := by
                        simp only [List.flatMap_cons, List.length_append] at hflat_len ⊢
                        omega
                      have hu01_mem := mem_left_union_right_of_mem_concat hLR h0.1 h1.1
                        (by simpa using hu01_len) h0.2.2 h1.2.2
                      refine ⟨by simp; omega, hu01_len, ?_⟩
                      simp only [List.length_append, decide_eq_true_eq]
                      split_ifs with hL
                      · exact hL
                      · exact (Finset.mem_union.mp hu01_mem).resolve_left hL
                    · simp only [decompStep, List.mem_cons, List.not_mem_nil, or_false] at hp_mem
                      rcases hp_mem with rfl | rfl <;> exact hd _ (by simp)
                | cons r2 rs2 =>
                    exact validDecomp_decompStep hLR (fun p hp ↦ hd p (by simp [hp]))
                      (by omega) (by simp)
      intro p hp
      simp only [decompStep, List.mem_cons] at hp
      rcases hp with rfl | hp
      · refine ⟨by simp; omega, huv_len, ?_⟩
        simp only [List.length_append, decide_eq_true_eq]
        split_ifs with hL
        · exact hL
        · exact (Finset.mem_union.mp huv_mem).resolve_left hL
      · exact hrest p hp
  | (true, u) :: (true, v) :: rest =>
      have hrest_len : (((true, v) :: rest).flatMap Prod.snd).length ≤ n := by
        simp only [List.flatMap_cons, List.length_append] at hlen ⊢
        omega
      have hrest : ValidDecomp n L R (decompStep L ((true, v) :: rest)) := by
        cases rest with
        | nil =>
            intro p hp
            simp only [decompStep, List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl
            exact hd _ (by simp)
        | cons r0 rs0 =>
            cases rs0 with
            | nil =>
                intro p hp
                have hp_mem : p ∈ decompStep L [(true, v), r0] := hp
                rcases r0 with ⟨b0, u0⟩
                cases b0
                · simp only [decompStep, List.mem_singleton] at hp_mem
                  subst hp_mem
                  have hu := hd (true, u) (by simp)
                  have h0 := hd (true, v) (by simp)
                  have h1 := hd (false, u0) (by simp)
                  simp only [ite_true, Bool.false_eq_true, ite_false] at hu h0 h1
                  have hlen_sum : u.length + v.length + u0.length ≤ n := by
                    simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
                      List.length_append, Nat.add_assoc] using hlen
                  have hvu_len : (v ++ u0).length ≤ n - 1 := by
                    simp only [List.length_append]
                    omega
                  have hvu_mem := mem_left_union_right_of_mem_concat hLR h0.1 h1.1
                    (by simpa using hvu_len) h0.2.2 h1.2.2
                  refine ⟨by simp; omega, hvu_len, ?_⟩
                  simp only [List.length_append, decide_eq_true_eq]
                  split_ifs with hL
                  · exact hL
                  · exact (Finset.mem_union.mp hvu_mem).resolve_left hL
                · simp only [decompStep, List.mem_cons, List.not_mem_nil, or_false] at hp_mem
                  rcases hp_mem with rfl | rfl
                  · exact hd _ (by simp)
                  · exact hd _ (by simp)
            | cons r1 rs1 =>
                exact validDecomp_decompStep hLR
                  (fun p hp ↦ hd p (by simp [hp])) hrest_len (by simp)
      intro p hp
      simp only [decompStep, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact hd _ (by simp)
      · exact hrest p hp
  | (false, u) :: q :: rest =>
      have hrest_len : ((q :: rest).flatMap Prod.snd).length ≤ n := by
        simp only [List.flatMap_cons, List.length_append] at hlen ⊢
        omega
      have hrest : ValidDecomp n L R (decompStep L (q :: rest)) := by
        cases rest with
        | nil =>
            intro p hp
            simp only [decompStep, List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl
            exact hd _ (by simp)
        | cons r0 rs0 =>
            cases rs0 with
            | nil =>
                intro p hp
                have hp_mem : p ∈ decompStep L [q, r0] := hp
                rcases q with ⟨bq, uq⟩
                rcases r0 with ⟨b0, u0⟩
                cases bq <;> cases b0
                · simp only [decompStep, List.mem_cons, List.not_mem_nil, or_false] at hp_mem
                  rcases hp_mem with rfl | rfl <;> exact hd _ (by simp)
                · simp only [decompStep, List.mem_cons, List.not_mem_nil, or_false] at hp_mem
                  rcases hp_mem with rfl | rfl <;> exact hd _ (by simp)
                · simp only [decompStep, List.mem_singleton] at hp_mem
                  subst hp_mem
                  have hu := hd (false, u) (by simp)
                  have h0 := hd (true, uq) (by simp)
                  have h1 := hd (false, u0) (by simp)
                  simp only [ite_true, Bool.false_eq_true, ite_false] at hu h0 h1
                  have hlen_sum : u.length + uq.length + u0.length ≤ n := by
                    simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
                      List.length_append, Nat.add_assoc] using hlen
                  have hqu_len : (uq ++ u0).length ≤ n - 1 := by
                    simp only [List.length_append]
                    omega
                  have hqu_mem := mem_left_union_right_of_mem_concat hLR h0.1 h1.1
                    (by simpa using hqu_len) h0.2.2 h1.2.2
                  refine ⟨by simp; omega, hqu_len, ?_⟩
                  simp only [List.length_append, decide_eq_true_eq]
                  split_ifs with hL
                  · exact hL
                  · exact (Finset.mem_union.mp hqu_mem).resolve_left hL
                · simp only [decompStep, List.mem_cons, List.not_mem_nil, or_false] at hp_mem
                  rcases hp_mem with rfl | rfl
                  · exact hd _ (by simp)
                  · exact hd _ (by simp)
            | cons r1 rs1 =>
                exact validDecomp_decompStep hLR
                  (fun p hp ↦ hd p (by simp [hp])) hrest_len (by simp)
      intro p hp
      simp only [decompStep, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact hd _ (by simp)
      · exact hrest p hp

private lemma length_decompStep_le (L : ℕ → Finset (List α)) :
    ∀ (r : List (Bool × List α)), (decompStep L r).length ≤ r.length
  | [] => by simp [decompStep]
  | [_] => by simp [decompStep]
  | (true, _) :: (false, _) :: rest => by
      simp only [decompStep, List.length_cons]
      have := length_decompStep_le L rest
      omega
  | (true, _) :: (true, v) :: rest => by
      simp only [decompStep, List.length_cons]
      have := length_decompStep_le L ((true, v) :: rest)
      simp only [List.length_cons] at this
      omega
  | (false, _) :: q :: rest => by
      simp only [decompStep, List.length_cons]
      have := length_decompStep_le L (q :: rest)
      simp only [List.length_cons] at this
      omega

/-- Any list of `Bool × List α` of length `≥ 3` starting with `true` and ending with `false`
contains an adjacent `(true, u), (false, v)` pair, so `decompStep` strictly decreases length. -/
private lemma length_decompStep_lt (L : ℕ → Finset (List α)) :
    ∀ (d : List (Bool × List α)), 3 ≤ d.length →
      (∃ u rest, d = (true, u) :: rest) →
      (∃ pre v, d = pre ++ [(false, v)]) →
      (decompStep L d).length < d.length
  | [], hlen, _, _ => by simp at hlen
  | [_], hlen, _, _ => by simp at hlen
  | [_, _], hlen, _, _ => by simp at hlen
  | (true, u) :: (false, v) :: rest, _, _, _ => by
      simp only [decompStep, List.length_cons]
      have hle := length_decompStep_le L rest
      omega
  | (true, u) :: (true, v) :: rest, hlen, _, hsuff => by
      simp only [decompStep, List.length_cons]
      rcases hsuff with ⟨pre, w', hpre⟩
      cases pre with
      | nil => simp at hpre
      | cons x xs =>
          simp only [List.cons_append, List.cons.injEq] at hpre
          rcases hpre with ⟨_, hrest_eq⟩
          cases xs with
          | nil => simp at hrest_eq
          | cons y ys =>
              cases ys with
              | nil =>
                  simp only [List.cons_append, List.nil_append, List.cons.injEq] at hrest_eq
                  rcases hrest_eq with ⟨_, rfl⟩
                  simp [decompStep]
              | cons z zs =>
                  have hlen_eq := congrArg List.length hrest_eq
                  simp only [List.length_cons, List.length_append] at hlen_eq
                  have hlen' : 3 ≤ ((true, v) :: rest).length := by
                    simp only [List.length_cons]
                    omega
                  have hsub := length_decompStep_lt L ((true, v) :: rest) hlen'
                    ⟨v, rest, rfl⟩ ⟨y :: z :: zs, w', hrest_eq⟩
                  simp only [List.length_cons] at hsub ⊢
                  omega
  | (false, _) :: _ :: _, _, ⟨_, _, hpref⟩, _ => by simp at hpref

/-- Helper: extending any word `z ∈ R m` (`1 ≤ m ≤ n - 1`) on the left by `L 1` lands in
`fimmelExtendedSet n L R` with length `m + 1`. -/
private lemma prepend_left_one_mem_fimmelExtendedSet [Fintype α] {n : ℕ}
    {L R : ℕ → Finset (List α)} (hLR : IsFimmelPartitionSeq n L R)
    {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n - 1) {z : List α} (hz : z ∈ R m) :
    ∃ x ∈ L 1, x ++ z ∈ fimmelExtendedSet n L R := by
  have hn3 := hLR.1
  obtain ⟨x, hx⟩ := hLR.2.1.2.2.1
  refine ⟨x, hx, ?_⟩
  by_cases htop : m = n - 1
  · subst htop
    refine mem_fimmelExtendedSet_of_mem_fimmelCode hLR ?_
    rw [mem_fimmelCode_iff]
    refine ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, ?_⟩
    rw [mem_wordConcat_iff]
    exact ⟨x, hx, z, hz, rfl⟩
  · have hmem : x ++ z ∈ L (1 + m) ∪ R (1 + m) :=
      mem_left_union_right_of_mem_concat hLR le_rfl hm1 (by omega) hx hz
    rcases Finset.mem_union.mp hmem with hL | hR
    · exact mem_fimmelExtendedSet_of_mem_left hLR (by omega) (by omega) hL
    · exact mem_fimmelExtendedSet_of_mem_right hLR (by omega) (by omega) hR

/-- Helper: extending any word `z ∈ L m` (`1 ≤ m ≤ n - 1`) on the right by `R 1` lands in
`fimmelExtendedSet n L R` with length `m + 1`. -/
private lemma append_right_one_mem_fimmelExtendedSet [Fintype α] {n : ℕ}
    {L R : ℕ → Finset (List α)} (hLR : IsFimmelPartitionSeq n L R)
    {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n - 1) {z : List α} (hz : z ∈ L m) :
    ∃ y ∈ R 1, z ++ y ∈ fimmelExtendedSet n L R := by
  have hn3 := hLR.1
  obtain ⟨y, hy⟩ := hLR.2.1.2.2.2
  refine ⟨y, hy, ?_⟩
  by_cases htop : m = n - 1
  · subst htop
    refine mem_fimmelExtendedSet_of_mem_fimmelCode hLR ?_
    rw [mem_fimmelCode_iff]
    refine ⟨n - 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, ?_⟩
    rw [mem_wordConcat_iff]
    have hy' : y ∈ R (n - (n - 1)) := by convert hy using 2; omega
    exact ⟨z, hz, y, hy', rfl⟩
  · have hmem : z ++ y ∈ L (m + 1) ∪ R (m + 1) :=
      mem_left_union_right_of_mem_concat hLR hm1 le_rfl (by omega) hz hy
    rcases Finset.mem_union.mp hmem with hL | hR
    · exact mem_fimmelExtendedSet_of_mem_left hLR (by omega) (by omega) hL
    · exact mem_fimmelExtendedSet_of_mem_right hLR (by omega) (by omega) hR

/-- Leading `true` is preserved by `decompStep` for any valid decomposition of length `≥ 3`
whose flattened word belongs to `fimmelExtendedSet n L R`. -/
private lemma decompStep_preserves_head [Fintype α] {n : ℕ} {L R : ℕ → Finset (List α)}
    (hLR : IsFimmelPartitionSeq n L R) {d : List (Bool × List α)}
    (hd : ValidDecomp n L R d) (hlen : (d.flatMap Prod.snd).length ≤ n)
    (hext : d.flatMap Prod.snd ∈ fimmelExtendedSet n L R)
    (hpref : ∃ u rest, d = (true, u) :: rest) (h3 : 3 ≤ d.length) :
    ∃ u' rest', decompStep L d = (true, u') :: rest' := by
  have hd_step := validDecomp_decompStep hLR hd hlen h3
  rcases hpref with ⟨u, rest, rfl⟩
  cases rest with
  | nil => simp at h3
  | cons q rest' =>
      rcases q with ⟨bq, v⟩
      cases bq
      · simp only [decompStep]
        refine ⟨u ++ v, decompStep L rest', ?_⟩
        congr 2
        rw [decide_eq_true_iff]
        by_contra hnotL
        have hp0 := hd_step (decide ((u ++ v) ∈ L (u.length + v.length)), u ++ v)
          (by simp [decompStep])
        simp only [List.length_append, hnotL, decide_false, Bool.false_eq_true, ↓reduceIte]
          at hp0
        have hu0 := hd (true, u) (by simp)
        have hv0 := hd (false, v) (by simp)
        simp only [ite_true, Bool.false_eq_true, ite_false] at hu0 hv0
        have hrest_pos : 1 ≤ (rest'.flatMap Prod.snd).length := by
          cases rest' with
          | nil => simp at h3
          | cons r0 rs0 =>
              have hr0 := hd r0 (by simp)
              simp only [List.flatMap_cons, List.length_append]
              omega
        have huv_lt_flat : (u ++ v).length <
            (((true, u) :: (false, v) :: rest').flatMap Prod.snd).length := by
          simp only [List.flatMap_cons, List.length_append]
          omega
        obtain ⟨x, hx, hxz⟩ := prepend_left_one_mem_fimmelExtendedSet hLR hp0.1 hp0.2.1 hp0.2.2
        have hxlen : x.length = 1 := length_eq_of_mem_left hLR le_rfl (by have := hLR.1; omega) hx
        have huv_pref_flat : u ++ v <+:
            ((true, u) :: (false, v) :: rest').flatMap Prod.snd := by
          simp only [List.flatMap_cons, ← List.append_assoc]
          exact List.prefix_append (u ++ v) (rest'.flatMap Prod.snd)
        exact no_proper_prefix_eq_proper_suffix_fimmelExtendedSet hLR (u ++ v).length
          (by simp; omega) (((true, u) :: (false, v) :: rest').flatMap Prod.snd) hext
          (x ++ (u ++ v)) hxz huv_lt_flat (by simp [hxlen])
          (u ++ v) rfl huv_pref_flat (List.suffix_append x (u ++ v))
      · simp only [decompStep]
        exact ⟨u, decompStep L ((true, v) :: rest'), rfl⟩

/-- Structural dichotomy for the last element of `decompStep L d₀` when `d₀` ends in `(false, v)`:
either `decompStep L d₀` ends in some `(false, v')`, or `d₀ = a ++ [(true, u), (false, v)]` with
`u ++ v ∈ L (u.length + v.length)`. -/
private lemma decompStep_last_dichotomy (L : ℕ → Finset (List α)) :
    ∀ (d₀ : List (Bool × List α)), (∃ pre v, d₀ = pre ++ [(false, v)]) →
      (∃ pre' v', decompStep L d₀ = pre' ++ [(false, v')]) ∨
      (∃ a u v, d₀ = a ++ [(true, u), (false, v)] ∧
        u ++ v ∈ L (u.length + v.length))
  | [], ⟨pre, v, hpre⟩ => by cases pre <;> simp at hpre
  | [p], ⟨pre, v, hpre⟩ => by
      cases pre with
      | nil =>
          simp only [List.nil_append, List.cons.injEq] at hpre
          rcases hpre with ⟨rfl, _⟩
          exact Or.inl ⟨[], v, rfl⟩
      | cons x xs => cases xs <;> simp at hpre
  | (true, u) :: (false, v) :: [], _ => by
      by_cases hL : u ++ v ∈ L (u.length + v.length)
      · exact Or.inr ⟨[], u, v, rfl, hL⟩
      · refine Or.inl ⟨[], u ++ v, ?_⟩
        simp [decompStep, hL]
  | (true, u) :: (false, v) :: z :: rest, hsuff => by
      have hsuff' : ∃ pre' w', z :: rest = pre' ++ [(false, w')] := by
        rcases hsuff with ⟨pre, w', hpre⟩
        cases pre with
        | nil => simp at hpre
        | cons x₁ xs₁ =>
            cases xs₁ with
            | nil => simp at hpre
            | cons x₂ xs₂ =>
                simp only [List.cons_append, List.cons.injEq] at hpre
                exact ⟨xs₂, w', hpre.2.2⟩
      rcases decompStep_last_dichotomy L (z :: rest) hsuff' with
        ⟨pre', v', hstep⟩ | ⟨a, u', v', heq, hL⟩
      · refine Or.inl ⟨(decide ((u ++ v) ∈ L (u.length + v.length)), u ++ v) :: pre', v', ?_⟩
        simp only [decompStep, hstep, List.cons_append]
      · refine Or.inr ⟨(true, u) :: (false, v) :: a, u', v', ?_, hL⟩
        simp [heq]
  | (true, u) :: (true, v) :: rest, hsuff => by
      have hsuff' : ∃ pre' w', (true, v) :: rest = pre' ++ [(false, w')] := by
        rcases hsuff with ⟨pre, w', hpre⟩
        cases pre with
        | nil => simp at hpre
        | cons x xs =>
            simp only [List.cons_append, List.cons.injEq] at hpre
            exact ⟨xs, w', hpre.2⟩
      rcases decompStep_last_dichotomy L ((true, v) :: rest) hsuff' with
        ⟨pre', v', hstep⟩ | ⟨a, u', v', heq, hL⟩
      · refine Or.inl ⟨(true, u) :: pre', v', ?_⟩
        simp only [decompStep, hstep, List.cons_append]
      · refine Or.inr ⟨(true, u) :: a, u', v', ?_, hL⟩
        simp [heq]
  | (false, u) :: q :: rest, hsuff => by
      have hsuff' : ∃ pre' w', q :: rest = pre' ++ [(false, w')] := by
        rcases hsuff with ⟨pre, w', hpre⟩
        cases pre with
        | nil => simp at hpre
        | cons x xs =>
            simp only [List.cons_append, List.cons.injEq] at hpre
            exact ⟨xs, w', hpre.2⟩
      rcases decompStep_last_dichotomy L (q :: rest) hsuff' with
        ⟨pre', v', hstep⟩ | ⟨a, u', v', heq, hL⟩
      · refine Or.inl ⟨(false, u) :: pre', v', ?_⟩
        simp only [decompStep, hstep, List.cons_append]
      · refine Or.inr ⟨(false, u) :: a, u', v', ?_, hL⟩
        simp [heq]

/-- Trailing `false` is preserved by `decompStep` for any valid decomposition of length `≥ 3`
whose flattened word belongs to `fimmelExtendedSet n L R`. -/
private lemma decompStep_preserves_last [Fintype α] {n : ℕ} {L R : ℕ → Finset (List α)}
    (hLR : IsFimmelPartitionSeq n L R) {d : List (Bool × List α)}
    (hd : ValidDecomp n L R d) (hlen : (d.flatMap Prod.snd).length ≤ n)
    (hext : d.flatMap Prod.snd ∈ fimmelExtendedSet n L R)
    (hsuff : ∃ pre v, d = pre ++ [(false, v)]) (h3 : 3 ≤ d.length) :
    ∃ pre' v', decompStep L d = pre' ++ [(false, v')] := by
  rcases decompStep_last_dichotomy L d hsuff with hok | ⟨a, u, v, heq, hL⟩
  · exact hok
  · exfalso
    have ha_ne : a ≠ [] := by
      rintro rfl
      rw [heq] at h3
      simp at h3
    have ha_pos : 1 ≤ (a.flatMap Prod.snd).length := by
      cases a with
      | nil => exact absurd rfl ha_ne
      | cons a0 as0 =>
          have ha0 := hd a0 (by simp [heq])
          simp only [List.flatMap_cons, List.length_append]
          omega
    have hu := hd (true, u) (by simp [heq])
    have hv := hd (false, v) (by simp [heq])
    simp only [ite_true, Bool.false_eq_true, ite_false] at hu hv
    have hflat_eq : d.flatMap Prod.snd = a.flatMap Prod.snd ++ (u ++ v) := by
      rw [heq, List.flatMap_append]
      simp
    have hn3 := hLR.1
    have huv_len : (u ++ v).length ≤ n - 1 := by
      rw [hflat_eq, List.length_append] at hlen
      omega
    have huv_pos : 1 ≤ (u ++ v).length := by simp; omega
    have huvm : (u ++ v) ∈ L (u ++ v).length := by simpa only [List.length_append] using hL
    obtain ⟨y, hy, hzy⟩ := append_right_one_mem_fimmelExtendedSet hLR huv_pos huv_len huvm
    have hylen : y.length = 1 := length_eq_of_mem_right hLR le_rfl (by have := hLR.1; omega) hy
    have huv_lt : (u ++ v).length < (d.flatMap Prod.snd).length := by
      rw [hflat_eq]
      simp only [List.length_append]
      omega
    have huv_suff : u ++ v <:+ d.flatMap Prod.snd := by
      rw [hflat_eq]
      exact List.suffix_append _ _
    exact no_proper_prefix_eq_proper_suffix_fimmelExtendedSet hLR (u ++ v).length huv_pos
      ((u ++ v) ++ y) hzy (d.flatMap Prod.snd) hext
      (by simp [hylen]) huv_lt (u ++ v) rfl (List.prefix_append _ _) huv_suff

/-- Proposition 4 & Corollary 2: for any word
`w ∈ fimmelExtendedSet n L R` of length `2 ≤ w.length ≤ n` whose first letter lies in `L 1` and
last letter lies in `R 1`, the decomposition sequence `{p_k(w)}_{k ≥ 0}` terminates in at most
`w.length` steps at a two-element decomposition `[(true, u), (false, v)]` with `u ++ v = w`. -/
theorem exists_decomp_terminates [Fintype α] {n : ℕ} {L R : ℕ → Finset (List α)}
    (hLR : IsFimmelPartitionSeq n L R) {w : List α} (hw2 : 2 ≤ w.length) (hwn : w.length ≤ n)
    (hext : w ∈ fimmelExtendedSet n L R)
    (hfirst : [w[0]'(by omega)] ∈ L 1) (hlast : [w[w.length - 1]'(by omega)] ∈ R 1) :
    ∃ k ≤ w.length, ∃ u v : List α,
      decompIter L w k = [(true, u), (false, v)] ∧ u ++ v = w ∧
      u ∈ L u.length ∧ v ∈ R v.length := by
  let Inv (d : List (Bool × List α)) : Prop :=
    ValidDecomp n L R d ∧
    d.flatMap Prod.snd = w ∧
    (∃ u rest, d = (true, u) :: rest) ∧
    (∃ pre v, d = pre ++ [(false, v)])
  have h_inv0 : Inv (decompIter L w 0) := by
    refine ⟨validDecomp_initDecomp hLR, flatMap_initDecomp L w, ?_, ?_⟩
    · cases w with
      | nil => simp at hw2
      | cons a ws =>
          simp only [List.getElem_cons_zero] at hfirst
          exact ⟨[a], initDecomp L ws, by simp [decompIter, initDecomp, hfirst]⟩
    · have hne : w ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hdrop : w.dropLast ++ [w[w.length - 1]'(by omega)] = w := by
        rw [← List.getLast_eq_getElem hne]
        exact List.dropLast_append_getLast hne
      have hnotL1 : [w[w.length - 1]'(by omega)] ∉ L 1 :=
        Finset.disjoint_right.mp hLR.2.1.2.1 hlast
      refine ⟨initDecomp L w.dropLast, [w[w.length - 1]'(by omega)], ?_⟩
      rw [decompIter]
      conv_lhs => rw [← hdrop]
      simp [initDecomp, hnotL1]
  have h_step : ∀ d : List (Bool × List α), Inv d → 3 ≤ d.length →
      Inv (decompStep L d) ∧ (decompStep L d).length < d.length ∧ 2 ≤ (decompStep L d).length := by
    rintro d ⟨hval, hflat, hpref, hsuff⟩ hlen3
    have hlen_w : (d.flatMap Prod.snd).length ≤ n := by rw [hflat]; exact hwn
    have hext_d : d.flatMap Prod.snd ∈ fimmelExtendedSet n L R := by rwa [hflat]
    obtain ⟨u', rest', hpref'⟩ := decompStep_preserves_head hLR hval hlen_w hext_d hpref hlen3
    obtain ⟨pre', v', hsuff'⟩ := decompStep_preserves_last hLR hval hlen_w hext_d hsuff hlen3
    have hlen2' : 2 ≤ (decompStep L d).length := by
      cases pre' with
      | nil =>
          rw [hpref', List.nil_append] at hsuff'
          simp at hsuff'
      | cons p0 ps0 =>
          have hlen_eq := congrArg List.length hsuff'
          simp only [List.length_cons, List.length_append] at hlen_eq
          omega
    exact ⟨⟨validDecomp_decompStep hLR hval hlen_w hlen3,
      by rw [flatMap_decompStep, hflat], ⟨u', rest', hpref'⟩, ⟨pre', v', hsuff'⟩⟩,
      length_decompStep_lt L d hlen3 hpref hsuff, hlen2'⟩
  have h_reach : ∀ m : ℕ, ∀ k : ℕ, (decompIter L w k).length = m → Inv (decompIter L w k) →
      ∃ k', k ≤ k' ∧ k' ≤ k + m ∧ (decompIter L w k').length = 2 ∧ Inv (decompIter L w k') := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro k hk hinv
      have hlen2 : 2 ≤ (decompIter L w k).length := by
        rcases hinv with ⟨_, _, ⟨u, rest, heq⟩, ⟨pre, v, hpre⟩⟩
        cases pre with
        | nil =>
            rw [heq, List.nil_append] at hpre
            simp at hpre
        | cons p0 ps0 =>
            have hlen_eq := congrArg List.length hpre
            simp only [List.length_cons, List.length_append] at hlen_eq
            omega
      rcases eq_or_lt_of_le (hk ▸ hlen2) with hm2 | hm3
      · exact ⟨k, le_rfl, by simp, hk.trans hm2.symm, hinv⟩
      · obtain ⟨hinv', hlt, _⟩ := h_step (decompIter L w k) hinv (hk ▸ hm3)
        rw [hk] at hlt
        obtain ⟨k', hk'ge, hk'le, hk'len, hinv''⟩ :=
          ih (decompStep L (decompIter L w k)).length hlt (k + 1) rfl hinv'
        exact ⟨k', by omega, by omega, hk'len, hinv''⟩
  obtain ⟨k', _, hk'le, hk'len, hval, hflat, ⟨u, rest, heq⟩, hsuff⟩ :=
    h_reach (decompIter L w 0).length 0 rfl h_inv0
  have hk'w : k' ≤ w.length := by
    have h0len : (decompIter L w 0).length = w.length := by
      simp [decompIter, initDecomp]
    rw [h0len, Nat.zero_add] at hk'le
    exact hk'le
  rw [heq] at hk'len hsuff hval hflat
  cases rest with
  | nil => simp at hk'len
  | cons q rest' =>
      cases rest' with
      | nil =>
          rcases hsuff with ⟨pre, v, hpre⟩
          cases pre with
          | nil => simp at hpre
          | cons x xs =>
              cases xs with
              | nil =>
                  simp only [List.cons_append, List.nil_append, List.cons.injEq] at hpre
                  rcases hpre with ⟨_, rfl, _⟩
                  have hu := hval (true, u) (by simp)
                  have hv := hval (false, v) (by simp)
                  simp only [ite_true, Bool.false_eq_true, ite_false] at hu hv
                  refine ⟨k', hk'w, u, v, heq, ?_, hu.2.2, hv.2.2⟩
                  simpa using hflat
              | cons y ys => simp at hpre
      | cons z zs => simp at hk'len

/-- Theorem 2: for every Fimmel partition sequence `(L, R)` of order `n ≥ 3`,
`|⋃_{i=1}^{n-1} (L_i R_{n-i})| = ∑_{i=1}^{n-1} |L_i| |R_{n-i}|`. -/
theorem card_fimmelCode [Fintype α] {n : ℕ} {L R : ℕ → Finset (List α)}
    (hLR : IsFimmelPartitionSeq n L R) :
    (fimmelCode n L R).card =
      ∑ i ∈ Finset.Icc 1 (n - 1), (L i).card * (R (n - i)).card := by
  have hn3 := hLR.1
  rw [fimmelCode_def, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro i hi
    rcases Finset.mem_Icc.mp hi with ⟨hi1, hin⟩
    exact card_wordConcat_of_length_eq (fun l hl ↦ length_eq_of_mem_left hLR hi1 hin hl)
  · intro i hi j hj hij
    rw [Function.onFun, Finset.disjoint_left]
    intro w hwi hwj
    wlog hlt : i < j generalizing i j with H
    · exact H hj hi hij.symm hwj hwi (by omega)
    rcases Finset.mem_Icc.mp hi with ⟨hi1, hin⟩
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjn⟩
    rcases mem_wordConcat_iff.mp hwi with ⟨a₁, ha₁, b₁, hb₁, hw₁⟩
    rcases mem_wordConcat_iff.mp hwj with ⟨a₂, ha₂, b₂, hb₂, hw₂⟩
    have ha₁len : a₁.length = i := length_eq_of_mem_left hLR hi1 hin ha₁
    have hb₁len : b₁.length = n - i := length_eq_of_mem_right hLR (by omega) (by omega) hb₁
    have ha₂len : a₂.length = j := length_eq_of_mem_left hLR hj1 hjn ha₂
    have hb₂len : b₂.length = n - j := length_eq_of_mem_right hLR (by omega) (by omega) hb₂
    let w₂ := (w.drop i).take (j - i)
    have hwlen : w.length = n := by rw [← hw₁, List.length_append, ha₁len, hb₁len]; omega
    have hw₂len : w₂.length = j - i := by
      simp only [w₂, List.length_take, List.length_drop, hwlen]
      omega
    have ha₂_eq : a₂ = a₁ ++ w₂ := by
      have ha₂_take : w.take j = a₂ := by rw [← hw₂, ← ha₂len, List.take_left]
      have ha₁_take : w.take i = a₁ := by rw [← hw₁, ← ha₁len, List.take_left]
      rw [← ha₂_take, ← ha₁_take]
      have hsplit := List.take_append_drop i (w.take j)
      rw [List.take_take, Nat.min_eq_left (by omega), List.drop_take] at hsplit
      exact hsplit.symm
    have hb₁_eq : b₁ = w₂ ++ b₂ := by
      have hb₁_drop : w.drop i = b₁ := by rw [← hw₁, ← ha₁len, List.drop_left]
      have hb₂_drop : w.drop j = b₂ := by rw [← hw₂, ← ha₂len, List.drop_left]
      rw [← hb₁_drop, ← hb₂_drop]
      have hsplit := List.take_append_drop (j - i) (w.drop i)
      rw [List.drop_drop, show i + (j - i) = j by omega] at hsplit
      exact hsplit.symm
    exact no_proper_prefix_eq_proper_suffix_fimmelExtendedSet hLR w₂.length (by omega)
      b₁ (mem_fimmelExtendedSet_of_mem_right hLR (by omega) (by omega) hb₁)
      a₂ (mem_fimmelExtendedSet_of_mem_left hLR hj1 hjn ha₂)
      (by omega) (by omega) w₂ rfl ⟨b₂, hb₁_eq.symm⟩ ⟨a₁, ha₂_eq.symm⟩

end DecompositionAndSize

end Papers.arxiv_2307_12593
