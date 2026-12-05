module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael J. Schlosser, Nicolas Allen Smoot,
   "A Finite-Bound Partition Equinumerosity Result Generalizing a Solution of a Problem Posed by
   Andrews and Deutsch", arXiv:2312.09973 (v1), https://arxiv.org/abs/2312.09973. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.PartitionStats
public import PaperLib.Combinatorics.Partition.PartMultiplicity

import Mathlib.Combinatorics.Enumerative.Partition.Glaisher

/-!
# Core Partition Statistics, Finite-Bound Partition Sets, and Large-Bound Stabilization

This module formalizes under standard Lean axioms the partition statistics and finite-bound
partition sets studied by Michael J. Schlosser and Nicolas Allen Smoot in `arXiv:2312.09973v1`,
together with their special cases, large-bound stabilization, the worked example at $n = 7, k = 2$,
and boundary/sharpness counterexamples.

## Main declarations

- `Papers.arxiv_2312_09973.divisiblePartCount`,
  `Papers.arxiv_2312_09973.largestRepeatedAtLeast`: multiplicity of parts divisible by $d$, and
  the largest part occurring at least $d$ times in an integer partition (`0` when no part occurs at
  least $d$ times), with evaluations at $n = 0$, $d = 0$, $d = 1$, additivity under
  `Nat.Partition.add`, and characterizations for $d \ge 1$.
- `Papers.arxiv_2312_09973.divisibleCountSet`, `Papers.arxiv_2312_09973.largestRepeatedSet`:
  the unbounded partition classes of $n$ with $k$ parts divisible by $d$ and with $k$ as the
  largest part occurring at least $d$ times, their specializations at $k = 0$ to
  `Nat.Partition.restricted`, `Nat.Partition.countRestricted`, `Nat.Partition.odds`, and
  `Nat.Partition.distincts`, and the $k = 0$ equinumerosity
  `Papers.arxiv_2312_09973.card_divisibleCountSet_zero_eq` from Glaisher's theorem.
- `Papers.arxiv_2312_09973.partSetA`, `Papers.arxiv_2312_09973.partSetB`: the finite-bound
  partition sets $A(n, k, d, m)$ and $B(n, k, d, m)$, regime-split membership lemmas for $m < k$
  and $k \le m$, and emptiness below $k d$.
- `Papers.arxiv_2312_09973.partSetA_eq_divisibleCountSet_of_lt`,
  `Papers.arxiv_2312_09973.partSetB_eq_largestRepeatedSet_of_lt`: stabilization of
  $A(n, k, d, m)$ and $B(n, k, d, m)$ to the unbounded partition sets whenever $n < m$
  (for $d \ge 1$, and $k \ge 1$ for $B$).
- `Papers.arxiv_2312_09973.divisibleCountSet_seven_two_two`,
  `Papers.arxiv_2312_09973.largestRepeatedSet_seven_two_two`,
  `Papers.arxiv_2312_09973.card_divisibleCountSet_one_zero_zero`,
  `Papers.arxiv_2312_09973.card_divisibleCountSet_one_one_zero`,
  `Papers.arxiv_2312_09973.not_isGreatest_pos_count_nonneg`,
  `Papers.arxiv_2312_09973.card_partSetA_ne_card_partSetB_zero_k`,
  `Papers.arxiv_2312_09973.card_partSetA_ne_card_partSetB_zero_d`: the Andrews–Deutsch
  $n = 7, k = 2$ enumeration and boundary/sharpness witnesses at $d = 0$ and $k = 0$.

## Source correspondence

Source file: `main.tex` (`arXiv:2312.09973v1`):

- Section 1, Monthly Problem 11908 (`main.tex` lines 75–85):
  `divisibleCountSet`, `largestRepeatedSet`, `divisibleCountSet_two_zero_eq_odds`,
  `largestRepeatedSet_two_zero_eq_distincts`, `divisibleCountSet_seven_two_two`,
  `largestRepeatedSet_seven_two_two`.
- Section 1, Theorem 1.1 (`\label{sythm}`, `main.tex` lines 95–97):
  `divisiblePartCount`, `largestRepeatedAtLeast`, `card_divisibleCountSet_zero_eq`, and the $d = 0$
  boundary witnesses `card_divisibleCountSet_one_zero_zero`,
  `card_divisibleCountSet_ne_card_largestRepeatedSet_zero`,
  `card_divisibleCountSet_one_one_zero`, `not_isGreatest_pos_count_nonneg`.
- Section 2, Definitions 2.1–2.2 (`main.tex` lines 121–130):
  `partSetA`, `partSetB`, `mem_partSetB_of_lt`, `mem_partSetB_of_le`,
  `partSetA_eq_empty_of_lt`, `partSetB_eq_empty_of_lt`.
- Section 2, Theorem 2.3 (`\label{stheorem}`, `main.tex` lines 131–135):
  large-bound reductions `partSetA_eq_divisibleCountSet_of_lt`,
  `partSetB_eq_largestRepeatedSet_of_lt`, and positivity sharpness witnesses
  `card_partSetA_ne_card_partSetB_zero_k`, `card_partSetA_ne_card_partSetB_zero_d`.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2312_09973

/-! ### Divisible-Part Multiplicity and Largest Repeated Part -/

/-- Number of parts (counted with multiplicity) of an integer partition `p` that are divisible by
`d`. -/
def divisiblePartCount (d : ℕ) {n : ℕ} (p : n.Partition) : ℕ :=
  (p.parts.filter (d ∣ ·)).card

/-- Definitional unfolding of `divisiblePartCount`. -/
theorem divisiblePartCount_def (d : ℕ) {n : ℕ} (p : n.Partition) :
    divisiblePartCount d p = (p.parts.filter (d ∣ ·)).card :=
  rfl

/-- Every partition of `0` has `0` parts divisible by `d`. -/
@[simp, grind =]
theorem divisiblePartCount_zero_right (d : ℕ) (p : Nat.Partition 0) :
    divisiblePartCount d p = 0 := by
  simp [divisiblePartCount_def]

/-- No part of an integer partition is divisible by `0`, since every part is positive. -/
@[simp, grind =]
theorem divisiblePartCount_zero_left {n : ℕ} (p : n.Partition) :
    divisiblePartCount 0 p = 0 := by
  rw [divisiblePartCount_def, Multiset.card_eq_zero, Multiset.filter_eq_nil]
  intro a ha h0
  exact (p.parts_pos ha).ne' (zero_dvd_iff.mp h0)

/-- Every part is divisible by `1`, so `divisiblePartCount 1 p` equals the total number of parts of
`p`. -/
@[simp, grind =]
theorem divisiblePartCount_one_left {n : ℕ} (p : n.Partition) :
    divisiblePartCount 1 p = p.parts.card := by
  simp [divisiblePartCount_def]

/-- `divisiblePartCount d` is additive under direct sum `Nat.Partition.add` of partitions. -/
theorem divisiblePartCount_add (d : ℕ) {m n : ℕ} (p : m.Partition) (q : n.Partition) :
    divisiblePartCount d (p.add q) = divisiblePartCount d p + divisiblePartCount d q := by
  simp [divisiblePartCount_def, Multiset.filter_add]

/-- The largest part of `p` that occurs with multiplicity at least `d`, or `0` if no part of `p`
occurs at least `d` times. -/
def largestRepeatedAtLeast (d : ℕ) {n : ℕ} (p : n.Partition) : ℕ :=
  {i ∈ p.parts.toFinset | d ≤ p.parts.count i}.max.getD 0

/-- Definitional unfolding of `largestRepeatedAtLeast`. -/
theorem largestRepeatedAtLeast_def (d : ℕ) {n : ℕ} (p : n.Partition) :
    largestRepeatedAtLeast d p = {i ∈ p.parts.toFinset | d ≤ p.parts.count i}.max.getD 0 :=
  rfl

/-- For the empty partition of `0`, `largestRepeatedAtLeast d p` is `0`. -/
@[simp, grind =]
theorem largestRepeatedAtLeast_zero_right (d : ℕ) (p : Nat.Partition 0) :
    largestRepeatedAtLeast d p = 0 := by
  simp only [largestRepeatedAtLeast_def, Nat.Partition.partition_zero_parts,
    Multiset.toFinset_zero, Finset.filter_empty, Finset.max_empty]
  rfl

/-- At threshold `d = 0`, every part present in `p` satisfies `0 ≤ p.parts.count i`, so
`largestRepeatedAtLeast 0 p` equals `p.largestPart`. -/
@[simp, grind =]
theorem largestRepeatedAtLeast_zero_left {n : ℕ} (p : n.Partition) :
    largestRepeatedAtLeast 0 p = p.largestPart := by
  rw [largestRepeatedAtLeast_def, Nat.Partition.largestPart_def,
    Finset.filter_true_of_mem fun _ _ ↦ Nat.zero_le _]

/-- At threshold `d = 1`, every part present in `p` occurs at least once, so
`largestRepeatedAtLeast 1 p` equals `p.largestPart`. -/
@[simp, grind =]
theorem largestRepeatedAtLeast_one_left {n : ℕ} (p : n.Partition) :
    largestRepeatedAtLeast 1 p = p.largestPart := by
  rw [largestRepeatedAtLeast_def, Nat.Partition.largestPart_def, Finset.filter_true_of_mem]
  intro i hi
  exact Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hi)

private theorem largestRepeatedAtLeast_eq_max' {d n : ℕ} {p : n.Partition}
    (hne : {i ∈ p.parts.toFinset | d ≤ p.parts.count i}.Nonempty) :
    largestRepeatedAtLeast d p = {i ∈ p.parts.toFinset | d ≤ p.parts.count i}.max' hne := by
  rw [largestRepeatedAtLeast_def, ← Finset.coe_max' hne]
  rfl

/-- For `1 ≤ d`, `largestRepeatedAtLeast d p = 0` if and only if every integer occurs fewer than
`d` times as a part of `p`. -/
theorem largestRepeatedAtLeast_eq_zero_iff {d n : ℕ} (hd : 1 ≤ d) (p : n.Partition) :
    largestRepeatedAtLeast d p = 0 ↔ ∀ i, p.parts.count i < d := by
  set S := {i ∈ p.parts.toFinset | d ≤ p.parts.count i}
  constructor
  · intro h0 i
    by_contra hge
    have hdi : d ≤ p.parts.count i := Nat.le_of_not_lt hge
    have hi_mem : i ∈ p.parts := Multiset.count_pos.mp (lt_of_lt_of_le hd hdi)
    have hne : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hi_mem, hdi⟩⟩
    have hmax_mem : S.max' hne ∈ p.parts :=
      Multiset.mem_toFinset.mp (Finset.mem_filter.mp (Finset.max'_mem S hne)).1
    have hpos : 0 < largestRepeatedAtLeast d p := by
      rw [largestRepeatedAtLeast_eq_max' hne]
      exact p.parts_pos hmax_mem
    exact hpos.ne' h0
  · intro hall
    have hempty : S = ∅ :=
      Finset.filter_false_of_mem fun i _ ↦ not_le_of_gt (hall i)
    simp only [largestRepeatedAtLeast_def, S, hempty, Finset.max_empty]
    rfl

/-- For `1 ≤ d`, `largestRepeatedAtLeast d p = 0` if and only if `p` belongs to
`Nat.Partition.countRestricted n d`. -/
theorem largestRepeatedAtLeast_eq_zero_iff_mem_countRestricted {d n : ℕ} (hd : 1 ≤ d)
    (p : n.Partition) :
    largestRepeatedAtLeast d p = 0 ↔ p ∈ Nat.Partition.countRestricted n d := by
  rw [largestRepeatedAtLeast_eq_zero_iff hd, Nat.Partition.countRestricted, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  constructor
  · exact fun h i _ ↦ h i
  · intro h i
    by_cases hi : i ∈ p.parts
    · exact h i hi
    · rw [Multiset.count_eq_zero.mpr hi]
      exact hd

/-- For `1 ≤ d` and `1 ≤ k`, `largestRepeatedAtLeast d p = k` if and only if `k` occurs at least
`d` times in `p` and every `i > k` occurs fewer than `d` times in `p`. -/
theorem largestRepeatedAtLeast_eq_iff_of_pos {d k n : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    (p : n.Partition) :
    largestRepeatedAtLeast d p = k ↔
      d ≤ p.parts.count k ∧ ∀ i, k < i → p.parts.count i < d := by
  set S := {i ∈ p.parts.toFinset | d ≤ p.parts.count i}
  constructor
  · intro heq
    have hne : S.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have h0 : largestRepeatedAtLeast d p = 0 := by
        simp only [largestRepeatedAtLeast_def, S, hempty, Finset.max_empty]
        rfl
      omega
    rw [largestRepeatedAtLeast_eq_max' hne] at heq
    have hk_mem : k ∈ S := heq ▸ Finset.max'_mem S hne
    refine ⟨(Finset.mem_filter.mp hk_mem).2, fun i hki ↦ ?_⟩
    by_contra hge
    have hdi : d ≤ p.parts.count i := Nat.le_of_not_lt hge
    have hi_mem : i ∈ p.parts := Multiset.count_pos.mp (lt_of_lt_of_le hd hdi)
    have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hi_mem, hdi⟩
    have hik : i ≤ k := heq ▸ Finset.le_max' S i hiS
    omega
  · rintro ⟨hdk, hgt⟩
    have hk_parts : k ∈ p.parts := Multiset.count_pos.mp (lt_of_lt_of_le hd hdk)
    have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hk_parts, hdk⟩
    have hne : S.Nonempty := ⟨k, hkS⟩
    rw [largestRepeatedAtLeast_eq_max' hne]
    refine le_antisymm ?_ (Finset.le_max' S k hkS)
    by_contra hlt
    have hmax_mem : S.max' hne ∈ S := Finset.max'_mem S hne
    exact (not_le_of_gt (hgt (S.max' hne) (Nat.lt_of_not_ge hlt)))
      (Finset.mem_filter.mp hmax_mem).2

/-! ### Unbounded Partition Sets and the Base Case $k = 0$ -/

/-- The finset of partitions of `n` having exactly `k` parts (counted with multiplicity) divisible
by `d`. -/
def divisibleCountSet (n k d : ℕ) : Finset n.Partition :=
  Finset.univ.filter fun p ↦ divisiblePartCount d p = k

/-- Definitional unfolding of `divisibleCountSet`. -/
theorem divisibleCountSet_def (n k d : ℕ) :
    divisibleCountSet n k d = Finset.univ.filter fun p ↦ divisiblePartCount d p = k :=
  rfl

/-- Membership characterization for `divisibleCountSet`. -/
@[simp, grind =]
theorem mem_divisibleCountSet {n k d : ℕ} {p : n.Partition} :
    p ∈ divisibleCountSet n k d ↔ divisiblePartCount d p = k := by
  simp [divisibleCountSet_def]

/-- Partitions of `n` with `0` parts divisible by `d` are precisely the partitions whose parts are
not divisible by `d`. -/
theorem divisibleCountSet_zero_mid_eq_restricted (n d : ℕ) :
    divisibleCountSet n 0 d = Nat.Partition.restricted n (¬ d ∣ ·) := by
  ext p
  simp [divisiblePartCount_def, Nat.Partition.restricted, Multiset.filter_eq_nil]

/-- Partitions of `n` with `0` even parts are precisely the partitions of `n` into odd parts. -/
theorem divisibleCountSet_two_zero_eq_odds (n : ℕ) :
    divisibleCountSet n 0 2 = Nat.Partition.odds n := by
  rw [divisibleCountSet_zero_mid_eq_restricted, Nat.Partition.odds]
  simp only [even_iff_two_dvd]

/-- The finset of partitions of `n` in which `k` is the largest part occurring at least `d` times
(with `k = 0` meaning no part occurs at least `d` times). -/
def largestRepeatedSet (n k d : ℕ) : Finset n.Partition :=
  Finset.univ.filter fun p ↦ largestRepeatedAtLeast d p = k

/-- Definitional unfolding of `largestRepeatedSet`. -/
theorem largestRepeatedSet_def (n k d : ℕ) :
    largestRepeatedSet n k d = Finset.univ.filter fun p ↦ largestRepeatedAtLeast d p = k :=
  rfl

/-- Membership characterization for `largestRepeatedSet`. -/
@[simp, grind =]
theorem mem_largestRepeatedSet {n k d : ℕ} {p : n.Partition} :
    p ∈ largestRepeatedSet n k d ↔ largestRepeatedAtLeast d p = k := by
  simp [largestRepeatedSet_def]

/-- For `1 ≤ d`, `largestRepeatedSet n 0 d` coincides with `Nat.Partition.countRestricted n d`. -/
theorem largestRepeatedSet_zero_mid_eq_countRestricted (n : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    largestRepeatedSet n 0 d = Nat.Partition.countRestricted n d := by
  ext p
  rw [mem_largestRepeatedSet, largestRepeatedAtLeast_eq_zero_iff_mem_countRestricted hd]

/-- Partitions of `n` in which no part is repeated at least twice (`k = 0, d = 2`) are precisely
the partitions of `n` into distinct parts. -/
theorem largestRepeatedSet_two_zero_eq_distincts (n : ℕ) :
    largestRepeatedSet n 0 2 = Nat.Partition.distincts n := by
  rw [largestRepeatedSet_zero_mid_eq_countRestricted n (by omega),
    Nat.Partition.countRestricted_two]

/-- For `1 ≤ d`, the `k = 0` instances `divisibleCountSet n 0 d` and `largestRepeatedSet n 0 d`
have the same cardinality by Glaisher's partition theorem. -/
theorem card_divisibleCountSet_zero_eq (n : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    #(divisibleCountSet n 0 d) = #(largestRepeatedSet n 0 d) := by
  rw [divisibleCountSet_zero_mid_eq_restricted, largestRepeatedSet_zero_mid_eq_countRestricted n hd]
  exact Nat.Partition.card_restricted_eq_card_countRestricted n hd

/-! ### Finite-Bound Partition Sets $A(n, k, d, m)$ and $B(n, k, d, m)$ -/

/-- The finite-bound partition set $A(n, k, d, m)$: partitions of `n` with exactly `k` parts
divisible by `d` and all other parts strictly less than `m * d`. -/
def partSetA (n k d m : ℕ) : Finset n.Partition :=
  Finset.univ.filter fun p ↦ divisiblePartCount d p = k ∧ ∀ j ∈ p.parts, ¬ d ∣ j → j < m * d

/-- Definitional unfolding of `partSetA`. -/
theorem partSetA_def (n k d m : ℕ) :
    partSetA n k d m =
      Finset.univ.filter fun p ↦
        divisiblePartCount d p = k ∧ ∀ j ∈ p.parts, ¬ d ∣ j → j < m * d :=
  rfl

/-- Membership characterization for `partSetA`. -/
@[simp, grind =]
theorem mem_partSetA {n k d m : ℕ} {p : n.Partition} :
    p ∈ partSetA n k d m ↔ divisiblePartCount d p = k ∧ ∀ j ∈ p.parts, ¬ d ∣ j → j < m * d := by
  simp [partSetA_def]

/-- When `n < k * d`, `partSetA n k d m` is empty because `k` positive parts divisible by `d` have
sum at least `k * d`. -/
theorem partSetA_eq_empty_of_lt {n k d m : ℕ} (hn : n < k * d) :
    partSetA n k d m = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  rw [mem_partSetA, divisiblePartCount_def] at hp
  have hle_sum : k * d ≤ (p.parts.filter (d ∣ ·)).sum := by
    rw [← hp.1, ← smul_eq_mul]
    refine Multiset.card_nsmul_le_sum fun a ha ↦ ?_
    obtain ⟨ha_mem, hdvd⟩ := Multiset.mem_filter.mp ha
    exact Nat.le_of_dvd (p.parts_pos ha_mem) hdvd
  have hsub_sum : (p.parts.filter (d ∣ ·)).sum ≤ n := by
    have hsplit := congrArg Multiset.sum (Multiset.filter_add_not (d ∣ ·) p.parts)
    rw [Multiset.sum_add, p.parts_sum] at hsplit
    omega
  omega

/-- Scoped decidability for bounded half-open natural-number quantification `lo < x ≤ hi`,
delegating to `Nat.decidableLoHiLe`. -/
scoped instance decidableLtLe (lo hi : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    Decidable (∀ x, lo < x → x ≤ hi → P x) :=
  decidable_of_iff (∀ x, lo + 1 ≤ x → x ≤ hi → P x) Iff.rfl

/-- The finite-bound partition set $B(n, k, d, m)$:
- when `m < k`, partitions of `n` whose largest part is `k * d` and whose parts strictly exceeding
  `m * d` are all divisible by `d`;
- when `k ≤ m`, partitions of `n` in which `k` occurs at least `d` times, every part is at most
  `m * d`, and every part `i` with `k < i ≤ m` occurs fewer than `d` times. -/
def partSetB (n k d m : ℕ) : Finset n.Partition :=
  Finset.univ.filter fun p ↦
    if m < k then
      p.largestPart = k * d ∧ ∀ i ∈ p.parts, m * d < i → d ∣ i
    else
      d ≤ p.parts.count k ∧ (∀ i ∈ p.parts, i ≤ m * d) ∧
        ∀ i, k < i → i ≤ m → p.parts.count i < d

/-- Definitional unfolding of `partSetB`. -/
theorem partSetB_def (n k d m : ℕ) :
    partSetB n k d m =
      Finset.univ.filter fun p ↦
        if m < k then
          p.largestPart = k * d ∧ ∀ i ∈ p.parts, m * d < i → d ∣ i
        else
          d ≤ p.parts.count k ∧ (∀ i ∈ p.parts, i ≤ m * d) ∧
            ∀ i, k < i → i ≤ m → p.parts.count i < d :=
  rfl

/-- Membership characterization for `partSetB`. -/
@[simp, grind =]
theorem mem_partSetB {n k d m : ℕ} {p : n.Partition} :
    p ∈ partSetB n k d m ↔
      if m < k then
        p.largestPart = k * d ∧ ∀ i ∈ p.parts, m * d < i → d ∣ i
      else
        d ≤ p.parts.count k ∧ (∀ i ∈ p.parts, i ≤ m * d) ∧
          ∀ i, k < i → i ≤ m → p.parts.count i < d := by
  simp [partSetB_def]

/-- Membership in `partSetB n k d m` in the regime `m < k`. -/
theorem mem_partSetB_of_lt {n k d m : ℕ} (hmk : m < k) (p : n.Partition) :
    p ∈ partSetB n k d m ↔ p.largestPart = k * d ∧ ∀ i ∈ p.parts, m * d < i → d ∣ i := by
  simp [hmk]

/-- Membership in `partSetB n k d m` in the regime `k ≤ m`. -/
theorem mem_partSetB_of_le {n k d m : ℕ} (hkm : k ≤ m) (p : n.Partition) :
    p ∈ partSetB n k d m ↔
      d ≤ p.parts.count k ∧ (∀ i ∈ p.parts, i ≤ m * d) ∧
        ∀ i, k < i → i ≤ m → p.parts.count i < d := by
  simp [not_lt_of_ge hkm]

/-- For `1 ≤ k` and `n < k * d`, `partSetB n k d m` is empty. -/
theorem partSetB_eq_empty_of_lt {n k d m : ℕ} (hk : 1 ≤ k) (hn : n < k * d) :
    partSetB n k d m = ∅ := by
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp at hn
    · exact hd
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  by_cases hmk : m < k
  · rw [mem_partSetB_of_lt hmk] at hp
    have hmem : k * d ∈ p.parts :=
      ((Nat.Partition.largestPart_eq_iff (Nat.mul_pos hk hd)).mp hp.1).1
    exact (not_le_of_gt hn) (p.le_of_mem_parts hmem)
  · rw [mem_partSetB_of_le (Nat.le_of_not_gt hmk)] at hp
    have hrep : Multiset.replicate d k ≤ p.parts :=
      Multiset.le_count_iff_replicate_le.mp hp.1
    have hsum := congrArg Multiset.sum (Multiset.sub_add_cancel hrep)
    rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, p.parts_sum, mul_comm d k] at hsum
    omega

/-! ### Large-Bound Stabilization ($n < m$) -/

/-- For `1 ≤ d` and `n < m`, the upper bound `m * d` on non-multiples of `d` is automatic for all
partitions of `n`, so `partSetA n k d m` stabilizes to `divisibleCountSet n k d`. -/
theorem partSetA_eq_divisibleCountSet_of_lt {n k d m : ℕ} (hd : 1 ≤ d) (hnm : n < m) :
    partSetA n k d m = divisibleCountSet n k d := by
  ext p
  rw [mem_partSetA, mem_divisibleCountSet, and_iff_left_iff_imp]
  intro _ j hj _
  calc j ≤ n := p.le_of_mem_parts hj
    _ < m := hnm
    _ ≤ m * d := Nat.le_mul_of_pos_right m hd

/-- For `1 ≤ k`, `1 ≤ d`, and `n < m`, `partSetB n k d m` stabilizes to
`largestRepeatedSet n k d`. -/
theorem partSetB_eq_largestRepeatedSet_of_lt {n k d m : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d)
    (hnm : n < m) :
    partSetB n k d m = largestRepeatedSet n k d := by
  by_cases hmk : m < k
  · have hnk : n < k := hnm.trans hmk
    have hnkd : n < k * d := lt_of_lt_of_le hnk (Nat.le_mul_of_pos_right k hd)
    rw [partSetB_eq_empty_of_lt hk hnkd]
    symm
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    rw [mem_largestRepeatedSet, largestRepeatedAtLeast_eq_iff_of_pos hd hk] at hp
    have hk_mem : k ∈ p.parts := Multiset.count_pos.mp (lt_of_lt_of_le hd hp.1)
    exact (not_le_of_gt hnk) (p.le_of_mem_parts hk_mem)
  · have hkm : k ≤ m := Nat.le_of_not_gt hmk
    ext p
    rw [mem_partSetB_of_le hkm, mem_largestRepeatedSet,
      largestRepeatedAtLeast_eq_iff_of_pos hd hk]
    constructor
    · rintro ⟨hdk, _, hlt⟩
      refine ⟨hdk, fun i hki ↦ ?_⟩
      by_cases him : i ≤ m
      · exact hlt i hki him
      · have hni : n < i := hnm.trans (Nat.lt_of_not_ge him)
        have hnot_mem : i ∉ p.parts := fun hi ↦ (not_le_of_gt hni) (p.le_of_mem_parts hi)
        rw [Multiset.count_eq_zero.mpr hnot_mem]
        exact hd
    · rintro ⟨hdk, hlt⟩
      refine ⟨hdk, fun i hi ↦ ?_, fun i hki _ ↦ hlt i hki⟩
      exact (p.le_of_mem_parts hi).trans (hnm.le.trans (Nat.le_mul_of_pos_right m hd))

/-! ### Andrews–Deutsch Example ($n = 7, k = 2, d = 2$) and Boundary/Sharpness Witnesses -/

/-- The partition $4 + 2 + 1$ of `7`. -/
def partitionSeven421 : Nat.Partition 7 :=
  Nat.Partition.ofSums 7 {4, 2, 1} rfl

/-- Definitional unfolding of `partitionSeven421`. -/
theorem partitionSeven421_def : partitionSeven421 = Nat.Partition.ofSums 7 {4, 2, 1} rfl :=
  rfl

/-- The partition $3 + 2 + 2$ of `7`. -/
def partitionSeven322 : Nat.Partition 7 :=
  Nat.Partition.ofSums 7 {3, 2, 2} rfl

/-- Definitional unfolding of `partitionSeven322`. -/
theorem partitionSeven322_def : partitionSeven322 = Nat.Partition.ofSums 7 {3, 2, 2} rfl :=
  rfl

/-- The partition $2 + 2 + 2 + 1$ of `7`. -/
def partitionSeven2221 : Nat.Partition 7 :=
  Nat.Partition.ofSums 7 {2, 2, 2, 1} rfl

/-- Definitional unfolding of `partitionSeven2221`. -/
theorem partitionSeven2221_def : partitionSeven2221 = Nat.Partition.ofSums 7 {2, 2, 2, 1} rfl :=
  rfl

/-- The partition $2 + 2 + 1 + 1 + 1$ of `7`. -/
def partitionSeven22111 : Nat.Partition 7 :=
  Nat.Partition.ofSums 7 {2, 2, 1, 1, 1} rfl

/-- Definitional unfolding of `partitionSeven22111`. -/
theorem partitionSeven22111_def :
    partitionSeven22111 = Nat.Partition.ofSums 7 {2, 2, 1, 1, 1} rfl :=
  rfl

private theorem partitionSeven421_parts : partitionSeven421.parts = {4, 2, 1} := by decide
private theorem partitionSeven322_parts : partitionSeven322.parts = {3, 2, 2} := by decide
private theorem partitionSeven2221_parts : partitionSeven2221.parts = {2, 2, 2, 1} := by decide
private theorem partitionSeven22111_parts : partitionSeven22111.parts = {2, 2, 1, 1, 1} := by
  decide

private theorem odd_multiset_sum_eq_one_or_three {m : Multiset ℕ}
    (hpos : ∀ x ∈ m, 0 < x) (hodd : ∀ x ∈ m, ¬ 2 ∣ x) :
    (m.sum = 1 → m = {1}) ∧ (m.sum = 3 → m = {3} ∨ m = {1, 1, 1}) := by
  have hm : ((m.sort (· ≥ ·) : List ℕ) : Multiset ℕ) = m := Multiset.sort_eq m (· ≥ ·)
  have hw_pos : ∀ x ∈ m.sort (· ≥ ·), 0 < x := fun x hx ↦ hpos x (by simpa using hx)
  have hw_odd : ∀ x ∈ m.sort (· ≥ ·), ¬ 2 ∣ x := fun x hx ↦ hodd x (by simpa using hx)
  have hw_sort := Multiset.pairwise_sort m (· ≥ ·)
  have hw_sum : (m.sort (· ≥ ·)).sum = m.sum := by rw [← Multiset.sum_coe, hm]
  suffices hlist :
      ((m.sort (· ≥ ·)).sum = 1 → m.sort (· ≥ ·) = [1]) ∧
        ((m.sort (· ≥ ·)).sum = 3 → m.sort (· ≥ ·) = [3] ∨ m.sort (· ≥ ·) = [1, 1, 1]) by
    refine ⟨fun h1 ↦ ?_, fun h3 ↦ ?_⟩
    · rw [← hm, hlist.1 (hw_sum.trans h1)]
      rfl
    · rcases hlist.2 (hw_sum.trans h3) with h | h <;> rw [← hm, h]
      · left; rfl
      · right; rfl
  generalize m.sort (· ≥ ·) = w at hw_pos hw_odd hw_sort ⊢
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩
  all_goals simp_all
  all_goals omega

/-- The partitions of `7` having `2` even parts are $4 + 2 + 1$, $3 + 2 + 2$, and
$2 + 2 + 1 + 1 + 1$. -/
theorem divisibleCountSet_seven_two_two :
    divisibleCountSet 7 2 2 = {partitionSeven421, partitionSeven322, partitionSeven22111} := by
  ext p
  simp only [mem_divisibleCountSet, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hp
    rw [divisiblePartCount_def] at hp
    set E := p.parts.filter (2 ∣ ·)
    set O := p.parts.filter (¬ 2 ∣ ·)
    have hEO : E + O = p.parts := Multiset.filter_add_not (2 ∣ ·) p.parts
    have hsum : E.sum + O.sum = 7 := by
      have h := congrArg Multiset.sum hEO
      simpa [p.parts_sum] using h
    have hw_eq : ((E.sort (· ≥ ·) : List ℕ) : Multiset ℕ) = E := Multiset.sort_eq E (· ≥ ·)
    have hw_len : (E.sort (· ≥ ·)).length = 2 := by rw [Multiset.length_sort, hp]
    have hw_sort := Multiset.pairwise_sort E (· ≥ ·)
    have hw_pos : ∀ x ∈ E.sort (· ≥ ·), 0 < x := fun x hx ↦
      p.parts_pos (Multiset.mem_of_mem_filter (by simpa [E] using hx))
    have hw_even : ∀ x ∈ E.sort (· ≥ ·), 2 ∣ x := fun x hx ↦
      (Multiset.mem_filter.mp (by simpa [E] using hx)).2
    have hw_sum : (E.sort (· ≥ ·)).sum = E.sum := by rw [← Multiset.sum_coe, hw_eq]
    have hO_pos : ∀ x ∈ O, 0 < x := fun x hx ↦ p.parts_pos (Multiset.mem_of_mem_filter hx)
    have hO_odd : ∀ x ∈ O, ¬ 2 ∣ x := fun x hx ↦ (Multiset.mem_filter.mp hx).2
    generalize E.sort (· ≥ ·) = w at hw_eq hw_len hw_sort hw_pos hw_even hw_sum
    rcases w with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
    · simp at hw_len
    · simp at hw_len
    · have ha_ge_b : b ≤ a := (List.pairwise_cons.mp hw_sort).1 b (by simp)
      have hb_pos : 0 < b := hw_pos b (by simp)
      have ha_even : 2 ∣ a := hw_even a (by simp)
      have hb_even : 2 ∣ b := hw_even b (by simp)
      have hab_sum : a + b = E.sum := by simpa using hw_sum
      have hab_cases : (a = 4 ∧ b = 2 ∧ O.sum = 1) ∨ (a = 2 ∧ b = 2 ∧ O.sum = 3) := by omega
      have hOdd := odd_multiset_sum_eq_one_or_three hO_pos hO_odd
      rcases hab_cases with ⟨rfl, rfl, hO1⟩ | ⟨rfl, rfl, hO3⟩
      · left
        apply Nat.Partition.ext
        rw [← hEO, ← hw_eq, hOdd.1 hO1, partitionSeven421_parts]
        decide
      · rcases hOdd.2 hO3 with hO_eq | hO_eq
        · right; left
          apply Nat.Partition.ext
          rw [← hEO, ← hw_eq, hO_eq, partitionSeven322_parts]
          decide
        · right; right
          apply Nat.Partition.ext
          rw [← hEO, ← hw_eq, hO_eq, partitionSeven22111_parts]
          decide
    · simp at hw_len
  · rintro (rfl | rfl | rfl)
    · rw [divisiblePartCount_def, partitionSeven421_parts]; decide
    · rw [divisiblePartCount_def, partitionSeven322_parts]; decide
    · rw [divisiblePartCount_def, partitionSeven22111_parts]; decide

/-- There are `3` partitions of `7` with `2` even parts. -/
theorem card_divisibleCountSet_seven_two_two : #(divisibleCountSet 7 2 2) = 3 := by
  rw [divisibleCountSet_seven_two_two]
  have h12 : partitionSeven421 ≠ partitionSeven322 := fun h ↦ by
    have hp := congrArg Nat.Partition.parts h
    rw [partitionSeven421_parts, partitionSeven322_parts] at hp
    exact absurd hp (by decide)
  have h13 : partitionSeven421 ≠ partitionSeven22111 := fun h ↦ by
    have hp := congrArg Nat.Partition.parts h
    rw [partitionSeven421_parts, partitionSeven22111_parts] at hp
    exact absurd hp (by decide)
  have h23 : partitionSeven322 ≠ partitionSeven22111 := fun h ↦ by
    have hp := congrArg Nat.Partition.parts h
    rw [partitionSeven322_parts, partitionSeven22111_parts] at hp
    exact absurd hp (by decide)
  simp [h12, h13, h23]

/-- The partitions of `7` whose largest repeated part is `2` are $3 + 2 + 2$, $2 + 2 + 2 + 1$, and
$2 + 2 + 1 + 1 + 1$. -/
theorem largestRepeatedSet_seven_two_two :
    largestRepeatedSet 7 2 2 = {partitionSeven322, partitionSeven2221, partitionSeven22111} := by
  ext p
  simp only [mem_largestRepeatedSet, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hp
    rw [largestRepeatedAtLeast_eq_iff_of_pos (by omega) (by omega)] at hp
    have hrep : Multiset.replicate 2 2 ≤ p.parts := Multiset.le_count_iff_replicate_le.mp hp.1
    set R := p.parts - Multiset.replicate 2 2
    have hR_add : R + Multiset.replicate 2 2 = p.parts := Multiset.sub_add_cancel hrep
    have hR_sum : R.sum = 3 := by
      have h := congrArg Multiset.sum hR_add
      rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, p.parts_sum] at h
      omega
    have hw_eq : ((R.sort (· ≥ ·) : List ℕ) : Multiset ℕ) = R := Multiset.sort_eq R (· ≥ ·)
    have hw_pos : ∀ x ∈ R.sort (· ≥ ·), 0 < x := fun x hx ↦
      p.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) (by simpa using hx))
    have hw_sort := Multiset.pairwise_sort R (· ≥ ·)
    have hw_sum : (R.sort (· ≥ ·)).sum = 3 := by rw [← Multiset.sum_coe, hw_eq, hR_sum]
    generalize R.sort (· ≥ ·) = w at hw_eq hw_pos hw_sort hw_sum
    have hw_cases : w = [3] ∨ w = [2, 1] ∨ w = [1, 1, 1] := by
      rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩
      all_goals simp_all
      all_goals omega
    rcases hw_cases with hw | hw | hw
    · left
      apply Nat.Partition.ext
      rw [← hR_add, ← hw_eq, hw, partitionSeven322_parts]
      decide
    · right; left
      apply Nat.Partition.ext
      rw [← hR_add, ← hw_eq, hw, partitionSeven2221_parts]
      decide
    · right; right
      apply Nat.Partition.ext
      rw [← hR_add, ← hw_eq, hw, partitionSeven22111_parts]
      decide
  · rintro (rfl | rfl | rfl)
    · rw [largestRepeatedAtLeast_def, partitionSeven322_parts]; decide
    · rw [largestRepeatedAtLeast_def, partitionSeven2221_parts]; decide
    · rw [largestRepeatedAtLeast_def, partitionSeven22111_parts]; decide

/-- There are `3` partitions of `7` whose largest repeated part is `2`. -/
theorem card_largestRepeatedSet_seven_two_two : #(largestRepeatedSet 7 2 2) = 3 := by
  rw [largestRepeatedSet_seven_two_two]
  have h12 : partitionSeven322 ≠ partitionSeven2221 := fun h ↦ by
    have hp := congrArg Nat.Partition.parts h
    rw [partitionSeven322_parts, partitionSeven2221_parts] at hp
    exact absurd hp (by decide)
  have h13 : partitionSeven322 ≠ partitionSeven22111 := fun h ↦ by
    have hp := congrArg Nat.Partition.parts h
    rw [partitionSeven322_parts, partitionSeven22111_parts] at hp
    exact absurd hp (by decide)
  have h23 : partitionSeven2221 ≠ partitionSeven22111 := fun h ↦ by
    have hp := congrArg Nat.Partition.parts h
    rw [partitionSeven2221_parts, partitionSeven22111_parts] at hp
    exact absurd hp (by decide)
  simp [h12, h13, h23]

/-- Equinumerosity for the worked example $n = 7, k = 2, d = 2$. -/
theorem card_divisibleCountSet_seven_two_two_eq :
    #(divisibleCountSet 7 2 2) = #(largestRepeatedSet 7 2 2) := by
  rw [card_divisibleCountSet_seven_two_two, card_largestRepeatedSet_seven_two_two]

private theorem largestPart_partition_one (p : Nat.Partition 1) : p.largestPart = 1 := by
  rw [Nat.Partition.largestPart_eq_iff Nat.one_pos, Nat.Partition.partition_one_parts]
  simp

/-- At `(n, k, d) = (1, 0, 0)`, every partition of `1` has `0` parts divisible by `0`, whereas no
partition of `1` has largest `0`-repeated part equal to `0`. -/
theorem card_divisibleCountSet_one_zero_zero :
    #(divisibleCountSet 1 0 0) = 1 ∧ #(largestRepeatedSet 1 0 0) = 0 := by
  constructor
  · have huniv : divisibleCountSet 1 0 0 = Finset.univ := by
      rw [Finset.eq_univ_iff_forall]
      intro p
      simp
    rw [huniv, Finset.card_univ]
    exact Fintype.card_unique
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro p hp
    rw [mem_largestRepeatedSet, largestRepeatedAtLeast_zero_left, largestPart_partition_one] at hp
    omega

/-- Boundary witness showing `#(divisibleCountSet 1 0 0) ≠ #(largestRepeatedSet 1 0 0)` at
`d = 0`. -/
theorem card_divisibleCountSet_ne_card_largestRepeatedSet_zero :
    #(divisibleCountSet 1 0 0) ≠ #(largestRepeatedSet 1 0 0) := by
  obtain ⟨h₁, h₂⟩ := card_divisibleCountSet_one_zero_zero
  omega

/-- At `(n, k, d) = (1, 1, 0)`, no partition of `1` has `1` part divisible by `0`, whereas the
unique partition `(1)` has largest `0`-repeated part equal to `1`. -/
theorem card_divisibleCountSet_one_one_zero :
    #(divisibleCountSet 1 1 0) = 0 ∧ #(largestRepeatedSet 1 1 0) = 1 := by
  constructor
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro p hp
    simp at hp
  · have huniv : largestRepeatedSet 1 1 0 = Finset.univ := by
      rw [Finset.eq_univ_iff_forall]
      intro p
      simp [largestPart_partition_one p]
    rw [huniv, Finset.card_univ]
    exact Fintype.card_unique

/-- If parts are quantified over all positive integers rather than parts present in `p`, the set
`{i : ℕ | 1 ≤ i ∧ 0 ≤ p.parts.count i}` has no greatest element `k`. -/
theorem not_isGreatest_pos_count_nonneg (n k : ℕ) (p : n.Partition) :
    ¬ IsGreatest {i : ℕ | 1 ≤ i ∧ 0 ≤ p.parts.count i} k := by
  intro h
  have hmem : k + 1 ∈ {i : ℕ | 1 ≤ i ∧ 0 ≤ p.parts.count i} :=
    ⟨by omega, Nat.zero_le (p.parts.count (k + 1))⟩
  have hle : k + 1 ≤ k := h.2 hmem
  omega

/-- Sharpness of `1 ≤ k` for finite-bound equinumerosity: at `(n, k, d, m) = (1, 0, 2, 1)`,
`#(partSetA 1 0 2 1) = 1` whereas `#(partSetB 1 0 2 1) = 0`. -/
theorem card_partSetA_ne_card_partSetB_zero_k :
    #(partSetA 1 0 2 1) = 1 ∧ #(partSetB 1 0 2 1) = 0 := by
  constructor
  · have huniv : partSetA 1 0 2 1 = Finset.univ := by
      rw [Finset.eq_univ_iff_forall]
      intro p
      rw [mem_partSetA, divisiblePartCount_def, Nat.Partition.partition_one_parts]
      decide
    rw [huniv, Finset.card_univ]
    exact Fintype.card_unique
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro p hp
    rw [mem_partSetB_of_le (by omega)] at hp
    have h0 : p.parts.count 0 = 0 := p.count_parts_zero
    omega

/-- Sharpness of `1 ≤ d` for finite-bound equinumerosity: at `(n, k, d, m) = (0, 1, 0, 1)`,
`#(partSetA 0 1 0 1) = 0` whereas `#(partSetB 0 1 0 1) = 1`. -/
theorem card_partSetA_ne_card_partSetB_zero_d :
    #(partSetA 0 1 0 1) = 0 ∧ #(partSetB 0 1 0 1) = 1 := by
  constructor
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro p hp
    rw [mem_partSetA, divisiblePartCount_zero_left] at hp
    omega
  · have huniv : partSetB 0 1 0 1 = Finset.univ := by
      rw [Finset.eq_univ_iff_forall]
      intro p
      rw [mem_partSetB_of_le (by omega), Nat.Partition.partition_zero_parts]
      simp
    rw [huniv, Finset.card_univ]
    exact Fintype.card_unique

end Papers.arxiv_2312_09973
