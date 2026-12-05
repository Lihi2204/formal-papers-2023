module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannah E. Burson, Hayan Nam, Simone
   Sisneros-Thiry, "On integer partitions corresponding to numerical semigroups",
   arXiv:2302.08391, https://arxiv.org/abs/2302.08391. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_08391.Defs

/-!
# Core Multiplicity Surgery, `pBar` Comparison, and `PMDist` Bijection

This module provides the shared partition-surgery primitives and proves the foundational
multiplicity enumeration results of Burson–Nam–Sisneros-Thiry under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2302_08391.pm_le_pBar`, `Papers.arxiv_2302_08391.pm_eq_pBar`:
  upper bound `PM n m ≤ pBar (n + 1 - m)` for positive `n, m` and equality when `n < 2 * m` and
  `m ≤ n + 1`.
- `Papers.arxiv_2302_08391.pm_equiv_pmDist`, `Papers.arxiv_2302_08391.pm_eq_pmDist`:
  explicit bijection `PMSet n j ≃ PMDistSet (n + 2) (j + 1)` and cardinality identity for
  `0 < j`, `j + 1 ≤ n ≤ 3 * j`.
- Partition surgery helpers (`ofList`, `removeOnes`, `addOnes`, `bumpLargestAndAddOne`,
  `lowerLargestAndDropOne`, and associated hook/beta-set lemmas) used across multiplicity
  recurrences.

## Source correspondence

- `main.tex` (`sec:multiplicity`, Proposition
  `prop:MultPartitionNumbers` and Lemma `Lemma:multInjection`).

## Formalization Notes

- In `arXiv:2302.08391v1`, the bijection `PMSet n j ≃ PMDistSet (n + 2) (j + 1)` requires
  `j + 1 ≤ n` in addition to `0 < j` and `n ≤ 3 * j` (at `n = j = 1`,
  `PM 1 1 = 0 ≠ 1 = PMDist 3 2`; at `n = j ≥ 2`, `PM j j = 0 ≠ 1 = PMDist (j + 2) (j + 1)`).
-/

@[expose] public section

namespace Papers.arxiv_2302_08391

/-! ### Partition surgery and Young diagram helpers -/

/-- Construct a partition of `n` from a list of positive parts summing to `n`. -/
def ofList {n : ℕ} (l : List ℕ) (hpos : ∀ x ∈ l, 0 < x) (hsum : l.sum = n) :
    n.Partition where
  parts := (l : Multiset ℕ)
  parts_pos hx := hpos _ (Multiset.mem_coe.mp hx)
  parts_sum := by simpa using hsum

/-- Multiset of parts of `ofList l hpos hsum`. -/
theorem ofList_parts {n : ℕ} (l : List ℕ) (hpos : ∀ x ∈ l, 0 < x) (hsum : l.sum = n) :
    (ofList l hpos hsum).parts = (l : Multiset ℕ) := rfl

/-- A partition whose descending sort equals `l` equals `ofList l hpos hsum`. -/
theorem eq_ofList_of_sort {n : ℕ} {p : n.Partition} {l : List ℕ}
    (hpos : ∀ x ∈ l, 0 < x) (hsum : l.sum = n) (hsort : p.parts.sort (· ≥ ·) = l) :
    p = ofList l hpos hsum := by
  apply Nat.Partition.ext
  rw [ofList_parts, ← hsort, Multiset.sort_eq]

/-- Largest part of `ofList (a :: t)` when all elements of `t` are at most `a`. -/
theorem largestPart_ofList_cons {n a : ℕ} {t : List ℕ}
    (hpos : ∀ x ∈ a :: t, 0 < x) (hsum : (a :: t).sum = n) (hle : ∀ x ∈ t, x ≤ a) :
    (ofList (a :: t) hpos hsum).largestPart = a := by
  rw [Nat.Partition.largestPart_eq_iff (hpos a (by simp)), ofList_parts]
  refine ⟨by simp, fun x hx ↦ ?_⟩
  simp only [Multiset.mem_coe, List.mem_cons] at hx
  rcases hx with rfl | hx'
  · exact le_rfl
  · exact hle x hx'

/-- If all elements of `l` are at least `2`, then `1` is not a part of `ofList l`. -/
theorem not_mem_one_ofList {n : ℕ} {l : List ℕ} (hpos : ∀ x ∈ l, 0 < x)
    (hsum : l.sum = n) (hge2 : ∀ x ∈ l, 2 ≤ x) : 1 ∉ (ofList l hpos hsum).parts :=
  fun h ↦ by have := hge2 1 (Multiset.mem_coe.mp h); omega

/-- Remove `m - 1` parts of size `1` from a partition `p` of `n`. -/
def removeOnes {n m r : ℕ} (hsum : n - (m - 1) = r) (p : n.Partition)
    (hc : m - 1 ≤ p.parts.count 1) : r.Partition where
  parts := p.parts - Multiset.replicate (m - 1) 1
  parts_pos hi := p.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hi)
  parts_sum := by
    have hsub : Multiset.replicate (m - 1) 1 ≤ p.parts :=
      Multiset.le_count_iff_replicate_le.mp hc
    have hsum' := congrArg Multiset.sum (Multiset.sub_add_cancel hsub)
    rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one, p.parts_sum] at hsum'
    omega

/-- Multiset of parts of `removeOnes hsum p hc`. -/
theorem removeOnes_parts {n m r : ℕ} (hsum : n - (m - 1) = r) (p : n.Partition)
    (hc : m - 1 ≤ p.parts.count 1) :
    (removeOnes hsum p hc).parts = p.parts - Multiset.replicate (m - 1) 1 := rfl

/-- `removeOnes` is injective on partitions with at least `m - 1` parts of size `1`. -/
theorem removeOnes_inj {n m r : ℕ} {hsum : n - (m - 1) = r} {p₁ p₂ : n.Partition}
    {hc₁ : m - 1 ≤ p₁.parts.count 1} {hc₂ : m - 1 ≤ p₂.parts.count 1}
    (heq : removeOnes hsum p₁ hc₁ = removeOnes hsum p₂ hc₂) : p₁ = p₂ := by
  apply Nat.Partition.ext
  have hparts := congrArg Nat.Partition.parts heq
  rw [removeOnes_parts, removeOnes_parts] at hparts
  have hs₁ := Multiset.le_count_iff_replicate_le.mp hc₁
  have hs₂ := Multiset.le_count_iff_replicate_le.mp hc₂
  rw [← Multiset.sub_add_cancel hs₁, ← Multiset.sub_add_cancel hs₂, hparts]

/-- Append `m - 1` parts of size `1` to a partition `q` of `r`. -/
def addOnes {r n m : ℕ} (hsum : r + (m - 1) = n) (q : r.Partition) :
    n.Partition where
  parts := q.parts + Multiset.replicate (m - 1) 1
  parts_pos hi := by
    rcases Multiset.mem_add.mp hi with hq | hr
    · exact q.parts_pos hq
    · rw [(Multiset.mem_replicate.mp hr).2]; exact Nat.one_pos
  parts_sum := by
    rw [Multiset.sum_add, q.parts_sum, Multiset.sum_replicate, smul_eq_mul, mul_one]
    exact hsum

/-- Multiset of parts of `addOnes hsum q`. -/
theorem addOnes_parts {r n m : ℕ} (hsum : r + (m - 1) = n) (q : r.Partition) :
    (addOnes hsum q).parts = q.parts + Multiset.replicate (m - 1) 1 := rfl

private theorem count_one_le_size {n : ℕ} (p : n.Partition) : p.parts.count 1 ≤ n :=
  (Multiset.count_le_card 1 p.parts).trans p.card_parts_le

/-- Removing all `m - 1` parts of size `1` leaves a partition with no parts of size `1`. -/
theorem removeOnes_notMem_one {n m r : ℕ} (hsum : n - (m - 1) = r)
    {p : n.Partition} (hc : p.parts.count 1 = m - 1) :
    1 ∉ (removeOnes hsum p hc.ge).parts := by
  rw [← Multiset.count_eq_zero, removeOnes_parts, Multiset.count_sub,
    Multiset.count_replicate_self, hc, Nat.sub_self]

/-- Appending `m - 1` parts of size `1` to a `1`-free partition produces multiplicity `m`. -/
theorem mult_addOnes {r n m : ℕ} (hm : 0 < m) (hsum : r + (m - 1) = n)
    {q : r.Partition} (hq : 1 ∉ q.parts) : mult (addOnes hsum q) = m := by
  rw [mult_def, addOnes_parts, Multiset.count_add, Multiset.count_replicate_self,
    Multiset.count_eq_zero.mpr hq, zero_add]
  omega

/-- Appending `m - 1` parts of size `1` to a nonempty `1`-free partition preserves `largestPart`. -/
theorem largestPart_addOnes {r n m : ℕ} (hsum : r + (m - 1) = n)
    {q : r.Partition} (hr : 0 < r) (hq : 1 ∉ q.parts) :
    (addOnes hsum q).largestPart = q.largestPart := by
  have hmem := Nat.Partition.largestPart_mem_parts hr q
  have hge2 : 2 ≤ q.largestPart := by
    have := q.parts_pos hmem
    have hne : q.largestPart ≠ 1 := fun h ↦ hq (h ▸ hmem)
    omega
  rw [Nat.Partition.largestPart_eq_iff (by omega), addOnes_parts, Multiset.mem_add]
  refine ⟨Or.inl hmem, fun a ha ↦ ?_⟩
  rcases Multiset.mem_add.mp ha with ha' | ha'
  · exact Nat.Partition.le_largestPart_of_mem ha'
  · rw [(Multiset.mem_replicate.mp ha').2]; omega

/-- Appending `m - 1` ones to a nonempty `1`-free partition preserves the multiplicity of
`largestPart`. -/
theorem count_largestPart_addOnes {r n m : ℕ} (hsum : r + (m - 1) = n)
    {q : r.Partition} (hr : 0 < r) (hq : 1 ∉ q.parts) :
    (addOnes hsum q).parts.count (addOnes hsum q).largestPart =
      q.parts.count q.largestPart := by
  have hmem := Nat.Partition.largestPart_mem_parts hr q
  have hne : q.largestPart ≠ 1 := fun h ↦ hq (h ▸ hmem)
  rw [largestPart_addOnes hsum hr hq, addOnes_parts, Multiset.count_add,
    Multiset.count_replicate]
  split_ifs with h
  · exact absurd h.symm hne
  · exact add_zero _

/-- Appending `m - 1` ones to a nonempty `1`-free partition adds `m - 1` to `frob`. -/
theorem frob_addOnes {r n m : ℕ} (hsum : r + (m - 1) = n)
    {q : r.Partition} (hr : 0 < r) (hq : 1 ∉ q.parts) :
    frob (addOnes hsum q) = frob q + (m - 1) := by
  have hn : 0 < n := by omega
  rw [frob_eq_largestPart_add_card_sub_one hn, frob_eq_largestPart_add_card_sub_one hr,
    largestPart_addOnes hsum hr hq, addOnes_parts, Multiset.card_add, Multiset.card_replicate]
  have hpos : 0 < q.parts.card :=
    Multiset.card_pos.mpr (fun h0 ↦ by simpa [h0] using Nat.Partition.largestPart_mem_parts hr q)
  omega

private theorem count_sort_parts {n : ℕ} (p : n.Partition) (x : ℕ) :
    (p.parts.sort (· ≥ ·)).count x = p.parts.count x := by
  rw [← Multiset.coe_count, Multiset.sort_eq]

/-- Sorting a decreasing-pairwise list coerced to a multiset recovers the list. -/
theorem coe_sort_ge_of_pairwise :
    ∀ {l : List ℕ}, l.Pairwise (· ≥ ·) → (l : Multiset ℕ).sort (· ≥ ·) = l
  | [], _ => Multiset.sort_zero (· ≥ ·)
  | a :: l, h => by
    rw [List.pairwise_cons] at h
    rw [← Multiset.cons_coe, Multiset.sort_cons a l (· ≥ ·) (by simpa using h.1),
      coe_sort_ge_of_pairwise h.2]

/-- Equality of the top two rows of the Young diagram holds iff `largestPart` appears at least
twice. -/
theorem rowLen_zero_eq_rowLen_one_iff {n : ℕ} {p : n.Partition}
    (hcard : 2 ≤ p.parts.card) :
    (YoungDiagram.ofPartition p).rowLen 0 = (YoungDiagram.ofPartition p).rowLen 1 ↔
      2 ≤ p.parts.count p.largestPart := by
  set l := p.parts.sort (· ≥ ·)
  have hl_len : l.length = p.parts.card := Multiset.length_sort _
  have hl_pair : l.Pairwise (· ≥ ·) := Multiset.pairwise_sort _ _
  have hrow0 : (YoungDiagram.ofPartition p).rowLen 0 = l.getD 0 0 :=
    YoungDiagram.rowLen_ofPartition p 0
  have hrow1 : (YoungDiagram.ofPartition p).rowLen 1 = l.getD 1 0 :=
    YoungDiagram.rowLen_ofPartition p 1
  have hl_lp : p.largestPart = l.getD 0 0 := by
    rw [Nat.Partition.largestPart_eq_rowLen_zero, hrow0]
  rw [hrow0, hrow1, hl_lp, ← count_sort_parts p]
  change l.getD 0 0 = l.getD 1 0 ↔ 2 ≤ l.count (l.getD 0 0)
  rcases l with _ | ⟨a, _ | ⟨b, t⟩⟩
  · simp at hl_len; omega
  · simp at hl_len; omega
  · rw [List.pairwise_cons] at hl_pair
    have hab : b ≤ a := hl_pair.1 b (by simp)
    have hta : ∀ x ∈ t, x ≤ b := (List.pairwise_cons.mp hl_pair.2).1
    change a = b ↔ 2 ≤ (a :: b :: t).count a
    simp only [List.count_cons, beq_self_eq_true, ↓reduceIte]
    by_cases hba : b = a
    · subst hba; simp
    · have ha_notMem : a ∉ t := fun hx ↦ hba (le_antisymm hab (hta a hx))
      have hbeq : (b == a) = false := beq_false_of_ne hba
      rw [hbeq, List.count_eq_zero.mpr ha_notMem]
      simp [Ne.symm hba]

/-- Strict inequality between the top two rows holds iff `largestPart` has multiplicity `1`. -/
theorem rowLen_one_lt_rowLen_zero_iff {n : ℕ} {p : n.Partition}
    (hcard : 2 ≤ p.parts.card) :
    (YoungDiagram.ofPartition p).rowLen 1 < (YoungDiagram.ofPartition p).rowLen 0 ↔
      p.parts.count p.largestPart = 1 := by
  have hn : 0 < n := by have := Nat.Partition.card_parts_le (μ := p); omega
  have hanti := (YoungDiagram.ofPartition p).rowLen_anti 0 1 (by omega)
  have hpos : 1 ≤ p.parts.count p.largestPart :=
    Multiset.count_pos.mpr (Nat.Partition.largestPart_mem_parts hn p)
  have heq := rowLen_zero_eq_rowLen_one_iff hcard
  omega

/-- Membership criterion in `p.betaSet` when `p` splits as a descending list `front` of parts
`≥ 2` plus `m` parts of size `1`. -/
theorem mem_betaSet_front_replicate_ones_iff {n m : ℕ} {p : n.Partition}
    {front : List ℕ} (hparts : p.parts = (front : Multiset ℕ) + Multiset.replicate m 1)
    (hpair : front.Pairwise (· ≥ ·)) (hge2 : ∀ a ∈ front, 2 ≤ a) (x : ℕ) :
    x ∈ p.betaSet ↔
      (∃ i < front.length, front.getD i 0 + (front.length + m - 1 - i) = x) ∨
        (1 ≤ x ∧ x ≤ m) := by
  have hlist : (front ++ List.replicate m 1).Pairwise (· ≥ ·) := by
    rw [List.pairwise_append]
    refine ⟨hpair, List.pairwise_replicate.mpr (Or.inr le_rfl), fun a ha b hb ↦ ?_⟩
    rw [(List.mem_replicate.mp hb).2]
    exact (hge2 a ha).trans' (by omega)
  have hcoe : p.parts = ((front ++ List.replicate m 1 : List ℕ) : Multiset ℕ) := by
    rw [hparts, ← Multiset.coe_replicate, ← Multiset.coe_add]
  have hsort : p.parts.sort (· ≥ ·) = front ++ List.replicate m 1 := by
    rw [hcoe, coe_sort_ge_of_pairwise hlist]
  have hcard : p.parts.card = front.length + m := by
    rw [hparts, Multiset.card_add, Multiset.coe_card, Multiset.card_replicate]
  have hcol0 : (YoungDiagram.ofPartition p).colLen 0 = front.length + m := by
    rw [YoungDiagram.colLen_zero_ofPartition, hcard]
  rw [Nat.Partition.mem_betaSet_iff]
  constructor
  · rintro ⟨i, hi, heq⟩
    rw [hcard] at hi
    rw [← YoungDiagram.firstColHook_apply,
      YoungDiagram.firstColHook_eq_rowLen_add (by rw [hcol0]; exact hi),
      hcol0, YoungDiagram.rowLen_ofPartition, hsort] at heq
    by_cases hif : i < front.length
    · refine Or.inl ⟨i, hif, ?_⟩
      rwa [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hif,
        ← List.getD_eq_getElem _ _ hif] at heq
    · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_right (by omega),
        List.getElem_replicate] at heq
      exact Or.inr ⟨by omega, by omega⟩
  · rintro (⟨i, hi, rfl⟩ | ⟨hx1, hxm⟩)
    · refine ⟨i, by rw [hcard]; omega, ?_⟩
      rw [← YoungDiagram.firstColHook_apply,
        YoungDiagram.firstColHook_eq_rowLen_add (by rw [hcol0]; omega),
        hcol0, YoungDiagram.rowLen_ofPartition, hsort,
        List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hi,
        ← List.getD_eq_getElem _ _ hi]
    · refine ⟨front.length + m - x, by rw [hcard]; omega, ?_⟩
      rw [← YoungDiagram.firstColHook_apply,
        YoungDiagram.firstColHook_eq_rowLen_add (by rw [hcol0]; omega),
        hcol0, YoungDiagram.rowLen_ofPartition, hsort,
        List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_right (by omega),
        List.getElem_replicate]
      omega

/-- A partition gives a numerical semigroup iff `numSet p` is closed under addition on elements
at least `mult p`. -/
theorem isNumSemigroupPartition_iff_ge_mult {n : ℕ} (p : n.Partition) :
    IsNumSemigroupPartition p ↔
      ∀ x, mult p ≤ x → ∀ y, mult p ≤ y → x ∈ numSet p → y ∈ numSet p → x + y ∈ numSet p := by
  refine ⟨fun h x _ y _ hx hy ↦ h x hx y hy, fun h x hx y hy ↦ ?_⟩
  rcases Nat.eq_zero_or_pos x with rfl | hx0
  · simpa using hy
  rcases Nat.eq_zero_or_pos y with rfl | hy0
  · simpa using hx
  exact h x (mult_le_of_mem_numSet p hx0 hx) y (mult_le_of_mem_numSet p hy0 hy) hx hy

/-- If `frob p = 2 * mult p`, then `p` cannot correspond to a numerical semigroup. -/
theorem not_isNumSemigroupPartition_of_frob_eq_two_mul {n m : ℕ} (hn : 0 < n)
    {p : n.Partition} (hm : mult p = m) (hf : frob p = 2 * m) :
    ¬ IsNumSemigroupPartition p := by
  intro hns
  have hmem := mult_mem_numSet p
  have hsum := hns (mult p) hmem (mult p) hmem
  rw [mem_numSet_iff, hm, ← two_mul, ← hf] at hsum
  exact hsum (frob_mem_betaSet hn p)

/-- Sum lower bound `2 * p.largestPart + 2 * (p.parts.card - 2) ≤ n` when `1 ∉ p.parts` and
`p.largestPart` occurs at least twice. -/
theorem sum_two_mul_largestPart_add_two_mul_card_sub_two_le {n : ℕ} (p : n.Partition)
    (h1 : 1 ∉ p.parts) (hlp : 2 ≤ p.parts.count p.largestPart) :
    2 * p.largestPart + 2 * (p.parts.card - 2) ≤ n := by
  have hrep : Multiset.replicate 2 p.largestPart ≤ p.parts :=
    Multiset.le_count_iff_replicate_le.mp hlp
  have hsum := congrArg Multiset.sum (Multiset.sub_add_cancel hrep)
  rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, p.parts_sum] at hsum
  have hcard := congrArg Multiset.card (Multiset.sub_add_cancel hrep)
  rw [Multiset.card_add, Multiset.card_replicate] at hcard
  have hge2 : ∀ x ∈ p.parts - Multiset.replicate 2 p.largestPart, 2 ≤ x := fun x hx ↦ by
    have hmem := Multiset.mem_of_le (Multiset.sub_le_self _ _) hx
    have := p.parts_pos hmem; have hne : x ≠ 1 := fun h ↦ h1 (h ▸ hmem); omega
  have hle := Multiset.card_nsmul_le_sum hge2
  rw [smul_eq_mul, mul_comm] at hle
  omega

/-- Number of parts `> 1` plus number of parts `= 1` equals `p.parts.card`. -/
theorem colLen_one_add_count_one {n : ℕ} (p : n.Partition) :
    (YoungDiagram.ofPartition p).colLen 1 + p.parts.count 1 = p.parts.card := by
  rw [YoungDiagram.colLen_ofPartition]
  have hsplit : (p.parts.filter (1 < ·)).card + (p.parts.filter (¬ 1 < ·)).card = p.parts.card := by
    rw [← Multiset.card_add, Multiset.filter_add_not]
  have hones : p.parts.filter (¬ 1 < ·) = Multiset.replicate (p.parts.count 1) 1 := by
    ext k
    by_cases hk : k = 1
    · subst hk; simp
    · by_cases hm : k ∈ p.parts
      · have hgt : 1 < k := Nat.lt_of_le_of_ne (p.parts_pos hm) (Ne.symm hk)
        simp [hgt.not_ge, Multiset.mem_replicate, hk]
      · simp [hm, Multiset.mem_replicate, hk]
  rw [hones, Multiset.card_replicate] at hsplit
  exact hsplit

/-- Expression for `n` in terms of `frob p` and the sum of `rowLen r - 1` for
`1 ≤ r < colLen 1`. -/
theorem card_eq_frob_add_sum_rowLen_sub_one {n : ℕ} (p : n.Partition)
    (hk : 1 ≤ (YoungDiagram.ofPartition p).colLen 1) :
    n = frob p + ∑ r ∈ Finset.Ico 1 ((YoungDiagram.ofPartition p).colLen 1),
      ((YoungDiagram.ofPartition p).rowLen r - 1) := by
  set μ := YoungDiagram.ofPartition p
  set k := μ.colLen 1
  have hcol0 : μ.colLen 0 = p.parts.card := YoungDiagram.colLen_zero_ofPartition p
  have hk_le : k ≤ μ.colLen 0 := μ.colLen_anti 0 1 (by omega)
  have hn : 0 < n := by have := Nat.Partition.card_parts_le (μ := p); omega
  have hsum : n = ∑ r ∈ Finset.range (μ.colLen 0), μ.rowLen r := by
    rw [← YoungDiagram.card_ofPartition p, YoungDiagram.card_eq_sum_range_rowLen μ le_rfl]
  have hsplit1 : ∑ r ∈ Finset.range (μ.colLen 0), μ.rowLen r =
      ∑ r ∈ Finset.range k, μ.rowLen r + ∑ r ∈ Finset.Ico k (μ.colLen 0), μ.rowLen r := by
    rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive μ.rowLen (Nat.zero_le k) hk_le,
      ← Finset.range_eq_Ico]
  have hsplit0 : ∑ r ∈ Finset.range k, μ.rowLen r =
      μ.rowLen 0 + ∑ r ∈ Finset.Ico 1 k, μ.rowLen r := by
    rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive μ.rowLen (by omega : 0 ≤ 1) hk,
      ← Finset.range_eq_Ico, Finset.range_one, Finset.sum_singleton]
  have htail : ∑ r ∈ Finset.Ico k (μ.colLen 0), μ.rowLen r = μ.colLen 0 - k := by
    have hcongr : ∑ r ∈ Finset.Ico k (μ.colLen 0), μ.rowLen r =
        ∑ _ ∈ Finset.Ico k (μ.colLen 0), 1 := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_Ico] at hr
      have hpos := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hr.2)
      have hle : ¬ 1 < μ.rowLen r := by
        rw [← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen]; omega
      omega
    rw [hcongr, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
  have hmid : ∑ r ∈ Finset.Ico 1 k, μ.rowLen r =
      (∑ r ∈ Finset.Ico 1 k, (μ.rowLen r - 1)) + (k - 1) := by
    have hcongr : ∑ r ∈ Finset.Ico 1 k, μ.rowLen r =
        ∑ r ∈ Finset.Ico 1 k, ((μ.rowLen r - 1) + 1) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_Ico] at hr
      have hgt1 := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hr.2)
      omega
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
  have hf := frob_eq_rowLen_zero_add_card_sub_one hn p
  change frob p = μ.rowLen 0 + p.parts.card - 1 at hf
  omega

private theorem firstColHook_add_excess_eq {n : ℕ} (p : n.Partition) {i : ℕ}
    (hi0 : 1 ≤ i) (hik : i < (YoungDiagram.ofPartition p).colLen 1) :
    (YoungDiagram.ofPartition p).firstColHook i +
        (∑ r ∈ Finset.Ico 1 i, ((YoungDiagram.ofPartition p).rowLen r - 1)) +
        ∑ r ∈ Finset.Ico (i + 1) ((YoungDiagram.ofPartition p).colLen 1),
          ((YoungDiagram.ofPartition p).rowLen r - 2) =
      (n - frob p) + mult p := by
  set μ := YoungDiagram.ofPartition p
  have hcol0 : μ.colLen 0 = p.parts.card := YoungDiagram.colLen_zero_ofPartition p
  have hk_le : μ.colLen 1 ≤ μ.colLen 0 := μ.colLen_anti 0 1 (by omega)
  have hi : i < μ.colLen 0 := hik.trans_le hk_le
  have hi_card : i < p.parts.card := hcol0 ▸ hi
  have hcnt : μ.colLen 1 + p.parts.count 1 = p.parts.card := colLen_one_add_count_one p
  have hn : 0 < n := by have := Nat.Partition.card_parts_le (μ := p); omega
  have hf_le := frob_le hn p
  have hcard := card_eq_frob_add_sum_rowLen_sub_one p (hi0.trans hik.le)
  change n = frob p + ∑ r ∈ Finset.Ico 1 (μ.colLen 1), (μ.rowLen r - 1) at hcard
  have hsplit : ∑ r ∈ Finset.Ico 1 (μ.colLen 1), (μ.rowLen r - 1) =
      (∑ r ∈ Finset.Ico 1 i, (μ.rowLen r - 1)) + (μ.rowLen i - 1) +
        ∑ r ∈ Finset.Ico (i + 1) (μ.colLen 1), (μ.rowLen r - 1) := by
    have h1 := (Finset.sum_Ico_consecutive (fun r ↦ μ.rowLen r - 1) hi0 hik.le).symm
    have h2 := Finset.sum_eq_sum_Ico_succ_bot hik (fun r ↦ μ.rowLen r - 1)
    rw [h1, h2, add_assoc]
  have htail : ∑ r ∈ Finset.Ico (i + 1) (μ.colLen 1), (μ.rowLen r - 1) =
      (∑ r ∈ Finset.Ico (i + 1) (μ.colLen 1), (μ.rowLen r - 2)) + (μ.colLen 1 - (i + 1)) := by
    have hcongr : ∑ r ∈ Finset.Ico (i + 1) (μ.colLen 1), (μ.rowLen r - 1) =
        ∑ r ∈ Finset.Ico (i + 1) (μ.colLen 1), ((μ.rowLen r - 2) + 1) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_Ico] at hr
      have hgt1 := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hr.2)
      omega
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
  have hrow_i : 1 < μ.rowLen i :=
    YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hik)
  rw [YoungDiagram.firstColHook_eq_rowLen_add hi, hcol0, mult_def]
  change μ.rowLen i + (p.parts.card - 1 - i) +
      (∑ r ∈ Finset.Ico 1 i, (μ.rowLen r - 1)) +
      ∑ r ∈ Finset.Ico (i + 1) (μ.colLen 1), (μ.rowLen r - 2) =
    n - frob p + (p.parts.count 1 + 1)
  omega

private theorem firstColHook_lt_frob_le {n : ℕ} (p : n.Partition) {i : ℕ}
    (hi0 : 1 ≤ i) (hi : i < (YoungDiagram.ofPartition p).colLen 0) :
    (YoungDiagram.ofPartition p).firstColHook i ≤ (n - frob p) + mult p := by
  set μ := YoungDiagram.ofPartition p
  have hcol0 : μ.colLen 0 = p.parts.card := YoungDiagram.colLen_zero_ofPartition p
  have hi_card : i < p.parts.card := hcol0 ▸ hi
  have hcnt : μ.colLen 1 + p.parts.count 1 = p.parts.card := colLen_one_add_count_one p
  have hn : 0 < n := by have := Nat.Partition.card_parts_le (μ := p); omega
  have hf_le := frob_le hn p
  by_cases hik : μ.colLen 1 ≤ i
  · have hrow1 : μ.rowLen i = 1 := by
      have hpos := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hi)
      have hle : ¬ 1 < μ.rowLen i := by
        rw [← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen]; omega
      omega
    rw [YoungDiagram.firstColHook_eq_rowLen_add hi, hrow1, hcol0, mult_def]
    omega
  · have hex := firstColHook_add_excess_eq p hi0 (Nat.not_le.mp hik)
    change μ.firstColHook i + _ + _ = _ at hex
    omega

/-- Any gap strictly smaller than `frob p` is at most `(n - frob p) + mult p`. -/
theorem mem_betaSet_lt_frob_le {n : ℕ} (p : n.Partition) {h : ℕ}
    (hh : h ∈ p.betaSet) (hlt : h < frob p) : h ≤ (n - frob p) + mult p := by
  rw [Nat.Partition.betaSet_def, YoungDiagram.mem_betaSet_iff] at hh
  rcases hh with ⟨i, hi, rfl⟩
  have hi0 : 1 ≤ i := by
    by_contra! h0
    have hi0' : i = 0 := by omega
    subst hi0'
    have hn : 0 < n := by
      have := Nat.Partition.card_parts_le (μ := p)
      have := YoungDiagram.colLen_zero_ofPartition p
      omega
    rw [YoungDiagram.firstColHook_apply, ← frob_of_pos hn p] at hlt
    exact hlt.false
  exact firstColHook_lt_frob_le p hi0 hi

/-- Extremal characterization of a first-column hook achieving `(n - frob p) + mult p`. -/
theorem firstColHook_lt_frob_eq_iff {n : ℕ} (p : n.Partition) {i : ℕ}
    (hi0 : 1 ≤ i) (hi : i < (YoungDiagram.ofPartition p).colLen 0)
    (heq : (YoungDiagram.ofPartition p).firstColHook i = (n - frob p) + mult p) :
    i = 1 ∧ 1 < (YoungDiagram.ofPartition p).rowLen 1 ∧
      ∀ r, 2 ≤ r → r < (YoungDiagram.ofPartition p).colLen 1 →
        (YoungDiagram.ofPartition p).rowLen r = 2 := by
  set μ := YoungDiagram.ofPartition p
  have hcol0 : μ.colLen 0 = p.parts.card := YoungDiagram.colLen_zero_ofPartition p
  have hi_card : i < p.parts.card := hcol0 ▸ hi
  have hcnt : μ.colLen 1 + p.parts.count 1 = p.parts.card := colLen_one_add_count_one p
  have hn : 0 < n := by have := Nat.Partition.card_parts_le (μ := p); omega
  have hf_le := frob_le hn p
  by_cases hik : μ.colLen 1 ≤ i
  · have hrow1 : μ.rowLen i = 1 := by
      have hpos := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hi)
      have hle : ¬ 1 < μ.rowLen i := by
        rw [← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen]; omega
      omega
    rw [YoungDiagram.firstColHook_eq_rowLen_add hi, hrow1, hcol0, mult_def] at heq
    omega
  · have hik' : i < μ.colLen 1 := Nat.not_le.mp hik
    have hex := firstColHook_add_excess_eq p hi0 hik'
    change μ.firstColHook i + (∑ r ∈ Finset.Ico 1 i, (μ.rowLen r - 1)) +
      ∑ r ∈ Finset.Ico (i + 1) (μ.colLen 1), (μ.rowLen r - 2) = (n - frob p) + mult p at hex
    have hsum1 : ∑ r ∈ Finset.Ico 1 i, (μ.rowLen r - 1) = 0 := by omega
    have hsum2 : ∑ r ∈ Finset.Ico (i + 1) (μ.colLen 1), (μ.rowLen r - 2) = 0 := by omega
    have hi1 : i = 1 := by
      by_contra hne
      have h1mem : 1 ∈ Finset.Ico 1 i := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
      have hterm0 : μ.rowLen 1 - 1 = 0 :=
        Nat.le_zero.mp ((Finset.single_le_sum (f := fun r ↦ μ.rowLen r - 1)
          (fun _ _ ↦ Nat.zero_le _) h1mem).trans hsum1.le)
      have hgt1 := YoungDiagram.mem_iff_lt_rowLen.mp
        (YoungDiagram.mem_iff_lt_colLen.mpr (by omega : 1 < μ.colLen 1))
      omega
    subst hi1
    have hrow1 := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hik')
    refine ⟨rfl, hrow1, fun r hr2 hrk ↦ ?_⟩
    have hrmem : r ∈ Finset.Ico (1 + 1) (μ.colLen 1) := Finset.mem_Ico.mpr ⟨hr2, hrk⟩
    have hterm0 : μ.rowLen r - 2 = 0 :=
      Nat.le_zero.mp ((Finset.single_le_sum (f := fun s ↦ μ.rowLen s - 2)
        (fun _ _ ↦ Nat.zero_le _) hrmem).trans hsum2.le)
    have hgt1 := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hrk)
    omega

/-! ### Bump/lower operations and beta-set correspondence -/

/-- Increase the largest part of a nonempty partition `p` of `n` by `1` and insert a part `1`. -/
def bumpLargestAndAddOne {n : ℕ} (hn : 0 < n) (p : n.Partition) :
    (n + 2).Partition where
  parts := (p.parts.erase p.largestPart) + {p.largestPart + 1, 1}
  parts_pos hi := by
    rcases Multiset.mem_add.mp hi with h1 | h2
    · exact p.parts_pos (Multiset.mem_of_mem_erase h1)
    · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h2
      rcases h2 with rfl | rfl <;> omega
  parts_sum := by
    have hmem := Nat.Partition.largestPart_mem_parts hn p
    have hsum := congrArg Multiset.sum (Multiset.cons_erase hmem)
    rw [Multiset.sum_cons, p.parts_sum] at hsum
    simp only [Multiset.sum_add, Multiset.insert_eq_cons, Multiset.sum_cons,
      Multiset.sum_singleton]
    omega

/-- Multiset of parts of `bumpLargestAndAddOne hn p`. -/
theorem bumpLargestAndAddOne_parts {n : ℕ} (hn : 0 < n) (p : n.Partition) :
    (bumpLargestAndAddOne hn p).parts =
      (p.parts.erase p.largestPart) + {p.largestPart + 1, 1} := rfl

/-- Number of parts of `bumpLargestAndAddOne hn p`. -/
theorem bumpLargestAndAddOne_card {n : ℕ} (hn : 0 < n) (p : n.Partition) :
    (bumpLargestAndAddOne hn p).parts.card = p.parts.card + 1 := by
  have hmem := Nat.Partition.largestPart_mem_parts hn p
  have hcard := congrArg Multiset.card (Multiset.cons_erase hmem)
  rw [Multiset.card_cons] at hcard
  simp only [bumpLargestAndAddOne_parts, Multiset.card_add, Multiset.insert_eq_cons,
    Multiset.card_cons, Multiset.card_singleton]
  omega

/-- Largest part of `bumpLargestAndAddOne hn p`. -/
theorem bumpLargestAndAddOne_largestPart {n : ℕ} (hn : 0 < n) (p : n.Partition) :
    (bumpLargestAndAddOne hn p).largestPart = p.largestPart + 1 := by
  have hpos := Nat.Partition.largestPart_pos hn p
  rw [Nat.Partition.largestPart_eq_iff (by omega), bumpLargestAndAddOne_parts]
  refine ⟨Multiset.mem_add.mpr (Or.inr (by simp)), fun a ha ↦ ?_⟩
  rcases Multiset.mem_add.mp ha with h1 | h2
  · exact (Nat.Partition.le_largestPart_of_mem (Multiset.mem_of_mem_erase h1)).trans (by omega)
  · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h2
    rcases h2 with rfl | rfl <;> omega

/-- Multiplicity of the new largest part in `bumpLargestAndAddOne hn p` is `1`. -/
theorem bumpLargestAndAddOne_count_largestPart {n : ℕ} (hn : 0 < n) (p : n.Partition) :
    (bumpLargestAndAddOne hn p).parts.count (p.largestPart + 1) = 1 := by
  have hpos := Nat.Partition.largestPart_pos hn p
  have hne0 : p.largestPart ≠ 0 := hpos.ne'
  rw [bumpLargestAndAddOne_parts, Multiset.count_add]
  have hnot1 : p.largestPart + 1 ∉ p.parts.erase p.largestPart := fun h ↦ by
    have := Nat.Partition.le_largestPart_of_mem (Multiset.mem_of_mem_erase h)
    omega
  rw [Multiset.count_eq_zero.mpr hnot1, zero_add, Multiset.insert_eq_cons,
    Multiset.count_cons_self, Multiset.count_singleton]
  simp [hne0]

/-- Count of parts of size `1` in `bumpLargestAndAddOne hn p` when `2 ≤ p.largestPart`. -/
theorem bumpLargestAndAddOne_count_one {n : ℕ} (hn : 0 < n) (p : n.Partition)
    (hL : 2 ≤ p.largestPart) :
    (bumpLargestAndAddOne hn p).parts.count 1 = p.parts.count 1 + 1 := by
  rw [bumpLargestAndAddOne_parts, Multiset.count_add, Multiset.count_erase_of_ne (by omega),
    Multiset.insert_eq_cons, Multiset.count_cons_of_ne (by omega), Multiset.count_singleton]
  simp

/-- Frobenius number of `bumpLargestAndAddOne hn p` is `frob p + 2`. -/
theorem bumpLargestAndAddOne_frob {n : ℕ} (hn : 0 < n) (p : n.Partition) :
    frob (bumpLargestAndAddOne hn p) = frob p + 2 := by
  rw [frob_eq_largestPart_add_card_sub_one (Nat.succ_pos _),
    frob_eq_largestPart_add_card_sub_one hn, bumpLargestAndAddOne_largestPart hn p,
    bumpLargestAndAddOne_card hn p]
  have hcard : 0 < p.parts.card := Multiset.card_pos.mpr
    (fun h0 ↦ by simpa [h0] using Nat.Partition.largestPart_mem_parts hn p)
  omega

private theorem sort_bumpLargestAndAddOne {n : ℕ} (hn : 0 < n) (p : n.Partition) :
    ∃ t : List ℕ, p.parts.sort (· ≥ ·) = p.largestPart :: t ∧
      (bumpLargestAndAddOne hn p).parts.sort (· ≥ ·) = (p.largestPart + 1) :: (t ++ [1]) := by
  have hl_pair : (p.parts.sort (· ≥ ·)).Pairwise (· ≥ ·) := Multiset.pairwise_sort _ _
  have hl_coe : ((p.parts.sort (· ≥ ·) : List ℕ) : Multiset ℕ) = p.parts := Multiset.sort_eq _ _
  rcases hls : p.parts.sort (· ≥ ·) with _ | ⟨a, t⟩
  · have hm := Nat.Partition.largestPart_mem_parts hn p
    rw [← hl_coe, hls] at hm; simp at hm
  · have ha_eq : a = p.largestPart := by
      rw [Nat.Partition.largestPart_eq_rowLen_zero, YoungDiagram.rowLen_ofPartition, hls]; rfl
    rw [ha_eq] at hls
    obtain ⟨ha_ge, ht_pair⟩ := List.pairwise_cons.mp (hls ▸ hl_pair)
    have ht_pos : ∀ x ∈ t, 1 ≤ x := fun x hx ↦
      p.parts_pos (hl_coe ▸ Multiset.mem_coe.mpr (hls ▸ by simp [hx]))
    have hpair' : ((p.largestPart + 1) :: (t ++ [1])).Pairwise (· ≥ ·) := by
      refine List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, List.pairwise_append.mpr
        ⟨ht_pair, List.pairwise_singleton _ _, fun x hx y hy ↦ ?_⟩⟩
      · rcases List.mem_append.mp hx with h | h
        · exact (ha_ge x h).trans (by omega)
        · simp only [List.mem_singleton] at h; omega
      · simp only [List.mem_singleton] at hy; subst hy; exact ht_pos x hx
    have hparts_eq : (bumpLargestAndAddOne hn p).parts =
        (((p.largestPart + 1) :: (t ++ [1]) : List ℕ) : Multiset ℕ) := by
      have herase : p.parts.erase p.largestPart = (t : Multiset ℕ) := by
        rw [← hl_coe, hls, ← Multiset.cons_coe, Multiset.erase_cons_head]
      rw [bumpLargestAndAddOne_parts, herase, Multiset.insert_eq_cons, Multiset.add_cons]
      conv_rhs => rw [← Multiset.cons_coe, ← Multiset.coe_add]
      rfl
    exact ⟨t, by rw [ha_eq], by rw [hparts_eq, coe_sort_ge_of_pairwise hpair']⟩

/-- Intermediate row lengths `1 ≤ i < p.parts.card` are preserved by `bumpLargestAndAddOne`. -/
theorem bumpLargestAndAddOne_rowLen_of_lt {n : ℕ} (hn : 0 < n) (p : n.Partition)
    {i : ℕ} (hi0 : 1 ≤ i) (hi : i < p.parts.card) :
    (YoungDiagram.ofPartition (bumpLargestAndAddOne hn p)).rowLen i =
      (YoungDiagram.ofPartition p).rowLen i := by
  obtain ⟨t, ht1, ht2⟩ := sort_bumpLargestAndAddOne hn p
  rw [YoungDiagram.rowLen_ofPartition, YoungDiagram.rowLen_ofPartition, ht1, ht2]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  have hj : j < t.length := by
    have hlen : (p.parts.sort (· ≥ ·)).length = p.parts.card := Multiset.length_sort _
    rw [ht1] at hlen; simp at hlen; omega
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega),
    List.getElem_cons_succ, List.getElem_cons_succ, List.getElem_append_left hj]

private theorem bumpLargestAndAddOne_rowLen_last {n : ℕ} (hn : 0 < n) (p : n.Partition) :
    (YoungDiagram.ofPartition (bumpLargestAndAddOne hn p)).rowLen p.parts.card = 1 := by
  obtain ⟨t, ht1, ht2⟩ := sort_bumpLargestAndAddOne hn p
  rw [YoungDiagram.rowLen_ofPartition, ht2]
  have hlen : t.length + 1 = p.parts.card := by
    have hlen' : (p.parts.sort (· ≥ ·)).length = p.parts.card := Multiset.length_sort _
    rw [ht1] at hlen'; simpa using hlen'
  rw [← hlen, List.getD_eq_getElem _ _ (by simp), List.getElem_cons_succ,
    List.getElem_append_right le_rfl]
  simp

/-- `frob p + 1` is never a gap of `bumpLargestAndAddOne hn p`. -/
theorem frob_add_one_notMem_betaSet_bump {n : ℕ} (hn : 0 < n) (p : n.Partition) :
    frob p + 1 ∉ (bumpLargestAndAddOne hn p).betaSet := by
  rw [Nat.Partition.mem_betaSet_iff]
  rintro ⟨i, hi, heq⟩
  rw [bumpLargestAndAddOne_card hn p] at hi
  rw [← YoungDiagram.firstColHook_apply,
    YoungDiagram.firstColHook_eq_rowLen_add
      (by rw [YoungDiagram.colLen_zero_ofPartition, bumpLargestAndAddOne_card hn p]; exact hi),
    YoungDiagram.colLen_zero_ofPartition, bumpLargestAndAddOne_card hn p] at heq
  have hcp : 0 < p.parts.card := Multiset.card_pos.mpr
    (fun h0 ↦ by simpa [h0] using Nat.Partition.largestPart_mem_parts hn p)
  have hf_p := frob_eq_rowLen_zero_add_card_sub_one hn p
  rcases eq_or_ne i 0 with rfl | hi0
  · rw [← Nat.Partition.largestPart_eq_rowLen_zero, bumpLargestAndAddOne_largestPart hn p,
      Nat.Partition.largestPart_eq_rowLen_zero] at heq
    omega
  · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with rfl | hilt
    · rw [bumpLargestAndAddOne_rowLen_last hn p] at heq
      have hfp : 0 < frob p := frob_pos hn p
      omega
    · rw [bumpLargestAndAddOne_rowLen_of_lt hn p (Nat.pos_of_ne_zero hi0) hilt] at heq
      have hanti := (YoungDiagram.ofPartition p).rowLen_anti 0 i (Nat.zero_le i)
      omega

/-- Shifted gap membership under `bumpLargestAndAddOne` for `0 < x < frob p`. -/
theorem mem_betaSet_bump_succ_iff {n : ℕ} (hn : 0 < n) (p : n.Partition)
    {x : ℕ} (hx0 : 0 < x) (hxF : x < frob p) :
    x + 1 ∈ (bumpLargestAndAddOne hn p).betaSet ↔ x ∈ p.betaSet := by
  have hcp : 0 < p.parts.card := Multiset.card_pos.mpr
    (fun h0 ↦ by simpa [h0] using Nat.Partition.largestPart_mem_parts hn p)
  have hf_p := frob_eq_rowLen_zero_add_card_sub_one hn p
  rw [Nat.Partition.mem_betaSet_iff, Nat.Partition.mem_betaSet_iff]
  constructor
  · rintro ⟨i, hi, heq⟩
    rw [bumpLargestAndAddOne_card hn p] at hi
    rw [← YoungDiagram.firstColHook_apply,
      YoungDiagram.firstColHook_eq_rowLen_add
        (by rw [YoungDiagram.colLen_zero_ofPartition, bumpLargestAndAddOne_card hn p]; exact hi),
      YoungDiagram.colLen_zero_ofPartition, bumpLargestAndAddOne_card hn p] at heq
    rcases eq_or_ne i 0 with rfl | hi0
    · rw [← Nat.Partition.largestPart_eq_rowLen_zero, bumpLargestAndAddOne_largestPart hn p,
        Nat.Partition.largestPart_eq_rowLen_zero] at heq
      omega
    · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with rfl | hilt
      · rw [bumpLargestAndAddOne_rowLen_last hn p] at heq; omega
      · rw [bumpLargestAndAddOne_rowLen_of_lt hn p (Nat.pos_of_ne_zero hi0) hilt] at heq
        refine ⟨i, hilt, ?_⟩
        rw [← YoungDiagram.firstColHook_apply,
          YoungDiagram.firstColHook_eq_rowLen_add
            (by rw [YoungDiagram.colLen_zero_ofPartition]; exact hilt),
          YoungDiagram.colLen_zero_ofPartition]
        omega
  · rintro ⟨i, hi, heq⟩
    rw [← YoungDiagram.firstColHook_apply,
      YoungDiagram.firstColHook_eq_rowLen_add
        (by rw [YoungDiagram.colLen_zero_ofPartition]; exact hi),
      YoungDiagram.colLen_zero_ofPartition] at heq
    have hi0 : 1 ≤ i := by
      by_contra! h0
      have hi0' : i = 0 := by omega
      subst hi0'
      omega
    refine ⟨i, by rw [bumpLargestAndAddOne_card hn p]; omega, ?_⟩
    rw [← YoungDiagram.firstColHook_apply,
      YoungDiagram.firstColHook_eq_rowLen_add
        (by rw [YoungDiagram.colLen_zero_ofPartition, bumpLargestAndAddOne_card hn p]; omega),
      YoungDiagram.colLen_zero_ofPartition, bumpLargestAndAddOne_card hn p,
      bumpLargestAndAddOne_rowLen_of_lt hn p hi0 hi]
    omega

/-- Shifted numerical-set membership under `bumpLargestAndAddOne` for `0 < x < frob p`. -/
theorem mem_numSet_bump_succ_iff {n : ℕ} (hn : 0 < n) (p : n.Partition)
    {x : ℕ} (hx0 : 0 < x) (hxF : x < frob p) :
    x + 1 ∈ numSet (bumpLargestAndAddOne hn p) ↔ x ∈ numSet p := by
  simp only [mem_numSet_iff, mem_betaSet_bump_succ_iff hn p hx0 hxF]

/-- Decrease the largest part of `p : (n + 2).Partition` by `1` and drop a part of size `1`. -/
def lowerLargestAndDropOne {n : ℕ} (p : (n + 2).Partition)
    (h1 : 1 ∈ p.parts) (hL : 3 ≤ p.largestPart) : n.Partition where
  parts := ((p.parts.erase 1).erase p.largestPart) + {p.largestPart - 1}
  parts_pos hi := by
    rcases Multiset.mem_add.mp hi with h | h
    · exact p.parts_pos (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase h))
    · rw [Multiset.mem_singleton.mp h]; omega
  parts_sum := by
    have hmemL : p.largestPart ∈ p.parts.erase 1 := by
      rw [Multiset.mem_erase_of_ne (by omega)]
      exact Nat.Partition.largestPart_mem_parts (Nat.succ_pos _) p
    have hsum1 := congrArg Multiset.sum (Multiset.cons_erase h1)
    have hsumL := congrArg Multiset.sum (Multiset.cons_erase hmemL)
    rw [Multiset.sum_cons, p.parts_sum] at hsum1
    rw [Multiset.sum_cons] at hsumL
    simp only [Multiset.sum_add, Multiset.sum_singleton]
    omega

/-- Multiset of parts of `lowerLargestAndDropOne p h1 hL`. -/
theorem lowerLargestAndDropOne_parts {n : ℕ} (p : (n + 2).Partition)
    (h1 : 1 ∈ p.parts) (hL : 3 ≤ p.largestPart) :
    (lowerLargestAndDropOne p h1 hL).parts =
      ((p.parts.erase 1).erase p.largestPart) + {p.largestPart - 1} := rfl

/-- Largest part of `lowerLargestAndDropOne p h1 hL` when `p.largestPart` occurs once. -/
theorem lowerLargestAndDropOne_largestPart {n : ℕ} (p : (n + 2).Partition)
    (h1 : 1 ∈ p.parts) (hL : 3 ≤ p.largestPart) (huniq : p.parts.count p.largestPart = 1) :
    (lowerLargestAndDropOne p h1 hL).largestPart = p.largestPart - 1 := by
  rw [Nat.Partition.largestPart_eq_iff (by omega), lowerLargestAndDropOne_parts]
  refine ⟨Multiset.mem_add.mpr (Or.inr (by simp)), fun a ha ↦ ?_⟩
  rcases Multiset.mem_add.mp ha with h | h
  · have hmem : a ∈ p.parts.erase p.largestPart := by
      rw [Multiset.erase_comm] at h; exact Multiset.mem_of_mem_erase h
    have hne : a ≠ p.largestPart := fun heq ↦ by
      rw [heq] at hmem
      have hge1 : 1 ≤ (p.parts.erase p.largestPart).count p.largestPart :=
        Multiset.count_pos.mpr hmem
      rw [Multiset.count_erase_self] at hge1
      omega
    have hle := Nat.Partition.le_largestPart_of_mem (Multiset.mem_of_mem_erase hmem)
    omega
  · rw [Multiset.mem_singleton.mp h]

/-- Count of parts of size `1` in `lowerLargestAndDropOne p h1 hL`. -/
theorem lowerLargestAndDropOne_count_one {n : ℕ} (p : (n + 2).Partition)
    (h1 : 1 ∈ p.parts) (hL : 3 ≤ p.largestPart) :
    (lowerLargestAndDropOne p h1 hL).parts.count 1 = p.parts.count 1 - 1 := by
  rw [lowerLargestAndDropOne_parts, Multiset.count_add, Multiset.count_erase_of_ne (by omega),
    Multiset.count_erase_self, Multiset.count_singleton]
  simp [show ¬ 1 = p.largestPart - 1 by omega]

private theorem multiset_erase_add_cancel {a b : ℕ} {s : Multiset ℕ}
    (ha : a ∈ s) (hb : b ∈ s.erase a) :
    (s.erase a).erase b + {a, b} = s := by
  have hpair : ({a, b} : Multiset ℕ) = a ::ₘ {b} := Multiset.insert_eq_cons _ _
  rw [hpair, Multiset.add_cons, add_comm ((s.erase a).erase b) {b}, Multiset.singleton_add,
    Multiset.cons_erase hb, Multiset.cons_erase ha]

/-- Right inverse identity for `bumpLargestAndAddOne ∘ lowerLargestAndDropOne` on parts. -/
theorem bump_lower_parts {n : ℕ} (hn : 0 < n) (p : (n + 2).Partition)
    (h1 : 1 ∈ p.parts) (hL : 3 ≤ p.largestPart) (huniq : p.parts.count p.largestPart = 1) :
    (bumpLargestAndAddOne hn (lowerLargestAndDropOne p h1 hL)).parts = p.parts := by
  rw [bumpLargestAndAddOne_parts, lowerLargestAndDropOne_largestPart p h1 hL huniq,
    lowerLargestAndDropOne_parts, show p.largestPart - 1 + 1 = p.largestPart by omega]
  have hcancel : (((p.parts.erase 1).erase p.largestPart) + {p.largestPart - 1}).erase
      (p.largestPart - 1) = (p.parts.erase 1).erase p.largestPart := by
    rw [add_comm, Multiset.singleton_add, Multiset.erase_cons_head]
  have hmemL : p.largestPart ∈ p.parts.erase 1 := by
    rw [Multiset.mem_erase_of_ne (by omega)]
    exact Nat.Partition.largestPart_mem_parts (Nat.succ_pos _) p
  rw [hcancel, Multiset.pair_comm]
  exact multiset_erase_add_cancel h1 hmemL

/-- Left inverse identity for `lowerLargestAndDropOne ∘ bumpLargestAndAddOne` on parts. -/
theorem lower_bump_parts {n : ℕ} (hn : 0 < n) (p : n.Partition) (hL : 2 ≤ p.largestPart) :
    (lowerLargestAndDropOne (bumpLargestAndAddOne hn p)
      (by rw [bumpLargestAndAddOne_parts]; simp)
      (by rw [bumpLargestAndAddOne_largestPart hn p]; omega)).parts = p.parts := by
  rw [lowerLargestAndDropOne_parts, bumpLargestAndAddOne_largestPart hn p,
    bumpLargestAndAddOne_parts, Nat.add_sub_cancel]
  have hmem := Nat.Partition.largestPart_mem_parts hn p
  have h1 : ((p.parts.erase p.largestPart + {p.largestPart + 1, 1}).erase 1) =
      p.parts.erase p.largestPart + {p.largestPart + 1} := by
    rw [Multiset.pair_comm, Multiset.insert_eq_cons, Multiset.add_cons,
      Multiset.erase_cons_head]
  have h2 : (p.parts.erase p.largestPart + {p.largestPart + 1}).erase (p.largestPart + 1) =
      p.parts.erase p.largestPart := by
    rw [add_comm, Multiset.singleton_add, Multiset.erase_cons_head]
  rw [h1, h2, add_comm, Multiset.singleton_add, Multiset.cons_erase hmem]

private theorem isNumSemigroupPartition_iff_bump {n j : ℕ} (hj : 0 < j) (hjn : j + 1 ≤ n)
    (hnj : n ≤ 3 * j) {μ : n.Partition} (hmult : mult μ = j) :
    IsNumSemigroupPartition μ ↔
      IsNumSemigroupPartition (bumpLargestAndAddOne (by omega : 0 < n) μ) := by
  have hn : 0 < n := by omega
  have hcnt1 : μ.parts.count 1 = j - 1 := by rw [← hmult, mult_def]; omega
  have hL : 2 ≤ μ.largestPart := by
    by_contra! hlt
    have hall1 : μ.parts = Multiset.replicate μ.parts.card 1 :=
      Multiset.eq_replicate_card.mpr fun a ha ↦ by
        have := μ.parts_pos ha; have := Nat.Partition.le_largestPart_of_mem ha; omega
    have hsum1 : μ.parts.sum = μ.parts.card := by
      conv_lhs => rw [hall1]
      simp
    have hcnt_eq : μ.parts.count 1 = μ.parts.card := by
      conv_lhs => rw [hall1]
      rw [Multiset.count_replicate_self]
    rw [μ.parts_sum] at hsum1; omega
  set p := bumpLargestAndAddOne hn μ
  have hmult_p : mult p = j + 1 := by
    rw [mult_def, bumpLargestAndAddOne_count_one hn μ hL, hcnt1]; omega
  have hfrob_p : frob p = frob μ + 2 := bumpLargestAndAddOne_frob hn μ
  rcases lt_trichotomy (frob μ) (2 * j) with hlt | heq | hgt
  · constructor <;> intro _ <;> exact isNumSemigroupPartition_of_frob_lt_two_mul_mult (by omega)
  · constructor <;> intro hns <;> exfalso
    · have hmem := mult_mem_numSet μ
      have := hns (mult μ) hmem (mult μ) hmem
      rw [mem_numSet_iff, hmult, ← two_mul, ← heq] at this
      exact this (frob_mem_betaSet hn μ)
    · have hmem := mult_mem_numSet p
      have := hns (mult p) hmem (mult p) hmem
      rw [mem_numSet_iff, hmult_p, show j + 1 + (j + 1) = frob p by omega] at this
      exact this (frob_mem_betaSet (Nat.succ_pos _) p)
  · have hbound_μ : ∀ h ∈ μ.betaSet, h < frob μ → h < 2 * j := fun h hh hlt ↦ by
      have := mem_betaSet_lt_frob_le μ hh hlt; rw [hmult] at this; omega
    have hbound_p : ∀ h ∈ p.betaSet, h < frob p → h < 2 * (j + 1) := fun h hh hlt ↦ by
      rcases eq_or_ne h 1 with rfl | hne1
      · omega
      · rcases eq_or_ne h 0 with rfl | hne0
        · exact absurd hh (Nat.Partition.betaSet_def p ▸ YoungDiagram.zero_notMem_betaSet _)
        · have hneF1 : h ≠ frob μ + 1 := fun he ↦
            frob_add_one_notMem_betaSet_bump hn μ (he ▸ hh)
          have hhlt : h - 1 < frob μ := by omega
          have hmem_μ : h - 1 ∈ μ.betaSet := by
            rw [← mem_betaSet_bump_succ_iff hn μ (by omega) hhlt, Nat.sub_add_cancel (by omega)]
            exact hh
          have := hbound_μ (h - 1) hmem_μ hhlt; omega
    constructor <;> intro hns
    · rw [isNumSemigroupPartition_iff_ge_mult]
      intro a ha_ge b hb_ge ha hb
      rw [hmult_p] at ha_ge hb_ge
      rw [mem_numSet_iff]
      intro hmem
      have hle : a + b ≤ frob p := le_frob_of_mem_betaSet p hmem
      have heq_frob : a + b = frob p := by
        by_contra hne
        have := hbound_p (a + b) hmem (lt_of_le_of_ne hle hne)
        omega
      have haF : a - 1 < frob μ := by omega
      have hbF : b - 1 < frob μ := by omega
      have ha_μ : a - 1 ∈ numSet μ := by
        rw [← mem_numSet_bump_succ_iff hn μ (by omega) haF, Nat.sub_add_cancel (by omega)]
        exact ha
      have hb_μ : b - 1 ∈ numSet μ := by
        rw [← mem_numSet_bump_succ_iff hn μ (by omega) hbF, Nat.sub_add_cancel (by omega)]
        exact hb
      have hsum_μ := hns _ ha_μ _ hb_μ
      rw [mem_numSet_iff, show (a - 1) + (b - 1) = frob μ by omega] at hsum_μ
      exact hsum_μ (frob_mem_betaSet hn μ)
    · rw [isNumSemigroupPartition_iff_ge_mult]
      intro a ha_ge b hb_ge ha hb
      rw [hmult] at ha_ge hb_ge
      rw [mem_numSet_iff]
      intro hmem
      have hle : a + b ≤ frob μ := le_frob_of_mem_betaSet μ hmem
      have heq_frob : a + b = frob μ := by
        by_contra hne
        have := hbound_μ (a + b) hmem (lt_of_le_of_ne hle hne)
        omega
      have ha_p : a + 1 ∈ numSet p := (mem_numSet_bump_succ_iff hn μ (by omega) (by omega)).mpr ha
      have hb_p : b + 1 ∈ numSet p := (mem_numSet_bump_succ_iff hn μ (by omega) (by omega)).mpr hb
      have hsum_p := hns _ ha_p _ hb_p
      rw [mem_numSet_iff, show (a + 1) + (b + 1) = frob p by omega] at hsum_p
      exact hsum_p (frob_mem_betaSet (Nat.succ_pos _) p)

/-! ### Upper bound and equality for `m > n / 2` -/

/-- For all positive integers `n` and `m`, `PM n m ≤ pBar (n + 1 - m)`. -/
theorem pm_le_pBar {n m : ℕ} (hn : 0 < n) (hm : 0 < m) : PM n m ≤ pBar (n + 1 - m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  by_cases hmn : m ≤ k + 1 + 1
  · rw [PM_def, pBar_def]
    refine Finset.card_le_card_of_injOn
      (fun p ↦ if hc : m - 1 ≤ p.parts.count 1 then
        removeOnes (by omega : k + 1 - (m - 1) = k + 1 + 1 - m) p hc
      else Nat.Partition.indiscrete (k + 1 + 1 - m))
      (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
    · simp only [Finset.mem_coe, mem_PMSet] at hp
      have hcnt : p.parts.count 1 = m - 1 := by rw [← hp.2, mult_def]; omega
      simp only [Finset.mem_coe, mem_noOnesSet]
      split_ifs with h
      · exact removeOnes_notMem_one (by omega) hcnt
      · exact absurd hcnt.ge h
    · simp only [Finset.mem_coe, mem_PMSet] at hp₁ hp₂
      have hc₁ : p₁.parts.count 1 = m - 1 := by rw [← hp₁.2, mult_def]; omega
      have hc₂ : p₂.parts.count 1 = m - 1 := by rw [← hp₂.2, mult_def]; omega
      dsimp only at heq
      split_ifs at heq with h1 h2
      · exact removeOnes_inj heq
      · exact absurd hc₂.ge h2
      · exact absurd hc₁.ge h1
      · exact absurd hc₁.ge h1
  · have hempty : PMSet (k + 1) m = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      rw [mem_PMSet] at hp
      have := count_one_le_size p
      rw [← hp.2, mult_def] at hmn
      omega
    rw [PM_def, hempty, Finset.card_empty]
    exact Nat.zero_le _

/-- When `0 < n`, `0 < m`, `m ≤ n + 1`, and `n < 2 * m`, every partition of `n` with `m - 1`
parts of size `1` corresponds to a numerical semigroup, so `PM n m = pBar (n + 1 - m)`. -/
theorem pm_eq_pBar {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (hmn : m ≤ n + 1) (hlt : n < 2 * m) :
    PM n m = pBar (n + 1 - m) := by
  apply le_antisymm (pm_le_pBar hn hm)
  rw [pBar_def, PM_def]
  refine Finset.card_le_card_of_injOn (addOnes (by omega : n + 1 - m + (m - 1) = n))
    (fun q hq ↦ ?_) (fun q₁ _ q₂ _ heq ↦ ?_)
  · simp only [Finset.mem_coe, mem_noOnesSet] at hq
    simp only [Finset.mem_coe, mem_PMSet]
    have hmult : mult (addOnes (by omega : n + 1 - m + (m - 1) = n) q) = m :=
      mult_addOnes hm _ hq
    refine ⟨isNumSemigroupPartition_of_frob_lt_two_mul_mult ?_, hmult⟩
    rw [hmult]
    exact (frob_le hn _).trans_lt hlt
  · apply Nat.Partition.ext
    have := congrArg Nat.Partition.parts heq
    rw [addOnes_parts, addOnes_parts] at this
    exact add_right_cancel this

/-! ### Bijection between `PMSet n j` and `PMDistSet (n + 2) (j + 1)` -/

/-- Any partition in `PMSet n j` with `j + 1 ≤ n` has largest part at least `2`. -/
theorem largestPart_ge_two_of_PMSet {n j : ℕ} (hjn : j + 1 ≤ n) {μ : n.Partition}
    (hμ : μ ∈ PMSet n j) : 2 ≤ μ.largestPart := by
  rw [mem_PMSet] at hμ
  have hcnt1 : μ.parts.count 1 = j - 1 := by rw [← hμ.2, mult_def]; omega
  by_contra! hlt
  have hall1 : μ.parts = Multiset.replicate μ.parts.card 1 :=
    Multiset.eq_replicate_card.mpr fun a ha ↦ by
      have := μ.parts_pos ha; have := Nat.Partition.le_largestPart_of_mem ha; omega
  have hsum1 : μ.parts.sum = μ.parts.card := by
    conv_lhs => rw [hall1]
    simp
  have hcnt_eq : μ.parts.count 1 = μ.parts.card := by
    conv_lhs => rw [hall1]
    rw [Multiset.count_replicate_self]
  rw [μ.parts_sum] at hsum1; omega

private theorem largestPart_ge_three_of_PMDistSet {n j : ℕ} (hjn : j + 1 ≤ n)
    {p : (n + 2).Partition} (hp : p ∈ PMDistSet (n + 2) (j + 1)) : 3 ≤ p.largestPart := by
  rw [mem_PMDistSet, mem_PMSet] at hp
  rcases hp with ⟨⟨_, hmult⟩, hcard, hdist⟩
  have hcnt1 : p.parts.count 1 = j := by have := hmult; rw [mult_def] at this; omega
  have hL2 : 2 ≤ p.largestPart := by
    by_contra! hlt
    have hrow1 : 1 ≤ (YoungDiagram.ofPartition p).rowLen 1 := by
      set l := p.parts.sort (· ≥ ·)
      have hl_len : l.length = p.parts.card := Multiset.length_sort _
      rw [YoungDiagram.rowLen_ofPartition]
      have h1 : 1 < l.length := by omega
      rw [List.getD_eq_getElem _ _ h1]
      exact p.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem h1))
    rw [← Nat.Partition.largestPart_eq_rowLen_zero] at hdist
    omega
  by_contra! hlt3
  have hL2' : p.largestPart = 2 := by omega
  have huniq : p.parts.count p.largestPart = 1 :=
    (rowLen_one_lt_rowLen_zero_iff hcard).mp hdist
  have hrest : ∀ a ∈ p.parts.erase p.largestPart, a = 1 := fun a ha ↦ by
    have ha_mem := Multiset.mem_of_mem_erase ha
    have ha_pos := p.parts_pos ha_mem
    have ha_le := Nat.Partition.le_largestPart_of_mem ha_mem
    have ha_ne : a ≠ p.largestPart := fun heq ↦ by
      rw [heq] at ha
      have hge1 : 1 ≤ (p.parts.erase p.largestPart).count p.largestPart := Multiset.count_pos.mpr ha
      rw [Multiset.count_erase_self] at hge1; omega
    omega
  have herase : p.parts.erase p.largestPart = Multiset.replicate (p.parts.card - 1) 1 :=
    Multiset.eq_replicate.mpr ⟨by
      have hmem := Nat.Partition.largestPart_mem_parts (Nat.succ_pos _) p
      have := congrArg Multiset.card (Multiset.cons_erase hmem)
      rw [Multiset.card_cons] at this; omega, hrest⟩
  have hsum := congrArg Multiset.sum
    (Multiset.cons_erase (Nat.Partition.largestPart_mem_parts (Nat.succ_pos _) p))
  rw [Multiset.sum_cons, p.parts_sum, herase, Multiset.sum_replicate, smul_eq_mul, mul_one,
    hL2'] at hsum
  have hcnt_erase : (p.parts.erase p.largestPart).count 1 = p.parts.card - 1 := by
    rw [herase, Multiset.count_replicate_self]
  rw [Multiset.count_erase_of_ne (by omega), hcnt1] at hcnt_erase
  omega

/-- Explicit bijection `PMSet n j ≃ PMDistSet (n + 2) (j + 1)` for `0 < j`, `j + 1 ≤ n`, and
`n ≤ 3 * j`, sending `μ` to the partition obtained by adding `1` to the largest part and
inserting a part of size `1`. -/
noncomputable def pm_equiv_pmDist {n j : ℕ} (hj : 0 < j) (hjn : j + 1 ≤ n) (hnj : n ≤ 3 * j) :
    PMSet n j ≃ PMDistSet (n + 2) (j + 1) where
  toFun μ :=
    ⟨{ parts := (μ.1.parts.erase μ.1.largestPart) + {μ.1.largestPart + 1, 1}
       parts_pos := fun hi ↦ by
         rcases Multiset.mem_add.mp hi with h1 | h2
         · exact μ.1.parts_pos (Multiset.mem_of_mem_erase h1)
         · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h2
           rcases h2 with rfl | rfl <;> omega
       parts_sum := by
         have hmem := Nat.Partition.largestPart_mem_parts (by omega : 0 < n) μ.1
         have hsum := congrArg Multiset.sum (Multiset.cons_erase hmem)
         rw [Multiset.sum_cons, μ.1.parts_sum] at hsum
         simp only [Multiset.sum_add, Multiset.insert_eq_cons, Multiset.sum_cons,
           Multiset.sum_singleton]
         omega }, by
      have hn : 0 < n := by omega
      have hL := largestPart_ge_two_of_PMSet hjn μ.2
      have hμ' := mem_PMSet.mp μ.2
      change bumpLargestAndAddOne hn μ.1 ∈ PMDistSet (n + 2) (j + 1)
      have hns := (isNumSemigroupPartition_iff_bump hj hjn hnj hμ'.2).mp hμ'.1
      have hmult : mult (bumpLargestAndAddOne hn μ.1) = j + 1 := by
        have hm := hμ'.2; rw [mult_def] at hm
        rw [mult_def, bumpLargestAndAddOne_count_one hn μ.1 hL]; omega
      have hcard : 2 ≤ (bumpLargestAndAddOne hn μ.1).parts.card := by
        rw [bumpLargestAndAddOne_card hn μ.1]
        have hmem := Nat.Partition.largestPart_mem_parts hn μ.1
        have : 0 < μ.1.parts.card := Multiset.card_pos.mpr fun h0 ↦ by rw [h0] at hmem; simp at hmem
        omega
      have hdist : (YoungDiagram.ofPartition (bumpLargestAndAddOne hn μ.1)).rowLen 1 <
          (YoungDiagram.ofPartition (bumpLargestAndAddOne hn μ.1)).rowLen 0 := by
        rw [rowLen_one_lt_rowLen_zero_iff hcard, bumpLargestAndAddOne_largestPart hn μ.1]
        exact bumpLargestAndAddOne_count_largestPart hn μ.1
      exact mem_PMDistSet.mpr ⟨mem_PMSet.mpr ⟨hns, hmult⟩, hcard, hdist⟩⟩
  invFun p :=
    ⟨{ parts := ((p.1.parts.erase 1).erase p.1.largestPart) + {p.1.largestPart - 1}
       parts_pos := fun hi ↦ by
         have hL := largestPart_ge_three_of_PMDistSet hjn p.2
         rcases Multiset.mem_add.mp hi with h | h
         · exact p.1.parts_pos (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase h))
         · rw [Multiset.mem_singleton.mp h]; omega
       parts_sum := by
         have hp' := mem_PMDistSet.mp p.2
         have hp_pm := mem_PMSet.mp hp'.1
         have h1 : 1 ∈ p.1.parts := by
           have hc := hp_pm.2; rw [mult_def] at hc; rw [← Multiset.count_pos]; omega
         have hL := largestPart_ge_three_of_PMDistSet hjn p.2
         have hmemL : p.1.largestPart ∈ p.1.parts.erase 1 := by
           rw [Multiset.mem_erase_of_ne (by omega)]
           exact Nat.Partition.largestPart_mem_parts (Nat.succ_pos _) p.1
         have hsum1 := congrArg Multiset.sum (Multiset.cons_erase h1)
         have hsumL := congrArg Multiset.sum (Multiset.cons_erase hmemL)
         rw [Multiset.sum_cons, p.1.parts_sum] at hsum1
         rw [Multiset.sum_cons] at hsumL
         simp only [Multiset.sum_add, Multiset.sum_singleton]
         omega }, by
      have hp' := mem_PMDistSet.mp p.2
      have hp_pm := mem_PMSet.mp hp'.1
      have h1 : 1 ∈ p.1.parts := by
        have hc := hp_pm.2; rw [mult_def] at hc; rw [← Multiset.count_pos]; omega
      have hL := largestPart_ge_three_of_PMDistSet hjn p.2
      change lowerLargestAndDropOne p.1 h1 hL ∈ PMSet n j
      have hn : 0 < n := by omega
      have huniq : p.1.parts.count p.1.largestPart = 1 :=
        (rowLen_one_lt_rowLen_zero_iff hp'.2.1).mp hp'.2.2
      have hbump : bumpLargestAndAddOne hn (lowerLargestAndDropOne p.1 h1 hL) = p.1 :=
        Nat.Partition.ext (bump_lower_parts hn p.1 h1 hL huniq)
      have hmult : mult (lowerLargestAndDropOne p.1 h1 hL) = j := by
        have hc := hp_pm.2; rw [mult_def] at hc
        rw [mult_def, lowerLargestAndDropOne_count_one p.1 h1 hL]; omega
      have hns := (isNumSemigroupPartition_iff_bump hj hjn hnj hmult).mpr (hbump.symm ▸ hp_pm.1)
      exact mem_PMSet.mpr ⟨hns, hmult⟩⟩
  left_inv μ := by
    apply Subtype.ext; apply Nat.Partition.ext
    exact lower_bump_parts (by omega) μ.1 (largestPart_ge_two_of_PMSet hjn μ.2)
  right_inv p := by
    apply Subtype.ext; apply Nat.Partition.ext
    have hp' := mem_PMDistSet.mp p.2
    have hp_pm := mem_PMSet.mp hp'.1
    have h1 : 1 ∈ p.1.parts := by
      have hc := hp_pm.2; rw [mult_def] at hc; rw [← Multiset.count_pos]; omega
    have hL := largestPart_ge_three_of_PMDistSet hjn p.2
    have huniq := (rowLen_one_lt_rowLen_zero_iff hp'.2.1).mp hp'.2.2
    exact bump_lower_parts (by omega) p.1 h1 hL huniq

/-- Parts formula for the forward map of `pm_equiv_pmDist`. -/
@[simp]
theorem pm_equiv_pmDist_apply_parts {n j : ℕ} (hj : 0 < j) (hjn : j + 1 ≤ n) (hnj : n ≤ 3 * j)
    (μ : PMSet n j) :
    (pm_equiv_pmDist hj hjn hnj μ).1.parts =
      (μ.1.parts.erase μ.1.largestPart) + {μ.1.largestPart + 1, 1} := rfl

/-- Parts formula for the inverse map of `pm_equiv_pmDist`. -/
@[simp]
theorem pm_equiv_pmDist_symm_apply_parts {n j : ℕ} (hj : 0 < j) (hjn : j + 1 ≤ n)
    (hnj : n ≤ 3 * j) (p : PMDistSet (n + 2) (j + 1)) :
    ((pm_equiv_pmDist hj hjn hnj).symm p).1.parts =
      ((p.1.parts.erase 1).erase p.1.largestPart) + {p.1.largestPart - 1} := rfl

/-- For `0 < j`, `j + 1 ≤ n`, and `n ≤ 3 * j`, `PM n j = PMDist (n + 2) (j + 1)`. -/
theorem pm_eq_pmDist {n j : ℕ} (hj : 0 < j) (hjn : j + 1 ≤ n) (hnj : n ≤ 3 * j) :
    PM n j = PMDist (n + 2) (j + 1) := by
  rw [PM_def, PMDist_def, ← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr (pm_equiv_pmDist hj hjn hnj)

end Papers.arxiv_2302_08391
