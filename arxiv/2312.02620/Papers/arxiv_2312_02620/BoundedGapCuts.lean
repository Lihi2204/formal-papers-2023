module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhash Chand Bhoria, Pramod Eyyunni,
   Runqiao Li, "On the combinatorics of r-chain minimal and maximal excludants",
   arXiv:2312.02620, https://arxiv.org/abs/2312.02620v1, DOI:
   https://doi.org/10.1016/j.disc.2024.114187. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02620.ExcludantDefs

/-!
# Bounded-Gap Partition Classes, Excludant Weights, and Horizontal Cuts

Bounded-gap partition classes $\mathcal{P}_r^0(n)$ and $\mathcal{P}_r^+(n)$, conjugation and
$r$-chain excludant characterizations, weight functions $\omega_r$ and $\Omega_r$, and horizontal
Ferrers-diagram cuts $\lambda\uparrow^{(i)}$ and $\lambda\downarrow^{(i)}$ supporting
`main.tex` (`arXiv:2312.02620`, *On the combinatorics of $r$-chain
minimal and maximal excludants*, Bhoria--Eyyunni--Li).

## Main declarations

All declarations live in the `Papers.arxiv_2312_02620` namespace:
* Bounded-gap partitions $\mathcal{P}_r^0(n)$, $\mathcal{P}_r^+(n)$, and weights $\omega_r$,
  $\Omega_r$: `instDecidableBoundedGap`, `boundedGapPartitions`, `boundedGapPartitions_def`,
  `unboundedGapPartitions`, `unboundedGapPartitions_def`, `mem_boundedGapPartitions`,
  `mem_unboundedGapPartitions`, `disjoint_boundedGapPartitions_unboundedGapPartitions`,
  `boundedGapPartitions_union_unboundedGapPartitions`, `mem_boundedGapPartitions_zero`,
  `mem_boundedGapPartitions_iff_conjugate_mem_countRestricted`,
  `card_boundedGapPartitions_eq_card_countRestricted`,
  `mem_boundedGapPartitions_iff_maexChain_eq_zero`,
  `mem_unboundedGapPartitions_iff_maexChain_pos`, `mem_boundedGapPartitions_iff_mexChain_eq`,
  `mexChain_add_le_largestPart_of_mem_unboundedGapPartitions`,
  `mexChain_add_sub_one_lt_largestPart_of_mem_unboundedGapPartitions`, `omegaWeight`,
  `omegaWeight_def`, `omegaWeight_of_mem_boundedGapPartitions`,
  `omegaWeight_of_mem_unboundedGapPartitions`, `omegaWeight_one`, `omegaCapWeight`,
  `omegaCapWeight_def`, `omegaCapWeight_of_mem_boundedGapPartitions`,
  `omegaCapWeight_of_mem_unboundedGapPartitions`, `omegaCapWeight_one`.
* Horizontal Ferrers cuts and witnesses: `upperCutSum`, `upperCutSum_def`,
  `lowerCutSum`, `lowerCutSum_def`, `upperCut`, `upperCut_def`, `upperCut_parts`, `lowerCut`,
  `lowerCut_def`, `lowerCut_parts`, `upperCutSum_add_lowerCutSum`,
  `upperCut_parts_add_lowerCut_parts`, `upperCut_one_parts`, `lowerCut_one_parts`,
  `upperCut_card_succ_parts`, `lowerCut_card_succ_parts`, `card_upperCut_parts`,
  `card_lowerCut_parts`, `forall_mem_lowerCut_le_of_mem_upperCut`, `largestPart_lowerCut`,
  `smallestPart_upperCut`, `excludant_chain_seven_two_witnesses`.

## Source correspondence

* `main.tex` (`arXiv:2312.02620`):
  - Section 1 (, , , ,
    , lines 153--234):
    `boundedGapPartitions`, `unboundedGapPartitions`, `omegaWeight`, `omegaCapWeight`,
    `mem_boundedGapPartitions_iff_conjugate_mem_countRestricted`,
    `mem_boundedGapPartitions_iff_maexChain_eq_zero`,
    `mem_boundedGapPartitions_iff_mexChain_eq`, `excludant_chain_seven_two_witnesses`.
  - Section 3 (, horizontal cut
    $\lambda\uparrow^{(i)}$, $\lambda\downarrow^{(i)}$, lines 410--415):
    `upperCut`, `lowerCut`, `upperCut_parts_add_lowerCut_parts`,
    `forall_mem_lowerCut_le_of_mem_upperCut`, `largestPart_lowerCut`, `smallestPart_upperCut`,
    `mexChain_add_le_largestPart_of_mem_unboundedGapPartitions`,
    `mexChain_add_sub_one_lt_largestPart_of_mem_unboundedGapPartitions`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_02620

open Nat.Partition
open scoped BigOperators Finset

/-! ### Section 1: Bounded-Gap Partitions $\mathcal{P}_r^0(n)$, $\mathcal{P}_r^+(n)$, and Weights -/

/-- Scoped decidability of the successive-part gap bound for `boundedGapPartitions`. -/
scoped instance instDecidableBoundedGap {n : ℕ} (p : n.Partition) (r : ℕ) :
    Decidable (∀ j (hj : j + 1 < (p.parts.sort (· ≥ ·)).length),
      (p.parts.sort (· ≥ ·))[j] - (p.parts.sort (· ≥ ·))[j + 1] ≤ r) :=
  decidable_of_iff
    (∀ j (hj : j < (p.parts.sort (· ≥ ·)).length - 1),
      (p.parts.sort (· ≥ ·))[j] - (p.parts.sort (· ≥ ·))[j + 1] ≤ r)
    ⟨fun h j hj ↦ h j (by omega), fun h j hj ↦ h j (by omega)⟩

/-- The finset $\mathcal{P}_r^0(n)$ of partitions of `n` where the gap between any two successive
parts is at most `r` and the smallest part is at most `r`. -/
def boundedGapPartitions (n r : ℕ) : Finset n.Partition :=
  Finset.univ.filter fun p ↦
    (∀ j (hj : j + 1 < (p.parts.sort (· ≥ ·)).length),
      (p.parts.sort (· ≥ ·))[j] - (p.parts.sort (· ≥ ·))[j + 1] ≤ r) ∧ p.smallestPart ≤ r

/-- Definitional unfolding of `boundedGapPartitions`. -/
theorem boundedGapPartitions_def (n r : ℕ) :
    boundedGapPartitions n r =
      Finset.univ.filter fun p ↦
        (∀ j (hj : j + 1 < (p.parts.sort (· ≥ ·)).length),
          (p.parts.sort (· ≥ ·))[j] - (p.parts.sort (· ≥ ·))[j + 1] ≤ r) ∧
        p.smallestPart ≤ r := by rfl

/-- The complementary finset $\mathcal{P}_r^+(n) = \mathcal{P}(n) \setminus \mathcal{P}_r^0(n)$. -/
def unboundedGapPartitions (n r : ℕ) : Finset n.Partition := Finset.univ \ boundedGapPartitions n r

/-- Definitional unfolding of `unboundedGapPartitions`. -/
theorem unboundedGapPartitions_def (n r : ℕ) :
    unboundedGapPartitions n r = Finset.univ \ boundedGapPartitions n r := by rfl

@[simp, grind =] theorem mem_boundedGapPartitions {n r : ℕ} {p : n.Partition} :
    p ∈ boundedGapPartitions n r ↔
      (∀ j (hj : j + 1 < (p.parts.sort (· ≥ ·)).length),
        (p.parts.sort (· ≥ ·))[j] - (p.parts.sort (· ≥ ·))[j + 1] ≤ r) ∧
      p.smallestPart ≤ r := by simp [boundedGapPartitions_def]

@[simp, grind =] theorem mem_unboundedGapPartitions {n r : ℕ} {p : n.Partition} :
    p ∈ unboundedGapPartitions n r ↔ p ∉ boundedGapPartitions n r := by
  simp [unboundedGapPartitions_def]

/-- `boundedGapPartitions n r` and `unboundedGapPartitions n r` are disjoint. -/
theorem disjoint_boundedGapPartitions_unboundedGapPartitions (n r : ℕ) :
    Disjoint (boundedGapPartitions n r) (unboundedGapPartitions n r) := by
  rw [unboundedGapPartitions_def]; exact disjoint_sdiff_self_right

/-- `boundedGapPartitions n r` and `unboundedGapPartitions n r` partition `Finset.univ`. -/
theorem boundedGapPartitions_union_unboundedGapPartitions (n r : ℕ) :
    boundedGapPartitions n r ∪ unboundedGapPartitions n r = Finset.univ := by
  ext p; simp only [Finset.mem_union, mem_unboundedGapPartitions, Finset.mem_univ, iff_true]
  exact em _

/-- Every partition of `0` belongs to `boundedGapPartitions 0 r`. -/
theorem mem_boundedGapPartitions_zero (p : Nat.Partition 0) (r : ℕ) :
    p ∈ boundedGapPartitions 0 r := by
  rw [mem_boundedGapPartitions]; refine ⟨fun j hj ↦ ?_, by simp⟩
  rw [Multiset.length_sort, partition_zero_parts, Multiset.card_zero] at hj; omega

/-- **Conjugation characterization of $\mathcal{P}_r^0(n)$**: `p ∈ boundedGapPartitions n r` iff
`p.conjugate ∈ countRestricted n (r + 1)`. -/
theorem mem_boundedGapPartitions_iff_conjugate_mem_countRestricted {n r : ℕ} {p : n.Partition} :
    p ∈ boundedGapPartitions n r ↔ p.conjugate ∈ countRestricted n (r + 1) := by
  rw [mem_boundedGapPartitions, countRestricted, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  have hcount_iff :
      (∀ i ∈ p.conjugate.parts, p.conjugate.parts.count i < r + 1) ↔
        ∀ t, 1 ≤ t → p.conjugate.parts.count t ≤ r :=
    ⟨fun h t _ ↦ by
      by_cases ht : t ∈ p.conjugate.parts
      · exact Nat.lt_succ_iff.mp (h t ht)
      · rw [Multiset.count_eq_zero.mpr ht]; exact Nat.zero_le r,
     fun h i hi ↦ Nat.lt_succ_iff.mpr (h i (p.conjugate.parts_pos hi))⟩
  rw [hcount_iff]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨fun _ t _ ↦ ?_, fun _ ↦ mem_boundedGapPartitions.mp (mem_boundedGapPartitions_zero p r)⟩
    rw [partition_zero_parts, Multiset.count_zero]; exact Nat.zero_le r
  · constructor
    · rintro ⟨hgap, hsmall⟩ t ht1
      rcases lt_trichotomy t (p.parts.sort (· ≥ ·)).length with hlt | rfl | hgt
      · rw [count_conjugate_parts_of_lt_length p ht1 hlt]
        have hj := hgap (t - 1) (by omega)
        have hsub : t - 1 + 1 = t := by omega
        simpa only [hsub] using hj
      · rwa [Multiset.length_sort, count_conjugate_parts_card hn p]
      · rw [count_conjugate_parts_of_length_lt p hgt]; exact Nat.zero_le r
    · intro hall; refine ⟨fun j hj ↦ ?_, ?_⟩
      · have h := hall (j + 1) (by omega)
        rwa [count_conjugate_parts_of_lt_length p (by omega) hj] at h
      · have hpos : 1 ≤ p.parts.card := by
          have := length_parts_sort_pos hn p; rwa [Multiset.length_sort] at this
        have h := hall p.parts.card hpos; rwa [count_conjugate_parts_card hn p] at h

/-- Conjugation restricts to an equinumerosity between `boundedGapPartitions n r` and
`countRestricted n (r + 1)`. -/
theorem card_boundedGapPartitions_eq_card_countRestricted (n r : ℕ) :
    (boundedGapPartitions n r).card = (countRestricted n (r + 1)).card := by
  refine Finset.card_bij (fun p _ ↦ p.conjugate)
    (fun _ hp ↦ mem_boundedGapPartitions_iff_conjugate_mem_countRestricted.mp hp)
    (fun _ _ _ _ h ↦ by simpa only [conjugate_conjugate] using congrArg conjugate h)
    fun q hq ↦ ⟨q.conjugate, ?_, conjugate_conjugate q⟩
  rwa [mem_boundedGapPartitions_iff_conjugate_mem_countRestricted, conjugate_conjugate]

private theorem sortedGE_exists_count_ge_succ_iff {s : List ℕ} (hs : s.SortedGE) (r : ℕ) :
    (∃ v, r + 1 ≤ s.count v) ↔ ∃ j, ∃ hj : j + r < s.length, s[j] = s[j + r] := by
  induction s with
  | nil => simp
  | cons a tl ih =>
    have htl : tl.SortedGE := hs.pairwise.tail.sortedGE
    constructor
    · rintro ⟨v, hv⟩
      by_cases hva : v = a
      · subst hva; rcases Nat.eq_zero_or_pos r with rfl | hr
        · exact ⟨0, by simp, rfl⟩
        · rw [List.count_cons_self] at hv
          have hlen : r ≤ tl.length := (by omega : r ≤ tl.count v).trans List.count_le_length
          have hjr : 0 + r < (v :: tl).length := by simp; omega
          refine ⟨0, hjr, ?_⟩
          have hget : (v :: tl)[0 + r]'hjr = tl[r - 1]'(by omega) := by
            rcases r with _ | r'
            · omega
            · simp only [Nat.zero_add, List.getElem_cons_succ, Nat.add_sub_cancel]
          rw [hget]
          have htop : tl[r - 1]'(by omega) ≤ v := hs.pairwise.rel_head_tail (List.getElem_mem _)
          by_contra hne
          have hdrop : (tl.drop (r - 1)).count v = 0 := by
            rw [List.count_eq_zero]; intro hx
            obtain ⟨i, hi, hvi⟩ := List.getElem_of_mem hx; rw [List.getElem_drop] at hvi
            have hi' : r - 1 + i < tl.length := by rw [List.length_drop] at hi; omega
            have hrel := htl.getElem_ge_getElem_of_le (hi := hi') (hj := by omega)
              (Nat.le_add_right (r - 1) i)
            simp only [List.getElem_cons_zero] at hne; omega
          have hcnt : tl.count v ≤ r - 1 := by
            conv_lhs => rw [← List.take_append_drop (r - 1) tl, List.count_append, hdrop, add_zero]
            exact List.count_le_length.trans (List.length_take_le (r - 1) tl)
          omega
      · rw [List.count_cons_of_ne (Ne.symm hva)] at hv
        obtain ⟨j, hj, heq⟩ := (ih htl).mp ⟨v, hv⟩
        refine ⟨j + 1, by simp; omega, ?_⟩
        have hsub : j + 1 + r = (j + r) + 1 := by omega
        simp only [List.getElem_cons_succ, hsub]; exact heq
    · rintro ⟨j, hj, heq⟩; cases j with
      | zero =>
        refine ⟨a, ?_⟩
        have htake_len : ((a :: tl).take (r + 1)).length = r + 1 :=
          List.length_take_of_le (by omega)
        have hall_eq : ∀ x ∈ (a :: tl).take (r + 1), a = x := by
          intro x hx; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx; rw [List.getElem_take]
          have hi_lt : i < (a :: tl).length := by rw [htake_len] at hi; omega
          have hi_le : i ≤ 0 + r := by rw [htake_len] at hi; omega
          have h1 := hs.getElem_ge_getElem_of_le (hi := hi_lt) (hj := by simp) (Nat.zero_le i)
          have h2 := hs.getElem_ge_getElem_of_le (hi := hj) (hj := hi_lt) hi_le
          simp only [List.getElem_cons_zero] at h1 heq; omega
        have hcnt_take : ((a :: tl).take (r + 1)).count a = r + 1 := by
          rw [List.count_eq_length.mpr hall_eq, htake_len]
        calc r + 1 = ((a :: tl).take (r + 1)).count a := hcnt_take.symm
          _ ≤ (a :: tl).count a := by
            conv_rhs => rw [← List.take_append_drop (r + 1) (a :: tl), List.count_append]
            omega
      | succ j =>
        have hj' : j + r < tl.length := by simp at hj; omega
        have heq' : tl[j]'(by omega) = tl[j + r]'hj' := by
          simpa only [Nat.succ_add, List.getElem_cons_succ] using heq
        obtain ⟨v, hv⟩ := (ih htl).mpr ⟨j, hj', heq'⟩
        exact ⟨v, hv.trans (by rw [List.count_cons]; omega)⟩

private theorem card_filter_lt_eq_add_sum_Icc {n : ℕ} (p : n.Partition) {a b : ℕ} (hab : a ≤ b) :
    (p.parts.filter (a < ·)).card =
      (p.parts.filter (b < ·)).card + ∑ m ∈ Finset.Icc (a + 1) b, p.parts.count m := by
  induction b with
  | zero => obtain rfl : a = 0 := by omega
            simp
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · rw [ih (by omega), card_filter_lt_parts_eq_add_count p b, Finset.sum_Icc_succ_top (by omega)]
      omega

/-- **Maximal-excludant characterization of $\mathcal{P}_r^0(n)$**: for `0 < r`, a partition `p`
belongs to `boundedGapPartitions n r` if and only if `maexChain p r = 0`. -/
theorem mem_boundedGapPartitions_iff_maexChain_eq_zero {n r : ℕ} (hr : 0 < r) {p : n.Partition} :
    p ∈ boundedGapPartitions n r ↔ maexChain p r = 0 := by
  rw [mem_boundedGapPartitions_iff_conjugate_mem_countRestricted, maexChain_eq_zero_iff hr,
    countRestricted, Finset.mem_filter]; simp only [Finset.mem_univ, true_and]
  set s := p.conjugate.parts.sort (· ≥ ·)
  have hs : s.SortedGE := (Multiset.pairwise_sort p.conjugate.parts (· ≥ ·)).sortedGE
  have hlen : s.length = p.largestPart := length_conjugate_parts_sort p
  have hnot_lhs :
      (¬ ∀ i ∈ p.conjugate.parts, p.conjugate.parts.count i < r + 1) ↔
        ∃ v, r + 1 ≤ s.count v := by
    push Not
    refine ⟨fun ⟨v, _, hv⟩ ↦ ⟨v, by rwa [← Multiset.coe_count, Multiset.sort_eq]⟩, fun ⟨v, hv⟩ ↦ ?_⟩
    have hv_mem : v ∈ p.conjugate.parts :=
      (Multiset.mem_sort (· ≥ ·)).mp (List.count_pos_iff.mp (by omega : 0 < s.count v))
    exact ⟨v, hv_mem, by rwa [← Multiset.sort_eq p.conjugate.parts (· ≥ ·), Multiset.coe_count]⟩
  rw [← not_iff_not, hnot_lhs, sortedGE_exists_count_ge_succ_iff hs r]; push Not
  constructor
  · rintro ⟨j, hj, heq⟩
    refine ⟨j + r, Finset.mem_Ico.mpr ⟨by omega, hlen ▸ hj⟩, ?_⟩
    have hj_len : j < s.length := by omega
    have heq' : (p.parts.filter (j < ·)).card = (p.parts.filter (j + r < ·)).card := by
      have h1 := getElem_conjugate_parts_sort p hj_len
      have h2 := getElem_conjugate_parts_sort p hj
      change s[j] = _ at h1; change s[j + r] = _ at h2; omega
    have htel := card_filter_lt_eq_add_sum_Icc p (a := j) (b := j + r) (by omega)
    have hsum0 : ∑ m ∈ Finset.Icc (j + 1) (j + r), p.parts.count m = 0 := by omega
    intro m hm; have hsub : j + r + 1 - r = j + 1 := by omega
    rw [hsub] at hm; exact Multiset.count_eq_zero.mp ((Finset.sum_eq_zero_iff.mp hsum0) m hm)
  · rintro ⟨k, hk, hnone⟩; rw [Finset.mem_Ico] at hk
    have hjr : k - r + r = k := by omega
    have hj_lt : (k - r) + r < s.length := by omega
    have hj_lt0 : k - r < s.length := by omega
    refine ⟨k - r, hj_lt, ?_⟩
    change (p.conjugate.parts.sort (· ≥ ·))[k - r] = (p.conjugate.parts.sort (· ≥ ·))[k - r + r]
    rw [getElem_conjugate_parts_sort p hj_lt0, getElem_conjugate_parts_sort p hj_lt, hjr,
      card_filter_lt_eq_add_sum_Icc p (a := k - r) (b := k) (by omega)]
    have hsub : k - r + 1 = k + 1 - r := by omega
    rw [hsub]
    have hsum0 : ∑ m ∈ Finset.Icc (k + 1 - r) k, p.parts.count m = 0 :=
      Finset.sum_eq_zero fun m hm ↦ Multiset.count_eq_zero.mpr (hnone m hm)
    omega

/-- **Maximal-excludant characterization of $\mathcal{P}_r^+(n)$**: for `0 < r`, a partition `p`
belongs to `unboundedGapPartitions n r` if and only if `0 < maexChain p r`. -/
theorem mem_unboundedGapPartitions_iff_maexChain_pos {n r : ℕ} (hr : 0 < r) {p : n.Partition} :
    p ∈ unboundedGapPartitions n r ↔ 0 < maexChain p r := by
  rw [mem_unboundedGapPartitions, mem_boundedGapPartitions_iff_maexChain_eq_zero hr]; omega

/-- **Minimal-excludant characterization of $\mathcal{P}_r^0(n)$**: a partition `p` belongs to
`boundedGapPartitions n r` if and only if `mexChain p r = p.largestPart + 1`. -/
theorem mem_boundedGapPartitions_iff_mexChain_eq {n r : ℕ} {p : n.Partition} :
    p ∈ boundedGapPartitions n r ↔ mexChain p r = p.largestPart + 1 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hnb : p ∉ boundedGapPartitions n 0 := by
        rw [mem_boundedGapPartitions]; have := smallestPart_pos hn p; omega
      have hm0 : mexChain p 0 = 1 :=
        mexChain_eq_iff.mpr ⟨Nat.one_pos, by simp, fun _ hj0 hj1 ↦ by omega⟩
      have hlp : 0 < p.largestPart := largestPart_pos hn p
      simp only [hnb, hm0, false_iff]; omega
  · rw [mem_boundedGapPartitions_iff_maexChain_eq_zero hr, maexChain_eq_zero_iff hr]
    constructor
    · intro hall; refine le_antisymm (mexChain_le_largestPart_succ p r) ?_
      by_contra! hlt
      have hm_le : mexChain p r ≤ p.largestPart := by omega
      have hpos := mexChain_pos p r
      have hn : 0 < n := by
        by_contra h0; obtain rfl : n = 0 := by omega
        rw [largestPart_zero] at hm_le; omega
      rcases lt_or_ge (mexChain p r + r - 1) p.largestPart with hwin | hwin
      · obtain ⟨m, hmI, hmp⟩ :=
          hall (mexChain p r + r - 1) (Finset.mem_Ico.mpr ⟨by omega, hwin⟩)
        rw [Finset.mem_Icc] at hmI
        exact notMem_parts_of_mem_Ico_mexChain (p := p) (r := r)
          (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) hmp
      · exact notMem_parts_of_mem_Ico_mexChain (p := p) (r := r)
          (m := p.largestPart) (Finset.mem_Ico.mpr ⟨hm_le, by omega⟩) (largestPart_mem_parts hn p)
    · intro heq k hk; rw [Finset.mem_Ico] at hk
      obtain ⟨m, hmI, hmp⟩ :=
        exists_mem_parts_of_lt_mexChain (p := p) (r := r) (k := k + 1 - r) (by omega) (by omega)
      rw [Finset.mem_Ico] at hmI; exact ⟨m, Finset.mem_Icc.mpr ⟨hmI.1, by omega⟩, hmp⟩

/-- For any `p ∈ unboundedGapPartitions n r`, `mexChain p r + r ≤ p.largestPart`. -/
theorem mexChain_add_le_largestPart_of_mem_unboundedGapPartitions {n r : ℕ} {p : n.Partition}
    (hp : p ∈ unboundedGapPartitions n r) : mexChain p r + r ≤ p.largestPart := by
  have hp' : p ∉ boundedGapPartitions n r := mem_unboundedGapPartitions.mp hp
  have hn : 0 < n := by
    by_contra h0; obtain rfl : n = 0 := by omega
    exact hp' (mem_boundedGapPartitions_zero p r)
  have hne : mexChain p r ≠ p.largestPart + 1 :=
    mt mem_boundedGapPartitions_iff_mexChain_eq.mpr hp'
  have hle : mexChain p r ≤ p.largestPart := by have := mexChain_le_largestPart_succ p r; omega
  by_contra! hlt
  exact notMem_parts_of_mem_Ico_mexChain (p := p) (r := r)
    (Finset.mem_Ico.mpr ⟨hle, hlt⟩) (largestPart_mem_parts hn p)

/-- For any `p ∈ unboundedGapPartitions n r`, `mexChain p r + r - 1 < p.largestPart`. -/
theorem mexChain_add_sub_one_lt_largestPart_of_mem_unboundedGapPartitions {n r : ℕ}
    {p : n.Partition} (hp : p ∈ unboundedGapPartitions n r) :
    mexChain p r + r - 1 < p.largestPart := by
  have hle := mexChain_add_le_largestPart_of_mem_unboundedGapPartitions hp
  have hpos := mexChain_pos p r; omega

/-- The weight $\omega_r(\lambda)$ equal to `0` on $\mathcal{P}_r^0(n)$ and `r - 1` on
$\mathcal{P}_r^+(n)$. -/
def omegaWeight {n : ℕ} (r : ℕ) (p : n.Partition) : ℕ :=
  if p ∈ boundedGapPartitions n r then 0 else r - 1

/-- Definitional unfolding of `omegaWeight`. -/
theorem omegaWeight_def {n : ℕ} (r : ℕ) (p : n.Partition) :
    omegaWeight r p = if p ∈ boundedGapPartitions n r then 0 else r - 1 := by rfl

/-- On `boundedGapPartitions n r`, `omegaWeight r p = 0`. -/
theorem omegaWeight_of_mem_boundedGapPartitions {n r : ℕ} {p : n.Partition}
    (hp : p ∈ boundedGapPartitions n r) : omegaWeight r p = 0 := by
  simp only [omegaWeight_def, hp, ↓reduceIte]

/-- On `unboundedGapPartitions n r`, `omegaWeight r p = r - 1`. -/
theorem omegaWeight_of_mem_unboundedGapPartitions {n r : ℕ} {p : n.Partition}
    (hp : p ∈ unboundedGapPartitions n r) : omegaWeight r p = r - 1 := by
  have hp' := mem_unboundedGapPartitions.mp hp; simp only [omegaWeight_def, hp', ↓reduceIte]

@[simp] theorem omegaWeight_one {n : ℕ} (p : n.Partition) : omegaWeight 1 p = 0 := by
  simp [omegaWeight_def]

/-- The weight $\Omega_r(\lambda)$ equal to `1` on $\mathcal{P}_r^0(n)$ and `r` on
$\mathcal{P}_r^+(n)$. -/
def omegaCapWeight {n : ℕ} (r : ℕ) (p : n.Partition) : ℕ :=
  if p ∈ boundedGapPartitions n r then 1 else r

/-- Definitional unfolding of `omegaCapWeight`. -/
theorem omegaCapWeight_def {n : ℕ} (r : ℕ) (p : n.Partition) :
    omegaCapWeight r p = if p ∈ boundedGapPartitions n r then 1 else r := by rfl

/-- On `boundedGapPartitions n r`, `omegaCapWeight r p = 1`. -/
theorem omegaCapWeight_of_mem_boundedGapPartitions {n r : ℕ} {p : n.Partition}
    (hp : p ∈ boundedGapPartitions n r) : omegaCapWeight r p = 1 := by
  simp only [omegaCapWeight_def, hp, ↓reduceIte]

/-- On `unboundedGapPartitions n r`, `omegaCapWeight r p = r`. -/
theorem omegaCapWeight_of_mem_unboundedGapPartitions {n r : ℕ} {p : n.Partition}
    (hp : p ∈ unboundedGapPartitions n r) : omegaCapWeight r p = r := by
  have hp' := mem_unboundedGapPartitions.mp hp; simp only [omegaCapWeight_def, hp', ↓reduceIte]

@[simp] theorem omegaCapWeight_one {n : ℕ} (p : n.Partition) : omegaCapWeight 1 p = 1 := by
  simp [omegaCapWeight_def]

/-! ### Section 2: Horizontal Cuts, Partition Concatenation, and Benchmark Witnesses -/

/-- Sum of the first `i - 1` decreasingly sorted parts of `p` (size of $\lambda\uparrow^{(i)}$). -/
def upperCutSum {n : ℕ} (p : n.Partition) (i : ℕ) : ℕ := ((p.parts.sort (· ≥ ·)).take (i - 1)).sum

/-- Definitional unfolding of `upperCutSum`. -/
theorem upperCutSum_def {n : ℕ} (p : n.Partition) (i : ℕ) :
    upperCutSum p i = ((p.parts.sort (· ≥ ·)).take (i - 1)).sum := by rfl

/-- Sum of the decreasingly sorted parts of `p` from index `i - 1` onward. -/
def lowerCutSum {n : ℕ} (p : n.Partition) (i : ℕ) : ℕ := ((p.parts.sort (· ≥ ·)).drop (i - 1)).sum

/-- Definitional unfolding of `lowerCutSum`. -/
theorem lowerCutSum_def {n : ℕ} (p : n.Partition) (i : ℕ) :
    lowerCutSum p i = ((p.parts.sort (· ≥ ·)).drop (i - 1)).sum := by rfl

/-- The upper horizontal cut $\lambda\uparrow^{(i)}$ of `p` (first `i - 1` sorted parts). -/
def upperCut {n : ℕ} (p : n.Partition) (i : ℕ) : (upperCutSum p i).Partition where
  parts := ↑((p.parts.sort (· ≥ ·)).take (i - 1))
  parts_pos hx := by
    exact p.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp (List.mem_of_mem_take
      (Multiset.mem_coe.mp hx)))
  parts_sum := by rw [upperCutSum_def]; exact Multiset.sum_coe _

/-- Definitional unfolding of `upperCut`. -/
theorem upperCut_def {n : ℕ} (p : n.Partition) (i : ℕ) :
    upperCut p i =
      { parts := ↑((p.parts.sort (· ≥ ·)).take (i - 1))
        parts_pos := by
          intro _ hx; exact p.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp (List.mem_of_mem_take
            (Multiset.mem_coe.mp hx)))
        parts_sum := by rw [upperCutSum_def]; exact Multiset.sum_coe _ } := by rfl

@[simp] theorem upperCut_parts {n : ℕ} (p : n.Partition) (i : ℕ) :
    (upperCut p i).parts = ↑((p.parts.sort (· ≥ ·)).take (i - 1)) := by rfl

/-- The lower horizontal cut $\lambda\downarrow^{(i)}$ of `p` (dropping `i - 1` sorted parts). -/
def lowerCut {n : ℕ} (p : n.Partition) (i : ℕ) : (lowerCutSum p i).Partition where
  parts := ↑((p.parts.sort (· ≥ ·)).drop (i - 1))
  parts_pos hx := by
    exact p.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp (List.mem_of_mem_drop
      (Multiset.mem_coe.mp hx)))
  parts_sum := by rw [lowerCutSum_def]; exact Multiset.sum_coe _

/-- Definitional unfolding of `lowerCut`. -/
theorem lowerCut_def {n : ℕ} (p : n.Partition) (i : ℕ) :
    lowerCut p i =
      { parts := ↑((p.parts.sort (· ≥ ·)).drop (i - 1))
        parts_pos := by
          intro _ hx; exact p.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp (List.mem_of_mem_drop
            (Multiset.mem_coe.mp hx)))
        parts_sum := by rw [lowerCutSum_def]; exact Multiset.sum_coe _ } := by rfl

@[simp] theorem lowerCut_parts {n : ℕ} (p : n.Partition) (i : ℕ) :
    (lowerCut p i).parts = ↑((p.parts.sort (· ≥ ·)).drop (i - 1)) := by rfl

/-- The sizes of the upper and lower horizontal cuts sum to `n`. -/
theorem upperCutSum_add_lowerCutSum {n : ℕ} (p : n.Partition) (i : ℕ) :
    upperCutSum p i + lowerCutSum p i = n := by
  rw [upperCutSum_def, lowerCutSum_def, ← List.sum_append, List.take_append_drop, sum_sort_parts]

/-- Recombining the parts of `upperCut p i` and `lowerCut p i` recovers `p.parts`. -/
theorem upperCut_parts_add_lowerCut_parts {n : ℕ} (p : n.Partition) (i : ℕ) :
    (upperCut p i).parts + (lowerCut p i).parts = p.parts := by
  rw [upperCut_parts, lowerCut_parts, Multiset.coe_add, List.take_append_drop, Multiset.sort_eq]

@[simp] theorem upperCutSum_one {n : ℕ} (p : n.Partition) : upperCutSum p 1 = 0 := by
  simp [upperCutSum_def]

@[simp] theorem lowerCutSum_one {n : ℕ} (p : n.Partition) : lowerCutSum p 1 = n := by
  simp [lowerCutSum_def]

/-- At `i = 1`, the upper cut is empty. -/
theorem upperCut_one_parts {n : ℕ} (p : n.Partition) : (upperCut p 1).parts = 0 := by
  simp [upperCut_parts]

/-- At `i = 1`, the lower cut retains all parts of `p`. -/
theorem lowerCut_one_parts {n : ℕ} (p : n.Partition) : (lowerCut p 1).parts = p.parts := by
  simp [lowerCut_parts]

@[simp] theorem upperCutSum_card_succ {n : ℕ} (p : n.Partition) :
    upperCutSum p (p.parts.card + 1) = n := by
  rw [upperCutSum_def, Nat.add_sub_cancel, ← Multiset.length_sort (r := (· ≥ ·)) (s := p.parts),
    List.take_length, sum_sort_parts]

@[simp] theorem lowerCutSum_card_succ {n : ℕ} (p : n.Partition) :
    lowerCutSum p (p.parts.card + 1) = 0 := by
  rw [lowerCutSum_def, Nat.add_sub_cancel, ← Multiset.length_sort (r := (· ≥ ·)) (s := p.parts),
    List.drop_length, List.sum_nil]

/-- At `i = p.parts.card + 1`, the upper cut retains all parts of `p`. -/
theorem upperCut_card_succ_parts {n : ℕ} (p : n.Partition) :
    (upperCut p (p.parts.card + 1)).parts = p.parts := by
  rw [upperCut_parts, Nat.add_sub_cancel, ← Multiset.length_sort (r := (· ≥ ·)) (s := p.parts),
    List.take_length, Multiset.sort_eq]

/-- At `i = p.parts.card + 1`, the lower cut is empty. -/
theorem lowerCut_card_succ_parts {n : ℕ} (p : n.Partition) :
    (lowerCut p (p.parts.card + 1)).parts = 0 := by
  rw [lowerCut_parts, Nat.add_sub_cancel, ← Multiset.length_sort (r := (· ≥ ·)) (s := p.parts),
    List.drop_length, Multiset.coe_nil]

/-- For `i ≤ p.parts.card + 1`, `upperCut p i` has `i - 1` parts. -/
theorem card_upperCut_parts {n : ℕ} {p : n.Partition} {i : ℕ} (hi : i ≤ p.parts.card + 1) :
    (upperCut p i).parts.card = i - 1 := by
  rw [upperCut_parts, Multiset.coe_card, List.length_take, Multiset.length_sort]; omega

/-- For `1 ≤ i`, `lowerCut p i` has `p.parts.card + 1 - i` parts. -/
theorem card_lowerCut_parts {n : ℕ} {p : n.Partition} {i : ℕ} (hi : 1 ≤ i) :
    (lowerCut p i).parts.card = p.parts.card + 1 - i := by
  rw [lowerCut_parts, Multiset.coe_card, List.length_drop, Multiset.length_sort]; omega

/-- Every part of `lowerCut p i` is at most every part of `upperCut p i`. -/
theorem forall_mem_lowerCut_le_of_mem_upperCut {n : ℕ} (p : n.Partition) (i : ℕ) :
    ∀ a ∈ (upperCut p i).parts, ∀ b ∈ (lowerCut p i).parts, b ≤ a := by
  have hp := Multiset.pairwise_sort p.parts (· ≥ ·)
  rw [← List.take_append_drop (i - 1) (p.parts.sort (· ≥ ·)), List.pairwise_append] at hp
  exact fun a ha b hb ↦ hp.2.2 a (Multiset.mem_coe.mp ha) b (Multiset.mem_coe.mp hb)

/-- For `1 ≤ i ≤ p.parts.card`, `(lowerCut p i).largestPart = (p.parts.sort (· ≥ ·))[i - 1]`. -/
theorem largestPart_lowerCut {n : ℕ} {p : n.Partition} {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ p.parts.card) :
    (lowerCut p i).largestPart =
      (p.parts.sort (· ≥ ·))[i - 1]'(by rw [Multiset.length_sort]; omega) := by
  set l := p.parts.sort (· ≥ ·)
  have hidx : i - 1 < l.length := by rw [Multiset.length_sort]; omega
  have hdrop : l.drop (i - 1) = l[i - 1] :: l.drop i := by
    have hsub : i - 1 + 1 = i := by omega
    simpa only [hsub] using List.drop_eq_getElem_cons hidx
  have hpos : 0 < l[i - 1] := p.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem hidx))
  rw [largestPart_eq_iff hpos, lowerCut_parts, hdrop]
  have hp : (l[i - 1] :: l.drop i).Pairwise (· ≥ ·) :=
    hdrop ▸ (Multiset.pairwise_sort p.parts (· ≥ ·)).drop
  rw [List.pairwise_cons] at hp
  refine ⟨Multiset.mem_coe.mpr List.mem_cons_self, fun a ha ↦ ?_⟩
  rcases List.mem_cons.mp (Multiset.mem_coe.mp ha) with rfl | hmem
  · exact le_rfl
  · exact hp.1 a hmem

/-- For `2 ≤ i ≤ p.parts.card + 1`, `(upperCut p i).smallestPart` equals
`(p.parts.sort (· ≥ ·))[i - 2]`. -/
theorem smallestPart_upperCut {n : ℕ} {p : n.Partition} {i : ℕ}
    (hi1 : 2 ≤ i) (hi2 : i ≤ p.parts.card + 1) :
    (upperCut p i).smallestPart =
      (p.parts.sort (· ≥ ·))[i - 2]'(by rw [Multiset.length_sort]; omega) := by
  set l := p.parts.sort (· ≥ ·)
  have hidx : i - 2 < l.length := by rw [Multiset.length_sort]; omega
  have htake : l.take (i - 1) = l.take (i - 2) ++ [l[i - 2]] := by
    have hsub : i - 1 = i - 2 + 1 := by omega
    rw [hsub]
    exact (List.take_add_one (l := l) (i := i - 2)).trans (by simp [List.getElem?_eq_getElem hidx])
  have hpos : 0 < l[i - 2] := p.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem hidx))
  rw [smallestPart_eq_iff hpos, upperCut_parts, htake]
  have hp : (l.take (i - 2) ++ [l[i - 2]]).Pairwise (· ≥ ·) :=
    htake ▸ (Multiset.pairwise_sort p.parts (· ≥ ·)).take
  rw [List.pairwise_append] at hp
  refine ⟨Multiset.mem_coe.mpr (List.mem_append_right _ (List.mem_singleton_self _)), fun a ha ↦ ?_⟩
  rcases List.mem_append.mp (Multiset.mem_coe.mp ha) with hmem | hmem
  · exact hp.2.2 a hmem l[i - 2] (List.mem_singleton_self _)
  · rw [List.mem_singleton.mp hmem]

/-- Concrete benchmark witnesses on partitions of `7` at chain length `r = 2`, separating
`Nat.Partition.mex`, `mexChain _ 2`, `maex`, `maexChain _ 2`, `boundedGapPartitions 7 2`, and the
two failure modes (internal part gap vs smallest-part bound) of `unboundedGapPartitions 7 2`. -/
theorem excludant_chain_seven_two_witnesses :
    let p₁ : (7 : ℕ).Partition := ofSums 7 {4, 2, 1} rfl
    let p₂ : (7 : ℕ).Partition := ofSums 7 {5, 1, 1} rfl
    let p₃ : (7 : ℕ).Partition := ofSums 7 {4, 3} rfl
    (p₁ ∈ boundedGapPartitions 7 2 ∧
      p₁.mex = 3 ∧ mexChain p₁ 2 = 5 ∧ maex p₁ = 3 ∧ maexChain p₁ 2 = 0) ∧
    (p₂ ∈ unboundedGapPartitions 7 2 ∧
      mexChain p₂ 2 = 2 ∧ maexChain p₂ 2 = 4 ∧
      (p₂.parts.filter (maexChain p₂ 2 < ·)).card = 1) ∧
    (p₃ ∈ unboundedGapPartitions 7 2 ∧
      mexChain p₃ 2 = 1 ∧ maexChain p₃ 2 = 2) := by
  dsimp only
  set p₁ : (7 : ℕ).Partition := ofSums 7 {4, 2, 1} rfl
  set p₂ : (7 : ℕ).Partition := ofSums 7 {5, 1, 1} rfl
  set p₃ : (7 : ℕ).Partition := ofSums 7 {4, 3} rfl
  have hp₁ : p₁.parts = {4, 2, 1} := by decide
  have hp₂ : p₂.parts = {5, 1, 1} := by decide
  have hp₃ : p₃.parts = {4, 3} := by decide
  have hlp₁ : p₁.largestPart = 4 := by rw [largestPart_eq_iff (by omega), hp₁]; decide
  have hlp₂ : p₂.largestPart = 5 := by rw [largestPart_eq_iff (by omega), hp₂]; decide
  have hlp₃ : p₃.largestPart = 4 := by rw [largestPart_eq_iff (by omega), hp₃]; decide
  have hmaex₁_2 : maexChain p₁ 2 = 0 := by
    rw [maexChain_eq_zero_iff (by omega), hlp₁, hp₁]; decide
  have hbg₁ : p₁ ∈ boundedGapPartitions 7 2 :=
    (mem_boundedGapPartitions_iff_maexChain_eq_zero (by omega)).mpr hmaex₁_2
  have hmaex₂_2 : maexChain p₂ 2 = 4 :=
    (maexChain_eq_iff (by omega)).mpr ⟨by omega, by rw [hlp₂]; omega, by rw [hp₂]; decide,
      fun _ _ h ↦ by rw [hlp₂] at h; omega⟩
  have hmaex₃_2 : maexChain p₃ 2 = 2 := by
    rw [maexChain_eq_iff (by omega), hlp₃, hp₃]
    refine ⟨by omega, by omega, by decide, fun j hj1 hj2 ↦ ?_⟩
    obtain rfl : j = 3 := by omega
    exact ⟨3, by decide, by decide⟩
  refine ⟨⟨hbg₁, ?_, by rw [mem_boundedGapPartitions_iff_mexChain_eq.mp hbg₁, hlp₁],
      (maex_eq_iff (by omega)).mpr ⟨by rw [hlp₁]; omega, by rw [hp₁]; decide,
        fun _ _ h ↦ by rw [hlp₁] at h; omega⟩, hmaex₁_2⟩,
    ⟨(mem_unboundedGapPartitions_iff_maexChain_pos (by omega)).mpr (by omega), ?_, hmaex₂_2,
      by rw [hmaex₂_2, hp₂]; decide⟩,
    ⟨(mem_unboundedGapPartitions_iff_maexChain_pos (by omega)).mpr (by omega),
      mexChain_eq_iff.mpr ⟨by omega, by rw [hp₃]; decide, fun _ _ _ ↦ by omega⟩, hmaex₃_2⟩⟩
  · rw [Nat.Partition.mex_eq_iff]; refine ⟨by omega, by rw [hp₁]; decide, fun m hm1 hm2 ↦ ?_⟩
    rcases (by omega : m = 1 ∨ m = 2) with rfl | rfl <;> rw [hp₁] <;> decide
  · rw [mexChain_eq_iff, hp₂]; refine ⟨by omega, by decide, fun j hj0 hj2 ↦ ?_⟩
    obtain rfl : j = 1 := by omega
    exact ⟨1, by decide, by decide⟩

end Papers.arxiv_2312_02620
