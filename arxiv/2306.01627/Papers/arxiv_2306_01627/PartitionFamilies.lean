module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena V. Konstantinova, Artem Kravchuk,
   "Distinct eigenvalues of the Transposition graph", arXiv:2306.01627v1,
   https://arxiv.org/abs/2306.01627. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.CayleySpectrum

/-!
# Explicit Partition Families for the Transposition Graph

This module develops the closed list-content bridge `listContent2`, canonical list-partition
constructor `partitionOfList`, shared `head ++ [2^r, 1^s]` infrastructure, and the first seven
explicit partition families from Table 1 and Section 3 of Elena V. Konstantinova and Artem
Kravchuk, *Distinct eigenvalues of the Transposition graph* (`arXiv:2306.01627v1`,
`\label{main-table}` and `\label{tech-lemmas}`).

## Main declarations

- **List-content and list-partition bridge**:
  - `listContent2`, `listContent2_nil`, `listContent2_cons`, `listContent2_def`,
    `listContent2_append`, `listContent2_replicate_one`, `listContent2_replicate_two`,
    `two_mul_totalContent_eq_listContent2`: closed formula for
    $2 \kappa(\lambda) = \sum_i \lambda_i (\lambda_i - 1 - 2i)$ on nonincreasing part lists.
  - `partitionOfList`, `partitionOfList_parts`, `sort_parts_partitionOfList_of_sortedGE`,
    `two_mul_totalContent_partitionOfList`: construction of `n.Partition` from positive part
    lists.
- **Shared `head ++ [2^r, 1^s]` helpers**:
  - `pairwise_ge_head_two_one`, `pos_head_two_one`, `sum_head_two_one`,
    `listContent2_head_two_one`, `totalContent_partitionOfList_head_two_one`,
    `nat_le_of_real_le`, `floor_sub_three_div_four_add_one_eq`.
- **Explicit partition families**:
  - `zeroOddPartition`, `sort_parts_zeroOddPartition`, `totalContent_zeroOddPartition`
    (`\label{main-table}` Row 1, odd $n \ge 1$, $\kappa = 0$).
  - `zeroEvenPartition`, `sort_parts_zeroEvenPartition`, `totalContent_zeroEvenPartition`
    (`\label{main-table}` Row 2, even $n \ge 4$, $\kappa = 0$).
  - `kk22Lemma5Partition`, `sort_parts_kk22Lemma5Partition`, `totalContent_kk22Lemma5Partition`
    (`\label{kk_22_l5}` / `\label{main-table}` Row 3, odd $n \ge 7$, $1 \le \lambda \le (n-3)/4$).
  - `oneEvenPartition`, `sort_parts_oneEvenPartition`, `totalContent_oneEvenPartition`
    (`\label{main-table}` Row 4, even $n \ge 14$, $\kappa = 1$).
  - `evenQuarterPartition`, `sort_parts_evenQuarterPartition`, `totalContent_evenQuarterPartition`
    (`\label{even_0_n-44}`, even $n \ge 12$, $2 \le \lambda \le (n-4)/4$).
  - `oddUpperPartition`, `sort_parts_oddUpperPartition`, `totalContent_oddUpperPartition`
    (`\label{odd_n2}`, odd $n \ge 5$, $(n+3)/4 \le \lambda \le (n-1)/2$).
  - `evenUpperPartition`, `sort_parts_evenUpperPartition`, `totalContent_evenUpperPartition`
    (`\label{even_n2}`, even $n \ge 10$, $(n+2)/4 \le \lambda \le (n-4)/2$).
-/

@[expose] public section

namespace Papers.arxiv_2306_01627

open SimpleGraph Nat.Partition

/-! ### 1. Closed List-Content Bridge and List Partitions -/

section ListContent

/-- Doubled shifted content sum $\sum_{i=0}^{|l|-1} l_i (l_i - 1 - 2(k + i))$ on a list of
parts `l`, starting at row offset `k`. -/
def listContent2 : ℕ → List ℕ → ℤ
  | _, [] => 0
  | k, x :: xs => (x : ℤ) * ((x : ℤ) - 1 - 2 * (k : ℤ)) + listContent2 (k + 1) xs

/-- Empty-list simplification for `listContent2`. -/
@[simp, grind =]
theorem listContent2_nil (k : ℕ) : listContent2 k [] = 0 := rfl

/-- Cons-step simplification for `listContent2`. -/
@[simp, grind =]
theorem listContent2_cons (k x : ℕ) (xs : List ℕ) :
    listContent2 k (x :: xs) =
      (x : ℤ) * ((x : ℤ) - 1 - 2 * (k : ℤ)) + listContent2 (k + 1) xs := rfl

/-- Closed indexed-sum formula for `listContent2`. -/
theorem listContent2_def (k : ℕ) (l : List ℕ) :
    listContent2 k l =
      ∑ i ∈ Finset.range l.length,
        (l.getD i 0 : ℤ) * ((l.getD i 0 : ℤ) - 1 - 2 * ((k : ℤ) + i)) := by
  induction l generalizing k with
  | nil => simp
  | cons x xs ih =>
    rw [listContent2_cons, ih (k + 1), List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_zero, add_zero]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    push_cast
    ring

/-- Concatenation formula for `listContent2`. -/
theorem listContent2_append (k : ℕ) (l₁ l₂ : List ℕ) :
    listContent2 k (l₁ ++ l₂) = listContent2 k l₁ + listContent2 (k + l₁.length) l₂ := by
  induction l₁ generalizing k with
  | nil => simp
  | cons x xs ih =>
    rw [List.cons_append, listContent2_cons, listContent2_cons, ih (k + 1), List.length_cons]
    ring_nf

/-- Closed evaluation of `listContent2` on `m` parts of size `1` starting at `k`. -/
theorem listContent2_replicate_one (k m : ℕ) :
    listContent2 k (List.replicate m 1) = -((m : ℤ) * (2 * (k : ℤ) + (m : ℤ) - 1)) := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, listContent2_cons, ih (k + 1)]
    push_cast
    ring

/-- Closed evaluation of `listContent2` on `m` parts of size `2` starting at `k`. -/
theorem listContent2_replicate_two (k m : ℕ) :
    listContent2 k (List.replicate m 2) = -2 * (m : ℤ) * (2 * (k : ℤ) + (m : ℤ) - 2) := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, listContent2_cons, ih (k + 1)]
    push_cast
    ring

/-- Twice the total content of any partition `p` equals `listContent2 0` on its decreasingly
sorted parts list. -/
theorem two_mul_totalContent_eq_listContent2 {n : ℕ} (p : n.Partition) :
    2 * p.totalContent = listContent2 0 (p.parts.sort (· ≥ ·)) := by
  rw [Nat.Partition.totalContent_def,
    YoungDiagram.two_mul_contentSum_eq_sum_range (N := (p.parts.sort (· ≥ ·)).length)
      (by rw [YoungDiagram.colLen_zero_ofPartition, Multiset.length_sort]),
    listContent2_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [YoungDiagram.rowLen_ofPartition, Nat.cast_zero, zero_add]

/-- Construct an integer partition of `n` from a list of positive parts summing to `n`. -/
def partitionOfList (n : ℕ) (l : List ℕ) (hsum : l.sum = n) (hpos : ∀ x ∈ l, 0 < x) :
    n.Partition where
  parts := (l : Multiset ℕ)
  parts_pos hi := hpos _ (Multiset.mem_coe.mp hi)
  parts_sum := (Multiset.sum_coe l).trans hsum

/-- The parts multiset of `partitionOfList` is the coerced list `l`. -/
@[simp, grind =]
theorem partitionOfList_parts (n : ℕ) (l : List ℕ) (hsum : l.sum = n)
    (hpos : ∀ x ∈ l, 0 < x) :
    (partitionOfList n l hsum hpos).parts = (l : Multiset ℕ) := rfl

/-- Sorting the parts of `partitionOfList n l hsum hpos` in nonincreasing order recovers `l` when
`l` is already nonincreasing. -/
theorem sort_parts_partitionOfList_of_sortedGE (n : ℕ) (l : List ℕ) (hsum : l.sum = n)
    (hpos : ∀ x ∈ l, 0 < x) (hsorted : l.Pairwise (· ≥ ·)) :
    (partitionOfList n l hsum hpos).parts.sort (· ≥ ·) = l := by
  rw [partitionOfList_parts, Multiset.coe_sort]
  exact List.mergeSort_eq_self _ hsorted

/-- Doubled total content formula for `partitionOfList` on a nonincreasing list. -/
theorem two_mul_totalContent_partitionOfList (n : ℕ) (l : List ℕ) (hsum : l.sum = n)
    (hpos : ∀ x ∈ l, 0 < x) (hsorted : l.Pairwise (· ≥ ·)) :
    2 * (partitionOfList n l hsum hpos).totalContent = listContent2 0 l := by
  rw [two_mul_totalContent_eq_listContent2,
    sort_parts_partitionOfList_of_sortedGE n l hsum hpos hsorted]

end ListContent

/-! ### 2. Shared Infrastructure for `head ++ [2^r, 1^s]` Families -/

section FamilyHelpers

private lemma pairwise_ge_replicate_two_one (r s : ℕ) :
    (List.replicate r 2 ++ List.replicate s 1).Pairwise (· ≥ ·) := by
  refine List.pairwise_append.mpr
    ⟨List.pairwise_replicate.mpr (.inr le_rfl),
      List.pairwise_replicate.mpr (.inr le_rfl), fun x hx y hy ↦ ?_⟩
  simp only [List.mem_replicate] at hx hy
  omega

private lemma pos_replicate_two_one (r s : ℕ) :
    ∀ x ∈ List.replicate r 2 ++ List.replicate s 1, 0 < x := by
  intro x hx
  simp only [List.mem_append, List.mem_replicate] at hx
  rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega

/-- A list of the form `head ++ List.replicate r 2 ++ List.replicate s 1` is nonincreasing when
`head` is nonincreasing and all entries of `head` are at least `2`. -/
theorem pairwise_ge_head_two_one (head : List ℕ) (r s : ℕ)
    (hhead : head.Pairwise (· ≥ ·)) (hge2 : ∀ x ∈ head, 2 ≤ x) :
    (head ++ List.replicate r 2 ++ List.replicate s 1).Pairwise (· ≥ ·) := by
  rw [List.append_assoc]
  refine List.pairwise_append.mpr ⟨hhead, pairwise_ge_replicate_two_one r s, fun x hx y hy ↦ ?_⟩
  have hx2 := hge2 x hx
  simp only [List.mem_append, List.mem_replicate] at hy
  rcases hy with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega

/-- Every entry of `head ++ List.replicate r 2 ++ List.replicate s 1` is positive when every entry
of `head` is at least `2`. -/
theorem pos_head_two_one (head : List ℕ) (r s : ℕ) (hge2 : ∀ x ∈ head, 2 ≤ x) :
    ∀ x ∈ head ++ List.replicate r 2 ++ List.replicate s 1, 0 < x := by
  intro x hx
  rw [List.append_assoc, List.mem_append] at hx
  rcases hx with hx | hx
  · exact Nat.lt_of_lt_of_le Nat.zero_lt_two (hge2 x hx)
  · exact pos_replicate_two_one r s x hx

/-- Sum of `head ++ List.replicate r 2 ++ List.replicate s 1`. -/
theorem sum_head_two_one (head : List ℕ) (r s : ℕ) :
    (head ++ List.replicate r 2 ++ List.replicate s 1).sum = head.sum + 2 * r + s := by
  simp [List.sum_append, List.sum_replicate, smul_eq_mul, Nat.mul_comm, Nat.add_assoc]

/-- Closed evaluation of `listContent2 0` on `head ++ List.replicate r 2 ++ List.replicate s 1`. -/
theorem listContent2_head_two_one (head : List ℕ) (r s : ℕ) :
    listContent2 0 (head ++ List.replicate r 2 ++ List.replicate s 1) =
      listContent2 0 head -
        2 * (r : ℤ) * (2 * (head.length : ℤ) + (r : ℤ) - 2) -
        (s : ℤ) * (2 * ((head.length : ℤ) + (r : ℤ)) + (s : ℤ) - 1) := by
  rw [listContent2_append, listContent2_append, listContent2_replicate_two,
    listContent2_replicate_one, List.length_append, List.length_replicate, zero_add]
  push_cast
  ring

/-- Total content evaluation for `partitionOfList` on `head ++ List.replicate r 2 ++
List.replicate s 1`. -/
theorem totalContent_partitionOfList_head_two_one {n : ℕ} (head : List ℕ) (r s : ℕ)
    (hsum : (head ++ List.replicate r 2 ++ List.replicate s 1).sum = n)
    (hpos : ∀ x ∈ head ++ List.replicate r 2 ++ List.replicate s 1, 0 < x)
    (hhead : head.Pairwise (· ≥ ·)) (hge2 : ∀ x ∈ head, 2 ≤ x) {z : ℤ}
    (hlc : listContent2 0 head -
      2 * (r : ℤ) * (2 * (head.length : ℤ) + (r : ℤ) - 2) -
      (s : ℤ) * (2 * ((head.length : ℤ) + (r : ℤ)) + (s : ℤ) - 1) = 2 * z) :
    (partitionOfList n (head ++ List.replicate r 2 ++ List.replicate s 1) hsum hpos).totalContent =
      z := by
  have h := two_mul_totalContent_partitionOfList n _ hsum hpos
    (pairwise_ge_head_two_one head r s hhead hge2)
  rw [listContent2_head_two_one] at h
  omega

/-- Cast a real inequality between natural numbers back to `ℕ`. -/
theorem nat_le_of_real_le {a b : ℕ} (h : (a : ℝ) ≤ (b : ℝ)) : a ≤ b := by
  exact_mod_cast h

/-- Floor evaluation `⌊((n : ℝ) - 3) / 4⌋ + 1 = z` for `4 * z - 1 ≤ n ≤ 4 * z + 2`. -/
theorem floor_sub_three_div_four_add_one_eq {n : ℕ} {z : ℤ}
    (hlo : 4 * z - 1 ≤ (n : ℤ)) (hhi : (n : ℤ) ≤ 4 * z + 2) :
    ⌊((n : ℝ) - 3) / 4⌋ + 1 = z := by
  rw [← eq_sub_iff_add_eq, Int.floor_eq_iff]
  have hlo' : (4 : ℝ) * (z : ℝ) - 1 ≤ (n : ℝ) := by exact_mod_cast hlo
  have hhi' : (n : ℝ) ≤ (4 : ℝ) * (z : ℝ) + 2 := by exact_mod_cast hhi
  push_cast
  constructor <;> linarith

end FamilyHelpers

/-! ### 3. Explicit Partition Families -/

section PartitionFamilies

/-- Canonical odd-$n$ zero-content partition $\bigl(\frac{n+1}{2}, 1^{(n-1)/2}\bigr) \vdash n$
for odd $n$. -/
def zeroOddPartition {n : ℕ} (hodd : Odd n) : n.Partition :=
  partitionOfList n ((n + 1) / 2 :: List.replicate ((n - 1) / 2) 1)
    (by obtain ⟨m, rfl⟩ := hodd; simp [List.sum_replicate, smul_eq_mul]; omega)
    (fun x hx ↦ by
      obtain ⟨m, rfl⟩ := hodd
      simp only [List.mem_cons, List.mem_replicate] at hx
      rcases hx with rfl | ⟨_, rfl⟩ <;> omega)

/-- Decreasingly sorted parts list of `zeroOddPartition`. -/
theorem sort_parts_zeroOddPartition {n : ℕ} (hodd : Odd n) :
    (zeroOddPartition hodd).parts.sort (· ≥ ·) =
      (n + 1) / 2 :: List.replicate ((n - 1) / 2) 1 := by
  refine sort_parts_partitionOfList_of_sortedGE _ _ _ _ ?_
  obtain ⟨m, rfl⟩ := hodd
  refine List.pairwise_cons.mpr ⟨fun y hy ↦ ?_, List.pairwise_replicate.mpr (.inr le_rfl)⟩
  rcases List.mem_replicate.mp hy with ⟨_, rfl⟩
  omega

/-- `zeroOddPartition` has total content `0`. -/
@[simp]
theorem totalContent_zeroOddPartition {n : ℕ} (hodd : Odd n) :
    (zeroOddPartition hodd).totalContent = 0 := by
  have h := two_mul_totalContent_eq_listContent2 (zeroOddPartition hodd)
  rw [sort_parts_zeroOddPartition hodd] at h
  obtain ⟨k, rfl⟩ := hodd
  have hk1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  have hk2 : (2 * k + 1 - 1) / 2 = k := by omega
  rw [hk1, hk2, listContent2_cons, listContent2_replicate_one] at h
  have hz : 2 * (zeroOddPartition ⟨k, rfl⟩).totalContent = 0 := by
    rw [h]; push_cast; ring
  omega

/-- Canonical even-$n$ zero-content partition $\bigl(\frac{n}{2}, 2, 1^{(n-4)/2}\bigr) \vdash n$
for even $n \ge 4$. -/
def zeroEvenPartition {n : ℕ} (hn : 4 ≤ n) (heven : Even n) : n.Partition :=
  partitionOfList n ([n / 2] ++ List.replicate 1 2 ++ List.replicate ((n - 4) / 2) 1)
    (by rw [sum_head_two_one]; obtain ⟨m, rfl⟩ := heven; simp; omega)
    (pos_head_two_one _ 1 _ (by obtain ⟨m, rfl⟩ := heven; simp; omega))

/-- Decreasingly sorted parts list of `zeroEvenPartition`. -/
theorem sort_parts_zeroEvenPartition {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    (zeroEvenPartition hn heven).parts.sort (· ≥ ·) =
      [n / 2, 2] ++ List.replicate ((n - 4) / 2) 1 :=
  sort_parts_partitionOfList_of_sortedGE _ _ _ _
    (pairwise_ge_head_two_one [n / 2] 1 ((n - 4) / 2) (by simp)
      (by obtain ⟨m, rfl⟩ := heven; simp; omega))

/-- `zeroEvenPartition` has total content `0`. -/
@[simp]
theorem totalContent_zeroEvenPartition {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    (zeroEvenPartition hn heven).totalContent = 0 := by
  obtain ⟨m, rfl⟩ := heven
  have hm1 : (m + m) / 2 = m := by omega
  have hm2 : (m + m - 4) / 2 = m - 2 := by omega
  refine totalContent_partitionOfList_head_two_one [(m + m) / 2] 1 ((m + m - 4) / 2) _ _
    (by simp) (by simp; omega) ?_
  simp only [hm1, hm2, listContent2_cons, listContent2_nil, List.length_cons, List.length_nil]
  push_cast
  rw [Nat.cast_sub (by omega : 2 ≤ m)]
  ring

/-- Canonical odd-$n$ partition family
$\bigl(\frac{n - 2\lambda + 1}{2}, \lambda + 2, 2^{\lambda - 1}, 1^{(n - 4\lambda - 1)/2}\bigr)$
of $n \ge 7$ with $1 \le \lambda \le \frac{n - 3}{4}$. -/
def kk22Lemma5Partition {n : ℕ} (hn : 7 ≤ n) (hodd : Odd n) {lam : ℕ} (hlam1 : 1 ≤ lam)
    (hlam2 : (lam : ℝ) ≤ ((n : ℝ) - 3) / 4) : n.Partition :=
  partitionOfList n
    ([(n - 2 * lam + 1) / 2, lam + 2] ++ List.replicate (lam - 1) 2 ++
      List.replicate ((n - 4 * lam - 1) / 2) 1)
    (by
      rw [sum_head_two_one]
      have h4 : 4 * lam + 3 ≤ n := nat_le_of_real_le (by push_cast; linarith)
      obtain ⟨m, rfl⟩ := hodd
      have hd1 : (2 * m + 1 - 2 * lam + 1) / 2 = m - lam + 1 := by omega
      have hd2 : (2 * m + 1 - 4 * lam - 1) / 2 = m - 2 * lam := by omega
      simp [hd1, hd2]; omega)
    (pos_head_two_one _ (lam - 1) _ (by
      have h4 : 4 * lam + 3 ≤ n := nat_le_of_real_le (by push_cast; linarith)
      obtain ⟨m, rfl⟩ := hodd
      have hd1 : (2 * m + 1 - 2 * lam + 1) / 2 = m - lam + 1 := by omega
      simp [hd1]; omega))

/-- Decreasingly sorted parts list of `kk22Lemma5Partition`. -/
theorem sort_parts_kk22Lemma5Partition {n : ℕ} (hn : 7 ≤ n) (hodd : Odd n) {lam : ℕ}
    (hlam1 : 1 ≤ lam) (hlam2 : (lam : ℝ) ≤ ((n : ℝ) - 3) / 4) :
    (kk22Lemma5Partition hn hodd hlam1 hlam2).parts.sort (· ≥ ·) =
      [(n - 2 * lam + 1) / 2, lam + 2] ++ List.replicate (lam - 1) 2 ++
        List.replicate ((n - 4 * lam - 1) / 2) 1 := by
  have h4 : 4 * lam + 3 ≤ n := nat_le_of_real_le (by push_cast; linarith)
  obtain ⟨m, rfl⟩ := hodd
  have hd1 : (2 * m + 1 - 2 * lam + 1) / 2 = m - lam + 1 := by omega
  exact sort_parts_partitionOfList_of_sortedGE _ _ _ _
    (pairwise_ge_head_two_one _ (lam - 1) ((2 * m + 1 - 4 * lam - 1) / 2)
      (by simp [hd1]; omega) (by simp [hd1]; omega))

/-- `kk22Lemma5Partition` has total content `lam`. -/
@[simp]
theorem totalContent_kk22Lemma5Partition {n : ℕ} (hn : 7 ≤ n) (hodd : Odd n) {lam : ℕ}
    (hlam1 : 1 ≤ lam) (hlam2 : (lam : ℝ) ≤ ((n : ℝ) - 3) / 4) :
    (kk22Lemma5Partition hn hodd hlam1 hlam2).totalContent = (lam : ℤ) := by
  have h4 : 4 * lam + 3 ≤ n := nat_le_of_real_le (by push_cast; linarith)
  obtain ⟨m, rfl⟩ := hodd
  have hd1 : (2 * m + 1 - 2 * lam + 1) / 2 = m - lam + 1 := by omega
  have hd2 : (2 * m + 1 - 4 * lam - 1) / 2 = m - 2 * lam := by omega
  refine totalContent_partitionOfList_head_two_one
    [(2 * m + 1 - 2 * lam + 1) / 2, lam + 2] (lam - 1) ((2 * m + 1 - 4 * lam - 1) / 2)
    _ _ (by simp [hd1]; omega) (by simp [hd1]; omega) ?_
  simp only [hd1, hd2, listContent2_cons, listContent2_nil, List.length_cons, List.length_nil]
  push_cast
  rw [Nat.cast_sub hlam1, Nat.cast_sub (by omega : lam ≤ m),
    Nat.cast_sub (by omega : 2 * lam ≤ m)]
  push_cast; ring

/-- Canonical even-$n$ partition $\bigl(\frac{n - 6}{2}, 4, 4, 2, 1^{(n - 14)/2}\bigr) \vdash n$
of total content `1` for even $n \ge 14$. -/
def oneEvenPartition {n : ℕ} (hn : 14 ≤ n) (heven : Even n) : n.Partition :=
  partitionOfList n ([(n - 6) / 2, 4, 4] ++ List.replicate 1 2 ++ List.replicate ((n - 14) / 2) 1)
    (by rw [sum_head_two_one]; obtain ⟨m, rfl⟩ := heven; simp; omega)
    (pos_head_two_one _ 1 _ (by obtain ⟨m, rfl⟩ := heven; simp; omega))

/-- Decreasingly sorted parts list of `oneEvenPartition`. -/
theorem sort_parts_oneEvenPartition {n : ℕ} (hn : 14 ≤ n) (heven : Even n) :
    (oneEvenPartition hn heven).parts.sort (· ≥ ·) =
      [(n - 6) / 2, 4, 4, 2] ++ List.replicate ((n - 14) / 2) 1 := by
  obtain ⟨m, rfl⟩ := heven
  exact sort_parts_partitionOfList_of_sortedGE _ _ _ _
    (pairwise_ge_head_two_one [(m + m - 6) / 2, 4, 4] 1 ((m + m - 14) / 2)
      (by simp; omega) (by simp; omega))

/-- `oneEvenPartition` has total content `1`. -/
@[simp]
theorem totalContent_oneEvenPartition {n : ℕ} (hn : 14 ≤ n) (heven : Even n) :
    (oneEvenPartition hn heven).totalContent = 1 := by
  obtain ⟨m, rfl⟩ := heven
  have hm1 : (m + m - 6) / 2 = m - 3 := by omega
  have hm2 : (m + m - 14) / 2 = m - 7 := by omega
  refine totalContent_partitionOfList_head_two_one [(m + m - 6) / 2, 4, 4] 1 ((m + m - 14) / 2)
    _ _ (by simp; omega) (by simp; omega) ?_
  simp only [hm1, hm2, listContent2_cons, listContent2_nil, List.length_cons, List.length_nil]
  push_cast
  rw [Nat.cast_sub (by omega : 3 ≤ m), Nat.cast_sub (by omega : 7 ≤ m)]
  ring

/-- Canonical even-$n$ partition family
$\bigl(\frac{n - 2\lambda}{2}, \lambda + 2, 3, 2^{\lambda - 2}, 1^{(n - 4\lambda - 2)/2}\bigr)$
of $n \ge 12$ with $2 \le \lambda \le \frac{n - 4}{4}$. -/
def evenQuarterPartition {n : ℕ} (hn : 12 ≤ n) (heven : Even n) {lam : ℕ} (hlam1 : 2 ≤ lam)
    (hlam2 : (lam : ℝ) ≤ ((n : ℝ) - 4) / 4) : n.Partition :=
  partitionOfList n
    ([(n - 2 * lam) / 2, lam + 2, 3] ++ List.replicate (lam - 2) 2 ++
      List.replicate ((n - 4 * lam - 2) / 2) 1)
    (by
      rw [sum_head_two_one]
      have h4 : 4 * lam + 4 ≤ n := nat_le_of_real_le (by push_cast; linarith)
      obtain ⟨m, rfl⟩ := heven
      have hd1 : (m + m - 2 * lam) / 2 = m - lam := by omega
      have hd2 : (m + m - 4 * lam - 2) / 2 = m - 2 * lam - 1 := by omega
      simp [hd1, hd2]; omega)
    (pos_head_two_one _ (lam - 2) _ (by
      have h4 : 4 * lam + 4 ≤ n := nat_le_of_real_le (by push_cast; linarith)
      obtain ⟨m, rfl⟩ := heven
      have hd1 : (m + m - 2 * lam) / 2 = m - lam := by omega
      simp [hd1]; omega))

/-- Decreasingly sorted parts list of `evenQuarterPartition`. -/
theorem sort_parts_evenQuarterPartition {n : ℕ} (hn : 12 ≤ n) (heven : Even n) {lam : ℕ}
    (hlam1 : 2 ≤ lam) (hlam2 : (lam : ℝ) ≤ ((n : ℝ) - 4) / 4) :
    (evenQuarterPartition hn heven hlam1 hlam2).parts.sort (· ≥ ·) =
      [(n - 2 * lam) / 2, lam + 2, 3] ++ List.replicate (lam - 2) 2 ++
        List.replicate ((n - 4 * lam - 2) / 2) 1 := by
  have h4 : 4 * lam + 4 ≤ n := nat_le_of_real_le (by push_cast; linarith)
  obtain ⟨m, rfl⟩ := heven
  have hd1 : (m + m - 2 * lam) / 2 = m - lam := by omega
  exact sort_parts_partitionOfList_of_sortedGE _ _ _ _
    (pairwise_ge_head_two_one _ (lam - 2) ((m + m - 4 * lam - 2) / 2)
      (by simp [hd1]; omega) (by simp [hd1]; omega))

/-- `evenQuarterPartition` has total content `lam`. -/
@[simp]
theorem totalContent_evenQuarterPartition {n : ℕ} (hn : 12 ≤ n) (heven : Even n) {lam : ℕ}
    (hlam1 : 2 ≤ lam) (hlam2 : (lam : ℝ) ≤ ((n : ℝ) - 4) / 4) :
    (evenQuarterPartition hn heven hlam1 hlam2).totalContent = (lam : ℤ) := by
  have h4 : 4 * lam + 4 ≤ n := nat_le_of_real_le (by push_cast; linarith)
  obtain ⟨m, rfl⟩ := heven
  have hd1 : (m + m - 2 * lam) / 2 = m - lam := by omega
  have hd2 : (m + m - 4 * lam - 2) / 2 = m - 2 * lam - 1 := by omega
  refine totalContent_partitionOfList_head_two_one
    [(m + m - 2 * lam) / 2, lam + 2, 3] (lam - 2) ((m + m - 4 * lam - 2) / 2) _ _
    (by simp [hd1]; omega) (by simp [hd1]; omega) ?_
  simp only [hd1, hd2, listContent2_cons, listContent2_nil, List.length_cons, List.length_nil]
  push_cast
  rw [Nat.cast_sub hlam1, Nat.cast_sub (by omega : lam ≤ m),
    Nat.cast_sub (by omega : 1 ≤ m - 2 * lam), Nat.cast_sub (by omega : 2 * lam ≤ m)]
  push_cast; ring

/-- Canonical odd-$n$ upper-segment partition family
$\bigl(\lambda + 1, \frac{n + 3 - 2\lambda}{2}, 2^{(n - 1)/2 - \lambda},
1^{(4\lambda - n - 3)/2}\bigr)$
of $n \ge 5$ with $\frac{n + 3}{4} \le \lambda \le \frac{n - 1}{2}$. -/
def oddUpperPartition {n : ℕ} (hn : 5 ≤ n) (hodd : Odd n) {lam : ℕ}
    (hlam1 : ((n : ℝ) + 3) / 4 ≤ (lam : ℝ)) (hlam2 : (lam : ℝ) ≤ ((n : ℝ) - 1) / 2) :
    n.Partition :=
  partitionOfList n
    ([lam + 1, (n + 3 - 2 * lam) / 2] ++ List.replicate ((n - 1) / 2 - lam) 2 ++
      List.replicate ((4 * lam - n - 3) / 2) 1)
    (by
      rw [sum_head_two_one]
      have h1 : n + 3 ≤ 4 * lam := nat_le_of_real_le (by push_cast; linarith)
      have h2 : 2 * lam + 1 ≤ n := nat_le_of_real_le (by push_cast; linarith)
      obtain ⟨m, rfl⟩ := hodd
      have hd1 : (2 * m + 1 + 3 - 2 * lam) / 2 = m - lam + 2 := by omega
      have hd3 : (4 * lam - (2 * m + 1) - 3) / 2 = 2 * lam - m - 2 := by omega
      simp [hd1, hd3]; omega)
    (pos_head_two_one _ ((n - 1) / 2 - lam) _ (by
      have h1 : n + 3 ≤ 4 * lam := nat_le_of_real_le (by push_cast; linarith)
      have h2 : 2 * lam + 1 ≤ n := nat_le_of_real_le (by push_cast; linarith)
      obtain ⟨m, rfl⟩ := hodd
      have hd1 : (2 * m + 1 + 3 - 2 * lam) / 2 = m - lam + 2 := by omega
      simp [hd1]; omega))

/-- Decreasingly sorted parts list of `oddUpperPartition`. -/
theorem sort_parts_oddUpperPartition {n : ℕ} (hn : 5 ≤ n) (hodd : Odd n) {lam : ℕ}
    (hlam1 : ((n : ℝ) + 3) / 4 ≤ (lam : ℝ)) (hlam2 : (lam : ℝ) ≤ ((n : ℝ) - 1) / 2) :
    (oddUpperPartition hn hodd hlam1 hlam2).parts.sort (· ≥ ·) =
      [lam + 1, (n + 3 - 2 * lam) / 2] ++ List.replicate ((n - 1) / 2 - lam) 2 ++
        List.replicate ((4 * lam - n - 3) / 2) 1 := by
  have h1 : n + 3 ≤ 4 * lam := nat_le_of_real_le (by push_cast; linarith)
  have h2 : 2 * lam + 1 ≤ n := nat_le_of_real_le (by push_cast; linarith)
  obtain ⟨m, rfl⟩ := hodd
  have hd1 : (2 * m + 1 + 3 - 2 * lam) / 2 = m - lam + 2 := by omega
  exact sort_parts_partitionOfList_of_sortedGE _ _ _ _
    (pairwise_ge_head_two_one _ ((2 * m + 1 - 1) / 2 - lam)
      ((4 * lam - (2 * m + 1) - 3) / 2) (by simp [hd1]; omega) (by simp [hd1]; omega))

/-- `oddUpperPartition` has total content `lam`. -/
@[simp]
theorem totalContent_oddUpperPartition {n : ℕ} (hn : 5 ≤ n) (hodd : Odd n) {lam : ℕ}
    (hlam1 : ((n : ℝ) + 3) / 4 ≤ (lam : ℝ)) (hlam2 : (lam : ℝ) ≤ ((n : ℝ) - 1) / 2) :
    (oddUpperPartition hn hodd hlam1 hlam2).totalContent = (lam : ℤ) := by
  have h1 : n + 3 ≤ 4 * lam := nat_le_of_real_le (by push_cast; linarith)
  have h2 : 2 * lam + 1 ≤ n := nat_le_of_real_le (by push_cast; linarith)
  obtain ⟨m, rfl⟩ := hodd
  have hd1 : (2 * m + 1 + 3 - 2 * lam) / 2 = m - lam + 2 := by omega
  have hd2 : (2 * m + 1 - 1) / 2 = m := by omega
  have hd3 : (4 * lam - (2 * m + 1) - 3) / 2 = 2 * lam - m - 2 := by omega
  refine totalContent_partitionOfList_head_two_one
    [lam + 1, (2 * m + 1 + 3 - 2 * lam) / 2] ((2 * m + 1 - 1) / 2 - lam)
    ((4 * lam - (2 * m + 1) - 3) / 2) _ _ (by simp [hd1]; omega) (by simp [hd1]; omega) ?_
  simp only [hd1, hd2, hd3, listContent2_cons, listContent2_nil, List.length_cons, List.length_nil]
  push_cast
  rw [Nat.cast_sub (by omega : lam ≤ m), Nat.cast_sub (by omega : 2 ≤ 2 * lam - m),
    Nat.cast_sub (by omega : m ≤ 2 * lam)]
  push_cast; ring

/-- Canonical even-$n$ upper-segment partition family
$\bigl(\lambda + 1, \frac{n + 2 - 2\lambda}{2}, 3, 2^{(n - 4)/2 - \lambda},
1^{(4\lambda - n - 2)/2}\bigr)$
of $n \ge 10$ with $\frac{n + 2}{4} \le \lambda \le \frac{n - 4}{2}$. -/
def evenUpperPartition {n : ℕ} (hn : 10 ≤ n) (heven : Even n) {lam : ℕ}
    (hlam1 : ((n : ℝ) + 2) / 4 ≤ (lam : ℝ)) (hlam2 : (lam : ℝ) ≤ ((n : ℝ) - 4) / 2) :
    n.Partition :=
  partitionOfList n
    ([lam + 1, (n + 2 - 2 * lam) / 2, 3] ++ List.replicate ((n - 4) / 2 - lam) 2 ++
      List.replicate ((4 * lam - n - 2) / 2) 1)
    (by
      rw [sum_head_two_one]
      have h1 : n + 2 ≤ 4 * lam := nat_le_of_real_le (by push_cast; linarith)
      have h2 : 2 * lam + 4 ≤ n := nat_le_of_real_le (by push_cast; linarith)
      obtain ⟨m, rfl⟩ := heven
      have hd1 : (m + m + 2 - 2 * lam) / 2 = m - lam + 1 := by omega
      have hd2 : (m + m - 4) / 2 = m - 2 := by omega
      have hd3 : (4 * lam - (m + m) - 2) / 2 = 2 * lam - m - 1 := by omega
      simp [hd1, hd2, hd3]; omega)
    (pos_head_two_one _ ((n - 4) / 2 - lam) _ (by
      have h1 : n + 2 ≤ 4 * lam := nat_le_of_real_le (by push_cast; linarith)
      have h2 : 2 * lam + 4 ≤ n := nat_le_of_real_le (by push_cast; linarith)
      obtain ⟨m, rfl⟩ := heven
      have hd1 : (m + m + 2 - 2 * lam) / 2 = m - lam + 1 := by omega
      simp [hd1]; omega))

/-- Decreasingly sorted parts list of `evenUpperPartition`. -/
theorem sort_parts_evenUpperPartition {n : ℕ} (hn : 10 ≤ n) (heven : Even n) {lam : ℕ}
    (hlam1 : ((n : ℝ) + 2) / 4 ≤ (lam : ℝ)) (hlam2 : (lam : ℝ) ≤ ((n : ℝ) - 4) / 2) :
    (evenUpperPartition hn heven hlam1 hlam2).parts.sort (· ≥ ·) =
      [lam + 1, (n + 2 - 2 * lam) / 2, 3] ++ List.replicate ((n - 4) / 2 - lam) 2 ++
        List.replicate ((4 * lam - n - 2) / 2) 1 := by
  have h1 : n + 2 ≤ 4 * lam := nat_le_of_real_le (by push_cast; linarith)
  have h2 : 2 * lam + 4 ≤ n := nat_le_of_real_le (by push_cast; linarith)
  obtain ⟨m, rfl⟩ := heven
  have hd1 : (m + m + 2 - 2 * lam) / 2 = m - lam + 1 := by omega
  exact sort_parts_partitionOfList_of_sortedGE _ _ _ _
    (pairwise_ge_head_two_one _ ((m + m - 4) / 2 - lam)
      ((4 * lam - (m + m) - 2) / 2) (by simp [hd1]; omega) (by simp [hd1]; omega))

/-- `evenUpperPartition` has total content `lam`. -/
@[simp]
theorem totalContent_evenUpperPartition {n : ℕ} (hn : 10 ≤ n) (heven : Even n) {lam : ℕ}
    (hlam1 : ((n : ℝ) + 2) / 4 ≤ (lam : ℝ)) (hlam2 : (lam : ℝ) ≤ ((n : ℝ) - 4) / 2) :
    (evenUpperPartition hn heven hlam1 hlam2).totalContent = (lam : ℤ) := by
  have h1 : n + 2 ≤ 4 * lam := nat_le_of_real_le (by push_cast; linarith)
  have h2 : 2 * lam + 4 ≤ n := nat_le_of_real_le (by push_cast; linarith)
  obtain ⟨m, rfl⟩ := heven
  have hd1 : (m + m + 2 - 2 * lam) / 2 = m - lam + 1 := by omega
  have hd2 : (m + m - 4) / 2 = m - 2 := by omega
  have hd3 : (4 * lam - (m + m) - 2) / 2 = 2 * lam - m - 1 := by omega
  refine totalContent_partitionOfList_head_two_one
    [lam + 1, (m + m + 2 - 2 * lam) / 2, 3] ((m + m - 4) / 2 - lam)
    ((4 * lam - (m + m) - 2) / 2) _ _ (by simp [hd1]; omega) (by simp [hd1]; omega) ?_
  simp only [hd1, hd2, hd3, listContent2_cons, listContent2_nil, List.length_cons, List.length_nil]
  push_cast
  rw [Nat.cast_sub (by omega : lam ≤ m), Nat.cast_sub (by omega : lam ≤ m - 2),
    Nat.cast_sub (by omega : 2 ≤ m), Nat.cast_sub (by omega : 1 ≤ 2 * lam - m),
    Nat.cast_sub (by omega : m ≤ 2 * lam)]
  push_cast; ring

end PartitionFamilies

end Papers.arxiv_2306_01627
