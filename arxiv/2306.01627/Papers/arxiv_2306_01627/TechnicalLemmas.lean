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

public import Papers.arxiv_2306_01627.PartitionFamilies

/-!
# Residue-Modulo-4 Partition Families and Section 3 Spectral Membership Lemmas

This module completes the Table 1 (`\label{main-table}`) and Section 3 (`\label{tech-lemmas}`)
partition families and spectral membership lemmas for the transposition graph
`SimpleGraph.transpositionGraph n` from Elena V. Konstantinova and Artem Kravchuk,
*Distinct eigenvalues of the Transposition graph* (`main.tex` and
`table.tex`).

## Main declarations

- **Residue-modulo-4 partition families**:
  - `evenModZeroPartition`, `sort_parts_evenModZeroPartition`,
    `totalContent_evenModZeroPartition` (`\label{even_mod0}`, $n \ge 20$, $n \equiv 0 \pmod{4}$).
  - `oddModOnePartition`, `sort_parts_oddModOnePartition`, `totalContent_oddModOnePartition`
    (`\label{odd_mod1}`, $n \ge 13$, $n \equiv 1 \pmod{4}$).
  - `evenModTwoPartition`, `sort_parts_evenModTwoPartition`, `totalContent_evenModTwoPartition`
    (`\label{even_mod2}`, $n \ge 22$, $n \equiv 2 \pmod{4}$).
  - `oddModThreePartition`, `sort_parts_oddModThreePartition`, `totalContent_oddModThreePartition`
    (`\label{odd_mod3}`, $n \ge 19$, $n \equiv 3 \pmod{4}$).
- **Table 1 and Section 3 spectral membership lemmas**:
  - `zero_mem_spectrumMultiset_transpositionGraph_of_odd`,
    `zero_mem_spectrumMultiset_transpositionGraph_of_even`: `\label{main-table}` Rows 1--2
    (`0 ∈ Spec(T_n)` for odd $n$ and even $n \ge 4$).
  - `kk_22_l5`: `\label{kk_22_l5}` (`[KK22, Lemma 5]`, odd $n \ge 7$, $1 \le \lambda \le (n-3)/4$).
  - `one_mem_spectrumMultiset_transpositionGraph_of_even`, `eigens_01`: `\label{main-table}` Row 4
    and `\label{eigens_01}` (`[KK22, Corollary of Lemma 3 and Lemma 4]`,
    $0, 1 \in \mathrm{Spec}(T_n)$ for $n \ge 14$).
  - `replace2_3`, `evenQuarterPartition_eq_replace2_3`, `even_0_n_4_4`: `\label{replace2_3}` and
    `\label{even_0_n-44}` (even $n \ge 12$, $2 \le \lambda \le (n-4)/4$), with
    `even_0_n_4_4` proved directly via `evenQuarterPartition_eq_replace2_3` and `replace2_3`.
  - `odd_n2` (`\label{odd_n2}`), `even_n2` (`\label{even_n2}`).
  - `even_mod0` (`\label{even_mod0}`), `odd_mod1` (`\label{odd_mod1}`),
    `even_mod2` (`\label{even_mod2}`), `odd_mod3` (`\label{odd_mod3}`), and the unified
    boundary-point lemma `floor_sub_three_div_four_add_one_mem_spectrumMultiset` for $n \ge 19$.
-/

@[expose] public section

namespace Papers.arxiv_2306_01627

open SimpleGraph Nat.Partition

/-! ### 1. Residue-Modulo-4 Partition Families -/

section ResiduePartitions

/-- Canonical partition $\bigl(\frac{n}{4}, \frac{n}{4}, 5, 4, 2^{(n - 20)/4}, 1\bigr) \vdash n$
for $n \ge 20$ with $n \equiv 0 \pmod{4}$. -/
def evenModZeroPartition {n : ℕ} (hn : 20 ≤ n) (hmod : n % 4 = 0) : n.Partition :=
  partitionOfList n
    ([n / 4, n / 4, 5, 4] ++ List.replicate ((n - 20) / 4) 2 ++ List.replicate 1 1)
    (by rw [sum_head_two_one]; simp; omega)
    (by exact pos_head_two_one [n / 4, n / 4, 5, 4] ((n - 20) / 4) 1 (by simp; omega))

/-- Decreasingly sorted parts list of `evenModZeroPartition`. -/
theorem sort_parts_evenModZeroPartition {n : ℕ} (hn : 20 ≤ n) (hmod : n % 4 = 0) :
    (evenModZeroPartition hn hmod).parts.sort (· ≥ ·) =
      [n / 4, n / 4, 5, 4] ++ List.replicate ((n - 20) / 4) 2 ++ [1] :=
  sort_parts_partitionOfList_of_sortedGE _ _ _ _
    (pairwise_ge_head_two_one [n / 4, n / 4, 5, 4] ((n - 20) / 4) 1 (by simp; omega)
      (by simp; omega))

/-- `evenModZeroPartition` has total content `⌊((n : ℝ) - 3) / 4⌋ + 1`. -/
@[simp]
theorem totalContent_evenModZeroPartition {n : ℕ} (hn : 20 ≤ n) (hmod : n % 4 = 0) :
    (evenModZeroPartition hn hmod).totalContent = ⌊((n : ℝ) - 3) / 4⌋ + 1 := by
  refine totalContent_partitionOfList_head_two_one [n / 4, n / 4, 5, 4] ((n - 20) / 4) 1 _ _
    (by simp; omega) (by simp; omega) ?_
  have hfl : ⌊((n : ℝ) - 3) / 4⌋ + 1 = ((n / 4 : ℕ) : ℤ) :=
    floor_sub_three_div_four_add_one_eq (by omega) (by omega)
  have hn4 : n / 4 = (n - 20) / 4 + 5 := by omega
  simp only [hfl, hn4, listContent2_cons, listContent2_nil, List.length_cons, List.length_nil]
  push_cast
  ring

/-- Canonical partition
$\bigl(\frac{n + 3}{4}, \frac{n + 3}{4}, 4, 2^{(n - 13)/4}, 1\bigr) \vdash n$
for $n \ge 13$ with $n \equiv 1 \pmod{4}$. -/
def oddModOnePartition {n : ℕ} (hn : 13 ≤ n) (hmod : n % 4 = 1) : n.Partition :=
  partitionOfList n
    ([(n + 3) / 4, (n + 3) / 4, 4] ++ List.replicate ((n - 13) / 4) 2 ++ List.replicate 1 1)
    (by rw [sum_head_two_one]; simp; omega)
    (by exact pos_head_two_one [(n + 3) / 4, (n + 3) / 4, 4] ((n - 13) / 4) 1 (by simp; omega))

/-- Decreasingly sorted parts list of `oddModOnePartition`. -/
theorem sort_parts_oddModOnePartition {n : ℕ} (hn : 13 ≤ n) (hmod : n % 4 = 1) :
    (oddModOnePartition hn hmod).parts.sort (· ≥ ·) =
      [(n + 3) / 4, (n + 3) / 4, 4] ++ List.replicate ((n - 13) / 4) 2 ++ [1] :=
  sort_parts_partitionOfList_of_sortedGE _ _ _ _
    (pairwise_ge_head_two_one [(n + 3) / 4, (n + 3) / 4, 4] ((n - 13) / 4) 1
      (by simp; omega) (by simp; omega))

/-- `oddModOnePartition` has total content `⌊((n : ℝ) - 3) / 4⌋ + 1`. -/
@[simp]
theorem totalContent_oddModOnePartition {n : ℕ} (hn : 13 ≤ n) (hmod : n % 4 = 1) :
    (oddModOnePartition hn hmod).totalContent = ⌊((n : ℝ) - 3) / 4⌋ + 1 := by
  refine totalContent_partitionOfList_head_two_one [(n + 3) / 4, (n + 3) / 4, 4] ((n - 13) / 4) 1
    _ _ (by simp; omega) (by simp; omega) ?_
  have hfl : ⌊((n : ℝ) - 3) / 4⌋ + 1 = (((n - 1) / 4 : ℕ) : ℤ) :=
    floor_sub_three_div_four_add_one_eq (by omega) (by omega)
  have h1 : (n + 3) / 4 = (n - 13) / 4 + 4 := by omega
  have h2 : (n - 1) / 4 = (n - 13) / 4 + 3 := by omega
  simp only [hfl, h1, h2, listContent2_cons, listContent2_nil, List.length_cons, List.length_nil]
  push_cast
  ring

/-- Canonical partition
$\bigl(\frac{n + 2}{4}, \frac{n - 2}{4}, 5, 4, 2^{(n - 22)/4}, 1, 1\bigr) \vdash n$
for $n \ge 22$ with $n \equiv 2 \pmod{4}$. -/
def evenModTwoPartition {n : ℕ} (hn : 22 ≤ n) (hmod : n % 4 = 2) : n.Partition :=
  partitionOfList n
    ([(n + 2) / 4, (n - 2) / 4, 5, 4] ++ List.replicate ((n - 22) / 4) 2 ++ List.replicate 2 1)
    (by rw [sum_head_two_one]; simp; omega)
    (by exact pos_head_two_one [(n + 2) / 4, (n - 2) / 4, 5, 4] ((n - 22) / 4) 2 (by simp; omega))

/-- Decreasingly sorted parts list of `evenModTwoPartition`. -/
theorem sort_parts_evenModTwoPartition {n : ℕ} (hn : 22 ≤ n) (hmod : n % 4 = 2) :
    (evenModTwoPartition hn hmod).parts.sort (· ≥ ·) =
      [(n + 2) / 4, (n - 2) / 4, 5, 4] ++ List.replicate ((n - 22) / 4) 2 ++ [1, 1] :=
  sort_parts_partitionOfList_of_sortedGE _ _ _ _
    (pairwise_ge_head_two_one [(n + 2) / 4, (n - 2) / 4, 5, 4] ((n - 22) / 4) 2
      (by simp; omega) (by simp; omega))

/-- `evenModTwoPartition` has total content `⌊((n : ℝ) - 3) / 4⌋ + 1`. -/
@[simp]
theorem totalContent_evenModTwoPartition {n : ℕ} (hn : 22 ≤ n) (hmod : n % 4 = 2) :
    (evenModTwoPartition hn hmod).totalContent = ⌊((n : ℝ) - 3) / 4⌋ + 1 := by
  refine totalContent_partitionOfList_head_two_one [(n + 2) / 4, (n - 2) / 4, 5, 4]
    ((n - 22) / 4) 2 _ _ (by simp; omega) (by simp; omega) ?_
  have hfl : ⌊((n : ℝ) - 3) / 4⌋ + 1 = (((n - 2) / 4 : ℕ) : ℤ) :=
    floor_sub_three_div_four_add_one_eq (by omega) (by omega)
  have h1 : (n + 2) / 4 = (n - 22) / 4 + 6 := by omega
  have h2 : (n - 2) / 4 = (n - 22) / 4 + 5 := by omega
  simp only [hfl, h1, h2, listContent2_cons, listContent2_nil, List.length_cons, List.length_nil]
  push_cast
  ring

/-- Canonical partition
$\bigl(\frac{n + 1}{4}, \frac{n + 1}{4}, 5, 3, 2^{(n - 19)/4}, 1\bigr) \vdash n$
for $n \ge 19$ with $n \equiv 3 \pmod{4}$. -/
def oddModThreePartition {n : ℕ} (hn : 19 ≤ n) (hmod : n % 4 = 3) : n.Partition :=
  partitionOfList n
    ([(n + 1) / 4, (n + 1) / 4, 5, 3] ++ List.replicate ((n - 19) / 4) 2 ++ List.replicate 1 1)
    (by rw [sum_head_two_one]; simp; omega)
    (by exact pos_head_two_one [(n + 1) / 4, (n + 1) / 4, 5, 3] ((n - 19) / 4) 1 (by simp; omega))

/-- Decreasingly sorted parts list of `oddModThreePartition`. -/
theorem sort_parts_oddModThreePartition {n : ℕ} (hn : 19 ≤ n) (hmod : n % 4 = 3) :
    (oddModThreePartition hn hmod).parts.sort (· ≥ ·) =
      [(n + 1) / 4, (n + 1) / 4, 5, 3] ++ List.replicate ((n - 19) / 4) 2 ++ [1] :=
  sort_parts_partitionOfList_of_sortedGE _ _ _ _
    (pairwise_ge_head_two_one [(n + 1) / 4, (n + 1) / 4, 5, 3] ((n - 19) / 4) 1
      (by simp; omega) (by simp; omega))

/-- `oddModThreePartition` has total content `⌊((n : ℝ) - 3) / 4⌋ + 1`. -/
@[simp]
theorem totalContent_oddModThreePartition {n : ℕ} (hn : 19 ≤ n) (hmod : n % 4 = 3) :
    (oddModThreePartition hn hmod).totalContent = ⌊((n : ℝ) - 3) / 4⌋ + 1 := by
  refine totalContent_partitionOfList_head_two_one [(n + 1) / 4, (n + 1) / 4, 5, 3]
    ((n - 19) / 4) 1 _ _ (by simp; omega) (by simp; omega) ?_
  have hfl : ⌊((n : ℝ) - 3) / 4⌋ + 1 = (((n + 1) / 4 : ℕ) : ℤ) :=
    floor_sub_three_div_four_add_one_eq (by omega) (by omega)
  have h1 : (n + 1) / 4 = (n - 19) / 4 + 5 := by omega
  simp only [hfl, h1, listContent2_cons, listContent2_nil, List.length_cons, List.length_nil]
  push_cast
  ring

end ResiduePartitions

/-! ### 2. Table 1 and Section 3 Spectral Membership Lemmas -/

section TechnicalLemmas

/-- For every odd `n`, `0` belongs to the adjacency spectrum of `SimpleGraph.transpositionGraph n`.
-/
theorem zero_mem_spectrumMultiset_transpositionGraph_of_odd {n : ℕ} (hodd : Odd n) :
    (0 : ℝ) ∈ (transpositionGraph n).spectrumMultiset := by
  simpa [totalContent_zeroOddPartition hodd] using
    totalContent_mem_spectrumMultiset_transpositionGraph n (zeroOddPartition hodd)

/-- For every even `n ≥ 4`, `0` belongs to the adjacency spectrum of
`SimpleGraph.transpositionGraph n`. -/
theorem zero_mem_spectrumMultiset_transpositionGraph_of_even {n : ℕ} (hn : 4 ≤ n)
    (heven : Even n) :
    (0 : ℝ) ∈ (transpositionGraph n).spectrumMultiset := by
  simpa [totalContent_zeroEvenPartition hn heven] using
    totalContent_mem_spectrumMultiset_transpositionGraph n (zeroEvenPartition hn heven)

/-- For odd `n ≥ 7` and integer `lam` with `1 ≤ lam ≤ (n - 3) / 4`, `(lam : ℝ)` belongs to the
adjacency spectrum of `SimpleGraph.transpositionGraph n`. -/
theorem kk_22_l5 {n : ℕ} (hn : 7 ≤ n) (hodd : Odd n) {lam : ℕ} (hlam1 : 1 ≤ lam)
    (hlam2 : (lam : ℝ) ≤ ((n : ℝ) - 3) / 4) :
    (lam : ℝ) ∈ (transpositionGraph n).spectrumMultiset := by
  simpa [totalContent_kk22Lemma5Partition hn hodd hlam1 hlam2] using
    totalContent_mem_spectrumMultiset_transpositionGraph n
      (kk22Lemma5Partition hn hodd hlam1 hlam2)

/-- For every even `n ≥ 14`, `1` belongs to the adjacency spectrum of
`SimpleGraph.transpositionGraph n`. -/
theorem one_mem_spectrumMultiset_transpositionGraph_of_even {n : ℕ} (hn : 14 ≤ n)
    (heven : Even n) :
    (1 : ℝ) ∈ (transpositionGraph n).spectrumMultiset := by
  simpa [totalContent_oneEvenPartition hn heven] using
    totalContent_mem_spectrumMultiset_transpositionGraph n (oneEvenPartition hn heven)

/-- For every `n ≥ 14`, both `0` and `1` belong to the adjacency spectrum of
`SimpleGraph.transpositionGraph n`. -/
theorem eigens_01 {n : ℕ} (hn : 14 ≤ n) :
    (0 : ℝ) ∈ (transpositionGraph n).spectrumMultiset ∧
      (1 : ℝ) ∈ (transpositionGraph n).spectrumMultiset := by
  rcases Nat.even_or_odd n with heven | hodd
  · exact ⟨zero_mem_spectrumMultiset_transpositionGraph_of_even (by omega) heven,
      one_mem_spectrumMultiset_transpositionGraph_of_even hn heven⟩
  · refine ⟨zero_mem_spectrumMultiset_transpositionGraph_of_odd hodd, ?_⟩
    have hk := kk_22_l5 (by omega) hodd (lam := 1) le_rfl (by
      have h7 : (7 : ℝ) ≤ n := by exact_mod_cast (by omega : 7 ≤ n)
      push_cast
      linarith)
    simpa using hk

/-- Replacing the third part `2` by `3` in a partition `(n₁, n₂, 2, ...)` with `3 ≤ n₂` yields a
partition of `n + 1` with the same `totalContent`, placing `(p.totalContent : ℝ)` in the spectrum
of `SimpleGraph.transpositionGraph (n + 1)`. -/
theorem replace2_3 {n : ℕ} (p : n.Partition) {n₁ n₂ : ℕ} {rest : List ℕ}
    (hp : p.parts.sort (· ≥ ·) = n₁ :: n₂ :: 2 :: rest) (hn₂ : 3 ≤ n₂) :
    ∃ q : (n + 1).Partition, q.parts.sort (· ≥ ·) = n₁ :: n₂ :: 3 :: rest ∧
      q.totalContent = p.totalContent ∧
      (p.totalContent : ℝ) ∈ (transpositionGraph (n + 1)).spectrumMultiset := by
  have hsort_p := Multiset.pairwise_sort p.parts (· ≥ ·)
  rw [hp] at hsort_p
  rcases List.pairwise_cons.mp hsort_p with ⟨hn₁_ge, hsort_p2⟩
  rcases List.pairwise_cons.mp hsort_p2 with ⟨hn₂_ge, hsort_2⟩
  rcases List.pairwise_cons.mp hsort_2 with ⟨h2_ge, hrest⟩
  have hn₁₂ : n₂ ≤ n₁ := hn₁_ge n₂ (by simp)
  have hpos_p : ∀ x ∈ n₁ :: n₂ :: 2 :: rest, 0 < x := fun x hx ↦
    p.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp (hp ▸ hx))
  have hsum_p := p.sum_sort_parts
  rw [hp] at hsum_p
  have hsum_q : (n₁ :: n₂ :: 3 :: rest).sum = n + 1 := by
    simp only [List.sum_cons] at hsum_p ⊢
    omega
  have hpos_q : ∀ x ∈ n₁ :: n₂ :: 3 :: rest, 0 < x := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · rcases List.mem_cons.mp hx with rfl | hx
        · omega
        · exact hpos_p x (by simp [hx])
  have hsorted_q : (n₁ :: n₂ :: 3 :: rest).Pairwise (· ≥ ·) := by
    refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_,
      List.pairwise_cons.mpr ⟨?_, hrest⟩⟩⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hn₁₂
      · rcases List.mem_cons.mp hy with rfl | hy
        · omega
        · exact le_trans (le_trans (h2_ge y hy) (by omega)) hn₁₂
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hn₂
      · exact le_trans (h2_ge y hy) (by omega)
    · intro y hy
      exact le_trans (h2_ge y hy) (by omega)
  let q := partitionOfList (n + 1) (n₁ :: n₂ :: 3 :: rest) hsum_q hpos_q
  have hq_sort : q.parts.sort (· ≥ ·) = n₁ :: n₂ :: 3 :: rest :=
    sort_parts_partitionOfList_of_sortedGE _ _ hsum_q hpos_q hsorted_q
  have hp2 := two_mul_totalContent_eq_listContent2 p
  have hq2 := two_mul_totalContent_eq_listContent2 q
  rw [hp] at hp2
  rw [hq_sort] at hq2
  simp only [listContent2_cons] at hp2 hq2
  have htot : q.totalContent = p.totalContent := by omega
  exact ⟨q, hq_sort, htot, htot ▸ totalContent_mem_spectrumMultiset_transpositionGraph (n + 1) q⟩

/-- Exact link between `evenQuarterPartition` (`\label{even_0_n-44}`) and `kk22Lemma5Partition`
(`\label{kk_22_l5}`) via `replace2_3` (`main.tex:193`): for even $n \ge 12$ and
$2 \le \lambda \le \frac{n - 4}{4}$, replacing the third part `2` by `3` in the odd-$(n - 1)$
partition `kk22Lemma5Partition` yields `evenQuarterPartition`. -/
theorem evenQuarterPartition_eq_replace2_3 {n : ℕ} (hn : 12 ≤ n) (heven : Even n) {lam : ℕ}
    (hlam1 : 2 ≤ lam) (hlam2 : (lam : ℝ) ≤ ((n : ℝ) - 4) / 4) :
    ∃ (hprev_odd : Odd (n - 1)) (hprev_7 : 7 ≤ n - 1) (hlam1' : 1 ≤ lam)
      (hlam2' : (lam : ℝ) ≤ (((n - 1 : ℕ) : ℝ) - 3) / 4)
      (hn1 : n - 1 + 1 = n),
      (kk22Lemma5Partition hprev_7 hprev_odd hlam1' hlam2').parts.sort (· ≥ ·) =
        ((n - 2 * lam) / 2) :: (lam + 2) :: 2 ::
          (List.replicate (lam - 2) 2 ++ List.replicate ((n - 4 * lam - 2) / 2) 1) ∧
      3 ≤ lam + 2 ∧
      ∃ q : (n - 1 + 1).Partition,
        q.parts.sort (· ≥ ·) = ((n - 2 * lam) / 2) :: (lam + 2) :: 3 ::
          (List.replicate (lam - 2) 2 ++ List.replicate ((n - 4 * lam - 2) / 2) 1) ∧
        q.totalContent = (kk22Lemma5Partition hprev_7 hprev_odd hlam1' hlam2').totalContent ∧
        ((kk22Lemma5Partition hprev_7 hprev_odd hlam1' hlam2').totalContent : ℝ) ∈
          (transpositionGraph (n - 1 + 1)).spectrumMultiset ∧
        q = hn1.symm ▸ evenQuarterPartition hn heven hlam1 hlam2 := by
  have hprev_odd : Odd (n - 1) := by
    obtain ⟨m, rfl⟩ := heven
    refine ⟨m - 1, ?_⟩
    omega
  have hprev_7 : 7 ≤ n - 1 := by omega
  have hlam1' : 1 ≤ lam := by omega
  have hlam2' : (lam : ℝ) ≤ (((n - 1 : ℕ) : ℝ) - 3) / 4 := by
    have hn1R : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ n)
    rw [hn1R]
    linarith
  have hn1 : n - 1 + 1 = n := by omega
  have hsort_prev :
      (kk22Lemma5Partition hprev_7 hprev_odd hlam1' hlam2').parts.sort (· ≥ ·) =
        ((n - 2 * lam) / 2) :: (lam + 2) :: 2 ::
          (List.replicate (lam - 2) 2 ++ List.replicate ((n - 4 * lam - 2) / 2) 1) := by
    have h4 : 4 * lam + 4 ≤ n := nat_le_of_real_le (by push_cast; linarith)
    obtain ⟨m, rfl⟩ := heven
    rw [sort_parts_kk22Lemma5Partition hprev_7 hprev_odd hlam1' hlam2']
    have hhead : (m + m - 1 - 2 * lam + 1) / 2 = (m + m - 2 * lam) / 2 := by omega
    have hlam_rep : lam - 1 = (lam - 2) + 1 := by omega
    have htail : (m + m - 1 - 4 * lam - 1) / 2 = (m + m - 4 * lam - 2) / 2 := by omega
    rw [hhead, hlam_rep, List.replicate_succ, htail]
    rfl
  obtain ⟨q, hq_sort, hq_tot, hq_spec⟩ :=
    replace2_3 (kk22Lemma5Partition hprev_7 hprev_odd hlam1' hlam2')
      hsort_prev (by omega : 3 ≤ lam + 2)
  refine ⟨hprev_odd, hprev_7, hlam1', hlam2', hn1, hsort_prev, by omega, q,
    hq_sort, hq_tot, hq_spec, ?_⟩
  have hpart : ∀ {m : ℕ} (hm : n = m) (q' : m.Partition),
      q'.parts.sort (· ≥ ·) = (evenQuarterPartition hn heven hlam1 hlam2).parts.sort (· ≥ ·) →
      q' = hm ▸ evenQuarterPartition hn heven hlam1 hlam2 := by
    rintro m rfl q' hq'
    exact Nat.Partition.sort_parts_injective hq'
  refine hpart hn1.symm q ?_
  rw [hq_sort, sort_parts_evenQuarterPartition hn heven hlam1 hlam2]
  rfl

/-- For even `n ≥ 12` and integer `lam` with `2 ≤ lam ≤ (n - 4) / 4`, `(lam : ℝ)` belongs to the
adjacency spectrum of `SimpleGraph.transpositionGraph n`, proved directly from
`evenQuarterPartition_eq_replace2_3`. -/
theorem even_0_n_4_4 {n : ℕ} (hn : 12 ≤ n) (heven : Even n) {lam : ℕ} (hlam1 : 2 ≤ lam)
    (hlam2 : (lam : ℝ) ≤ ((n : ℝ) - 4) / 4) :
    (lam : ℝ) ∈ (transpositionGraph n).spectrumMultiset := by
  obtain ⟨hprev_odd, hprev_7, hlam1', hlam2', hn1, _, _, _, _, _, hq_spec, _⟩ :=
    evenQuarterPartition_eq_replace2_3 hn heven hlam1 hlam2
  rw [totalContent_kk22Lemma5Partition hprev_7 hprev_odd hlam1' hlam2', Int.cast_natCast]
    at hq_spec
  exact hn1 ▸ hq_spec

/-- For odd `n ≥ 5` and integer `lam` with `(n + 3) / 4 ≤ lam ≤ (n - 1) / 2`, `(lam : ℝ)` belongs
to the adjacency spectrum of `SimpleGraph.transpositionGraph n`. -/
theorem odd_n2 {n : ℕ} (hn : 5 ≤ n) (hodd : Odd n) {lam : ℕ}
    (hlam1 : ((n : ℝ) + 3) / 4 ≤ (lam : ℝ)) (hlam2 : (lam : ℝ) ≤ ((n : ℝ) - 1) / 2) :
    (lam : ℝ) ∈ (transpositionGraph n).spectrumMultiset := by
  simpa [totalContent_oddUpperPartition hn hodd hlam1 hlam2] using
    totalContent_mem_spectrumMultiset_transpositionGraph n
      (oddUpperPartition hn hodd hlam1 hlam2)

/-- For even `n ≥ 10` and integer `lam` with `(n + 2) / 4 ≤ lam ≤ (n - 4) / 2`, `(lam : ℝ)`
belongs to the adjacency spectrum of `SimpleGraph.transpositionGraph n`. -/
theorem even_n2 {n : ℕ} (hn : 10 ≤ n) (heven : Even n) {lam : ℕ}
    (hlam1 : ((n : ℝ) + 2) / 4 ≤ (lam : ℝ)) (hlam2 : (lam : ℝ) ≤ ((n : ℝ) - 4) / 2) :
    (lam : ℝ) ∈ (transpositionGraph n).spectrumMultiset := by
  simpa [totalContent_evenUpperPartition hn heven hlam1 hlam2] using
    totalContent_mem_spectrumMultiset_transpositionGraph n
      (evenUpperPartition hn heven hlam1 hlam2)

/-- For `n ≥ 20` with `n % 4 = 0`, `⌊((n : ℝ) - 3) / 4⌋ + 1` belongs to the adjacency spectrum of
`SimpleGraph.transpositionGraph n`. -/
theorem even_mod0 {n : ℕ} (hn : 20 ≤ n) (hmod : n % 4 = 0) :
    ((⌊((n : ℝ) - 3) / 4⌋ + 1 : ℤ) : ℝ) ∈ (transpositionGraph n).spectrumMultiset := by
  simpa [totalContent_evenModZeroPartition hn hmod] using
    totalContent_mem_spectrumMultiset_transpositionGraph n (evenModZeroPartition hn hmod)

/-- For `n ≥ 13` with `n % 4 = 1`, `⌊((n : ℝ) - 3) / 4⌋ + 1` belongs to the adjacency spectrum of
`SimpleGraph.transpositionGraph n`. -/
theorem odd_mod1 {n : ℕ} (hn : 13 ≤ n) (hmod : n % 4 = 1) :
    ((⌊((n : ℝ) - 3) / 4⌋ + 1 : ℤ) : ℝ) ∈ (transpositionGraph n).spectrumMultiset := by
  simpa [totalContent_oddModOnePartition hn hmod] using
    totalContent_mem_spectrumMultiset_transpositionGraph n (oddModOnePartition hn hmod)

/-- For `n ≥ 22` with `n % 4 = 2`, `⌊((n : ℝ) - 3) / 4⌋ + 1` belongs to the adjacency spectrum of
`SimpleGraph.transpositionGraph n`. -/
theorem even_mod2 {n : ℕ} (hn : 22 ≤ n) (hmod : n % 4 = 2) :
    ((⌊((n : ℝ) - 3) / 4⌋ + 1 : ℤ) : ℝ) ∈ (transpositionGraph n).spectrumMultiset := by
  simpa [totalContent_evenModTwoPartition hn hmod] using
    totalContent_mem_spectrumMultiset_transpositionGraph n (evenModTwoPartition hn hmod)

/-- For `n ≥ 19` with `n % 4 = 3`, `⌊((n : ℝ) - 3) / 4⌋ + 1` belongs to the adjacency spectrum of
`SimpleGraph.transpositionGraph n`. -/
theorem odd_mod3 {n : ℕ} (hn : 19 ≤ n) (hmod : n % 4 = 3) :
    ((⌊((n : ℝ) - 3) / 4⌋ + 1 : ℤ) : ℝ) ∈ (transpositionGraph n).spectrumMultiset := by
  simpa [totalContent_oddModThreePartition hn hmod] using
    totalContent_mem_spectrumMultiset_transpositionGraph n (oddModThreePartition hn hmod)

/-- For every `n ≥ 19`, `⌊((n : ℝ) - 3) / 4⌋ + 1` belongs to the adjacency spectrum of
`SimpleGraph.transpositionGraph n`. -/
theorem floor_sub_three_div_four_add_one_mem_spectrumMultiset {n : ℕ} (hn : 19 ≤ n) :
    ((⌊((n : ℝ) - 3) / 4⌋ + 1 : ℤ) : ℝ) ∈ (transpositionGraph n).spectrumMultiset := by
  have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hmod with h | h | h | h
  · exact even_mod0 (by omega) h
  · exact odd_mod1 (by omega) h
  · exact even_mod2 (by omega) h
  · exact odd_mod3 hn h

end TechnicalLemmas

end Papers.arxiv_2306_01627
