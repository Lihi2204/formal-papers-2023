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

public import Papers.arxiv_2312_09973.Bijection

/-!
# Worked Partition Examples for the Finite-Bound Bijection

This module formalizes under standard Lean axioms the two concrete worked examples illustrating the
finite-bound partition bijection `schlosserSmootEquiv` in both parameter regimes $m < k$ and
$k \le m$ in Section 2 of `arXiv:2312.09973v1`:

1. **Regime $m < k$ ($d = 3, k = 7, m = 4, n = 123$)**:
   Constructs `example1Lambda` in $A(123, 7, 3, 4)$ and `example1Kappa` in $B(123, 7, 3, 4)$,
   verifies every intermediate subpartition ($\mu$, $o$, $\mu^\ast$, $\mu^\ast_0$, $\epsilon$,
   $\delta$), and proves `schlosserSmootEquiv_example1`.
2. **Regime $k \le m$ ($d = 3, k = 4, m = 7, n = 189$)**:
   Constructs `example2Lambda` in $A(189, 4, 3, 7)$ and `example2Kappa` in $B(189, 4, 3, 7)$,
   verifies every intermediate subpartition ($\mu$, $o$, $\mu^\ast$, $\mu^\ast_0$, $\epsilon$,
   $\delta$), and proves `schlosserSmootEquiv_example2`.

## Main declarations

- `Papers.arxiv_2312_09973.example1Lambda`, `Papers.arxiv_2312_09973.example1Kappa`,
  `Papers.arxiv_2312_09973.example1Lambda_mem`, `Papers.arxiv_2312_09973.example1Kappa_mem`,
  `Papers.arxiv_2312_09973.example1_subpartitions`,
  `Papers.arxiv_2312_09973.schlosserSmootEquiv_example1`: concrete $m < k$ partition instance
  at $(n, k, d, m) = (123, 7, 3, 4)$.
- `Papers.arxiv_2312_09973.example2Lambda`, `Papers.arxiv_2312_09973.example2Kappa`,
  `Papers.arxiv_2312_09973.example2Lambda_mem`, `Papers.arxiv_2312_09973.example2Kappa_mem`,
  `Papers.arxiv_2312_09973.example2_subpartitions`,
  `Papers.arxiv_2312_09973.schlosserSmootEquiv_example2`: concrete $k \le m$ partition instance
  at $(n, k, d, m) = (189, 4, 3, 7)$.

## Source correspondence

Source file: `main.tex` (`arXiv:2312.09973v1`):

- Section 2, first worked example (`main.tex` lines 251–290):
  `example1Lambda`, `example1Kappa`, `example1Lambda_mem`, `example1Kappa_mem`,
  `example1_subpartitions`, `schlosserSmootEquiv_example1`.
- Section 2, second worked example (`main.tex` lines 292–321):
  `example2Lambda`, `example2Kappa`, `example2Lambda_mem`, `example2Kappa_mem`,
  `example2_subpartitions`, `schlosserSmootEquiv_example2`.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2312_09973

private theorem multiset_eq_of_count_eq_bounded {a b : Multiset ℕ} {B : ℕ}
    (ha : ∀ i, B < i → a.count i = 0) (hb : ∀ i, B < i → b.count i = 0)
    (h0 : a.count 0 = b.count 0) (hle : ∀ i ∈ Finset.Icc 1 B, a.count i = b.count i) :
    a = b := by
  apply Multiset.ext.mpr; intro i
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · exact h0
  · by_cases hiB : i ≤ B
    · exact hle i (Finset.mem_Icc.mpr ⟨hi, hiB⟩)
    · rw [ha i (Nat.lt_of_not_ge hiB), hb i (Nat.lt_of_not_ge hiB)]

private theorem count_coe_eq_zero_of_forall_le {L : List ℕ} {B : ℕ}
    (hL : ∀ x ∈ L, x ≤ B) {i : ℕ} (hi : B < i) : (L : Multiset ℕ).count i = 0 :=
  Multiset.count_eq_zero.mpr fun hmem ↦ (not_le_of_gt hi) (hL i (Multiset.mem_coe.mp hmem))

private theorem conjugate_parts_eq_of_sorted_list {n B : ℕ} (μ : n.Partition)
    {L M : List ℕ} (hμ : μ.parts = (L : Multiset ℕ)) (hL : L.Pairwise (· ≥ ·))
    (hcard : L.length = B) (hM_le : ∀ x ∈ M, x ≤ B)
    (h0 : (M : Multiset ℕ).count 0 = 0)
    (hcnt : ∀ i ∈ Finset.Icc 1 B,
      (if i = 0 then 0 else L.getD (i - 1) 0 - L.getD i 0) = (M : Multiset ℕ).count i) :
    μ.conjugate.parts = (M : Multiset ℕ) := by
  have hμ_sort : μ.parts.sort (· ≥ ·) = L := by
    rw [hμ]; exact List.mergeSort_eq_self (· ≥ ·) hL
  refine multiset_eq_of_count_eq_bounded (B := B) ?_
    (fun i hi ↦ count_coe_eq_zero_of_forall_le hM_le hi) ?_ ?_
  · intro i hi
    refine Multiset.count_eq_zero.mpr fun hmem ↦ ?_
    have hle := μ.conjugate.le_largestPart_of_mem hmem
    rw [Nat.Partition.largestPart_conjugate, hμ, Multiset.coe_card, hcard] at hle
    omega
  · rw [μ.conjugate.count_parts_zero, h0]
  · intro i hi
    rw [count_conjugate_parts, hμ_sort]
    exact hcnt i hi

/-- Concrete source partition $\lambda \in A(123, 7, 3, 4)$ in the regime $m < k$:
$(2)15 + 12 + 11 + 9 + 8 + (4)7 + (2)6 + 5 + 3 + (2)2 + 1$. -/
def example1Lambda : Nat.Partition 123 :=
  Nat.Partition.ofSums 123
    ([15, 15, 12, 11, 9, 8, 7, 7, 7, 7, 6, 6, 5, 3, 2, 2, 1] : Multiset ℕ) (by decide)

/-- Definitional unfolding of `example1Lambda`. -/
theorem example1Lambda_def :
    example1Lambda = Nat.Partition.ofSums 123
      ([15, 15, 12, 11, 9, 8, 7, 7, 7, 7, 6, 6, 5, 3, 2, 2, 1] : Multiset ℕ) (by decide) :=
  rfl

private theorem example1Lambda_parts :
    example1Lambda.parts =
      ([15, 15, 12, 11, 9, 8, 7, 7, 7, 7, 6, 6, 5, 3, 2, 2, 1] : Multiset ℕ) := by
  decide

/-- Concrete target partition $\kappa \in B(123, 7, 3, 4)$ in the regime $m < k$:
$21 + 18 + 11 + 8 + (4)7 + 5 + (3)4 + (3)3 + (5)2 + 1$. -/
def example1Kappa : Nat.Partition 123 :=
  Nat.Partition.ofSums 123
    ([21, 18, 11, 8, 7, 7, 7, 7, 5, 4, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 1] : Multiset ℕ) (by decide)

/-- Definitional unfolding of `example1Kappa`. -/
theorem example1Kappa_def :
    example1Kappa = Nat.Partition.ofSums 123
      ([21, 18, 11, 8, 7, 7, 7, 7, 5, 4, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 1] : Multiset ℕ)
      (by decide) :=
  rfl

private theorem example1Kappa_parts :
    example1Kappa.parts =
      ([21, 18, 11, 8, 7, 7, 7, 7, 5, 4, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 1] : Multiset ℕ) := by
  decide

/-- Membership of `example1Lambda` in `partSetA 123 7 3 4`. -/
theorem example1Lambda_mem : example1Lambda ∈ partSetA 123 7 3 4 := by
  rw [mem_partSetA, divisiblePartCount_def, example1Lambda_parts]
  decide

/-- Membership of `example1Kappa` in `partSetB 123 7 3 4`. -/
theorem example1Kappa_mem : example1Kappa ∈ partSetB 123 7 3 4 := by
  rw [mem_partSetB_of_lt (by decide), Nat.Partition.largestPart_eq_iff (by decide),
    example1Kappa_parts]
  decide

/-- Verification of all intermediate subpartitions ($\mu$, $o$, $\mu^\ast$, $\mu^\ast_0$,
$\epsilon$, $\delta$) at $(n, k, d, m) = (123, 7, 3, 4)$. -/
theorem example1_subpartitions :
    (divisibleSubpartition 3 example1Lambda).parts = ([15, 15, 12, 9, 6, 6, 3] : Multiset ℕ) ∧
    (indivisibleSubpartition 3 example1Lambda).parts =
      ([11, 8, 7, 7, 7, 7, 5, 2, 2, 1] : Multiset ℕ) ∧
    (divisibleSubpartition 3 example1Lambda).conjugate.parts =
      ([7, 7, 7, 6, 6, 6, 4, 4, 4, 3, 3, 3, 2, 2, 2] : Multiset ℕ) ∧
    muStarZeroParts 4 (divisibleSubpartition 3 example1Lambda).conjugate =
      ([4, 4, 4, 3, 3, 3, 2, 2, 2] : Multiset ℕ) ∧
    epsilonParts 3 4 7 (divisibleSubpartition 3 example1Lambda).conjugate =
      ([21, 18] : Multiset ℕ) ∧
    nyirendaParts 3 4 (indivisibleSubpartition 3 example1Lambda) =
      ([11, 8, 7, 7, 7, 7, 5, 2, 2, 1] : Multiset ℕ) := by
  set μ := divisibleSubpartition 3 example1Lambda
  set o := indivisibleSubpartition 3 example1Lambda
  have hμ : μ.parts = ([15, 15, 12, 9, 6, 6, 3] : Multiset ℕ) := by
    rw [divisibleSubpartition_parts, example1Lambda_parts]; decide
  have ho : o.parts = ([11, 8, 7, 7, 7, 7, 5, 2, 2, 1] : Multiset ℕ) := by
    rw [indivisibleSubpartition_parts, example1Lambda_parts]; decide
  have hμ_conj :
      μ.conjugate.parts = ([7, 7, 7, 6, 6, 6, 4, 4, 4, 3, 3, 3, 2, 2, 2] : Multiset ℕ) :=
    conjugate_parts_eq_of_sorted_list (B := 7) μ hμ (by decide) (by decide) (by decide)
      (by decide) (by decide)
  have hmu0 : muStarZeroParts 4 μ.conjugate = ([4, 4, 4, 3, 3, 3, 2, 2, 2] : Multiset ℕ) := by
    rw [muStarZeroParts_def, hμ_conj]; decide
  have heps : epsilonParts 3 4 7 μ.conjugate = ([21, 18] : Multiset ℕ) := by
    have h_check :
        ∀ i ∈ Finset.Icc 1 21,
          (if 3 ∣ i ∧ 12 < i ∧ i ≤ 21 then
              ([7, 7, 7, 6, 6, 6, 4, 4, 4, 3, 3, 3, 2, 2, 2] : Multiset ℕ).count (i / 3) / 3
            else 0) = ([21, 18] : Multiset ℕ).count i := by
      decide
    refine multiset_eq_of_count_eq_bounded (B := 21) ?_
      (fun i hi ↦ count_coe_eq_zero_of_forall_le (by decide) hi) ?_ ?_
    · intro i hi
      rw [count_epsilonParts (by decide) 4 7 μ.conjugate i]
      split_ifs with h
      · omega
      · rfl
    · rw [count_epsilonParts (by decide) 4 7 μ.conjugate 0]; decide
    · intro i hi
      rw [count_epsilonParts (by decide) 4 7 μ.conjugate i, hμ_conj]
      exact h_check i hi
  have hny : nyirendaParts 3 4 o = ([11, 8, 7, 7, 7, 7, 5, 2, 2, 1] : Multiset ℕ) := by
    simp only [nyirendaParts_def, nyirendaDigit_def, nyirendaQuot_def, ho]
    decide
  exact ⟨hμ, ho, hμ_conj, hmu0, heps, hny⟩

/-- Exact verification that `schlosserSmootEquiv` maps `example1Lambda` to `example1Kappa`. -/
theorem schlosserSmootEquiv_example1 :
    (schlosserSmootEquiv 123 (by decide) (by decide) 4
      ⟨example1Lambda, example1Lambda_mem⟩).1 = example1Kappa := by
  apply Nat.Partition.ext
  obtain ⟨_, _, _, hmu0, heps, hny⟩ := example1_subpartitions
  rw [schlosserSmootEquiv_parts, schlosserSmootParts_def, hmu0, heps, hny, example1Kappa_parts]
  decide

/-- Concrete source partition $\lambda \in A(189, 4, 3, 7)$ in the regime $k \le m$:
$24 + 21 + 20 + 17 + 15 + (4)14 + 9 + (2)7 + (5)2 + (3)1$. -/
def example2Lambda : Nat.Partition 189 :=
  Nat.Partition.ofSums 189
    ([24, 21, 20, 17, 15, 14, 14, 14, 14, 9, 7, 7, 2, 2, 2, 2, 2, 1, 1, 1] : Multiset ℕ)
    (by decide)

/-- Definitional unfolding of `example2Lambda`. -/
theorem example2Lambda_def :
    example2Lambda = Nat.Partition.ofSums 189
      ([24, 21, 20, 17, 15, 14, 14, 14, 14, 9, 7, 7, 2, 2, 2, 2, 2, 1, 1, 1] : Multiset ℕ)
      (by decide) :=
  rfl

private theorem example2Lambda_parts :
    example2Lambda.parts =
      ([24, 21, 20, 17, 15, 14, 14, 14, 14, 9, 7, 7, 2, 2, 2, 2, 2, 1, 1, 1] : Multiset ℕ) := by
  decide

/-- Concrete target partition $\kappa \in B(189, 4, 3, 7)$ in the regime $k \le m$:
$20 + 17 + (4)14 + (2)7 + 6 + (9)4 + (7)3 + (8)2 + (3)1$. -/
def example2Kappa : Nat.Partition 189 :=
  Nat.Partition.ofSums 189
    ([20, 17, 14, 14, 14, 14, 7, 7, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4,
      3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1] : Multiset ℕ) (by decide)

/-- Definitional unfolding of `example2Kappa`. -/
theorem example2Kappa_def :
    example2Kappa = Nat.Partition.ofSums 189
      ([20, 17, 14, 14, 14, 14, 7, 7, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4,
        3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1] : Multiset ℕ) (by decide) :=
  rfl

private theorem example2Kappa_parts :
    example2Kappa.parts =
      ([20, 17, 14, 14, 14, 14, 7, 7, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4,
        3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1] : Multiset ℕ) := by
  decide

/-- Membership of `example2Lambda` in `partSetA 189 4 3 7`. -/
theorem example2Lambda_mem : example2Lambda ∈ partSetA 189 4 3 7 := by
  rw [mem_partSetA, divisiblePartCount_def, example2Lambda_parts]
  decide

/-- Membership of `example2Kappa` in `partSetB 189 4 3 7`. -/
theorem example2Kappa_mem : example2Kappa ∈ partSetB 189 4 3 7 := by
  rw [mem_partSetB_of_le (by decide), example2Kappa_parts]
  decide

/-- Verification of all intermediate subpartitions ($\mu$, $o$, $\mu^\ast$, $\mu^\ast_0$,
$\epsilon$, $\delta$) at $(n, k, d, m) = (189, 4, 3, 7)$. -/
theorem example2_subpartitions :
    (divisibleSubpartition 3 example2Lambda).parts = ([24, 21, 15, 9] : Multiset ℕ) ∧
    (indivisibleSubpartition 3 example2Lambda).parts =
      ([20, 17, 14, 14, 14, 14, 7, 7, 2, 2, 2, 2, 2, 1, 1, 1] : Multiset ℕ) ∧
    (divisibleSubpartition 3 example2Lambda).conjugate.parts =
      ([4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1] : Multiset ℕ) ∧
    muStarZeroParts 7 (divisibleSubpartition 3 example2Lambda).conjugate =
      ([4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1] : Multiset ℕ) ∧
    epsilonParts 3 7 4 (divisibleSubpartition 3 example2Lambda).conjugate = 0 ∧
    nyirendaParts 3 7 (indivisibleSubpartition 3 example2Lambda) =
      ([20, 17, 14, 14, 14, 14, 7, 7, 6, 3, 2, 2] : Multiset ℕ) := by
  set μ := divisibleSubpartition 3 example2Lambda
  set o := indivisibleSubpartition 3 example2Lambda
  have hμ : μ.parts = ([24, 21, 15, 9] : Multiset ℕ) := by
    rw [divisibleSubpartition_parts, example2Lambda_parts]; decide
  have ho : o.parts =
      ([20, 17, 14, 14, 14, 14, 7, 7, 2, 2, 2, 2, 2, 1, 1, 1] : Multiset ℕ) := by
    rw [indivisibleSubpartition_parts, example2Lambda_parts]; decide
  have hμ_conj :
      μ.conjugate.parts =
        ([4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1] :
          Multiset ℕ) :=
    conjugate_parts_eq_of_sorted_list (B := 4) μ hμ (by decide) (by decide) (by decide)
      (by decide) (by decide)
  have hmu0 :
      muStarZeroParts 7 μ.conjugate =
        ([4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1] :
          Multiset ℕ) := by
    rw [muStarZeroParts_def, hμ_conj]; decide
  have heps : epsilonParts 3 7 4 μ.conjugate = 0 := epsilonParts_of_le 3 (by decide) _
  have hny : nyirendaParts 3 7 o = ([20, 17, 14, 14, 14, 14, 7, 7, 6, 3, 2, 2] : Multiset ℕ) := by
    simp only [nyirendaParts_def, nyirendaDigit_def, nyirendaQuot_def, ho]
    decide
  exact ⟨hμ, ho, hμ_conj, hmu0, heps, hny⟩

/-- Exact verification that `schlosserSmootEquiv` maps `example2Lambda` to `example2Kappa`. -/
theorem schlosserSmootEquiv_example2 :
    (schlosserSmootEquiv 189 (by decide) (by decide) 7
      ⟨example2Lambda, example2Lambda_mem⟩).1 = example2Kappa := by
  apply Nat.Partition.ext
  obtain ⟨_, _, _, hmu0, heps, hny⟩ := example2_subpartitions
  rw [schlosserSmootEquiv_parts, schlosserSmootParts_def, hmu0, heps, hny, example2Kappa_parts]
  decide

end Papers.arxiv_2312_09973
