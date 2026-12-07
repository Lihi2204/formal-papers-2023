module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akihiro Higashitani, Akane Kanno, Ryota
   Ueji, "Behaviors of pairs of dimensions and depths of edge ideals", arXiv:2301.04763,
   https://arxiv.org/abs/2301.04763, DOI: https://doi.org/10.1080/00927872.2023.2186698.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_04763.ChordalBound
public import Papers.arxiv_2301_04763.LargeIndep
public import Papers.arxiv_2301_04763.Realizability

/-!
# Main Theorems of `arXiv:2301.04763v2` (Sections 1, 3, and 4)

This module assembles the headline theorems, corollaries, and remarks of Akihiro Higashitani,
Akane Kanno, and Ryota Ueji, *Behaviors of pairs of dimensions and depths of edge ideals*
(`arXiv:2301.04763v2`):

1. **Theorem 1.1 (`cStar_subset_graphDepthDim`)**:
   For every field `k` and vertex count `n`,
   $C^*(n) \subseteq \mathrm{Graph}_{\mathrm{depth},\dim}(n)$.
2. **Theorem 1.3 (`mem_cStar_of_mem_graphDepthDim_of_sub_three_le`)**:
   For every field `k`, `n ≥ 2`, and $(a, b) \in \mathrm{Graph}_{\mathrm{depth},\dim}(n)$ with
   $b \ge n - 3$, one has $(a, b) \in C^*(n)$.
3. **Corollary 1.4 (`cStar_eq_graphDepthDim_of_two_le_of_le_twelve`,
   `cStar_eq_graphDepthDim_zero`, `not_cStar_eq_graphDepthDim_one`)**:
   For every field `k`, $C^*(n) = \mathrm{Graph}_{\mathrm{depth},\dim}(n)$ holds whenever
   $2 \le n \le 12$ (as well as at $n = 0$, where both sets are empty, whereas at $n = 1$,
   $C^*(1) = \emptyset \ne \{(1, 1)\} = \mathrm{Graph}_{\mathrm{depth},\dim}(1)$).
4. **Remark 3.4 (`graphDepthDim_thirteen_eq_cases`)**:
   At $n = 13$, $\mathrm{Graph}_{\mathrm{depth},\dim}(13)$ equals either $C^*(13)$ or
   $C^*(13) \cup \{(8, 9)\}$.
5. **Theorem 1.5 (`cStar_eq_chordalGraphDepthDim`)**:
   For every field `k` and vertex count `n ≥ 2`,
   $C^*(n) = \mathrm{Graph}_{\mathrm{depth},\dim}^{\mathrm{chordal}}(n)$.

## Main declarations

- `cStar_subset_graphDepthDim` (Theorem 1.1)
- `cStar_eq_graphDepthDim_of_two_le_of_le_twelve`, `cStar_eq_graphDepthDim_zero`,
  `not_cStar_eq_graphDepthDim_one` (Corollary 1.4)
- `graphDepthDim_thirteen_eq_cases` (Remark 3.4)
- `cStar_eq_chordalGraphDepthDim` (Theorem 1.5)
- `witness_nondegenerate_rat` (non-degenerate witness over `ℚ`)

## Source correspondence

- Source document: `main.tex` (`arXiv:2301.04763v2`).
- Theorem 1.1 (`\label{thm:inc}`, lines 158–160, citing `\cite[Theorem 2.8]{HKKMV}`):
  `cStar_subset_graphDepthDim`.
- Theorem 1.3 (`\label{main1}`, lines 172–174):
  `mem_cStar_of_mem_graphDepthDim_of_sub_three_le` (in `LargeIndep.lean`).
- Corollary 1.4 (`\label{cor:small}`, lines 176–178, proof at lines 638–662):
  `cStar_eq_graphDepthDim_of_two_le_of_le_twelve`, `cStar_eq_graphDepthDim_zero`,
  `not_cStar_eq_graphDepthDim_one`.
- Remark 3.4 (lines 664–669): `graphDepthDim_thirteen_eq_cases`.
- Theorem 1.5 (`\label{main2}`, lines 190–192, proved via Sections 4.1–4.2):
  `cStar_eq_chordalGraphDepthDim`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_04763

open SimpleGraph

/-! ### 1. Inclusion $C^*(n) \subseteq \mathrm{Graph}_{\mathrm{depth},\dim}(n)$ (Theorem 1.1) -/

/-- **Theorem 1.1 (`arXiv:2301.04763v2`)**: for every field `k` and vertex
count `n`, `cStar n ⊆ graphDepthDim k n`. -/
theorem cStar_subset_graphDepthDim (k : Type*) [Field k] (n : ℕ) :
    cStar n ⊆ graphDepthDim k n :=
  (cStar_subset_chordalGraphDepthDim k n).trans (chordalGraphDepthDim_subset_graphDepthDim k n)

/-! ### 2. Small Vertex Counts $n \le 12$ and $n = 13$ (Corollary 1.4 and Remark 3.4) -/

/-- **Corollary 1.4 (`arXiv:2301.04763v2`)**: for every field `k` and vertex
count `2 ≤ n ≤ 12`, `cStar n = graphDepthDim k n`. -/
theorem cStar_eq_graphDepthDim_of_two_le_of_le_twelve (k : Type*) [Field k] {n : ℕ}
    (hn2 : 2 ≤ n) (hn12 : n ≤ 12) :
    cStar n = graphDepthDim k n := by
  refine Set.Subset.antisymm (cStar_subset_graphDepthDim k n) fun ⟨a, b⟩ hmem ↦ ?_
  have hbounds := bounds_of_mem_graphDepthDim hn2 hmem
  by_cases heq : a = b
  · subst heq
    exact mem_cStar_of_diag_mem_graphDepthDim hn2 hmem
  · by_cases hbn1 : b = (n : ℤ) - 1
    · subst hbn1
      rw [eq_one_of_sub_one_mem_graphDepthDim hmem]
      exact one_sub_one_mem_cStar hn2
    · by_contra hnot
      have hc' : (a, b) ∈ cPrime n :=
        mem_cPrime_iff.mpr ⟨⟨hbounds.1, by omega, by omega⟩, hnot⟩
      have hb_ge : (n : ℤ) - 3 ≤ b := by
        rcases mem_cPrime_le_twelve hn12 hc' with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
      exact hnot (mem_cStar_of_mem_graphDepthDim_of_sub_three_le hn2 hmem hb_ge)

/-- At `n = 0`, both `cStar 0` and `graphDepthDim k 0` are empty. -/
theorem cStar_eq_graphDepthDim_zero (k : Type*) [Field k] :
    cStar 0 = graphDepthDim k 0 := by
  rw [cStar_zero, graphDepthDim_zero]

/-- Sharpness of `2 ≤ n` in Corollary 1.4: at `n = 1`, `cStar 1 = ∅` whereas
`graphDepthDim k 1 = {(1, 1)}`. -/
theorem not_cStar_eq_graphDepthDim_one (k : Type*) [Field k] :
    cStar 1 ≠ graphDepthDim k 1 := by
  rw [cStar_one, graphDepthDim_one]
  intro heq
  exact Set.notMem_empty ((1 : ℤ), (1 : ℤ)) (heq ▸ Set.mem_singleton ((1 : ℤ), (1 : ℤ)))

/-- **Remark 3.4 (`arXiv:2301.04763v2`)**: at `n = 13`, `graphDepthDim k 13` is equal either to
`cStar 13` or to `cStar 13 ∪ {(8, 9)}`. -/
theorem graphDepthDim_thirteen_eq_cases (k : Type*) [Field k] :
    graphDepthDim k 13 = cStar 13 ∨ graphDepthDim k 13 = cStar 13 ∪ {((8 : ℤ), (9 : ℤ))} := by
  have hsub1 : cStar 13 ⊆ graphDepthDim k 13 := cStar_subset_graphDepthDim k 13
  have hsub2 : graphDepthDim k 13 ⊆ cStar 13 ∪ {((8 : ℤ), (9 : ℤ))} := by
    rintro ⟨a, b⟩ hmem
    have hbounds := bounds_of_mem_graphDepthDim (by omega : 2 ≤ 13) hmem
    by_cases heq : a = b
    · subst heq
      exact Or.inl (mem_cStar_of_diag_mem_graphDepthDim (by omega) hmem)
    · by_cases hbn1 : b = 12
      · subst hbn1
        rw [eq_one_of_sub_one_mem_graphDepthDim hmem]
        exact Or.inl (one_sub_one_mem_cStar (by omega))
      · by_cases hin : (a, b) ∈ cStar 13
        · exact Or.inl hin
        · have hc' : (a, b) ∈ cPrime 13 :=
            mem_cPrime_iff.mpr ⟨⟨hbounds.1, by omega, by omega⟩, hin⟩
          rcases mem_cPrime_thirteen_iff_cases hc' with h89 | hb10 | hb11
          · exact Or.inr h89
          · exact Or.inl (mem_cStar_of_mem_graphDepthDim_of_sub_three_le (by omega) hmem
              (by omega))
          · exact Or.inl (mem_cStar_of_mem_graphDepthDim_of_sub_three_le (by omega) hmem
              (by omega))
  by_cases h89_mem : ((8 : ℤ), (9 : ℤ)) ∈ graphDepthDim k 13
  · right
    refine Set.Subset.antisymm hsub2 (Set.union_subset hsub1 ?_)
    exact Set.singleton_subset_iff.mpr h89_mem
  · left
    refine Set.Subset.antisymm (fun p hp ↦ ?_) hsub1
    rcases hsub2 hp with hcs | h89
    · exact hcs
    · exact absurd (h89 ▸ hp) h89_mem

/-! ### 3. Characterization for Connected Chordal Graphs (Theorem 1.5) -/

/-- **Theorem 1.5 (`arXiv:2301.04763v2`)**: for every field `k` and vertex
count `2 ≤ n`, `cStar n = chordalGraphDepthDim k n`. -/
theorem cStar_eq_chordalGraphDepthDim (k : Type*) [Field k] {n : ℕ} (hn : 2 ≤ n) :
    cStar n = chordalGraphDepthDim k n :=
  Set.Subset.antisymm (cStar_subset_chordalGraphDepthDim k n)
    (chordalGraphDepthDim_subset_cStar k hn)

/-! ### 4. Non-Degenerate Intended-Domain Witness over `ℚ` -/

/-- Non-degenerate witness over `ℚ` certifying simultaneous realizability and non-emptiness across
the main theorems: `(5, 6) ∈ cStar 9 \ cMinus 9` is realized in `chordalGraphDepthDim ℚ 9` and
`graphDepthDim ℚ 9` with `b = 9 - 3`; `(2, 2)` is a non-trivial Cohen–Macaulay pair at `n = 4`;
`(5, 7) ∉ cStar 9 ∪ graphDepthDim ℚ 9` witnesses the `b = n - 2` exclusion; and
`(6, 7) ∉ cStar 10 ∪ graphDepthDim ℚ 10` witnesses the `b = n - 3` exclusion. -/
theorem witness_nondegenerate_rat :
    ((5 : ℤ), (6 : ℤ)) ∈ cStar 9 ∧
      ((5 : ℤ), (6 : ℤ)) ∉ cMinus 9 ∧
      ((5 : ℤ), (6 : ℤ)) ∈ chordalGraphDepthDim ℚ 9 ∧
      ((5 : ℤ), (6 : ℤ)) ∈ graphDepthDim ℚ 9 ∧
      ((2 : ℤ), (2 : ℤ)) ∈ graphDepthDim ℚ 4 ∧
      ((5 : ℤ), (7 : ℤ)) ∉ cStar 9 ∧
      ((5 : ℤ), (7 : ℤ)) ∉ graphDepthDim ℚ 9 ∧
      ((6 : ℤ), (7 : ℤ)) ∉ cStar 10 ∧
      ((6 : ℤ), (7 : ℤ)) ∉ graphDepthDim ℚ 10 := by
  have h56_cStar : ((5 : ℤ), (6 : ℤ)) ∈ cStar 9 := by
    rw [mem_cStar_iff_mul]
    omega
  have h56_not_cMinus : ((5 : ℤ), (6 : ℤ)) ∉ cMinus 9 := by
    rw [mem_cMinus_iff_div]
    omega
  have h56_ch : ((5 : ℤ), (6 : ℤ)) ∈ chordalGraphDepthDim ℚ 9 :=
    cStar_subset_chordalGraphDepthDim ℚ 9 h56_cStar
  have h56_gr : ((5 : ℤ), (6 : ℤ)) ∈ graphDepthDim ℚ 9 :=
    chordalGraphDepthDim_subset_graphDepthDim ℚ 9 h56_ch
  have h22_cStar : ((2 : ℤ), (2 : ℤ)) ∈ cStar 4 := by
    rw [mem_cStar_iff_mul]
    omega
  have h22_gr : ((2 : ℤ), (2 : ℤ)) ∈ graphDepthDim ℚ 4 :=
    cStar_subset_graphDepthDim ℚ 4 h22_cStar
  have h57_not : ((5 : ℤ), (7 : ℤ)) ∉ cStar 9 := by
    rw [mem_cStar_iff_mul]
    omega
  have h57_not_gr : ((5 : ℤ), (7 : ℤ)) ∉ graphDepthDim ℚ 9 :=
    sub_two_notMem_graphDepthDim_of_notMem_cStar ℚ (n := 9) (a := 5) (by omega) h57_not
  have h67_not : ((6 : ℤ), (7 : ℤ)) ∉ cStar 10 := by
    rw [mem_cStar_iff_mul]
    omega
  have h67_not_gr : ((6 : ℤ), (7 : ℤ)) ∉ graphDepthDim ℚ 10 :=
    sub_three_notMem_graphDepthDim_of_notMem_cStar ℚ (n := 10) (a := 6) (by omega) h67_not
  exact ⟨h56_cStar, h56_not_cMinus, h56_ch, h56_gr, h22_gr, h57_not, h57_not_gr, h67_not,
    h67_not_gr⟩

end Papers.arxiv_2301_04763

end
