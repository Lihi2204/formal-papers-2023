module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leslie Ann Goldberg, Marc Roth,
   "Parameterised and Fine-grained Subgraph Counting, modulo $2$", arXiv:2301.01696,
   https://arxiv.org/abs/2301.01696, DOI: https://doi.org/10.1007/s00453-023-01178-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01696.MatchingSplit
public import Papers.arxiv_2301_01696.ParityW1
public import Papers.arxiv_2301_01696.TreeCaseFork
public import Papers.arxiv_2301_01696.TreeCaseH
public import Papers.arxiv_2301_01696.TreeCaseStar
public import Papers.arxiv_2301_01696.TreeMatchSplit

/-!
# Section 4: Dichotomy for Recursively Enumerable Classes of Trees (`thm:main`)

This module combines the structural trichotomy (`lem_non_matchsplit_trees`, Section 4) with the
three `⊕W[1]`-hardness reductions (`lem_TreeHardnessCaseH` in Section 4.1,
`lem_TreeHardnessCaseStar` in Section 4.2, and `lem_TreeHardnessCaseFork` in Section 4.3) and the
polynomial-time algorithm for matching-splittable classes (`MatchingSplit`) to prove Main Theorem 2
(`thm:main`) of Goldberg and Roth (`arXiv:2301.01696`, `main.tex:300–302`):

- For every recursively enumerable class `𝒯` of trees:
  - If `IsMatchingSplittable 𝒯`, then `⊕Sub(𝒯)` is solvable in polynomial time (hence in `FPT`).
  - Otherwise, `⊕Sub(𝒯)` is `⊕W[1]`-complete.
-/

public section

namespace Papers.arxiv_2301_01696

open Cslib.Complexity

section MainTheorem2

/-- **Main Theorem 2 (`thm:main`) — Tractable Branch**:
if `𝒯` is a matching-splittable class of trees, then `⊕Sub(𝒯)` is in `P` (hence in `FPT`). -/
theorem thm_main_tractable {𝒯 : Set Graph} (hMS : IsMatchingSplittable 𝒯) :
    ParitySub 𝒯 ∈ P (encSubInstanceOn 𝒯) ∧
      ParitySub 𝒯 ∈ FPT (encSubInstanceOn 𝒯) (paramSub 𝒯) :=
  ⟨isMatchingSplittable_mem_P hMS, isMatchingSplittable_mem_FPT hMS⟩

/-- **Main Theorem 2 (`thm:main`) — Intractable Branch**:
if `𝒯` is a recursively enumerable class of trees that is NOT matching-splittable, then
`⊕Sub(𝒯)` is `⊕W[1]`-complete. -/
theorem thm_main_intractable {𝒯 : Set Graph} (hRE : IsRecursivelyEnumerable 𝒯)
    (hTree : IsTreeClass 𝒯) (hNotMS : ¬IsMatchingSplittable 𝒯) :
    ParityW1Complete (encSubInstanceOn 𝒯) (paramSub 𝒯) (ParitySub 𝒯) := by
  refine ⟨?_, paritySub_in_parityW1 𝒯⟩
  rcases lem_non_matchsplit_trees hTree hNotMS with hFork | hStar | hHal
  · exact lem_TreeHardnessCaseFork hRE hTree.2 hFork
  · exact lem_TreeHardnessCaseStar hRE hTree.2 hStar
  · exact lem_TreeHardnessCaseH hRE hTree.2 hHal

/-- **Main Theorem 2 (`thm:main`) — Full Dichotomy for Trees**:
for every recursively enumerable class `𝒯` of trees:
- if `IsMatchingSplittable 𝒯`, then `⊕Sub(𝒯) ∈ P` (hence `∈ FPT`);
- otherwise, `⊕Sub(𝒯)` is `⊕W[1]`-complete. -/
theorem thm_main {𝒯 : Set Graph} (hRE : IsRecursivelyEnumerable 𝒯) (hTree : IsTreeClass 𝒯) :
    (IsMatchingSplittable 𝒯 →
      ParitySub 𝒯 ∈ P (encSubInstanceOn 𝒯) ∧
        ParitySub 𝒯 ∈ FPT (encSubInstanceOn 𝒯) (paramSub 𝒯)) ∧
    (¬IsMatchingSplittable 𝒯 →
      ParityW1Complete (encSubInstanceOn 𝒯) (paramSub 𝒯) (ParitySub 𝒯)) :=
  ⟨thm_main_tractable, thm_main_intractable hRE hTree⟩

end MainTheorem2

end Papers.arxiv_2301_01696
