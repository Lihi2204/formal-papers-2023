# Optimal LZ-End Parsing is Hard (`arXiv:2302.02586`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hideo Bannai, Mitsuru Funakoshi, Kazuhiro Kurita, Yuto Nakashima, Kazuhisa Seto, and Takeaki Uno, *"Optimal LZ-End Parsing is Hard"* (`arXiv:2302.02586`).

## Source & Attribution

- **Title**: *Optimal LZ-End Parsing is Hard*
- **Author(s)**: Hideo Bannai, Mitsuru Funakoshi, Kazuhiro Kurita, Yuto Nakashima, Kazuhisa Seto, Takeaki Uno
- **Copyright**: Copyright © 2023 Hideo Bannai, Mitsuru Funakoshi, Kazuhiro Kurita, Yuto Nakashima, Kazuhisa Seto, Takeaki Uno (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2302.02586 (`arXiv:2302.02586v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization covers every compiled definition, problem, theorem, construction, and illustrative figure in `main.tex`:

1. **LZ-End Parsing & Hierarchy (Section 2, Definition 1, Figure 1)**: Formalizes general LZ-End-like parsings (`IsLZEndParsing`), greedy LZ-End parsings (`IsGreedyLZEndParsing`, executable `greedyLZEnd`), the measures $z_{no}(w) \le z_{end}(w) \le z_e(w)$, and the Figure 1 separation witness `aacbbbbaababbabbba` ($z_e = 12$, $z_{end} \le 11$).
2. **NP-Completeness of `OptLE` (Section 3, Problem 2, Theorem 3, Figure 2)**: Proves `OptLE ∈ Cslib.Complexity.NP encOptLEInstance` via an explicit polynomial-time verifier (`OptLENP.lean`), constructs the reduction gadget string $\mathcal{W}_G$ (`ReductionDefs.lean`), establishes the exact combinatorial identity $z_{end}(\mathcal{W}_G) = 13n + 22m + \tau_G$ for every finite simple graph without requiring connectivity or minimum degree $\ge 2$ (`ReductionUpper.lean`, `ReductionChunks.lean`, `ReductionLower.lean`), verifies the Figure 2 $K_3$ gadget witness ($\tau(K_3) = 2$, $z_{end}(\mathcal{W}_{K_3}) = 107$), and proves a polynomial-time many-one reduction from `Cslib.Complexity.VertexCover` to `OptLE`, establishing `OptLE_npComplete : Cslib.Complexity.NPComplete encOptLEInstance OptLE` (`Hardness.lean`).
3. **Partial MAX-SAT Formulation (Section 4)**: Formalizes the Partial MAX-SAT CNF instance over `Cslib.Logic.PL.CNF` using Sinz's (2005) linear-size sequential counter for the cardinality constraints (`MaxSAT.lean`), proves exact soundness, completeness, and optimization equivalence `optLZEndSize w ≤ k ↔ ...` (`MaxSATCorrectness.lean`), and proves explicit $O(n^2)$ bounds on the number of variables, clauses, and total literal occurrences.
4. **Approximation Ratio Lower Bound (Section 5, Theorem 4)**: Defines the binary string family $w_k$, computes the exact greedy parsing size $z_e(w_k) = 2K + k + 5$ (`LowerBoundGreedy.lean`), constructs the smaller LZ-End parsing of size $K + k + 6$ together with the lower bound $K + 1 \le z_{no}(w_k) \le z_{end}(w_k)$, and proves both $z_e(w_k) / z_{end}(w_k) \to 2$ and $z_e(w_k) / z_{no}(w_k) \to 2$ (`LowerBound.lean`).

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2302_02586` | Root module exporting all submodules below |
| `Papers.arxiv_2302_02586.Defs` | LZ-End / greedy LZ-End / non-overlapping LZ77 definitions, `OptLE`, encoding `encOptLEInstance`, Figure 1 witness |
| `Papers.arxiv_2302_02586.OptLENP` | Polynomial-time verifier `optLEVerifier` and `OptLE_mem_NP` |
| `Papers.arxiv_2302_02586.ReductionDefs` | `NormGraph`, `normVertexCoverNum`, disjoint mod-4 symbol alphabet, reduction string `reductionWord` ($\mathcal{W}_G$) |
| `Papers.arxiv_2302_02586.ReductionUpper` | Cover-induced parsing `coverParsing` and upper bound `optLZEndSize_reductionWord_le` |
| `Papers.arxiv_2302_02586.ReductionChunks` | Unique-hash chunk splitting, substring uniqueness of `blockRBody`, mod-3 invariant `seg_R_mod3_bound` |
| `Papers.arxiv_2302_02586.ReductionLower` | Lower bound `le_length_of_isLZEndParsing_reductionWord`, exact identity `optLZEndSize_reductionWord`, Figure 2 $K_3$ witness |
| `Papers.arxiv_2302_02586.Hardness` | Executable graph normalization, polynomial-time reduction `vertexCoverToOptLE`, `OptLE_npHard`, `OptLE_npComplete` (`Theorem 3`) |
| `Papers.arxiv_2302_02586.MaxSAT` | Partial MAX-SAT CNF clauses over `Cslib.Logic.PL.CNF`, Sinz sequential counter, $O(n^2)$ size bounds |
| `Papers.arxiv_2302_02586.MaxSATCorrectness` | Forward soundness, backward completeness, exact equivalence `optLZEndSize_le_iff_maxSAT`, ground witness |
| `Papers.arxiv_2302_02586.LowerBoundGreedy` | Binary family `lowerBoundWord` ($w_k$), substring exclusions, greedy parsing recurrence and size `2K + k + 5` |
| `Papers.arxiv_2302_02586.LowerBound` | Smaller parsing `smallPhrases`, lower bound `K + 1 ≤ z_no(w_k)`, `Theorem 4` (`exists_binary_family_ratio_tendsto_two`) |

## Main Formalized Results

| Paper Item (`main.tex`) | Lean Declaration(s) | Summary |
| :--- | :--- | :--- |
| Definition 1 (`main.tex:165–177`) | `Papers.arxiv_2302_02586.IsLZEndParsing`, `IsGreedyLZEndParsing`, `greedyLZEnd`, `optLZEndSize`, `greedyLZEndSize` | General and greedy LZ-End parsings, existence/uniqueness, and hierarchy `z_no ≤ z_end ≤ z_e` |
| Figure 1 (`main.tex:179–193`) | `Papers.arxiv_2302_02586.greedyLZEndSize_fig1Word`, `optLZEndSize_fig1Word_le`, `optLZEndSize_lt_greedyLZEndSize_fig1Word` | Separation on `aacbbbbaababbabbba`: $z_e = 12$ and $z_{end} \le 11$ |
| Problem 2 (`main.tex:211–214`) | `Papers.arxiv_2302_02586.OptLEInstance`, `encOptLEInstance`, `OptLE`, `mem_OptLE_iff` | Decision problem `OptLE` and polynomial-time binary encoding |
| Section 3 Gadget (`main.tex:221–323`) | `Papers.arxiv_2302_02586.reductionWord`, `optLZEndSize_reductionWord`, `optLZEndSize_reductionWord_lt_iff` | Exact identity $z_{end}(\mathcal{W}_G) = 13n + 22m + \tau_G$ and $z_{end}(\mathcal{W}_G) < 13n + 22m + k \iff \tau_G < k$ |
| Figure 2 (`main.tex:241–256`) | `Papers.arxiv_2302_02586.fig2K3Graph`, `normVertexCoverNum_fig2K3`, `optLZEndSize_fig2K3`, `vertexCoverToOptLE_fig2_yes`, `vertexCoverToOptLE_fig2_no` | Complete graph $K_3$ gadget witness: $\tau(K_3) = 2$, $z_{end}(\mathcal{W}_{K_3}) = 107$ |
| Theorem 3 (`main.tex:217–219`) | `Papers.arxiv_2302_02586.OptLE_mem_NP`, `polyTimeReducible_vertexCover_optLE`, `OptLE_npHard`, `OptLE_npComplete` | `OptLE` is NP-complete (`Cslib.Complexity.NPComplete encOptLEInstance OptLE`) |
| Section 4 MAX-SAT (`main.tex:396–481`) | `Papers.arxiv_2302_02586.maxSATHardClauses`, `maxSATSoftClauses`, `optLZEndSize_le_iff_maxSAT`, `length_maxSATHardClauses_le`, `cnfSize_maxSAT_le`, `length_vars_maxSAT_le` | Soundness, completeness, exact optimization equivalence, and $O(n^2)$ CNF/variable bounds |
| Theorem 4 (`main.tex:558–609`) | `Papers.arxiv_2302_02586.greedyLZEndSize_lowerBoundWord`, `optLZEndSize_lowerBoundWord_le`, `lbK_add_one_le_optLZEndSize_lowerBoundWord`, `tendsto_ratio_greedy_opt_two`, `exists_binary_family_ratio_tendsto_two` | Binary family $w_k$ with $z_e(w_k) / z_{end}(w_k) \to 2$ |
| Section 5 Remark (`main.tex:622`) | `Papers.arxiv_2302_02586.lbK_add_one_le_lz77NoSize_lowerBoundWord`, `tendsto_ratio_greedy_lz77No_two` | Same binary family satisfies $z_e(w_k) / z_{no}(w_k) \to 2$ |

## Upstream Dependencies Reused

- **Complexity classes & reductions (`CslibFrontier`)**: `Cslib.Complexity.NP`, `Cslib.Complexity.IsVerifier`, `Cslib.Complexity.PolyTimeReducible`, `Cslib.Complexity.NPHard`, `Cslib.Complexity.NPComplete`, `Cslib.Complexity.VertexCover`, `Cslib.Complexity.VertexCoverInstance`, `Cslib.Complexity.VertexCover_npComplete`, `Cslib.Complexity.Graph`, `Cslib.Complexity.unaryBlocks`, `Cslib.Complexity.selectDistinct`.
- **Multi-tape Turing machine polynomial-time calculus (`CslibFrontier`)**: `Turing.MultiTapeTM.ComputableInPolyTime`, `encNat`, `encUnary`, `encList`, `encPair`, `encBool`, `encBits`.
- **Propositional CNF (`CslibFrontier`)**: `Cslib.Logic.PL.CNF`, `Cslib.Logic.PL.Literal`, `Cslib.Logic.PL.CNF.eval`.
- **Standard library (`Mathlib`)**: `Filter.Tendsto`, `Finset`, `List.IsPrefix`, `List.IsSuffix`, `List.IsInfix`, `Polynomial`.
