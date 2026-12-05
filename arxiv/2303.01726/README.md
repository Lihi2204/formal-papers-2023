# Tight Bounds for the Sensitivity of CDAWGs with Left-End Edits

Complete Lean 4 formalization of the results in Hiroto Fujimaru, Yuto Nakashima, and Shunsuke
Inenaga, *Tight bounds for the sensitivity of CDAWGs with left-end edits* (`arXiv:2303.01726`),
proved under standard Lean axioms with zero `sorry`s.

## Source & Attribution

- **Title**: *Tight bounds for the sensitivity of CDAWGs with left-end edits*
- **Author(s)**: Hiroto Fujimaru, Yuto Nakashima, Shunsuke Inenaga
- **Copyright**: Copyright © 2023 Hiroto Fujimaru, Yuto Nakashima, Shunsuke Inenaga (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.01726 (`arXiv:2303.01726`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2303_01726` and are exported through
`Papers/arxiv_2303_01726.lean`:

| Module | Contents |
| --- | --- |
| `Defs.lean` | Substrings, beginning/ending positions, left/right equivalence classes (`≡^L`, `≡^R`), maximal substrings `M(T)`, CDAWG nodes/edges/out-degree/size `e(T)`, Fact 1 (`maximal_cdawg_equiv`), and worst-case left-end additive sensitivities `asLeftIns`, `asLeftDel`, `asLeftSub`. |
| `Prelims.lean` | Out-degree identities, maximal repeats `M(T) \ {ε, T}`, unary and near-unary CDAWG sizes, and shared left-end edit lemmas. |
| `Insertion.lean` | Section 3.1: Lemmas 1–6, counterexamples and sharp repairs for Lemmas 3 and 6, and Theorem 1 (`AS_LeftIns(e, n) ≤ e - 1` for `e ≥ 3`). |
| `Deletion.lean` | Section 4.1: Lemma 7 and Theorem 3 (`AS_LeftDel(e, n) ≤ e - 2`). |
| `Substitution.lean` | Section 5.1: Lemmas 8–11 and Theorem 5 (`AS_LeftSub(e, n) ≤ e` for `n ≥ 4`, `e ≥ 3`). |
| `AltWord.lean` | Unified combinatorial engine for alternating words `b^r (ab)^p c (ab)^q t` (`r ≤ 2`, `t ∈ {[], [d]}`). |
| `LowerBounds.lean` | Sections 3.2, 4.2, 5.2 and Appendix A: Theorems 2, 4, and 6 (tight sensitivity lower bounds for left-end insertion, deletion, and substitution). |
| `LeftOnline.lean` | Section 6: Theorem 7 and Remark 1 (quadratic `Ω(n²)` work lower bound for leftward online CDAWG construction with a unique end-marker), plus concrete finite-alphabet witnesses. |

## Paper-to-Lean Correspondence

| Paper Claim | Source Location | Lean Declaration (`Papers.arxiv_2303_01726.*`) |
| --- | --- | --- |
| Fact 1 (`fact:maximal_CDAWG`) | `main.tex:198-200` | `maximal_cdawg_equiv`, `card_cdawgNodes_eq_card_maximalSubstrings` |
| Lemma 1 (`lem:node_created`) | `main.tex:270-273` | `node_created_ins`, `prefix_of_node_created_ins` |
| Lemma 2 (`lemma:binary_a_source`) | `main.tex:305-309` | `binary_a_source`, `binary_a_source_of_outDegree_nil_eq_two` |
| Lemma 3 (`lemma:ternary_a_source`) | `main.tex:356-360` | `ternary_a_source` (repaired; counterexample `ternary_a_source_counterexample`) |
| Lemma 4 (`lemmma:new_nodes`) | `main.tex:388-390` | `fIns_le_cdawgSize`, `fIns_le_cdawgSize_sub_one` |
| Lemma 5 (`lemma:new_branches`) | `main.tex:398-401` | `new_branches_ins`, `gIns_le_one` |
| Lemma 6 (`lemma:reduce_one_edge`) | `main.tex:442-445` | `reduce_one_edge`, `reduce_one_edge_of_two_le_outDegree` (repaired; counterexample `reduce_one_edge_counterexample`) |
| Theorem 1 (Section 3.1) | `main.tex:467-469` | `cdawgSize_cons_sub_le`, `asLeftIns_le` |
| Theorem 2 (`theo:lowerbound_insertion`) | `main.tex:475-480`, App. A.1 | `lowerbound_insertion`, `le_asLeftIns` |
| Lemma 7 (`lem:node_created_del`) | `main.tex:542-546` | `node_created_del`, `node_created_del_detail` |
| Theorem 3 (Section 4.1) | `main.tex:579-581` | `cdawgSize_del_sub_le`, `asLeftDel_le` |
| Theorem 4 (`theo:lowerbound_deletion`) | `main.tex:586-591`, App. A.2 | `lowerbound_deletion`, `le_asLeftDel` |
| Lemma 8 (`lem:injective_ax`) | `main.tex:675-677` | `injective_ax`, `not_mem_maximal_cons_of_del_created` |
| Lemma 9 (`lem:injective_bax`) | `main.tex:699-702` | `injective_bax` |
| Lemma 10 (`lem:new_nodes_sub`) | `main.tex:723-725` | `fSub_le_cdawgSize_sub_one` |
| Lemma 11 (`lem:new_branches_sub`) | `main.tex:730-732` | `gSub_le_one` |
| Theorem 5 (Section 5.1) | `main.tex:738-740` | `cdawgSize_sub_le`, `asLeftSub_le` |
| Theorem 6 (`theo:lowerbound_substitution`) | `main.tex:745-750`, App. A.3 | `lowerbound_substitution`, `le_asLeftSub` |
| Theorem 7 (`theo:lowerbound_leftonline`) & Remark 1 | `main.tex:796-800`, `867-873` | `lowerbound_leftonline`, `exists_leftOnline_quadratic`, `leftOnlineEdgeWork_le_updates` |
| Concrete witnesses (Fig. 1, Thms. 1–7) | `main.tex:188-193` | `witness_figure1_cdawg`, `witness_sensitivity_bounds_fin3`, `witness_leftonline_fin4` |

## Formalization Notes

Two intermediate lemmas in Section 3.1 of `arXiv:2303.01726` state their alphabet-size hypothesis
in terms of the ambient alphabet size `σ` while their proofs rely on the effective alphabet size
`d_T(ε)` (the number of distinct characters actually occurring in `T`). Both discrepancies are
localized and repairable; all main theorems (Theorems 1–7) hold unconditionally as stated.

1. **Lemma 3 (`lemma:ternary_a_source`, `main.tex:356-360`,
   `arXiv:2303.01726`)**: The stated hypothesis assumes `σ ≥ 3`, while the proof
   (`main.tex:364-365`) uses `d_T(ε) = σ ≥ 3`. When `T` uses only two distinct characters over a
   ternary ambient alphabet `Fin 3`, the literal statement fails:
   `Papers.arxiv_2303_01726.ternary_a_source_counterexample` exhibits `T = [0, 1, 1]` over
   `Fin 3` (`|T| = 3`, `e(T) = 3`) with `[0] ∉ M(T)` and `[0] ∈ M(0 :: T)`, yet
   `d_{0 :: T}([0]) = 2 = d_T(ε)`. Replacing `σ ≥ 3` by `3 ≤ outDegree T []` yields the sharp
   repaired statement `Papers.arxiv_2303_01726.ternary_a_source`, and all downstream results
   (`fIns_le_cdawgSize_sub_one`, Theorem 1, `fSub_le_cdawgSize_sub_one`, Theorem 5) hold without
   restriction on `outDegree T []`.

2. **Lemma 6 (`lemma:reduce_one_edge`, `main.tex:442-445`,
   `arXiv:2303.01726`)**: The stated lemma omits `x ≠ T` (equivalently, non-unary `T`); its proof
   (`main.tex:458`) deduces `T ≠ x` from `σ ≥ 2`, implicitly assuming `d_T(ε) ≥ 2`. On a unary
   string over a binary ambient alphabet `Fin 2`,
   `Papers.arxiv_2303_01726.reduce_one_edge_counterexample` exhibits `T = [0, 0, 0]` and
   `x = [0, 0, 0]` (`|T| = 3`, `e(T) = 3`) with `0 :: x ∉ M(T)` and `0 :: x ∈ M(0 :: T)`, yet
   `d_{0 :: T}(x) = 1 ≠ 0 = d_T(x)`. Adding `x ≠ T` (`Papers.arxiv_2303_01726.reduce_one_edge`)
   or `2 ≤ outDegree T []` (`Papers.arxiv_2303_01726.reduce_one_edge_of_two_le_outDegree`)
   restores the claim, and Theorem 1 (`cdawgSize_cons_sub_le`, `asLeftIns_le`) holds
   unconditionally including unary strings.
