# Deciding Whether a Mapping Torus Is of Full Rank (`arXiv:2306.07602`)

Lean 4 formalization of Juemin Lin and Jianchun Wu, *Deciding whether a mapping torus is of full rank* (`arXiv:2306.07602`), proving the entry-GCD characterization of full-rank free abelian mapping tori $\mathbb{Z}^n \rtimes_\phi \mathbb{Z}$ for $n \ge 3$, the decidability of full rank for all $n$, and the decidability of the exact rank of $\mathbb{Z}^3 \rtimes_\phi \mathbb{Z}$.

## Source & Attribution

- **Title**: *Deciding whether a mapping torus is of full rank*
- **Author(s)**: Juemin Lin, Jianchun Wu
- **Copyright**: Copyright © 2023 Juemin Lin, Jianchun Wu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.07602 (`arXiv:2306.07602`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

- `Papers/arxiv_2306_07602/Defs.lean` — paper-level abbreviations (`orbitSubgroup`, `IsGeneratingOrbitSet`, `IsMinGeneratingOrbitSet`, `minOrbitGen`, `entryGcd`, `mappingTorus`, `mappingTorusOfAddAut`), integral conjugacy (`IsIntegrallyConjugate`), matrix types $\mathcal{H}$, $\mathcal{H}_0$, $\mathcal{H}_n$ (`IsTypeH`, `IsTypeH0`, `typeHnGcd`, `IsTypeHn`), and the three Lemma 3.6 conditions (`IsTypeHnCondI`, `IsTypeHnCondII`, `IsTypeHnCondIII`).
- `Papers/arxiv_2306_07602/Preliminaries.lean` — Section 2 results (Lemmas 2.2–2.6), including the Levitt–Metaftsis rank formula $\mathrm{rank}(\mathbb{Z}^n \rtimes_\phi \mathbb{Z}) = m_A + 1$ proved directly from scratch under standard Lean axioms.
- `Papers/arxiv_2306_07602/Conjugation.lean` — Section 3 conjugation reductions (Proposition 3.2, Lemma 3.4, Proposition 3.5).
- `Papers/arxiv_2306_07602/BasisExtension.lean` — direct unimodular basis-extension criterion (`minOrbitGen_lt_of_twoVec_minorGcd_eq_one`) via $2 \times n$ maximal-minor GCD $1$.
- `Papers/arxiv_2306_07602/MinorReduction.lean` — Lemma 3.6 (Conditions I, II, III) using the basis-extension criterion from `BasisExtension.lean`.
- `Papers/arxiv_2306_07602/MainResults.lean` — Corollary 3.7, Theorem 3.8, Theorem 1.1, Theorem 1.3 (both $n \ge 3$ and uniform / fixed-$n$ all-dimension versions), Corollary 1.4, and unconditional non-degenerate joint-hypothesis witnesses.

## Formalization Notes

All declarations across all six modules — including Theorem 1.1, the all-$n$ forms of Theorem 1.3 (via the $n = 2$ branch), and Corollary 1.4 — rely solely on the standard Lean foundational axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms or megatheorems. The Levitt–Metaftsis rank-$2$ decidability theorem imported from `PaperLib.GroupTheory.SemidirectProduct.LevittMetaftsisPillar` is fully proved in `PaperLib` (via `PaperLib.GroupTheory.SemidirectProduct.CompanionDecidability`).

## Theorem and Definition Mapping

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2306_07602.*`) | Module | Axioms |
|---|---|---|---|
| Theorem 1.1 (`\label{rk2}`, [LM, Thm. 1.1], L124–126) | `thm_1_1_decidable_rank_eq_two`, `thm_1_1_decidable_rank_eq_two_fixed` | `MainResults.lean` | Standard Lean axioms only |
| Question 1.2 (Levitt–Metaftsis, L131–133) | *(open question in prose; no formal claim)* | — | — |
| Theorem 1.3 (`\label{mthm}`, L186–188, $n \ge 3$) | `thm_1_3_decidable_full_rank_of_three_le`, `thm_1_3_exists_computable_decide_full_rank_of_three_le` | `MainResults.lean` | Standard Lean axioms only |
| Theorem 1.3 (`\label{mthm}`, L186–188, all $n$) | `thm_1_3_decidable_full_rank`, `thm_1_3_decidable_full_rank_fixed` | `MainResults.lean` | Standard Lean axioms only |
| Corollary 1.4 (L192–194) | `cor_1_4_exists_computable_rank_dim_three`, `cor_1_4_decidable_rank_dim_three` | `MainResults.lean` | Standard Lean axioms only |
| Definition 2.1 (L209–211) | `orbitSubgroup`, `IsGeneratingOrbitSet`, `IsMinGeneratingOrbitSet`, `minOrbitGen` | `Defs.lean` | Standard Lean axioms only |
| Lemma 2.2 (`\label{cor:l}`, L214–219) | `lemma_2_2_minOrbitGen_sub_smul_one` | `Preliminaries.lean` | Standard Lean axioms only |
| Lemma 2.3 (`\label{LM}`, [LM, Cor. 2.4], L222–224) | `lemma_2_3_rank_mappingTorus`, `lemma_2_3_rank_mappingTorusOfAddAut` | `Preliminaries.lean` | Standard Lean axioms only |
| Lemma 2.4 (`\label{lem:co}`, L250–255) | `lemma_2_4_minOrbitGen_conj` | `Preliminaries.lean` | Standard Lean axioms only |
| Lemma 2.5 (`\label{lem:n}`, L260–265) | `lemma_2_5_minOrbitGen_eq_dim_of_entryGcd_ne_one` | `Preliminaries.lean` | Standard Lean axioms only |
| Lemma 2.6 (`\label{lem:g}`, L277–282) | `lemma_2_6_entryGcd_mul` | `Preliminaries.lean` | Standard Lean axioms only |
| Definition 3.1 (L314–324) | `IsTypeH`, `IsTypeH0`, `typeHnGcd`, `IsTypeHn` | `Defs.lean` | Standard Lean axioms only |
| Proposition 3.2 (`\label{prop:h}`, L327–391) | `prop_3_2_exists_conj_typeH` | `Conjugation.lean` | Standard Lean axioms only |
| Remark 3.3 (L392–394) | *(prose remark on Hessenberg form; no separate claim)* | — | — |
| Lemma 3.4 (`\label{lem:v}`, L396–418) | `lemma_3_4_exists_gcd_linear_comb`, `lemma_3_4_int` | `Conjugation.lean` | Standard Lean axioms only |
| Proposition 3.5 (`\label{lem:hn}`, L421–479) | `prop_3_5_exists_conj_typeHn` | `Conjugation.lean` | Standard Lean axioms only |
| Lemma 3.6 (`\label{lem:ma}`, L483–715) | `minOrbitGen_lt_of_twoVec_minorGcd_eq_one`, `lemma_3_6_caseI`, `lemma_3_6_caseII`, `lemma_3_6_caseIII`, `lemma_3_6_minOrbitGen_lt_of_typeHn` | `BasisExtension.lean`, `MinorReduction.lean` | Standard Lean axioms only |
| Corollary 3.7 (`\label{cor:hn}`, L717–735) | `cor_3_7_minOrbitGen_lt_of_typeH` | `MainResults.lean` | Standard Lean axioms only |
| Theorem 3.8 (`\label{mthm2}`, L738–749) | `thm_3_8_minOrbitGen_eq_dim_iff`, `thm_3_8_rank_eq_full_iff` | `MainResults.lean` | Standard Lean axioms only |
| Non-degenerate witnesses | `witness_thm_3_8_full_and_nonfull`, `witness_cor_3_7`, `witness_lemma_3_6_all_cases` | `MainResults.lean` | Standard Lean axioms only |
