# Refuting approaches to the log-rank conjecture for XOR functions

Lean 4 (`v4.36.0`) formalization of Hamed Hatami, Kaave Hosseini, Shachar Lovett, and Anthony
Ostuni, *Refuting approaches to the log-rank conjecture for XOR functions* (`arXiv:2312.09400`).

All theorems, lemmas, claims, examples, and refutations in the paper are completely proved with
zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), directly
reusing `Mathlib` and `CslibFrontier` carriers (`Cslib.BitString.chi`,
`Cslib.BitString.fourierCoeff`, `Cslib.BitString.fourierCoeff_ite_forall_mem_eq`,
`Cslib.BitString.toZModSpace`, `Cslib.BitString.orthogonal`, `Cslib.DecisionTree`, and
`Cslib.Communication.LogRankConjecture`).

## Source & Attribution

- **Title**: *Refuting approaches to the log-rank conjecture for XOR functions*
- **Author(s)**: Hamed Hatami, Kaave Hosseini, Shachar Lovett, Anthony Ostuni
- **Copyright**: Copyright © 2023 Hamed Hatami, Kaave Hosseini, Shachar Lovett, Anthony Ostuni (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.09400 (`arXiv:2312.09400`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalized Results

Every compiled statement in `update.tex` is formalized 1:1 in
`namespace Papers.arxiv_2312_09400`:

| Paper Item (`update.tex`) | Lean Declaration | Module |
| --- | --- | --- |
| Conjecture 1.1 (`conj:LRC`) | `Papers.arxiv_2312_09400.logRankConjecture` (`Cslib.Communication.LogRankConjecture`) | `Defs` |
| Conjecture 1.2 (`conj:XORLRC`) | `Papers.arxiv_2312_09400.xorLogRankConjecture` | `Defs` |
| §1.2 Greedy folding conjecture | `Papers.arxiv_2312_09400.polylogFoldingConjecture` | `Defs` |
| Theorem 1.3 (`thm:nogreedy`) | `Papers.arxiv_2312_09400.noGreedy` | `SubspaceAddressing` |
| Refutation of §1.2 greedy folding | `Papers.arxiv_2312_09400.not_polylogFoldingConjecture` | `SubspaceAddressing` |
| Conjecture 1.5 (`conj:manydir`, Mande–Sanyal) | `Papers.arxiv_2312_09400.mandeSanyalConjecture` | `Defs` |
| Theorem 1.6 (`thm:mainthm`) | `Papers.arxiv_2312_09400.mainTheorem` | `BinaryTreeFolding` |
| Refutation of Conjecture 1.5 | `Papers.arxiv_2312_09400.not_mandeSanyalConjecture` | `BinaryTreeFolding` |
| Fact 2.1 (`fct:Fourier_subspace`) | `Papers.arxiv_2312_09400.indicator_affineSubspace_eq_sum_fourier`, `fourierCoeff_indicator_affineSubspace` | `FourierSubspace` |
| Theorem 3.1 (`thm:preciseGreedy`) | `Papers.arxiv_2312_09400.preciseGreedy` | `SubspaceAddressing` |
| Example 3.2 (Addressing) | `Papers.arxiv_2312_09400.addressingFn`, `addressingFn_eq_sum` | `SubspaceAddressing` |
| Example 3.3 (`ex:subspaceAddressing`) | `Papers.arxiv_2312_09400.subspaceAddressingFn` | `SubspaceAddressing` |
| Lemma 3.4 (`lemma:random-f`) | `Papers.arxiv_2312_09400.prob_goodSubspaceFamily_ge`, `exists_goodSubspaceFamily` | `RandomSubspaces` |
| Claim 3.5 (`claim:sizeOfS`) | `Papers.arxiv_2312_09400.card_fourierSupport_subspaceAddressing_ge` | `SubspaceAddressing` |
| Claim 3.6 (`claim:intersectionsize`) | `Papers.arxiv_2312_09400.card_orthogonal_inter_translate` | `FourierSubspace` |
| Claim 3.7 (Folding upper bound) | `Papers.arxiv_2312_09400.foldingSize_subspaceAddressing_le` | `SubspaceAddressing` |
| Remark 3.8 (`rmk:improvedBounds`) | `Papers.arxiv_2312_09400.improvedGreedy` | `SubspaceAddressing` |
| Theorem 4.1 (`thm:quantifiedMain`) | `Papers.arxiv_2312_09400.quantifiedMain` | `BinaryTreeFolding` |
| Equation (1) (`fsum`) & Fourier support | `Papers.arxiv_2312_09400.fullBinaryTreeFn_eq_leaf_sum`, `mem_fourierSupport_fullBinaryTreeFn_iff` | `BinaryTreeFolding` |
| Claim 4.2 (LCA depth bound) | `Papers.arxiv_2312_09400.lcaDepth_ge_of_foldingSize_ge` | `BinaryTreeFolding` |
| §5 (`sec:conc`) PDT upper bounds | `Papers.arxiv_2312_09400.subspaceAddressing_pdtComplexity_le`, `fullBinaryTreeFn_pdtComplexity_le` | `SubspaceAddressing`, `BinaryTreeFolding` |

## Module Structure

- `Papers/arxiv_2312_09400.lean`: Root export module for `Papers.arxiv_2312_09400`.
- `Papers/arxiv_2312_09400/Defs.lean`: Boolean Fourier analysis on `𝔽₂^ι` bridged to `Cslib.BitString`, folding intersections `|(𝒮 + γ₁) ∩ (𝒮 + γ₂)|`, uniform finite probability, `ParityDecisionTree`, and Section 1 conjectures.
- `Papers/arxiv_2312_09400/FourierSubspace.lean`: Affine subspace Fourier expansion (Fact 2.1) and orthogonal complement coset intersections (Claim 3.6).
- `Papers/arxiv_2312_09400/RandomSubspaces.lean`: Probabilistic existence of `2^k` disjoint affine subspaces with bounded orthogonal incidence (Lemma 3.4) and parametric variant for Remark 3.8.
- `Papers/arxiv_2312_09400/SubspaceAddressing.lean`: Addressing functions (Examples 3.2–3.3), Fourier sparsity and folding bounds (Claims 3.5 & 3.7), Theorems 3.1 & 1.3, refutation of polylogarithmic greedy folding, Remark 3.8, and Section 5 PDT bound.
- `Papers/arxiv_2312_09400/BinaryTreeFolding.lean`: Full binary decision tree Fourier analysis, Claim 4.2, Theorems 4.1 & 1.6, refutation of Conjecture 1.5 (Mande–Sanyal 2020), and Section 5 PDT bound.

## Building & Verification

```bash
lake build
```
