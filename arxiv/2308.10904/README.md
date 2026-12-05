# An Alternative Proof of Gödel's First Incompleteness Theorem

Formalization in Lean 4 (`v4.36.0`, under standard Lean axioms) of Zuhair A. Al-Johar's preprint *An alternative proof of Gödel's first incompleteness theorem* (`arXiv:2308.10904v1`, August 2023).

## Source & Attribution

- **Title**: *An alternative proof of Godel's first incompleteness theorem*
- **Author(s)**: Zuhair A. Al-Johar
- **Copyright**: Copyright © 2023 Zuhair A. Al-Johar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.10904 (`arXiv:2308.10904v1`); arXiv math.LO (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, and theorems in `Papers.arxiv_2308_10904` are proved completely from scratch with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or megatheorems imported.

Both proofs in the paper are formalized in full:
1. **With minimality** (Section 2): formalized for arbitrary first-order theories $T \supseteq \mathsf{PA}^-$ satisfying the parameter-free definable least-number principle (`SatisfiesLeastNumberPrinciple T`) and representing provability, diagonal substitution, and the diagonal extension code map (`incompleteness_with_minimality`), and instantiated on `peanoTheory` (`peanoTheory_incomplete_with_minimality`).
2. **Without minimality** (Section 3): formalized for arbitrary first-order theories $T \supseteq \mathsf{PA}^-$ without induction (`incompleteness_without_minimality`), together with full representability over `paMinusTheory` via Robinson's $\mathsf{Q}$ / $\mathsf{R}$ (`exists_representsFunction_of_paMinus`, `exists_representsProofPred_of_paMinus`) and concrete undecidability and $\mathbb{N}$-truth of Al-Johar's explicit sentence $\sigma$ in both `paMinusTheory` (`paMinusTheory_incomplete_without_minimality`) and `peanoTheory` (`peanoTheory_incomplete_without_minimality`).

## Section-to-Module Mapping

| Paper Section | Content Formalized | Lean Module |
|:--- |:--- |:--- |
| Sections 2 & 4 | Hilbert proof coding (`hilbertProofCode`), computability of proof verification, parametric diagonalization (`diagExtTemplate`, `diagExtSentence`, `diagExtCodeMap`), numeral discreteness in $\mathsf{PA}^-$, strong representability in $\mathsf{PA}$ | `Papers/arxiv_2308_10904/ProofRepresentability.lean` |
| Sections 2 & 4 | Extension formula $E_s(v)$, $D(E_s(v))$, computable map $h$ and $\mathrm{Dgn}(x,y)$, remote predicate $\mathrm{remote}(y)$, Lemma 0, Lemma I, and Lemma II | `Papers/arxiv_2308_10904/DiagonalExtension.lean` |
| Section 2 | Fixed-point lemma over $\mathsf{PA}^-$, existence of a remote sentence via the Gödel sentence, unique existence and non-standardness of $\mathfrak{K}$, undecidable sentence $\sigma$, $\sigma^* = D(E_\sigma(v))$, and incompleteness with minimality | `Papers/arxiv_2308_10904/IncompletenessWithMinimality.lean` |
| Sections 3 & 4 | Induction-free $E_s(v)$ and $\mathrm{remote}(y)$, Lemmas I and II without minimality, induction-free fixed point $\sigma$, representability over $\mathsf{PA}^-$, and undecidability in `paMinusTheory` and `peanoTheory` | `Papers/arxiv_2308_10904/IncompletenessWithoutMinimality.lean` |
