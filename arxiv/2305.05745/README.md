# Information Spectrum Converse for Minimum Entropy Couplings and Functional Representations

Lean 4 formalization of **Yanina Y. Shkel** and **Anuj Kumar Yadav**, *"Information Spectrum Converse for Minimum Entropy Couplings and Functional Representations"*, `arXiv:2305.05745v1` (`https://arxiv.org/abs/2305.05745`).

## Source & Attribution

- **Title**: *Information Spectrum Converse for Minimum Entropy Couplings and Functional Representations*
- **Author(s)**: Yanina Y. Shkel, Anuj Kumar Yadav
- **Copyright**: Copyright © 2023 Yanina Y. Shkel, Anuj Kumar Yadav (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.05745 (`arXiv:2305.05745v1`); arXiv cs.IT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every formalizable definition, lemma, theorem, corollary, analytical remark, and worked numerical example in `arXiv:2305.05745v1` is formalized and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero megatheorems and zero open-conjecture or conditional hypotheses.

Discrete probability mass functions are modeled on Mathlib's `PMF` carrier, measure-theoretic multi-marginal couplings bridge to `TauCeti.Measure.IsMultiCoupling`, conditional Shannon entropy and mutual information bridge to `InformationTheory.condEntropyReal` and `InformationTheory.mutualInfo`, and reusable discrete information-spectrum, majorization, Schur-concavity, Cicalese–Vaccaro greatest lower bound, upper-tail envelope, and greedy extremal distribution theory lives in `PaperLib/InformationTheory/InformationSpectrum/{Basic,Majorization,Envelope,Greedy}.lean`.

## Section-to-Module Mapping

| Paper section (`arXiv:2305.05745v1`) | Source items | Lean module |
|:--- |:--- |:--- |
| Section II-B & Appendix A | Definitions 1–2 (`def:1`, `def:2`), Equations (5)–(6) (`eq:frl1`, `eq:frl2`), Lemma 1 (`lemma:1`), Remark 2 (`eq:lkl`) | `Papers/arxiv_2305_05745/CouplingEquivalence.lean` |
| Section III-A/B, Section V & Appendix C | Theorem 1 (`thm:1`), Remark 3 (`rem:fff`), Remark 4, Corollary 1 (`cor:1`) | `Papers/arxiv_2305_05745/SpectrumConverse.lean` |
| Section II-C, Section III-A/B, Section IV-A & Appendix B | Equations (10)–(11) (`eq:cheuk`, `eq:yana2`), Definition 3 ($\preceq_\imath$), Lemma 2 (`lem:preceq`), Lemma 3 (`lem:greedy`), Corollary 2 (`cor:3`), Remark 1 (`rem:11`), Theorem 2 (`thm:compare`) | `Papers/arxiv_2305_05745/LowerBoundComparison.lean` (building on `PaperLib/InformationTheory/InformationSpectrum/{Majorization,Envelope,Greedy}.lean`) |
| Section IV-B | Example 1 (`example:1`, Figure 1 regimes) and Example 2 (`example:2`, Figure 2 exact optimality) | `Papers/arxiv_2305_05745/NumericalExamples.lean` |
