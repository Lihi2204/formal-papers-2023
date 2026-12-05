# Signatures of Physical Constraints in Rotating Rigid Bodies (`arXiv:2302.01758v1`)

Lean 4 formalization of the mathematical definitions, propositions, lemmas, and theorems in
G. J. Gutierrez Guillen, E. Aldo Arroyo, P. Mardesic, and D. Sugny, *Signatures of physical
constraints in rotating rigid bodies* (`arXiv:2302.01758v1`), verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Signatures of physical constraints in rotating rigid bodies*
- **Authors**: G. J. Gutierrez Guillen, E. Aldo Arroyo, P. Mardesic, D. Sugny
- **e-Print**: [arXiv:2302.01758v1](https://arxiv.org/abs/2302.01758) (`arXiv:2302.01758v1`, primary source
  `file_01_02_23.tex`)
- **Published DOI**: [10.1088/1751-8121/acded5](https://doi.org/10.1088/1751-8121/acded5) (*J. Phys. A:
  Math. Theor.* **56** (2023), 265201)
- **Original License**: Copyright (c) 2023 the author(s), licensed under Creative Commons
  Attribution 4.0 International ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/),
  [legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)), provided without warranties.
- **Adaptation Notice**: This Lean 4 formalization is an AI-generated adaptation translating the
  mathematical statements and proofs of `arXiv:2302.01758v1` into Lean 4; no endorsement by the
  original authors is implied.

## Scope & Formalization Overview

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
The formalization covers all analytical definitions, elliptic-integral bounds, Montgomery geometric
phase theorems, time-reversal error (TRE) curve properties, boundary intersection theorems,
asymptotic bounds, and injectivity characterization of physical rigid bodies in Sections 2–7 and
Appendices A–B of `arXiv:2302.01758v1`. Numerical plots in Figures 1–8 of the source article are
illustrated via concrete benchmark instances (`physicalBenchmark`, `nonPhysicalBenchmark`) and
certified analytical enclosures (`minSeparatrixTreDefect_bounds`,
`asymptotic_perfect_tre_beta_bounds`).

## Section-to-Module Mapping

| Source Section (`file_01_02_23.tex`) | Key Paper Items | Lean Module (`Papers.arxiv_2302_01758.*`) |
|:--- |:--- |:--- |
| Section 2 | Eqs. (1)–(5), Prop. 1 | `Basic` |
| Section 3 | Eqs. (6)–(9), (15)–(16) (Euler equations & energy $H, c$) | `Basic`, `MontgomeryPhase` |
| Section 4 | Def. 1, Thm. 1, Thm. 2 | `MontgomeryPhase` |
| Section 5 | Lemma 1, Prop. 2, Prop. 3, Lemma 2, Remark 1 | `TreCurve`, `TreImplicit`, `TreContinuity` |
| Section 6 | Thm. 3, Lemma 3, Prop. 4, Thm. 4 | `TreMultiIntersection`, `TreContinuity`, `TrePhysicalSignature` |
| Section 7 | Lemma 4, Lemma 5, Remark 2, Eqs. (32)–(35) | `ParameterDependence`, `AsymptoticBounds` |
| Appendix A | Lemma 7, Lemma 8 | `EllipticIntegral` |
| Appendix B | Lemma 6, Eqs. (42)–(45) | `TreMultiIntersection` |
