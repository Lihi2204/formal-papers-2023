# The next case of Andrásfai's conjecture (`arXiv:2308.06070v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tomasz Łuczak, Joanna Polcyn, and Christian Reiher, *The next case of Andrásfai's conjecture* (`arXiv:2308.06070v2`).

## Source & Attribution

- **Title**: *The next case of Andrásfai's conjecture*
- **Author(s)**: Tomasz Łuczak, Joanna Polcyn, Christian Reiher
- **Copyright**: Copyright © 2025 Tomasz Łuczak, Joanna Polcyn, Christian Reiher (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.06070 (`arXiv:2308.06070v2`); DOI: https://doi.org/10.1016/j.jctb.2024.12.010; Journal of Combinatorial Theory, Series B
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, fact, claim, lemma, corollary, conjecture statement, and theorem of `main.tex` is formalized in Lean 4 inside `namespace Papers.arxiv_2308_06070` on canonical `SimpleGraph` carriers (`SimpleGraph.ramseyTuranNumber`, `SimpleGraph.IsRamseyTuranExtremal`, `SimpleGraph.andrasfaiGraph`, `SimpleGraph.andrasfaiQuad`, `SimpleGraph.genZykovSymm`, `SimpleGraph.IsBipartite`, `SimpleGraph.oddGirth`).

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms and zero `sorry`s.

## Main Result

Theorem 1.2 (`th:main`) is proved in `Papers.arxiv_2308_06070.Main` as:
- `ramseyTuranNumber_three_eq_andrasfaiQuad_four`: if `4 * n ≤ 11 * s` and `8 * s ≤ 3 * n`, then `(SimpleGraph.ramseyTuranNumber 3 n s : ℤ) = SimpleGraph.andrasfaiQuad 4 n s`.
- `ramseyTuranNumber_three_eq_poly_four`: explicit polynomial form `6 * n^2 - 32 * n * s + 44 * s^2`.
- `ramseyTuranNumber_three_eq_of_real_bounds`: real-inequality form for `4 * n / 11 ≤ s ≤ 3 * n / 8`.
- Concrete witnesses: `ex(19, 7) = 66` (strictly interior), `ex(11, 4) = 22` (lower endpoint), and `ex(8, 3) = 12` (upper endpoint).

## Module Map

- `Papers/arxiv_2308_06070/Defs.lean`: `andrasfaiQuad_four`, Conjecture 1.1 (`andrasfaiRamseyTuranConjecture_iff_andrasfaiQuad`, characterizing `SimpleGraph.AndrasfaiRamseyTuranConjecture`), Definitions 2.1–2.3 (`fortress`, `Imprint`, `Mould`), Facts 2.4–2.7, Lemma 2.9, Corollary 2.10, Fact 3.1, Lemma 3.2, and Definition 3.3 (`delta`, `IsMinCounterexample`).
- `Papers/arxiv_2308_06070/Moulds.lean`: Lemma 2.8 (`Γ_3`-mould upper bound), Lemma 2.11 (upgrading a `Γ_k`-imprint to a `Γ_k`-mould), and Corollary 2.12 (`Γ_3`-imprint upper bound).
- `Papers/arxiv_2308_06070/FortressTricks.lean`: Lemma 3.4, Corollary 3.5, Lemma 3.6, Equation `(3.2)`, Lemma 3.7, Fact 4.2, and Fact 4.3.
- `Papers/arxiv_2308_06070/PentagonMould.lean`: Lemma 4.1 (existence of a fortress vertex with a unique neighbour in a `Γ_2`-mould).
- `Papers/arxiv_2308_06070/PentagonImprints.lean`: Lemma 4.4 (absence of `Γ_2`-imprints in minimal counterexamples, Stages A–E).
- `Papers/arxiv_2308_06070/BipartiteElimination.lean`: Claims 5.3–5.5, conditional Lemma 5.2, Fact 5.6, and elimination of minimal counterexamples with bipartite fortresses.
- `Papers/arxiv_2308_06070/Main.lean`: Lemma 5.1 (bipartiteness of fortresses in minimal counterexamples), unconditional Lemma 5.2, `not_isMinCounterexample`, Theorem 1.2, and concrete witnesses.
