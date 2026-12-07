# The translation invariant product measure problem in non-sigma finite case

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of Nicha Khenkhok, *"The translation invariant product measure problem in non-sigma
finite case"*, `arXiv:2309.17247v1`.

## Source & Attribution

- **Title**: *The translation invariant product measure problem in non-sigma finite case*
- **Author(s)**: Nicha Khenkhok
- **Copyright**: Copyright © 2023 Nicha Khenkhok (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.17247 (`arXiv:2309.17247v1`); arXiv math.GM (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate derivations, and theorems from the compiled source (`main.tex` of
`arXiv:2309.17247v1`) are formalized and proved in Lean 4 under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no external megatheorems and no unproved conjecture or
external-theorem hypotheses.

## Module Structure

- [`PaperLib.MeasureTheory.Measure.ProductMeasure`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/MeasureTheory/Measure/ProductMeasure.lean):
  General Fremlin product-measure framework (`IsProductMeasure`), uniqueness and translation
  invariance in the $\sigma$-finite case, the Carathéodory product measure
  (`Measure.caratheodoryProduct`), and the completely locally determined product measure
  (`Measure.cldProduct`) with semifiniteness and rectangle properties.
- [`Papers.arxiv-2309.17247.DiagonalProduct`](Papers/arxiv_2309_17247/DiagonalProduct.lean) (Sections 1 and 2):
  Vertical shifts $B + c$, `TranslationInvariantProductMeasureConjecture`, uniqueness and
  vertical-shift invariance when $(X, \mathcal{A}, \mu)$ is $\sigma$-finite, the non-$\sigma$-finite
  counting measure on $[0, 1]$, $\pi$ and $\rho$ on $[0, 1] \times \mathbb{R}$, the box-grid
  representation and measurability of $\Delta = \{(x, x) : x \in [0, 1]\}$, and the evaluations
  $\pi(\Delta) = \infty$ and $\rho(\Delta) = \rho(\Delta + 1) = 0$.
- [`Papers.arxiv-2309.17247.CounterexampleMeasure`](Papers/arxiv_2309_17247/CounterexampleMeasure.lean) (Section 3 and Abstract):
  Diagonal embedding $f(x) = (x, x)$, the singular diagonal measure
  $\xi(E) = \nu(f^{-1}(E \cap \Delta))$ with its explicit $\sigma$-additivity derivation, the
  product measure $\eta = \rho + \xi$, the three-case rectangle verification, the separation
  $\eta(\Delta) = 1 \neq 0 = \eta(\Delta + 1)$ proving the main theorem and refuting the
  conjecture, and the infinite parametric family $\eta_t = \rho + t \cdot \xi$ ($t \in [0, \infty)$).
- [`Papers.arxiv-2309.17247`](Papers/arxiv_2309_17247/): Top-level umbrella export.
