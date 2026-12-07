# One-element Extensions of Hyperplane Arrangements (`arXiv:2308.09885v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hang Cai, Houshan Fu, and Suijie Wang, *One-element Extensions of
Hyperplane Arrangements* (`arXiv:2308.09885v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record discrepancies between the compiled LaTeX source (`Extension-Affine.tex` in
`arXiv:2308.09885v1`) and the verified Lean 4 statements in `Papers/arxiv_2308_09885/`.

### 1. Corollary 6.1 (`Extension-Affine.tex`, lines 794–802)

- **Source statement**: For an essential arrangement $\mathcal{A}$ in $\mathbb{F}^d$ and two
  hyperplanes $H_{\bm{\alpha}, a}$ and $H_{\bm{\alpha}', a'}$, if
  $X_{(\bm{\alpha}, a)} \subseteq X_{(\bm{\alpha}', a')}$ in $L(\tilde{\mathcal{A}})$, then
  $L(\mathcal{A}/H_{\bm{\alpha}, a}) \cong L(\mathcal{A}/H_{\bm{\alpha}', a'})$ and
  $\chi(\mathcal{A}/H_{\bm{\alpha}, a}, t) = \chi(\mathcal{A}/H_{\bm{\alpha}', a'}, t)$.
- **Note**: The proof in `Extension-Affine.tex` (lines 800–802) invokes Theorem 2.1, which applies
  when $(\bm{\alpha}, a)$ and $(\bm{\alpha}', a')$ lie in the same stratum
  $M(\tilde{\mathcal{A}}/X)$, i.e., when $X_{(\bm{\alpha}, a)} = X_{(\bm{\alpha}', a')}$. Under
  strict inclusion $X_{(\bm{\alpha}, a)} \subsetneq X_{(\bm{\alpha}', a')}$, the intersection
  posets and characteristic polynomials of the restrictions need not agree.
- **Counterexample (`erratum_corollary_6_1_counterexample`)**: Take the essential arrangement
  $\mathcal{A} = \{H_1 : x_1 = 0,\; H_2 : x_1 = 1,\; H_3 : x_2 = 0\}$ in $\mathbb{R}^2$ from
  Example 2.4 (`Extension-Affine.tex`, line 349).
  - For $H = H_{(0, 1), 0} : x_2 = 0$, the stratum flat $X_{(0, 1, 0)} = \{x_1 = 0,\, x_3 = 0\}$
    has dimension $1$ in $L(\tilde{\mathcal{A}})$, and $\mathcal{A}/H$ consists of two distinct
    points $x_1 = 0$ and $x_1 = 1$ on the line $x_2 = 0$, so $|L(\mathcal{A}/H)| = 3$ and
    $\chi(\mathcal{A}/H, t) = t - 2$.
  - For $H' = H_{(1, 1), 2} : x_1 + x_2 = 2$, the vector $(1, 1, 2)$ lies in the open top stratum
    $X_{(1, 1, 2)} = \mathbb{R}^3 \in L(\tilde{\mathcal{A}})$, so
    $X_{(0, 1, 0)} \subseteq X_{(1, 1, 2)}$, while $\mathcal{A}/H'$ consists of three distinct
    points $(0, 2)$, $(1, 1)$, and $(2, 0)$ on the line $x_1 + x_2 = 2$, giving
    $|L(\mathcal{A}/H')| = 4$ and $\chi(\mathcal{A}/H', t) = t - 3$.
- **Amended statement (`corollary_6_1_orderIso`, `corollary_6_1_repaired`)**: Assuming
  $X_{(\bm{\alpha}, a)} = X_{(\bm{\alpha}', a')}$ (with $\bm{\alpha} \ne \bm{0}$ and
  $\bm{\alpha}' \ne \bm{0}$), we obtain an explicit order isomorphism
  $L(\mathcal{A}/H_{\bm{\alpha}, a}) \simeq_o L(\mathcal{A}/H_{\bm{\alpha}', a'})$ and
  $\chi(\mathcal{A}/H_{\bm{\alpha}, a}, t) = \chi(\mathcal{A}/H_{\bm{\alpha}', a'}, t)$.

### 2. Example 2.4 (`Extension-Affine.tex`, lines 408–412)

- **Source statement**: For $\mathcal{A} = \{H_1 : x_1 = 0,\; H_2 : x_1 = 1,\; H_3 : x_2 = 0\}$
  in $\mathbb{R}^2$, lines 408–412 list the Whitney polynomials $w(\mathcal{A} + H_{\bm{\alpha}, a})$
  for the five non-central strata classes without the $s^2$ terms.
- **Formalization note**: By the definition of the bivariate Whitney polynomial in Equation (2)
  (`Extension-Affine.tex`, line 277), each $0$-dimensional flat
  $X \in L_0(\mathcal{A} + H_{\bm{\alpha}, a})$ contributes $\mu(\mathbb{R}^2, X)\, s^{2 - 0} t^0 = s^2$,
  so the $s^2$ coefficient equals $|L_0(\mathcal{A} + H_{\bm{\alpha}, a})| \in \{2, 3, 4, 5\}$.
  The exact bivariate polynomials including these $s^2$ terms are proved in
  `Papers/arxiv_2308_09885/ExamplesAndErrata.lean`.

## Source & Attribution

- **Title**: *One-element Extensions of Hyperplane Arrangements*
- **Author(s)**: Hang Cai, Houshan Fu, Suijie Wang
- **Copyright**: Copyright © 2023 Hang Cai, Houshan Fu, Suijie Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.09885 (`arXiv:2308.09885v1`); arXiv math.CO (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Formalization Notes

- Every compiled definition, lemma, proposition, theorem, corollary, and worked example in
  `Extension-Affine.tex` (`arXiv:2308.09885v1`) is formalized in
  `Papers/arxiv_2308_09885/` under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`).
- In Corollary 6.1 (`Extension-Affine.tex`, lines 794–802), the literal
  hypothesis $X_{(\bm{\alpha}, a)} \subseteq X_{(\bm{\alpha}', a')}$ does not hold on Example 2.4;
  `Papers/arxiv_2308_09885/ExamplesAndErrata.lean` provides a counterexample and
  `Papers/arxiv_2308_09885/HyperplaneRestriction.lean` proves the amended statement under
  $X_{(\bm{\alpha}, a)} = X_{(\bm{\alpha}', a')}$. See `## Formalization Notes` for
  details.

## Module Overview

- `Papers/arxiv_2308_09885/Defs.lean`: Core definitions of one-element affine extensions
  $\mathcal{A} + H_{\bm{\alpha}, a}$, linearizations $\mathcal{A}^o$, coning $c\mathcal{A}$,
  induced adjoint arrangements $\tilde{\mathcal{A}}$, and stratum flats $X_{(\bm{\alpha}, a)}$.
- `Papers/arxiv_2308_09885/Classification.lean`: Stratum classification of intersection posets,
  characteristic polynomials, and bivariate Whitney polynomials (Theorem 2.1, Lemmas 3.1–3.2).
- `Papers/arxiv_2308_09885/LinearClassification.lean`: Reduction from non-essential arrangements
  and classifications for linear arrangements (Corollaries 3.3–3.5).
- `Papers/arxiv_2308_09885/WhitneyInvariants.lean`: Bivariate Whitney polynomials, unsigned
  Whitney numbers $w_i^+(\mathcal{A})$ and $W_i(\mathcal{A})$, and basic polynomial identities.
- `Papers/arxiv_2308_09885/NBCAndZaslavsky.lean`: Affine independence, broken circuits, and the
  Affine NBC Theorem (Theorem 4.1).
- `Papers/arxiv_2308_09885/Zaslavsky.lean`: Zaslavsky's region count formula
  $r(\mathcal{A}) = (-1)^d \chi(\mathcal{A}, -1)$ and $i$-face count formulas.
- `Papers/arxiv_2308_09885/ComparisonLemmas.lean`: Flat transfer and rank monotonicity lemmas
  along stratum inclusions $X_{(\bm{\alpha}, a)} \subseteq X_{(\bm{\alpha}', a')}$ (Lemmas 4.2–4.5).
- `Papers/arxiv_2308_09885/UniformComparison.lean`: Uniform comparison inequalities for Whitney
  numbers, region counts, and $i$-face counts (Theorem 2.2, Corollaries 4.6–4.8).
- `Papers/arxiv_2308_09885/FiniteFieldPointCount.lean`: Finite-field point counting and order
  isomorphism invariance for characteristic polynomials over $\mathbb{F}_q$ (Theorem 5.1).
- `Papers/arxiv_2308_09885/PrimeReduction.lean`: Prime-modulus reduction for rational arrangements
  (Lemma 5.2).
- `Papers/arxiv_2308_09885/StratumBaseChange.lean`: Base-change invariance of `stratumCharPoly`
  over finite fields.
- `Papers/arxiv_2308_09885/ConvolutionFormula.lean`: Convolution formulas for characteristic
  polynomials of one-element extensions over $\mathbb{F}_q$ and $\mathbb{R}$ (Theorem 2.3).
- `Papers/arxiv_2308_09885/HyperplaneRestriction.lean`: Hyperplane restriction
  $\mathcal{A} / H_{\bm{\alpha}, a}$, non-essential restriction reduction, and repaired
  Corollary 6.1.
- `Papers/arxiv_2308_09885/Restriction.lean`: Monotonicity of Whitney numbers and region counts
  under hyperplane restriction (Corollary 6.2).
- `Papers/arxiv_2308_09885/Example24Setup.lean`: Adjoint arrangement $\tilde{\mathcal{A}}$ and
  flat lattice $L(\tilde{\mathcal{A}})$ setup for Example 2.4.
- `Papers/arxiv_2308_09885/ExamplesAndErrata.lean`: Complete formal verification of Example 2.4,
  non-vacuity witness for amended Corollary 6.1, and counterexample to the literal statement.
- `## Formalization Notes`: Statement discrepancies and formalization notes.
