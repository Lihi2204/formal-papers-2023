# Formalization of `arXiv:2305.15409`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Smooth homomorphisms admit noetherian reductions*
- **Author(s)**: Nitin Nitsure
- **Copyright**: Copyright © 2023 Nitin Nitsure (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.15409 (`arXiv:2305.15409v1`); arXiv math.AC (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, constructions, and theorems of Nitin Nitsure's *Smooth homomorphisms admit noetherian reductions* (`main.tex`, `arXiv:2305.15409`, dated 25 March 2023):

- **Proposition 1** (Noetherian reduction of smooth ring homomorphisms, with injective subring descent `A₀ ↪ A` and injective induced map `B₀ → B`),
- **Corollary 2** (All smooth homomorphisms are flat, proved by reducing to Noetherian base rings via Proposition 1, applying J. Conde-Lago's Noetherian smooth-implies-flat theorem `Algebra.Smooth.flat_of_isNoetherianRing` from Mathlib, and base-changing flatness).

All declarations live inside the isolated namespace `Papers.arxiv_2305_15409`.

## Source-to-Module Mapping

| Source item (`main.tex`) | Lean module | Main declarations |
|:--- |:--- |:--- |
| Proof of Proposition 1, coefficient subalgebra (lines 89–108) | [CoefficientSubalgebra.lean](Papers/arxiv_2305_15409/CoefficientSubalgebra.lean) | `smoothDescentOffset`, `IsSmoothThickeningWitness`, `smoothDescentSubalgebra`, `isNoetherianRing_smoothDescentSubalgebra`, `smoothDescentRel`, `smoothDescentLinearCoeff`, `smoothDescentQuadCoeff` |
| Proof of Proposition 1, descended quotient, base change, and smoothness (lines 109–144) | [DescentQuotient.lean](Papers/arxiv_2305_15409/DescentQuotient.lean) | `smoothDescentIdeal`, `SmoothDescentQuotient`, `smoothDescentToQuotient`, `smoothDescentPolyBaseChangeEquiv`, `smoothDescentQuotBaseChangeEquiv`, `smoothDescentBaseChangeEquiv`, `smoothDescentEndo`, `smoothDescentSection`, `smooth_smoothDescentQuotient` |
| Proposition 1 (lines 66–149) and Corollary 2 (lines 155–164) | [NoetherianReduction.lean](Papers/arxiv_2305_15409/NoetherianReduction.lean) | `exists_smoothThickeningWitness`, `injective_induced_of_smooth_of_injective`, `exists_subalgebra_noetherian_reduction`, `exists_noetherian_reduction`, `ringHom_exists_noetherian_reduction`, `flat_of_smooth`, `ringHom_flat_of_smooth` |
| Non-Noetherian intended-domain verification | [NonVacuity.lean](Papers/arxiv_2305_15409/NonVacuity.lean) | `not_isNoetherianRing_mvPolynomial_nat_int`, `smooth_hyperbolaQuotient`, `flat_hyperbolaQuotient`, `coe_smoothDescentSubalgebra_hyperbola_ne_univ` |

## Verification

Build and check axioms for the paper umbrella module with:

```bash
lake build
lake exe axioms --module 'Papers.arxiv_2305_15409'
```
