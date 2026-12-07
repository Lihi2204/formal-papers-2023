# On Salem numbers which are exceptional units

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Toufik Zaïmi, *On Salem numbers which are exceptional units* (`arXiv:2309.07723v2`, submitted 2023-09-14).

## Source & Attribution

- **Title**: *On Salem numbers which are exceptional units*
- **Author(s)**: Toufik Zaïmi (Toufik Zaimi)
- **Copyright**: Copyright © 2023 Toufik Zaïmi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.07723 (`arXiv:2309.07723v2`); arXiv math.NT (2023-09-14)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results from `main.tex` (Theorems 1–3, Propositions 1–4, Lemmas 1–2, Equations (2)–(18), and Examples (1)–(4)) are formalized inside `namespace Papers.arxiv_2309_07723`.

## Section-to-Module Map

| Paper Section / Item | Lean Module | Key Declarations (`Papers.arxiv_2309_07723.*`) |
|:--- |:--- |:--- |
| §1 Introduction, Theorem 1 (i)–(iv) | `Papers/arxiv-2309.07723/MainTheorems.lean` | `Real.theorem_1`, `Real.infinite_salem_pow_sub_one_unit_of_odd`, `Real.infinite_salem_pow_sub_one_unit_of_mod_four_eq_two`, `Real.infinite_salem_pow_sub_one_unit_of_two_pow`, `Real.infinite_salem_pow_sub_one_unit_of_mod_eight_eq_four` |
| §1 Theorem 2 & Corollaries ($n = 12$, finite sets) | `Papers/arxiv-2309.07723/MainTheorems.lean` | `Real.infinite_degrees_infinite_salem_pow_sub_one_unit`, `Real.exists_infinite_even_degrees_forall_mem_pow_sub_one_unit`, `Real.infinite_salem_pow_twelve_sub_one_unit` |
| §1 Cyclotomic trace $C_n(x)$ & §3 Theorem 3 | `Papers/arxiv-2309.07723/CyclotomicTrace.lean`, `Papers/arxiv-2309.07723/TraceConstruction.lean` | `Polynomial.cyclotomicTracePoly`, `Polynomial.traceConstructionOdd`, `Polynomial.traceConstructionEven`, `Real.salem_trace_construction_odd`, `Real.salem_trace_construction_even`, `Real.infinite_salem_of_traceConstruction_odd`, `Real.infinite_salem_of_traceConstruction_even` |
| §2 Equations (2)–(3), Propositions 1–3 | `Papers/arxiv-2309.07723/SmallOrderCriteria.lean` | `Real.IsSalem.isAlgebraicUnit_sub_one_iff_coeff`, `Real.IsSalem.isAlgebraicUnit_pow_two_sub_one_iff_coeff`, `Real.IsSalem.isAlgebraicUnit_pow_four_sub_one_iff_coeff`, `Real.IsSalem.isAlgebraicUnit_pow_three_sub_one_iff_coeff`, `Real.IsSalem.isAlgebraicUnit_pow_two_sub_one_iff_trace`, `Real.IsSalem.isAlgebraicUnit_pow_three_sub_one_iff_trace`, `Real.IsSalem.isAlgebraicUnit_pow_four_sub_one_iff_trace`, `Real.IsSalem.isAlgebraicUnit_pow_six_sub_one_iff_trace` |
| §2 Examples (1)–(4) | `Papers/arxiv-2309.07723/SmallOrderExamples.lean` | `Polynomial.examplePolyF`, `Polynomial.examplePolyG`, `Polynomial.examplePolyH`, `Real.infinite_salem_deg_six_pow_two_sub_one_unit`, `Real.existsUnique_salem_deg_six_pow_four_sub_one_unit`, `Real.existsUnique_salem_deg_four_pow_three_sub_one_unit`, `Real.infinite_salem_deg_ten_forall_le_four_unit` |
| §2 Proposition 4 ($n = 5$, $t \le 3$) | `Papers/arxiv-2309.07723/DegreeSixOrderFive.lean` | `Polynomial.orderFiveCubicTrace`, `Real.orderFivePairSeq`, `Real.infinite_salem_deg_six_pow_five_sub_one_unit`, `Real.eq_three_of_le_three_of_isSalem_pow_five_sub_one_unit`, `Real.infinite_salem_pow_five_sub_one_unit_iff_eq_three` |
| §3 Lemmas 1–2 | `Papers/arxiv-2309.07723/CyclotomicTrace.lean` | `Polynomial.chebyshevTracePoly`, `Polynomial.isCoprime_map_rat_chebyshevTracePoly_cyclotomicTracePoly`, `Polynomial.isCoprime_map_rat_cyclotomicTracePoly_iff` |

## Formalization Notes

- **Degree parity of $Q(x)$ for $n = 4$ (`SmallOrderCriteria.lean`)**: In §2 (`main.tex`, lines 530–535), the source preprint states that when $\alpha^n - 1$ is a unit for $n \in \{2, 4\}$, the Salem trace polynomial $T(x)$ of odd degree $t$ factors as $C_n(x)(x^2 - 4)Q(x) - 1$ for a monic polynomial $Q(x) \in \mathbb{Z}[x]$ of odd degree. While $\deg(C_2(x)(x^2 - 4)) = 2$ indeed forces $\deg Q = t - 2$ to be odd for $n = 2$, for $n = 4$ we have $C_4(x) = x$, so $\deg(C_4(x)(x^2 - 4)) = 3$ and $\deg Q = t - 3$ is even. The Lean declaration `Real.IsSalem.exists_factor_salemTracePoly_of_pow_two_or_four` states the exact parity in each case: `(n = 2 → Odd Q.natDegree) ∧ (n = 4 → Even Q.natDegree)`.
