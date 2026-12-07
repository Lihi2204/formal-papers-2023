# Kahane's Upper Density and Syndetic Sets in LCA Groups (`arXiv:2309.06088v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

1. **Typographical omission of the difference set in `Corollary 2` (`cor:genFurst`, `main.tex`, line 678, `arXiv:2309.06088v2`)**:
   - **Note**: The second sentence of `Corollary 2` (`cor:genFurst`) states that the finite set of translations $K$ satisfies $G = S + K$, whereas the statement concerns the difference set $S - S$ (as in `Theorem 4`, `th:general-hegyvari`, which yields $(A - A) + B = G$) and requires $G = (S - S) + K$.
   - **Formal counterexample**: On $(\mathbb{R}, \lambda)$, the half-line $S = [0, \infty)$ is Lebesgue measurable and satisfies $\overline{D}(S) = 1 > 0$, yet every compact subset $K \subseteq \mathbb{R}$ is bounded below and therefore satisfies $S + K \neq \mathbb{R}$. This is formalized in `Papers.arxiv_2309_06088.cor_genFurst_literal_add_counterexample` (`SyndeticDifference.lean`).
   - **Formalized statement**: With $(S - S) + K = G$, the result holds for every measurable subset $S \subseteq G$ with $\overline{D}(S) > 0$, with a finite translation set $K$ satisfying $\# K \le \lfloor 1 / \overline{D}(S) \rfloor$. This is proved in `Papers.arxiv_2309_06088.exists_finset_sub_add_eq_univ_of_auudSet_pos` (`SyndeticDifference.lean`).

2. **Missing factor of $\mu(H - H)$ in the witness-measure estimate of `Remark 6` (`rem:Ksize`, `main.tex`, line 857, `arXiv:2309.06088v2`)**:
   - **Note**: `Remark 6` (`rem:Ksize`) writes $\# B \le 1 / (\rho_j \mu(H))$, $\rho_j \ge \rho / n$, and $n \le (1 + \varepsilon) \rho \mu(H - H)$, and concludes $\mu(B + H - H) \le (n / \rho) \mu(H) \le (1 + \varepsilon) \mu(H - H) / \mu(H)$. Multiplying $\# B \le n / (\rho \mu(H))$ by $\mu(H - H)$ instead yields $\mu(B + H - H) \le (\# B) \mu(H - H) \le (1 + \varepsilon) \mu(H - H)^2 / \mu(H)$, so the printed numerator omits one factor of $\mu(H - H)$ (which is dimensionally homogeneous with $\mu$).
   - **Formal counterexample**: On $(\mathbb{R}, \lambda)$, taking $S = 100\mathbb{Z}$, $\varepsilon = 1 / 2$, and $H = (-500, 500) \in \mathcal{B}_0$ gives $0 < \overline{D}^{\#}(S) = 1 / 100 < \infty$ and $(1 + \varepsilon) \lambda(H - H) / \lambda(H) = 3$, whereas any compact subset $K \subseteq \mathbb{R}$ satisfying $(S - S) + K = \mathbb{R}$ must have $\lambda(K) \ge 100$. This is formalized in `Papers.arxiv_2309_06088.rem_Ksize_printed_bound_counterexample` (`SyndeticDifference.lean`).
   - **Formalized statement**: Replacing the upper bound by $(1 + \varepsilon) \mu(H - H)^2 / \mu(H)$ yields a true quantitative estimate for both the compact witness $K$ and $B + (H - H)$, proved in `Papers.arxiv_2309_06088.exists_syndetic_witness_measure_le_of_auudCount` (`SyndeticDifference.lean`).

## Source & Attribution

- **Title**: *Kahane's upper density and syndetic sets in LCA groups*
- **Author(s)**: Szilárd Gy. Révész
- **Copyright**: Copyright © 2023 Szilárd Gy. Révész (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.06088 (`arXiv:2309.06088v2`); arXiv math.CA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, intermediate lemmas, propositions, theorems, corollaries, and quantitative remarks from `main.tex` (`arXiv:2309.06088v2`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and all declarations isolated inside `namespace Papers.arxiv_2309_06088`:

- **Compactly syndetic sets and generalized upper densities** ($\overline{D}$ and $\overline{\Delta}$) on locally compact Abelian groups, including comparison $\overline{D}(\nu) \le \overline{\Delta}(\nu)$, discrete equality, translation invariance, and finite subadditivity.
- **Rudin's almost-invariance lemma** for Haar measure on LCA groups (and its symmetric difference-set variant $W - W$), proved via Ruzsa's elementary polynomial-growth argument.
- **Classical Kahane upper densities** on $\mathbb{R}$, $\mathbb{R}^d$, $\mathbb{Z}$, and $\mathbb{Z}^d$, together with the classical difference-set propositions of Erdős–Sárközy, Hegyvári ($\sigma$-finite Abelian groups), and Fürstenberg ($\mathbb{Z}$).
- **Totik's separation theorem** showing that $\overline{\Delta}(\delta_0) = \infty > \overline{D}(\delta_0)$ in every non-discrete LCA group, the **translate lower-bound lemma** for uniformly locally bounded Borel measures on arbitrary LCA groups, and the **equivalence $\overline{D}(\nu) = \overline{D}_K(\nu)$** on $\mathbb{R}^d$ and $\mathbb{Z}^d$.
- **Syndetic difference-set theorems on general LCA groups**: finite covering of $G$ by at most $\lfloor 1 / \overline{\Delta}(A) \rfloor$ translates of $A - A$, compact syndeticity and finite covering for $\overline{D}(S) > 0$, and compact syndeticity of $S - S$ when $0 < \overline{D}^{\#}(S) < \infty$ via packing upper bounds, fattening lower bounds, bounded-degree difference-avoiding partitions, and quantitative witness-measure estimates (including sharpness counterexamples for $\overline{D}^{\#}(S) = \infty$).

## Module Map

| Source Section / Labels | Lean Module | Main Declarations |
|:--- |:--- |:--- |
| Sections 1, 4, 6, 9 (`def:compactdensity`, `finitedensity`, `prop:densitycompari`, `l:subadditivity`) | [`Defs.lean`](Papers/arxiv_2309_06088/Defs.lean) | `IsCompactAddSyndetic`, `IsPrecompactOpen`, `auud`, `auudSet`, `auudCount`, `finAuud`, `finAuudSet`, `finAuudCount`, `auud_le_finAuud`, `finAuud_eq_auud_of_discreteTopology`, `auud_sum_le` |
| Section 4 (`th:Rudinlemma`) & Section 9 | [`Rudin.lean`](Papers/arxiv_2309_06088/Rudin.lean) | `iterAddSet`, `exists_precompactOpen_sub_measure_add_lt`, `rudin_haar_almost_invariant` |
| Sections 1, 2, 7 (`def:K2`, `prop:ErdSar`, `thm:hegyvari`, `prop:Furst`) | [`ClassicalDensity.lean`](Papers/arxiv_2309_06088/ClassicalDensity.lean) | `kahaneUpperDensity`, `kahaneUpperDensityReal`, `kahaneUpperDensityInt`, `kahaneUpperDensityIntOne`, `erdos_sarkozy_bounded_gaps`, `hegyvari_sigmaFinite`, `furstenberg_int` |
| Section 5 (`l:translationlemma`, `VN+z`) | [`TranslationLemma.lean`](Papers/arxiv_2309_06088/TranslationLemma.lean) | `IsUniformlyLocallyBounded`, `exists_vadd_measure_ge_of_lt_auud` |
| Section 6 (`prop:DeltalargerthanD`) | [`TotikSeparation.lean`](Papers/arxiv_2309_06088/TotikSeparation.lean) | `finAuud_dirac_zero_eq_top`, `auud_dirac_zero_lt_top`, `exists_isProbabilityMeasure_auud_lt_finAuud`, `auud_dirac_zero_lt_finAuud_real` |
| Sections 4, 5 (`th:Requivalence`, `c:easy`) | [`Equivalence.lean`](Papers/arxiv_2309_06088/Equivalence.lean) | `auud_eq_kahaneUpperDensity_of_isUniformlyLocallyBounded`, `auud_eq_kahaneUpperDensity_of_isFiniteMeasureOnCompacts`, `auud_eq_kahaneUpperDensity_of_isOpen`, `auud_count_eq_kahaneUpperDensityInt_of_isOpen` (also re-exports `TranslationLemma` and `TotikSeparation`) |
| Sections 1, 8, 9 (`thm:intorgenth`, `th:general-hegyvari`, `cor:genFurst`, `thm:strongFurst`, `l:packdensity`, `l:fattening`, `l:ifclearthengood`, `l:partition`, `rem:Ksize`) | [`SyndeticDifference.lean`](Papers/arxiv_2309_06088/SyndeticDifference.lean) | `exists_finset_sub_add_eq_univ_natFloor_of_finAuudSet_pos`, `exists_finset_sub_add_eq_univ_of_auudSet_pos`, `measure_le_inv_auudCount_of_packing`, `auudCount_mul_measure_le_auudSet_add`, `exists_isPrecompactOpen_partition_card_le`, `isCompactAddSyndetic_sub_of_auudCount_pos_lt_top`, `exists_syndetic_witness_measure_le_of_auudCount` |
| Statement discrepancies (`cor:genFurst`, `rem:Ksize`) | `## Formalization Notes` | Formal documentation and counterexample references |
