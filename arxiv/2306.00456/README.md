# Riemann-Roch for the ring $\mathbb{Z}$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alain Connes and Caterina Consani, *Riemann--Roch for the ring $\mathbb{Z}$* (`arXiv:2306.00456v1`; published version: *Comptes Rendus. Mathématique* 362 (2024), 489--500, DOI `10.5802/crmath.543`).

## Source & Attribution

- **Title**: *Riemann-Roch for the ring $\mathbb Z$*
- **Author(s)**: Alain Connes, Caterina Consani
- **Copyright**: Copyright © 2023 Alain Connes, Caterina Consani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.00456 (`arXiv:2306.00456v1`); DOI: https://doi.org/10.5802/crmath.543 (*Comptes Rendus. Mathématique* 362 (2024), 489--500)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None.

## Scope

This formalization covers all mathematical definitions, lemmas, propositions, and theorems in Sections 1--5 of `arXiv:2306.00456v1`, proven under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Tolerant $\mathbb{S}$-modules and $\mathbb{S}$-dimension** (`Papers.arxiv_2306_00456.TolerantSModule`, instantiating `PaperLib.AlgebraicTopology.SegalGammaSet.ToleranceModule`): norm submodules $\|HA\|_\lambda$ (eq. (2.1)), subset-sum $\mathbb{S}$-submodules $(HA)_X$ (Lemma 2.1), $\|H\mathbb{R}\|_1$-module action on $(H\mathbb{R})_{[-\lambda,\lambda]}$ (Proposition 2.2), tolerant $\mathbb{S}$-modules $\Gamma\mathcal{T}_*$, metric tolerant $\mathbb{S}$-modules $(HA, d)_r$, $\mathbb{S}$-generating sets (Definition 2.1), and $\mathbb{S}$-dimension $\dim_{\mathbb{S}}$.
- **Generating sets of $[-a, a] \subset \mathbb{Z}$** (`Papers.arxiv_2306_00456.IntIntervalGenerator`): minimal generating sets for symmetric integer intervals (Lemma 3.1, eq. (3.1), Lemma 3.2), proving $\dim_{\mathbb{S}} (H\mathbb{Z})_{[-a, a]} = n + 1 = \lceil \log_2(2a + 1) \rceil$ for $2^{n-1} \le a < 2^n$ ($n \ge 1$; and $0$ for $a = 0$).
- **Adelic $H^0_{\mathbb{S}}(D)$ and Theorem 3.3** (`Papers.arxiv_2306_00456.ZeroCohomologyDim`): adelic $D$-box $\mathcal{O}_{\mathbb{A}}(D) \subset \mathbb{A}_{\mathbb{Q}}$, isomorphism $H^0_{\mathbb{S}}(D) \cong (H\mathbb{Z})_{[-\lfloor e^{\deg D} \rfloor, \lfloor e^{\deg D} \rfloor]}$, and $\dim_{\mathbb{S}} H^0_{\mathbb{S}}(D) = \lceil \deg_2 D \rceil + 1$ for $\deg D \ge 0$ (`0` for $\deg D < 0$).
- **Base-$(-2)$ circle generators and $H^1_{\mathbb{S}}(D)$** (`Papers.arxiv_2306_00456.FirstCohomologyDim`): sequence $j(n)$ (eq. (4.1)), subset-sum bijection onto $\Delta(n)$ (Lemma 4.1), dimension formula for $U(1)_\lambda = (\mathbb{R}/\mathbb{Z}, d)_\lambda$ (Proposition 4.2), and adelic $H^1_{\mathbb{S}}(D)$ via strong approximation on $\mathbb{A}_{\mathbb{Q}} / (\mathbb{Q} + \mathcal{O}_{\mathbb{A}}(D)) \cong U(1)$.
- **Riemann-Roch formula and canonical divisor** (`Papers.arxiv_2306_00456.RiemannRoch`): right-continuous ceiling function $\lceil x \rceil'$ (Figure 1), main Riemann-Roch theorem $\dim_{\mathbb{S}} H^0_{\mathbb{S}}(D) - \dim_{\mathbb{S}} H^1_{\mathbb{S}}(D) = \lceil \deg_2 D \rceil' + 1$ (Theorems 1.1 and 5.1), and evaluation at the canonical divisor $K = -2\{2\}$ with $\deg_2(K) = -2$.

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
|---|---|---|
| Section 2, eq. (2.1), Lemma 2.1, Prop. 2.2, Def. 2.1 | `Papers/arxiv_2306_00456/TolerantSModule.lean` | `normSubSpmModule`, `subsetSumSModule`, `SAlgebraModule`, `normRealOneActRealIcc`, `GammaTolerance`, `metricTolerantModule`, `IsSGeneratingSet`, `IsSGeneratingSubset`, `sDim`, `sDim_eq_sInf_set_encard` |
| Section 3, Lemma 3.1, eq. (3.1), Lemma 3.2 | `Papers/arxiv_2306_00456/IntIntervalGenerator.lean` | `intIccSpace`, `sDim_intIccSpace_eq_sInf`, `strictCeil_logb_two_add_one_le_sDim`, `exists_pos_finset_subset_sums_Icc`, `sDim_intIccSpace_eq_succ` |
| Section 3, Theorem 3.3 (eq. (3.2)) | `Papers/arxiv_2306_00456/ZeroCohomologyDim.lean` | `adeleBox`, `H0SSpace`, `H0SModuleIsoIntIcc`, `sDim_H0SSpace_of_nonneg`, `sDim_H0SSpace_of_neg`, `sDim_H0SSpace_ne_top` |
| Section 4, eq. (4.1), Lemma 4.1, Prop. 4.2 (eq. (4.2)) | `Papers/arxiv_2306_00456/FirstCohomologyDim.lean` | `negTwoSeq`, `negTwoEquivDelta`, `negTwoSubsetSum_bijOn`, `existsUnique_negTwoFinset_sum`, `unitCircleSModule`, `sDim_unitCircleSModule`, `H1SSpace`, `H1SSpace_rel_iff`, `sDim_H1SSpace_eq_unitCircle`, `sDim_H1SSpace_ne_top` |
| Sections 1 & 5, Theorems 1.1 & 5.1 (eqs. (1.1), (5.1)), Figure 1 | `Papers/arxiv_2306_00456/RiemannRoch.lean` | `rightContCeil`, `rightContCeil_continuousWithinAt_Ici`, `rightContCeil_unique`, `riemannRoch`, `riemannRoch_withTop`, `riemannRoch_sub_one`, `canonicalDivisorZZ`, `deg₂_canonicalDivisorZZ`, `riemannRoch_canonicalDivisorZZ` |
