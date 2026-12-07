# Understanding Recent Deep-Learning Techniques for Identifying Collective Variables of Molecular Dynamics (`arXiv:2307.00365v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (under standard Lean axioms) of the mathematical theory of collective variable (CV) identification for molecular dynamics presented by Wei Zhang and Christof Schütte (`arXiv:2307.00365v2`).

## Source & Attribution

- **Title**: *Understanding recent deep-learning techniques for identifying collective variables of molecular dynamics*
- **Author(s)**: Wei Zhang, Christof Schütte
- **Copyright**: Copyright © 2023 Wei Zhang, Christof Schütte (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.00365 (`arXiv:2307.00365v2`); arXiv cs.LG (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Overview

The formalization proves all analytical theorems, variational principles, effective-dynamics identities, and autoencoder characterizations from Sections 1–4 and Appendix A of `arXiv:2307.00365v2` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Analytical regularity assumptions**: Discrete-spectrum and compact-embedding hypotheses stated informally in the preprint (compactness of the Sobolev inclusion $H^1(\mu) \hookrightarrow L^2(\mu)$, $C^2$ regularity of leading eigenfunctions for the slow-CV attainment theorem, and spectral-energy compatibility of the effective Sobolev pullback) are stated explicitly as theorem hypotheses.
- **Numerical experiments (Section 4)**: The two-dimensional molecular potentials (`example1Potential` and `example2Potential`), their quadratic coercivity bounds, and the existence and second-moment integrability of their invariant Boltzmann–Gibbs probability measures are proved formally; stochastic Euler–Maruyama trajectories and neural-network optimizer runs from Section 4 are outside the scope of deductive proof.

## Module Structure

| Paper Section | Equations / Results | Lean Module | Key Declarations |
| --- | --- | --- | --- |
| Sec. 2.1, App. A | Eqs. (2)–(5), Lemma 2 | `Papers.arxiv_2307_00365.Generator` | `gibbsMeasure`, `langevinGenerator`, `integral_neg_langevinGenerator_mul_self`, `integral_sq_langevinGenerator_eq`, `ou_bochner_hessian_witness` |
| Sec. 2.1–2.2, App. A | Eqs. (6)–(8), Lemma 1 | `Papers.arxiv_2307_00365.TransferOperator` | `transferCLM`, `isSelfAdjoint_transferCLM`, `transferEnergy_lp_eq_inner_sub`, `eigenvalue_le_one`, `hasSum_transferCLM_pow_sub_mean`, `hasSum_transferEnergy_eq` |
| Sec. 2.1, 2.3 | Weighted Sobolev space $H^1(\mu)$ | `Papers.arxiv_2307_00365.WeightedSobolev` | `WeightedH1`, `WeightedH1.incl`, `WeightedH1.denseRange_incl`, `WeightedH1.dirichletForm_ofSmooth_eq`, `WeightedH1.eq_zero_of_dirichletEnergy_eq_zero` |
| Sec. 2.2–2.3 | Eqs. (9)–(10), (14)–(18), Thms. 1–2, Prop. 1 | `Papers.arxiv_2307_00365.VariationalCV` | `exists_generator_spectral_sequence`, `variational_form_generator`, `variational_form_transfer`, `isLeast_slowCVObjective`, `generatorLoss`, `transferLoss` |
| Sec. 2.2 | Eqs. (11)–(13), Prop. 2 | `Papers.arxiv_2307_00365.EffectiveDynamics` | `condLevelMeasure`, `effectiveMeasure`, `effectiveGenerator`, `effectiveGenerator_comp_ae_eq_condExp`, `effective_eigenvalue_ge`, `effective_eigenvalue_le_add_energy`, `effective_eigenvalue_eq_of_eigenmap` |
| Sec. 3–4 | Eqs. (19)–(25), 2D potentials | `Papers.arxiv_2307_00365.Autoencoder` | `aeLoss`, `aeLoss_linear_eq_starProjection`, `timeLaggedAELoss_tendsto_of_ergodic`, `expectedTimeLaggedAELoss_bias_variance`, `isLeast_expectedTimeLaggedAELoss_decoder`, `example1Potential`, `example2Potential` |

## Verification

Check individual modules or the root umbrella with:

```bash
lake build
lake exe axioms --module 'Papers.arxiv_2307_00365'
```
