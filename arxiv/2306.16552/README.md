# Learning Fair Classifiers via Min-Max F-divergence Regularization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Meiyu Zhong and Ravi Tandon, *Learning Fair Classifiers via Min-Max F-divergence Regularization* (`arXiv:2306.16552v1`).

## Source & Attribution

- **Title**: *Learning Fair Classifiers via Min-Max F-divergence Regularization*
- **Author(s)**: Meiyu Zhong, Ravi Tandon
- **Copyright**: Copyright © 2023 Meiyu Zhong, Ravi Tandon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.16552 (`arXiv:2306.16552v1`); arXiv cs.LG (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all theoretical definitions, propositions, equations, variational bounds, min-max training objectives, divergence estimators, and fairness–accuracy tradeoff results in `arXiv:2306.16552v1` (Sections II, III, IV-A, Figures 1–2(a), Table I, Algorithm 1, and Appendix A). All theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

Empirical neural-network experiments on benchmark datasets (COMPAS, Adult, Law School, CelebA, Moon) in Sections IV-B/C and Appendices B–C report experimental training measurements rather than mathematical theorems and are not formalized.

## Section-to-Module Mapping

| Source Location (`arXiv:2306.16552v1`) | Lean 4 Module | Key Formalized Results |
|:--- |:--- |:--- |
| Section II, Eq. (1), Def. 1, Table I | `Papers/arxiv_2306_16552/ClassifierAndFDivergence.lean` | Randomized & thresholded classifiers (`IsProbClassifier`, `thresholdClassifier`), group-conditional prediction laws (`condPredMeasure`, `condLabelPredMeasure`), Bochner integral representation for $F$-divergences (`fDiv_eq_ofReal_integral_of_lsc`), and KL, $\chi^2$, Squared Hellinger, and Total Variation generators (`klGen`, `chiSqGen`, `sqHellingerGen`, `tvGen`). |
| Section II, Defs. 2–3, Eqs. (2)–(3), Appendices B–C | `Papers/arxiv_2306_16552/GroupFairness.lean` | Demographic Parity (`HasDemographicParity`, `deltaDP`) and Equalized Odds (`HasEqualizedOdds`, `deltaEO`), exact Total-Variation bridges for binary sensitive groups (`deltaDP_bool_eq_tvDist`, `deltaDP_eq_sum_half_tvDist`), multi-group generalizations (`HasDemographicParityMulti`, `deltaDPMulti`), groupwise TPR/FPR decompositions (`hasEqualizedOdds_iff_tpr_fpr`, `deltaEO_eq_sum_tpr_fpr`), and convexity under classifier mixtures (`deltaDP_sum_le`, `deltaEO_sum_le`). |
| Section III, Eqs. (5)–(6) | `Papers/arxiv_2306_16552/VariationalFormulation.lean` | Fenchel conjugate on $[0, \infty)$ (`fenchelConjNonneg`) with closed forms for $\chi^2$ (`fenchelConjNonneg_sub_one_sq`), KL (`fenchelConjNonneg_mul_log`), and Squared Hellinger (`fenchelConjNonneg_sqHellingerGen_of_lt_one`), general variational identity $D_f(P \parallel Q) = \sup_T (\mathbb{E}_P[T] - \mathbb{E}_Q[f^*(T)])$ (`iSup_ofReal_varDivObj_eq_fDiv`, `sSup_varDivObj_eq_toReal_fDiv`, and subgradient attainment `varDivObj_eq_toReal_fDiv_of_subgrad`, Eq. 5), and parametric lower bound $D_f^{(w)}(P \parallel Q) \le D_f(P \parallel Q)$ (`iSup_ofReal_varDivObj_le_fDiv`, Eq. 6). |
| Section III, Eq. (4), Eqs. (7)–(10), Fig. 1, Alg. 1, Appendix A | `Papers/arxiv_2306_16552/MinMaxTraining.lean` | Empirical estimator $\hat{D}_f^{(w)}$ (`empVarDivEst`, Eqs. 7–8) and population consistency (`integral_empVarDivEst_eq_varDivObj`), regularized objective **OPT** (`fairRegObj`, Eq. 4) and specializations (`fairRegObjDP`, `fairRegObjEO`), **MIN-MAX-OPT** (`minMaxSurrogateObj`), alternating optimization step inequalities (`minMaxSurrogateObj_le_of_step1`, `minMaxSurrogateObj_step2_le_of_le`, Alg. 1 & Fig. 1), SELU and sigmoid activations (`selu`, `sigmoid`), and CON/DRE estimators (`conDivEst`, `dreDivEst`, Eqs. 9–10). |
| Section IV-A, Def. 4, Prop. 1, Eq. (8), Fig. 2(a) | `Papers/arxiv_2306_16552/FairnessAccuracyTradeoff.lean` | Classifier accuracy (`classifierAcc`) and affine linearity (`classifierAcc_sum`, Eq. 8), DP/EO achievability (`IsAchievableDP`, `IsAchievableEO`, Def. 4), convex-hull achievability (`isAchievableDP_sum`, `isAchievableEO_sum`, `convexHull_subset_faRocDP`, `convexHull_subset_faRocEO`, Prop. 1), FA-ROC frontier (`faRocFrontier`, `monotoneOn_faRocFrontier`, `concaveOn_faRocFrontier`), `faAuc`, `lowBiasFaAuc`, low-bias masking identity (`faAuc_eq_weighted_lowBiasFaAuc`), and exact benchmark witness (`exists_bool_faRoc_and_auc_witness`). |

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2306_16552'
```
