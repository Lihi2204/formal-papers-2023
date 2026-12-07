# Formalization of `arxiv-2303.05406`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Title:** Linear rates of asymptotic regularity for Halpern-type iterations
**Authors:** Horațiu Cheval and Laurențiu Leuștean
**Source:** `main.tex` (`arXiv:2303.05406v3`; published in *Mathematics of Computation*, 2024, https://doi.org/10.1090/mcom/3991)
**Umbrella module:** `Papers.arxiv_2303_05406`

## Source & Attribution

- **Title**: *Linear rates of asymptotic regularity for Halpern-type iterations*
- **Author(s)**: Horaţiu Cheval, Laurenţiu Leuştean
- **Copyright**: Copyright © 2023 Horaţiu Cheval, Laurenţiu Leuştean (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.05406 (`arXiv:2303.05406v3`); *Mathematics of Computation* (2024), DOI: https://doi.org/10.1090/mcom/3991
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package provides a complete, `sorry`-free Lean 4 formalization of every definition, lemma,
proposition, corollary, and application in Cheval & Leuștean (`arXiv:2303.05406v3`), built directly
on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, with all paper declarations strictly
isolated inside `namespace Papers.arxiv_2303_05406`.

## Formalization Notes

- **Ambient domain vs. subset $C$ in Sections 3.4 and 3.5 (`Papers.arxiv_2303_05406.ProximalPoint`)**:
  In Sections 3.4 and 3.5 (equations (23) and (29), `main.tex` lines 358 and 479), the source
  manuscript writes $x, u \in C$ for the initial point and anchor, whereas the operator families
  $(T_n : X \to X)$ and $A : X \to 2^X$ are defined on the ambient space $X$. In
  `Papers.arxiv_2303_05406.ProximalPoint`, the corresponding sequences and rate theorems are
  formalized for arbitrary $x, u \in X$, which strictly generalizes $x, u \in C$ (and any convex
  subset $C \subseteq X$ is likewise covered directly via `Metric.WHyperbolicSpace.subtype`).

## Shared `PaperLib` Infrastructure Reused

| Module | Mathematical Content |
| :--- | :--- |
| `PaperLib.Analysis.FormalizedPaper.SabachShtern` | `IsConvergenceRate`, rate-extraction lemmas, Sabach--Shtern recurrence (`sabach_shtern_le`, `sabach_shtern_le_of_eq`), tight positive witness, and sharpness counterexamples for $N \ge 2$ and $J \ge N$ |
| `PaperLib.Geometry.Metric.ConicalBicombing.Hyperbolic` | `Metric.WHyperbolicSpace`, 4-axiom constructor `ofAxioms`, `(W1)` distance convexity, heterogeneous convex combination bound `dist_conical_hetero`, canonical models (`ofNormedSpace`, `ofBusemannSpace`, `ofCATZeroSpace`, `subtype`), and `AddCircle` obstruction |
| `PaperLib.Geometry.Metric.FirmlyNonexpansive` | `Metric.IsAsymptoticallyRegular`, `Metric.IsMapAsymptoticallyRegular`, `Metric.IsFamilyAsymptoticallyRegular`, `Metric.IsP2`, `Metric.IsConditionC1`, `Metric.IsJointlyP2`, `Metric.WHyperbolicSpace.IsFirmlyNonexpansive`, `Metric.WHyperbolicSpace.IsJointlyFirmlyNonexpansive`, $\mathrm{CAT}(0)$ and Hilbert characterizations, and nontrivial separation witnesses |
| `PaperLib.Optimization.MonotoneOperator.JointResolvent` | Joint $(P_2)$, joint firm nonexpansiveness, condition `(C1)`, $1$-Lipschitzness, and common fixed-point characterization for resolvent families $(J_{\gamma_i A})$ of maximally monotone operators on real Hilbert spaces |
| `PaperLib.Geometry.Metric.JostResolvent` | Full theory of Jost's resolvent $J_{\gamma f}$ on complete $\mathrm{CAT}(0)$ metric spaces: affine lower bounds via nested convex intersection, global existence & uniqueness, fixed points = minimizers, geodesic resolvent identity, joint $(P_2)$, joint firm nonexpansiveness, condition `(C1)`, and sharpness witnesses |
| `PaperLib.Optimization.MonotoneOperator.Halpern` | `MonotoneOperator.halpernIter` and Lieder's exact $O(1 / (n + 1))$ Hilbert-space rate `MonotoneOperator.norm_sub_halpernIter_le` |

## Paper Modules (`Papers/arxiv_2303_05406/`, `namespace Papers.arxiv_2303_05406`)

| Source Section / Results | Module | Main Declarations |
| :--- | :--- | :--- |
| Section 1 (Lemma 1.1), Section 2 (Proposition 2.1, eqs. (3)–(4)), iteration definitions (eqs. (5), (10), (20)) | `Papers.arxiv_2303_05406.Preliminaries` | `sabachShtern_le`, `wHyperbolic_dist_left`, `wHyperbolic_dist_right`, `wHyperbolic_dist_hetero`, `halpernSeq`, `samSeq`, `samSeq_const_eq_halpernSeq`, `altIterSeq`, `samSeq_param_mem_Icc`, `samParam_sabach_shtern_div`, `samParam_apply_le_div`, `rates_of_sam_hyperbolic_bounds` |
| Section 3.1 (Proposition 3.1, eqs. (6)–(7)), Section 3.2 (Lemma 3.2, Proposition 3.3, eqs. (17)–(18), Corollary 3.4) | `Papers.arxiv_2303_05406.SAMAndHalpern` | `samSeq_dist_succ_le`, `samSeq_dist_apply_le`, `samSeq_dist_fixedPt_le`, `samSeq_dist_f_apply_le`, `samSeq_dist_succ_le_div`, `samSeq_dist_apply_le_div`, `samSeq_rates`, `halpernSeq_dist_succ_le_div`, `halpernSeq_dist_apply_le_div`, `halpernSeq_rates`, `halpernSeq_shifted_succ_eq`, `halpernSeq_rates_shifted`, `halpernSeq_rates_shifted_of_diam_le`, `halpernSeq_ofNormedSpace_eq_halpernIter`, `norm_sub_halpernSeq_le_lieder`, `halpernSeq_lieder_rate`, `dist_halpernSeq_le_lieder_subtype`, `halpernSeq_lieder_rate_subtype`, `sam_halpern_convex_subset_witness`, `halpernSeq_const_one_not_asymptoticallyRegular_witness` |
| Section 3.3 (Lemma 3.5, linear rates for AIM and Xu's alternative regularization) | `Papers.arxiv_2303_05406.AlternativeMethod` | `altIterSeq_dist_succ_le`, `altIterSeq_dist_apply_le`, `altIterSeq_dist_fixedPt_le`, `altIterSeq_dist_self_f_le`, `altIterSeq_dist_succ_le_div`, `altIterSeq_dist_apply_le_div`, `altIterSeq_rates`, `altIterSeq_const_rates`, `altIterSeq_convex_subset_witness`, `altIterSeq_const_one_not_asymptoticallyRegular_witness` |
| Section 3.4 (eq. (23), Lemma 3.6, condition (C1) eq. (24), Lemmas 3.7–3.8, Propositions 3.9–3.10), Section 3.5 (eq. (29)), Section 3.6 (Jost's resolvent on complete $\mathrm{CAT}(0)$ spaces) | `Papers.arxiv_2303_05406.ProximalPoint` | `happaSeq`, `isJointlyP2_isConditionC1`, `isJointlyFirmlyNonexpansive_isJointlyP2`, `isJointlyFirmlyNonexpansive_isConditionC1`, `happaSeq_dist_fixedPt_le`, `happaSeq_dist_succ_le`, `happaSeq_dist_apply_le`, `happaSeq_dist_apply_other_le`, `happaSeq_dist_succ_le_div`, `happaSeq_dist_apply_le_div`, `happaSeq_dist_apply_other_le_div`, `happaSeq_rates`, `hppaSeq`, `hppaSeq_alpha_one_succ`, `hppaSeq_gamma_const_eq_halpernSeq`, `hppaSeq_gamma_const_succ`, `hppaSeq_bounds`, `hppaSeq_rates`, `jostHappaSeq`, `jostHappaSeq_bounds`, `jostHappaSeq_rates`, `exists_hppaSeq_rates_euclidean_two`, `exists_jostHappaSeq_rates_euclidean_two`, `exists_happaSeq_not_asymptoticallyRegular_without_fixedPt` |

## Verification

All modules compile with `warningAsError = true`, `0` `sorry`s, `0` linter errors, and depend
strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
