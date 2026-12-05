# Power of Standard Information for $L_\infty$ Periodic Approximation (`arXiv:2304.14748`)

## Source & Attribution

- **Title**: *On the power of standard information for tractability for $L_\infty$ approximation of periodic functions in the worst case setting*
- **Author(s)**: Jiaxin Geng, Heping Wang
- **Copyright**: Copyright © 2023 Jiaxin Geng, Heping Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.14748 (`arXiv:2304.14748`); arXiv math.NA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete Lean 4 formalization of `arXiv:2304.14748` (publication date `2023-04-28`, `main.tex`), all inside `namespace Papers.arxiv_2304_14748` and exported by [Papers/arxiv_2304_14748.lean](Papers/arxiv_2304_14748/).

The paper proves that for worst-case $L_\infty$ approximation $\mathrm{APP} = \{\mathrm{APP}_{\infty, d}\}_{d \ge 1}$ from a multivariate periodic reproducing kernel Hilbert space $H^\omega(\mathbb{T}^d)$ into $C(\mathbb{T}^d)$:
1. Standard information $\Lambda^{\mathrm{std}}$ (point evaluations) is polynomially comparable to general linear information $\Lambda^{\mathrm{all}}$: $g_{c_1 m}(\mathrm{APP}_{\infty, d}) \le c_2 a_{m+1}(\mathrm{APP}_{\infty, d})$ and $n^\star(\varepsilon, d; \Lambda^{\mathrm{std}}) \le 2 c_1 n^\star(\varepsilon / c_2, d; \Lambda^{\mathrm{all}})$.
2. All twelve algebraic and exponential tractability notions (`ALG`/`EXP` $\times$ `SPT`, `PT`, `QPT`, `WT`, `(s, t)-WT`, `UWT`) and both `SPT` exponents coincide between $\Lambda^{\mathrm{all}}$ and $\Lambda^{\mathrm{std}}$ under both absolute (`abs`) and normalized (`nor`) error criteria, with two-sided bounds on the `ALG-QPT` and `EXP-QPT` exponents.
3. For both weighted Korobov spaces $H(K_{d, \mathbf{r}, \mathbf{g}})$ (Subsection 5.1, including Remark 5.3 on Kuo–Wasilkowski–Woźniakowski spaces) and exponential-weight Korobov spaces $H(K_{d, \mathbf{a}, \mathbf{b}})$ (Subsection 5.2), average-case $L_2$ tractability for $\Lambda^{\mathrm{all}}$ and worst-case $L_\infty$ tractability for $\Lambda^{\mathrm{all}}$ and $\Lambda^{\mathrm{std}}$ obey the exact parameter characterizations in Theorems 5.1–5.2 and 5.4–5.8.

## Scope & Source Correspondence

- In `main.tex`, Theorems 5.1 and 5.2 label their sub-items `1, 2, 4, 5, 6, 7` (skipping item number `3`); `thm5_1_korobov_avg` and `thm5_2_korobov_worst` match those six numbered assertions faithfully.
- Three typographical/mathematical issues in `arXiv:2304.14748` (`main.tex:394`, `main.tex:421`, and `main.tex:1490`) are resolved in `Defs.lean` and `WeightedKorobov.lean`, with verified genuine-carrier counterexamples in `ErrataExamples.lean` and full details in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Source Coverage | Key Declarations |
| --- | --- | --- |
| [Papers/arxiv_2304_14748.lean](Papers/arxiv_2304_14748/) | Root export | Re-exports all 19 leaf modules under `Papers.arxiv_2304_14748` |
| [Defs.lean](Papers/arxiv_2304_14748/Defs.lean) | §2.1 (Eqs. (2.1)–(2.6)) | `kernelSupNorm`, `rkhs_integral_diag_le`, `InfoClass`, `minWorstCaseErr`, `samplingNumber`, `initialErr`, `approxNumber`, `minWorstCaseErr_all_eq_approxNumber`, `SingularSystem`, `christoffelSup_eq_nikolskii` |
| [TractabilityDefs.lean](Papers/arxiv_2304_14748/TractabilityDefs.lean) | §2.2–§2.3 (Eqs. (2.9), (2.11)–(2.15)) | `PeriodicSobolevSpace`, `periodicEmbeddingInfty`, `periodicEmbeddingL2`, `ErrorCriterion`, `infoComplexity`, `IsAlgSPT`..`IsAlgUWT`, `IsExpSPT`..`IsExpUWT`, tractability exponents |
| [PeriodicApprox.lean](Papers/arxiv_2304_14748/PeriodicApprox.lean) | §2.2 (`[CKS, Thm 3.4]`) | `periodicModeEquiv`, `periodicEigenvalue`, `kernelSupNorm_periodicSobolevSpace`, `periodicSingularSystem`, `christoffelSup_periodicSingularSystem`, `minWorstCaseErr_all_periodicEmbeddingInfty`, `initialErr_periodicEmbeddingInfty` |
| [TractabilityEquiv.lean](Papers/arxiv_2304_14748/TractabilityEquiv.lean) | §2.3 & §4 (Thms 2.4, 4.1–4.5, Rem 4.3) | `thm4_1_algPT_iff`, `thm4_1_algSPT_iff`, `thm4_1_algSPTExponent_eq`, `thm4_2_expQPT_iff`, `remark4_3_*`, `thm4_4_expSTWT_iff`, `thm4_5_expUWT_iff`, `thm2_4_tractability_equivalences` |
| [MainBoundsCore.lean](Papers/arxiv_2304_14748/MainBoundsCore.lean) | §3 (Lems 3.1–3.3) | `rkhsProj`, `rkhsEmbeddingCont`, `lemma3_3_dyadic_tail_bound`, `lemma3_1_and_3_2_twoBlock_subsampling`, `lemma3_1_and_3_2_tail_sampling_bound` |
| [MainBounds.lean](Papers/arxiv_2304_14748/MainBounds.lean) | §2.4 & §3 (Thms 2.1–2.4) | `thm2_1_samplingNumber_rkhs_le`, `thm2_2_samplingNumber_periodic_le`, `thm2_3_infoComplexity_std_le`, `thm2_4_periodic_tractability` |
| [AverageCaseEquiv.lean](Papers/arxiv_2304_14748/AverageCaseEquiv.lean) | §5 (`main.tex:1278-1344`) | `periodicGaussianMeasure`, `avgCase_cov_kernel_eigenpair`, `avgCase_initialErr_eq`, `avgCase_minErr_eq_worstCase_all`, `avgCase_infoComplexity_eq`, `avgCase_tractability_iff_worstCase_all` |
| [ProductTractabilityCore.lean](Papers/arxiv_2304_14748/ProductTractabilityCore.lean) | §5.1–§5.2 core | `logPlus`, `prodWorstAll`, `product_infoComplexity_le_of_rpow_trace`, `product_algSPT_pt_iff` |
| [ProductTractabilityLower.lean](Papers/arxiv_2304_14748/ProductTractabilityLower.lean) | §5.1–§5.2 lower bounds | `product_nWorstAll_gt_half_card_of_finset`, `product_entropy_lower_bound`, `initialErr_sq_le_exp_sum_g`, `product_algPT_nor_liminf_gt_one` |
| [ProductTractability.lean](Papers/arxiv_2304_14748/ProductTractability.lean) | §5.1 product tractability | `product_algQPT_nor_iff`, `product_algSPT_pt_iff`, `product_algUWT_iff`, `product_algSTWT_gt_one`, `product_algWT_iff`, `product_algSTWT_lt_one_iff` |
| [KorobovSpaces.lean](Papers/arxiv_2304_14748/KorobovSpaces.lean) | §5.1 (Eqs. (5.2)–(5.3), Rem 5.3) | `IsKorobovParams`, `korobovWeight`, `KorobovSpace`, `tsum_korobovWeight_inv_sq`, `korobovKernel_eq_prod`, `kwwKorobovWeight`, `KwwKorobovSpace` |
| [WeightedKorobov.lean](Papers/arxiv_2304_14748/WeightedKorobov.lean) | §5.1 (Thms 5.1–5.2, Rem 5.3) | `thm5_1_korobov_avg`, `thm5_2_korobov_worst`, `remark5_4_kwwKorobov_algSPT_pt_iff`, `remark5_4_kwwKorobov_tractability_all_iff_std` |
| [ExpKorobovSpaces.lean](Papers/arxiv_2304_14748/ExpKorobovSpaces.lean) | §5.2 (Eq. (5.4)) | `IsExpKorobovParams`, `expKorobovWeight`, `ExpKorobovSpace`, `tsum_expKorobovWeight_inv_sq`, `expKorobovKernel_eq_prod`, `expKorobovWorstAll` |
| [ExpKorobovBounds.lean](Papers/arxiv_2304_14748/ExpKorobovBounds.lean) | §5.2 complexity bounds | `infoComplexity_le_of_rpow_trace`, `expKorobovWorstAll_nor_le_abs`, `expKorobov_nWorstAll_gt_half_card_of_finset`, `expKorobov_box_upper_bound` |
| [ExpKorobovExpBounds.lean](Papers/arxiv_2304_14748/ExpKorobovExpBounds.lean) | §5.2 (Thms 5.4(1), 5.6(1)) | `expKorobov_nWorstAll_nor_gt_half_card_of_cube`, `expKorobov_nWorstAll_nor_gt_half_card_of_box`, `expKorobov_expSPT_pt_iff` |
| [ExpKorobovExpUWT.lean](Papers/arxiv_2304_14748/ExpKorobovExpUWT.lean) | §5.2 (Thms 5.6(2–3), 5.8(1–2)) | `expKorobov_expUWT_iff`, `expKorobov_expSTWT_gt_one` |
| [ExpKorobovExpWT.lean](Papers/arxiv_2304_14748/ExpKorobovExpWT.lean) | §5.2 (Thms 5.4(2), 5.6(4–7), 5.8(3–5)) | `expKorobov_expSTWT_s_ge_one_t_one_of_tendsto`, `expKorobov_expSTWT_lt_one_s_le_one_t_iff`, `expKorobov_expSTWT_one_lt_one_of_tendsto`, `expKorobov_expSTWT_one_lt_one_case2_contra`, `expKorobov_expSTWT_gt_one_lt_one_of_tendsto` |
| [ExponentialKorobov.lean](Papers/arxiv_2304_14748/ExponentialKorobov.lean) | §5.2 (Thms 5.4–5.8) | `thm5_3_expKorobov_worst`, `thm5_4_expKorobov_avg_alg`, `thm5_5_expKorobov_avg_exp`, `thm5_6_expKorobov_worst_alg`, `thm5_7_expKorobov_worst_exp` |
| [ErrataExamples.lean](Papers/arxiv_2304_14748/ErrataExamples.lean) | §2.1 & §5.1 issues | `erratum_initialErr_zero_counterexample`, `erratum_trace_kernelSupNorm_sq_counterexample`, `erratum_thm5_2_part4_counterexample` |

## Formalization Notes

The compiled preprint `main.tex` (`arXiv:2304.14748`, published `2023-04-28`) contains three typographical/boundary issues identified during formalization. Each is resolved cleanly in the Lean 4 statements and demonstrated by a compiling genuine-carrier counterexample in [ErrataExamples.lean](Papers/arxiv_2304_14748/ErrataExamples.lean).

1. **Free index $n$ in initial error definition (`main.tex:394`, Subsection 2.1)**
   - *Printed claim*: Subsection 2.1 writes $e(0, S_d) := e(n, S_d; \Lambda)$ with $n$ instead of $0$ on the right-hand side, directly before the displayed formula $e(0, S_d) = \sup_{\|f\|_{H(K_d)} \le 1} \|S_d f\|_{C(D)}$.
   - *Mathematical issue*: For $n \ge 1$, $e(n, S_d; \Lambda)$ can be strictly smaller than $e(0, S_d; \Lambda) = \sup_{\|f\| \le 1} \|S_d f\|$.
   - *Counterexample & resolution*: In [ErrataExamples.lean](Papers/arxiv_2304_14748/ErrataExamples.lean), `erratum_initialErr_zero_counterexample` proves that on the genuine weighted Korobov space `KorobovSpace 1 (fun _ ↦ 1) (fun _ ↦ 1)` over `UnitAddTorus (Fin 1)`, $e(1, S_1; \Lambda^{\mathrm{all}}) < e(0, S_1; \Lambda^{\mathrm{all}}) = e(0, S_1)$ while `minWorstCaseErr_zero_eq_initialErr` (`Defs.lean`) establishes $e(0, S_d; \Lambda) = \mathrm{initialErr}\ S_d$ for all $\Lambda$. The formalization defines `initialErr` (`Defs.lean`) using $n = 0$.

2. **Omitted square on $\|K_d\|_\infty$ in the trace bound (`main.tex:421`, Subsection 2.1)**
   - *Printed claim*: Subsection 2.1 states $\mathrm{Tr}(K_d) = \int_D K_d(x, x)\,d\varrho_d(x) \le \|K_d\|_\infty$ for $\|K_d\|_\infty := \sup_{x \in D} K_d(x, x)^{1/2} < \infty$.
   - *Mathematical issue*: Since $K_d(x, x) \le \|K_d\|_\infty^2$ and $\varrho_d$ is a probability measure, the sharp bound is $\mathrm{Tr}(K_d) \le \|K_d\|_\infty^2$. Whenever $\mathrm{Tr}(K_d) > 1$ (e.g., whenever $\|K_d\|_\infty > 1$ on a shift-invariant torus RKHS), $\|K_d\|_\infty = \sqrt{\mathrm{Tr}(K_d)} < \mathrm{Tr}(K_d)$.
   - *Counterexample & resolution*: In [Defs.lean](Papers/arxiv_2304_14748/Defs.lean), `rkhs_integral_diag_le` proves $\int_D \operatorname{Re} K(x, x)\,d\varrho(x) \le \|K\|_\infty^2$. In [ErrataExamples.lean](Papers/arxiv_2304_14748/ErrataExamples.lean), `erratum_trace_kernelSupNorm_sq_counterexample` proves that `KorobovSpace 1 (fun _ ↦ 1) (fun _ ↦ 1)` on `UnitAddTorus (Fin 1)` with Haar probability measure has a continuous kernel with $\mathrm{Tr}(K_1) \ge 3$ and $\|K_1\|_\infty = \sqrt{\mathrm{Tr}(K_1)} < \mathrm{Tr}(K_1) \le \|K_1\|_\infty^2$.

3. **Strict $> 1$ instead of $\ge 1$ in Theorem 5.2, Part 4 (`main.tex:1490`, Subsection 5.1)**
   - *Printed claim*: Theorem 5.2(4) (`main.tex:1490`) characterizes algebraic uniform weak tractability (`ALG-UWT`) for worst-case $L_\infty$ approximation on $H(K_{d, \mathbf{r}, \mathbf{g}})$ by $\liminf_{j \to \infty} \frac{\ln(1/g_j)}{\ln j} > 1$, omitting the boundary $= 1$ that appears in the companion average-case Theorem 5.1(4) (`main.tex:1445-1447`).
   - *Mathematical issue*: By Section 5's equivalence between average-case $L_2$ ($\Lambda^{\mathrm{all}}$) and worst-case $L_\infty$ ($\Lambda^{\mathrm{all}}$) and Theorem 2.4 ($\Lambda^{\mathrm{all}}$ vs. $\Lambda^{\mathrm{std}}$), `ALG-UWT` holds iff $\liminf_{j \to \infty} \frac{\ln(1/g_j)}{\ln j} \ge 1$.
   - *Counterexample & resolution*: In [WeightedKorobov.lean](Papers/arxiv_2304_14748/WeightedKorobov.lean), `thm5_2_korobov_worst` proves the sharp $\ge 1$ characterization for both $\Lambda^{\mathrm{all}}$ and $\Lambda^{\mathrm{std}}$ under both `abs` and `nor`. In [ErrataExamples.lean](Papers/arxiv_2304_14748/ErrataExamples.lean), `erratum_thm5_2_part4_counterexample` verifies that `rEx j = 1` and `gEx j = 1 / (j + 1)` satisfy all `IsKorobovParams` hypotheses and have $\liminf_{j \to \infty} \frac{\ln(1/g_j)}{\ln j} = 1$, yet `KorobovSpace d rEx gEx` is algebraically uniformly weakly tractable (`IsAlgUWT`) for both $\Lambda^{\mathrm{all}}$ and $\Lambda^{\mathrm{std}}$ under both `abs` and `nor`.
