# Formalization of `arXiv:2303.13905`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical discrepancies identified during the formalization of Sébastien Ott, *"A note on the renormalization group approach to the Central Limit Theorem"* (`arXiv:2303.13905`, compiled from `CLT_via_renorm_grp.tex`; `SOURCE_LICENSE.txt` dated `2023-03-24`, with internal author remarks indicating revisions after the second arXiv version and no separate `arxiv_metadata.json` version pin on disk).

### 1. Non-Compactness of Lyapunov Sublevel Sets in Section 2

- **Location**: Section 2, proof of Corollary 2.2 (`CLT_via_renorm_grp.tex`, lines 279–282).
- **Source statement**: For a fixed measure $\nu \in \mathcal{Q}_2 = \{\mu \in \mathcal{P}_2 : E_\mu(X) = 0,\, E_\mu(X^2) = 1\}$ and $V(\mu) = \mathrm{d}_2(\mu, \gamma)$, the proof defines
  $$D = \{\mu \in \mathcal{Q}_2 : 0 \leq V(\mu) \leq V(\nu)\}$$
  and asserts: *"By items 3, 2 of Theorem 2.1, $D$ is compact."*
- **Note**: Items 2 and 3 of Theorem 2.1 establish continuity of $V$ and boundedness of $D$ in $(\mathcal{Q}_2, \mathrm{d}_2)$ (in fact $\mathrm{d}_2(\mu_1, \mu_2) \leq 2$ globally on $\mathcal{Q}_2$). However, $(\mathcal{Q}_2, \mathrm{d}_2)$—equipped with the topology of weak convergence (`instMetricSpaceQSpaceTwo`)—is neither complete nor proper, so closed and bounded subsets of $\mathcal{Q}_2$ are not necessarily compact. For every non-Gaussian measure $\nu \in \mathcal{Q}_2 \setminus \{\gamma\}$, the sublevel set $D$ fails to be compact. (Only in the trivial case $\nu = \gamma$ is $D = \{\gamma\}$ a compact singleton.)
- **Formal Lean counterexample (`Papers/arxiv_2303_13905/LyapunovProof.lean`)**:
  - For any `ν : QSpace 2` satisfying `ν ≠ stdGaussianQ 2 (by norm_num)`, set `α := min 1 (lyapunovV ν) ∈ (0, 1]` and consider the sequence
    $$\mu_n = (1 - \alpha)\gamma + \alpha \Big(\big(1 - R_n^{-2}\big)\delta_0 + \frac{1}{2 R_n^2}\delta_{-R_n} + \frac{1}{2 R_n^2}\delta_{R_n}\Big), \qquad R_n = n + 1.$$
  - Each `μ_n = tailEscapeQTwo α (n + 1) ...` is a genuine probability measure on $\mathbb{R}$ with zero mean, unit second moment, and finite second moment (`tailEscapeQTwo`), and satisfies `lyapunovV (tailEscapeQTwo α (n + 1) ...) ≤ α / 2 ≤ lyapunovV ν` (`lyapunovV_tailEscapeQTwo_le`), so every term belongs to $D$.
  - As $n \to \infty$, `tailEscapeProb α (n + 1) ...` converges weakly in `ProbabilityMeasure ℝ` to `diracLimitProb α ... = (1 - α) γ + α δ_0` (`tendsto_tailEscapeProb_atTop`), which has second moment $1 - \alpha < 1$ and therefore does not belong to `QSpace 2`.
  - Since `QSpace.toProb : QSpace 2 → ProbabilityMeasure ℝ` is a topological embedding (`isEmbedding_toProb 2`) into a Hausdorff space, no subsequence of `(μ_n)` can converge in `QSpace 2`. Theorem `not_isCompact_lyapunovV_levelSet` proves
    `¬ IsCompact {μ : QSpace 2 | 0 ≤ lyapunovV μ ∧ lyapunovV μ ≤ lyapunovV ν}` for every `ν ≠ stdGaussianQ 2`.
- **Amended proof and preserved theorem**: The statement of Corollary 2.2 itself remains valid. In `Papers/arxiv_2303_13905/LyapunovProof.lean`, compactness of the full sublevel set $D$ is replaced by compactness of the orbit closure `closure (Set.range (fun n : ℕ ↦ renormQTwo^[n] ν))` in `QSpace 2` (`isCompact_closure_renormQTwo_iterate`), established via Chebyshev tightness, Prokhorov's theorem, and uniform integrability of `x ↦ x^2` along the renormalization orbit `(renormQTwo^[n] ν)` (`isUniformlyIntegrable_sq_renormQTwo_iterate`). Applying the Lyapunov subsequence argument to this compact orbit closure proves `tendsto_lyapunovV_renormQTwo_iterate`, `tendsto_renormQTwo_iterate`, and `iIndepFun.tendstoInDistribution_dyadic_sum_of_qSpaceTwo`.

## Source & Attribution

- **Title**: *A note on the renormalization group approach to the Central Limit Theorem*
- **Author(s)**: Sébastien Ott
- **Copyright**: Copyright © 2023 Sébastien Ott (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.13905 (`arXiv:2303.13905v3`); arXiv math.PR (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

*Source record note*: Compiled from `CLT_via_renorm_grp.tex` (whose author footnote describes post-second-version updates on the arXiv; `SOURCE_LICENSE.txt` records `arXiv ID: 2303.13905` and `Publication Date: 2023-03-24`, with no separate `arxiv_metadata.json` version pin on disk).

---

## Scope

All formalizable compiled results across Sections 1–3 and Appendix A of the source preprint are formalized in Lean 4 with zero `sorry`s, using only standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and no imported external axiom pillars:

- **Section 1 & Appendix A** (`d_3` metric on `Q_3`, renormalization operator `T`, moment stability, Gaussian fixed point, `2^{-1/2}` contraction, and the `L^3` Central Limit Theorem for both dyadic iterates and general `N → ∞` normalized sums).
- **Section 2** (`d_2` metrizing weak convergence on `Q_2`, the Lyapunov function `V(ν) = d_2(ν, γ)` and its four properties, a formal counterexample refuting the proof-step claim that sublevel sets `{μ ∈ Q_2 : 0 ≤ V(μ) ≤ V(ν)}` are compact, and a repaired proof of the dyadic `L^2` Central Limit Theorem via uniform integrability of second moments and Prokhorov precompactness along renormalization orbits). See `## Formalization Notes` for the full analysis and counterexample.
- **Section 3** (ideal convolution and `s`-ideal scaling properties, general `ζ`-structured metrics over measurable test-function classes `F : Set (ℝ → E)`, the doubling bound `d(ν ∗ ν, μ ∗ μ) ≤ 2 d(ν, μ)`, renormalization contraction convergence for `s > 2`, and concrete instantiations on both the bounded complex Fourier metrics `d_s` for `2 < s ≤ 3` and the unbounded smooth real-valued Zolotarev metrics `ζ_s` for `2 < s ≤ 3`, including `s = 5/2` and `s = 3`).

*Informal remarks and notation slips*:
- The closing prose remarks in Section 3 (discussing Bessaga's converse to the Banach fixed point theorem and asking whether `Q_2` can be exhausted by an increasing sequence of metric subspaces `Q_2^(n)`) are informal speculation rather than theorems of the preprint and are not formalized.
- In equation (9) of Section 1.3, `d_3([ν]_λ, [ν]_λ) ≤ λ^3 d_3(ν, μ)` contains a typographical repetition of `[ν]_λ` in the second argument for `[μ]_λ`; `fourierDist_scaleMeasure_le` proves the intended scaling inequality `d_r([μ]_λ, [ν]_λ) ≤ |λ|^r d_r(μ, ν)`.
- In equation (10) of Corollary 2.2, `2^{-n/2} \sum_{k=0}^{2^n} X_i` has minor typographical slips in the lower summation limit and summand subscript; `iIndepFun.tendstoInDistribution_dyadic_sum_of_qSpaceTwo` formalizes the intended `2^n`-term normalized sum `2^{-n/2} ∑_{k < 2^n} X_k`.

---

## Module Architecture and Source Mapping

| Module | Source Coverage | Key Declarations (`Papers.arxiv_2303_13905.*`) |
|:--- |:--- |:--- |
| [`FourierMetric.lean`](Papers/arxiv_2303_13905/FourierMetric.lean) | Section 1.1 (Lemma 1.1), Appendix A, Section 2 (`Q_2`, `d_2`) | `QSpace`, `stdGaussian`, `stdGaussianQ`, `fourierEDist`, `fourierDist`, `fourierDist_three_le`, `fourierEDist_three_lt_top`, `fourierDist_three_triangle`, `fourierDist_three_eq_zero_iff`, `tendsto_of_tendsto_fourierDist_three`, `fourierDist_two_le_two`, `tendsto_iff_tendsto_fourierDist_two`, `instMetricSpaceQSpaceTwo` |
| [`RenormalizationGroup.lean`](Papers/arxiv_2303_13905/RenormalizationGroup.lean) | Section 1.2 (Lemma 1.2, Equations (4)–(5)), Section 1.3 (Theorem 1.3, Corollary 1.4, Equation (9)) | `scaleMeasure`, `scaleProb`, `renormMeasure`, `renormProb`, `renormQTwo`, `renormQThree`, `renormQThree_integral_abs_pow_three_le`, `renormMeasure_stdGaussian`, `renormQThree_stdGaussian`, `renormMeasure_iterate_eq`, `iIndepFun.hasLaw_dyadic_sum_renorm`, `fourierDist_three_renorm_le`, `fourierDist_three_iterate_stdGaussian_le`, `fourierDist_three_conv_le`, `fourierDist_scaleMeasure_le`, `fourierDist_three_normalized_sum_le`, `tendsto_renormQThree_iterate`, `tendsto_normalized_convolutionPower`, `iIndepFun.tendstoInDistribution_normalized_sum_of_qSpaceThree` |
| [`LyapunovProof.lean`](Papers/arxiv_2303_13905/LyapunovProof.lean) | Section 2 (Theorem 2.1, Corollary 2.2 counterexample and repair) | `lyapunovV`, `lyapunovV_stdGaussian`, `lyapunovV_pos_of_ne`, `continuous_lyapunovV`, `lyapunovV_bounded_level_sets`, `tendsto_charFun_sub_quad_div_sq_zero`, `lyapunovV_renorm_lt`, `tailEscapeProb`, `tailEscapeQTwo`, `not_isCompact_lyapunovV_levelSet`, `isUniformlyIntegrable_sq_renormQTwo_iterate`, `isCompact_closure_renormQTwo_iterate`, `tendsto_lyapunovV_renormQTwo_iterate`, `tendsto_renormQTwo_iterate`, `iIndepFun.tendstoInDistribution_dyadic_sum_of_qSpaceTwo` |
| [`IdealMetrics.lean`](Papers/arxiv_2303_13905/IdealMetrics.lean) | Section 3 (Equations (11)–(13), doubling and contraction convergence) | `idealConvProb`, `idealScaleProb`, `idealRenormProb`, `zetaEDist`, `zetaDist`, `IsIdealConvolution`, `IsIdealConvolutionOn`, `IsIdealScaling`, `IsIdealScalingOn`, `IsSIdeal`, `IsSIdealOn`, `zetaEDist_conv_le_of_translate_on`, `zetaDist_conv_self_le`, `ZetaMetric`, `IsWeaklyFiner`, `ZetaMetric.dist_idealRenormProb_le`, `ZetaMetric.tendsto_iterate_idealRenormProb`, `ZetaMetric.tendsto_iterate_idealRenormProb_on`, `fourierZetaMetric`, `fourierZetaMetricFiveHalves`, `fourierZetaMetricThree`, `isWeaklyFiner_fourierZetaMetric`, `tendsto_iterate_idealRenormProb_fourierDist` |
| [`ZolotarevMetric.lean`](Papers/arxiv_2303_13905/ZolotarevMetric.lean) | Section 3 (unbounded smooth Zolotarev `ζ_s` instantiation for `2 < s ≤ 3`) | `zolotarevTestSet`, `zolotarevEDist`, `zolotarevDist`, `zolotarevRemainder`, `abs_zolotarevRemainder_le`, `zolotarevEDist_le_moment`, `isIdealConvolutionOn_zolotarev`, `isSIdealOn_zolotarev`, `zolotarevZetaMetric`, `isWeaklyFiner_zolotarev`, `tendsto_iterate_idealRenormProb_zolotarev`, `zolotarevZetaMetricFiveHalves`, `zolotarevZetaMetricThree`, `nonvacuous_zolotarevZetaMetric_rademacher` |
| [`NonVacuity.lean`](Papers/arxiv_2303_13905/NonVacuity.lean) | Non-degeneracy and sharpness benchmarks across Sections 1–3 | `rademacherQThree`, `rademacherQTwo`, `rademacherQFiveHalves`, `rademacherProductProb`, `rademacherCoord`, `nonvacuous_lemma_one_one_and_stability`, `nonvacuous_contraction_and_clt_rademacher`, `nonvacuous_qSpaceTwo_metric_rademacher`, `nonvacuous_fourierZetaMetricThree_rademacher`, `nonvacuous_fourierZetaMetricFiveHalves_rademacher`, `no_qSpace_dirac_zero`, `no_qSpace_dirac_one`, `fourierEDist_dirac_one_stdGaussian_eq_top`, `fourierEDist_dirac_zero_stdGaussian_eq_top` |

---

## Non-Vacuity and Benchmark Verification

Every space, metric structure, and limit theorem is exercised on concrete non-Gaussian inhabitants in [`NonVacuity.lean`](Papers/arxiv_2303_13905/NonVacuity.lean) and [`ZolotarevMetric.lean`](Papers/arxiv_2303_13905/ZolotarevMetric.lean):

- **Symmetric Rademacher witnesses**: `rademacherQThree`, `rademacherQTwo`, and `rademacherQFiveHalves` inhabit `QSpace 3`, `QSpace 2`, and `QSpace (5 / 2)` with positive Fourier distance to `stdGaussian`, strict single-step displacement under `renormQThree`, and third moment `1`.
- **Infinite-product i.i.d. process**: `(rademacherProductProb, rademacherCoord)` instantiates the full hypothesis bundle of the `L^3` Central Limit Theorem (`nonvacuous_contraction_and_clt_rademacher`) with explicit `O(2^{-n/2})` and `O(N^{-1/2})` convergence rates.
- **`ζ`-metric instantiations**: `nonvacuous_fourierZetaMetricThree_rademacher` and `nonvacuous_fourierZetaMetricFiveHalves_rademacher` verify joint satisfiability of `ZetaMetric ℂ`, `IsIdealConvolution`, `IsSIdeal`, `IsWeaklyFiner`, and contraction convergence for `d_s` (`s = 3`, `s = 5 / 2`), while `nonvacuous_zolotarevZetaMetric_rademacher` verifies joint satisfiability of `ZetaMetric ℝ`, `IsIdealConvolutionOn`, `IsSIdealOn`, `IsWeaklyFiner`, and contraction convergence for Zolotarev's unbounded smooth `ζ_s` (`2 < s ≤ 3`).
- **Sharpness outside `Q_r`**: `no_qSpace_dirac_zero`, `no_qSpace_dirac_one`, `fourierEDist_dirac_one_stdGaussian_eq_top` (`s > 1`), and `fourierEDist_dirac_zero_stdGaussian_eq_top` (`s > 2`) show that violating either the zero-mean or unit-variance constraint excludes a distribution from `QSpace r` and forces `fourierEDist s · stdGaussian = ⊤`.
