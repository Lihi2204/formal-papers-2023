# Rates of Asymptotic Regularity of the Tikhonov–Mann Iteration for Families of Mappings

## Formalization Notes

The notes below record three minor statement and proof discrepancies observed while formalizing `main.tex` (*Rates of asymptotic regularity of the Tikhonov-Mann iteration for families of mappings*, Horațiu Cheval, `arXiv:2304.11366v2`).

### 1. Theorem 3.5 (Section 3.1): Asymptotic Regularity vs. $(T_n)$-Asymptotic Regularity

- **Source statement**: Theorem 3.5 concludes that $(x_n)$ is "$(T_n)$-asymptotically regular" with rate $\Sigma(k) = \max\{\sigma(6M(k + 1)\psi_0(k) - 1), \chi(3k + 2) + 1\} + 1$.
- **Note**: Theorem 3.5 does not assume $(\mathrm{C}4_q)$ or $(\mathrm{C}5_q)$, and its proof applies the quantitative Xu lemma to $s_n = d(x_n, x_{n+1})$, establishing **asymptotic regularity** (`IsRateOfAsymptoticRegularity x Sigma`). The rate of $(T_n)$-asymptotic regularity (`d(x_n, T_n x_n) → 0`) is derived subsequently in Theorem 3.7 using Lemma 3.6.
- **Counterexample & formalization**: In `Papers/arxiv_2304_11366/ForwardBackward.lean`, `erratum1_generalARRate_not_familyAR` instantiates $X = \mathbb{R}$, $T_n(x) = 0$, $x_0 = u = 1$, $\beta_n = 1 - \frac{1}{n + 1}$, and $\lambda_n = 0$: all hypotheses of Theorem 3.5 hold and `generalARRate` is a valid rate of asymptotic regularity (`d(x_n, x_{n+1}) = 0`), whereas $d(x_n, T_n x_n) = 1$ for all $n$. Accordingly, `isRateOfAsymptoticRegularity_tikhonovMannSeq` in `Papers/arxiv_2304_11366/GeneralRates.lean` proves asymptotic regularity with rate `generalARRate`, and `isRateOfFamilyAsymptoticRegularity_tikhonovMannSeq` proves $(T_n)$-asymptotic regularity with rate `generalFamilyARRate`.

### 2. Example 3.8 (Section 3.2): Choice of $\psi_0(k)$ in the Proof

- **Source proof step**: In the proof of Example 3.8, $\psi_0(k)$ is defined as $\chi(3k + 2) = 24M(k + 1) - 1$.
- **Note**: For $\beta_n = 1 - \frac{1}{n + 1}$, one has $\prod_{n=0}^{N} \beta_{n+1} = \frac{1}{N + 2}$, so at $N = \chi(3k + 2) = 24M(k + 1) - 1$ the product equals $\frac{1}{24M(k + 1) + 1} < \frac{1}{24M(k + 1) - 1}$, violating the lower bound $\frac{1}{\psi_0(k)} \le \prod_{n=0}^{\chi(3k+2)} \beta_{n+1}$ (`erratum2_psi0_inequality_counterexample`). Taking $\psi_0(k) = \chi(3k + 2) + 2 = 24M(k + 1) + 1$ satisfies the hypothesis of Theorem 3.5 and yields $144M^2(k + 1)^2 + 6M(k + 1)$.
- **Formalization**: Both the stated quadratic rates $144M^2(k + 1)^2 - 6M(k + 1)$ (`exampleQuadARRate`) and $576M^2\lceil 1/\lambda \rceil^2(k + 1)^2 - 12M\lceil 1/\lambda \rceil(k + 1)$ (`exampleQuadFamilyARRate`) of Example 3.8 nevertheless hold unconditionally and are proved verbatim in `example_isRateOfAsymptoticRegularity` and `example_isRateOfFamilyAsymptoticRegularity` in `Papers/arxiv_2304_11366/GeneralRates.lean`.

### 3. Corollary 4.1 (Section 4): Relaxation Parameter Range $(\lambda_n) \subset (0, 1/\alpha_n]$

- **Source statement**: In Section 4, $(\lambda_n)$ is assumed to satisfy $\lambda_n \in (0, 1/\alpha_n]$ where $\alpha_n = \frac{2\beta}{4\beta - \gamma_n} \in (1/2, 1)$, and the proof of Corollary 4.1 invokes Theorem 3.5 directly.
- **Note**: Since $\gamma_n \in (0, 2\beta)$ implies $\alpha_n \in (1/2, 1)$, one has $1/\alpha_n \in (1, 2)$, so the interval $(0, 1/\alpha_n]$ includes values $\lambda_n > 1$ outside $[0, 1]$. Theorem 3.5 requires $\lambda_n \in [0, 1]$ (`erratum3_overrelaxation_step_counterexample`).
- **Formalization**: `tikhonovForwardBackward_isRateOfAsymptoticRegularity` and `tikhonovForwardBackward_isRateOfFamilyAsymptoticRegularity` in `Papers/arxiv_2304_11366/ForwardBackward.lean` assume $\lambda_n \in [0, 1]$ (and $\lambda_n \ge 1/\Lambda$ in the family-regularity corollary), matching the hypotheses of Theorems 3.5 and 3.7.

## Source & Attribution

- **Title**: *Rates of asymptotic regularity of the Tikhonov-Mann iteration for families of mappings*
- **Author(s)**: Horațiu Cheval
- **Copyright**: Copyright © 2023 Horațiu Cheval (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.11366 (`arXiv:2304.11366v2`, updated 2023-06-13); arXiv math.OC (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This Lean 4 development formalizes the entire mathematical content of `main.tex` (`arXiv:2304.11366v2`) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

All definitions, quantitative conditions, intermediate bounds, rate theorems, modified Halpern equivalence results, and Tikhonov–forward–backward corollaries are stated over canonical shared carriers (`Metric.WHyperbolicSpace`, `IsRateOfConvergence`, `IsCauchyModulus`, `IsSeriesCauchyModulus`, `IsRateOfAsymptoticRegularity`, `QuantitativeRates.IsRateOfFamilyAsymptoticRegularity`, `QuantitativeRates.IsRateOfMapAsymptoticRegularity`, `MonotoneOperator.IsMaximalMonotone`, `IsCocoercive`, `MonotoneOperator.forwardBackwardOp`).

## Module Structure

- `Papers/arxiv_2304_11366.lean`: top-level export module re-exporting all submodules.
- `Papers/arxiv_2304_11366/Defs.lean`: Section 2 derived $W$-hyperbolic identities, Tikhonov–Mann iteration definitions (`tikhonovMannSeq`, `tikhonovMannAnchorSeq`), quantitative conditions $(\mathrm{C}1_q)$–$(\mathrm{C}8_q)$ and Eq. (9), and uniform/recursive bounds (Lemmas 3.1–3.3).
- `Papers/arxiv_2304_11366/GeneralRates.lean`: Proposition 3.4 (`condC6q_of_condJP2`), Theorem 3.5 and its embedded Claim (`isCauchyModulus_combinedStep`, `isRateOfAsymptoticRegularity_tikhonovMannSeq`), Lemma 3.6 (`isRateOfFamilyAsymptoticRegularity_of_isRateOfAsymptoticRegularity`), Theorem 3.7 (`isRateOfFamilyAsymptoticRegularity_tikhonovMannSeq`), and Example 3.8 (`example_isRateOfAsymptoticRegularity`, `example_isRateOfFamilyAsymptoticRegularity`).
- `Papers/arxiv_2304_11366/LinearRatesAndHalpern.lean`: Sabach–Shtern lemma (`sabach_shtern_lemma`), Theorem 3.10 linear rates (`linear_dist_succ_le`, `linear_dist_apply_self_le`, `linear_dist_apply_const_le`, `linear_isRateOfAsymptoticRegularity`, `linear_isRateOfFamilyAsymptoticRegularity`, `linear_isRateOfMapAsymptoticRegularity`), and Propositions 3.11–3.12 relating the Tikhonov–Mann and modified Halpern iterations (`modifiedHalpernSeq_eq_anchorSeq`, `halpern_isRateOfAsymptoticRegularity_of_tikhonovMann`, `tikhonovMann_isRateOfAsymptoticRegularity_of_halpern`, `halpern_isRateOfFamilyAsymptoticRegularity_of_tikhonovMann`, `tikhonovMann_isRateOfFamilyAsymptoticRegularity_of_halpern`).
- `Papers/arxiv_2304_11366/ForwardBackward.lean`: Section 4 Tikhonov–forward–backward algorithm with variable step size (`tikhonovForwardBackwardSeq`, `tikhonovForwardBackwardAnchorSeq`), Corollary 4.1 (`tikhonovForwardBackward_isRateOfAsymptoticRegularity`, `tikhonovForwardBackward_isRateOfFamilyAsymptoticRegularity`), non-vacuity witness (`witness_tikhonovForwardBackward`), and counterexamples documenting minor source discrepancies (`erratum1_generalARRate_not_familyAR`, `erratum2_psi0_inequality_counterexample`, `erratum3_overrelaxation_step_counterexample`).

## Source Traceability

| Source (`main.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Definition 2.1 (Section 2.2, axioms (W1)–(W4)) | `Metric.WHyperbolicSpace` |
| Proposition 2.2 (Section 2.2) | `prop_W_derived_dist_left`, `prop_W_derived_dist_right`, `prop_W_derived_general`, `prop_W_derived_common_left` |
| Eqs. (4)–(5) (Tikhonov–Mann iteration, Section 3) | `tikhonovMannSeq`, `tikhonovMannAnchorSeq` |
| Conditions $(\mathrm{C}1_q)$–$(\mathrm{C}8_q)$ and Eq. (9) (Section 3) | `CondC1q`–`CondC8q`, `CondJP2` |
| Lemma 3.1 & Eq. (6) | `tmBound`, `dist_tikhonovMannSeq_le`, `dist_tikhonovMannSeq_anchor_le`, `dist_tikhonovMannAnchorSeq_le`, `dist_tikhonovMannAnchorSeq_apply_le` |
| Lemma 3.2 (Eqs. (7)–(8)) | `dist_tikhonovMannAnchorSeq_succ_le`, `dist_tikhonovMannSeq_succ_succ_le` |
| Lemma 3.3 | `dist_tikhonovMannAnchorSeq_apply_self_le`, `dist_tikhonovMannSeq_apply_self_le`, `mul_dist_tikhonovMannSeq_apply_self_le` |
| Proposition 3.4 | `cauchyTModulusOfJP2`, `condC6q_of_condJP2` |
| Theorem 3.5 & Claim (Eq. (10)) | `combinedCauchyModulus`, `isCauchyModulus_combinedStep`, `generalARRate`, `isRateOfAsymptoticRegularity_tikhonovMannSeq` |
| Lemma 3.6 | `arToFamilyARRate`, `isRateOfFamilyAsymptoticRegularity_of_isRateOfAsymptoticRegularity` |
| Theorem 3.7 | `generalFamilyARRate`, `isRateOfFamilyAsymptoticRegularity_tikhonovMannSeq` |
| Example 3.8 | `exampleQuadARRate`, `exampleQuadFamilyARRate`, `example_isRateOfAsymptoticRegularity`, `example_isRateOfFamilyAsymptoticRegularity` |
| Lemma 3.9 (Eq. (15)) | `sabach_shtern_lemma` |
| Theorem 3.10 (linear rates) | `linear_dist_succ_le`, `linear_dist_apply_self_le`, `linear_dist_apply_const_le`, `linear_isRateOfAsymptoticRegularity`, `linear_isRateOfFamilyAsymptoticRegularity`, `linear_isRateOfMapAsymptoticRegularity` |
| Proposition 3.11 (modified Halpern identity) | `modifiedHalpernSeq`, `modifiedHalpernAuxSeq`, `modifiedHalpernSeq_eq_anchorSeq` |
| Proposition 3.12 (modified Halpern rate translation) | `halpernTranslationRate`, `halpern_isRateOfAsymptoticRegularity_of_tikhonovMann`, `tikhonovMann_isRateOfAsymptoticRegularity_of_halpern`, `halpern_isRateOfFamilyAsymptoticRegularity_of_tikhonovMann`, `tikhonovMann_isRateOfFamilyAsymptoticRegularity_of_halpern` |
| Corollary 4.1 (Section 4) | `tikhonovForwardBackwardSeq`, `tikhonovForwardBackward_isRateOfAsymptoticRegularity`, `tikhonovForwardBackward_isRateOfFamilyAsymptoticRegularity` |
