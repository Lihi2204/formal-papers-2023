# Formalization of `arXiv:2303.11061`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Convergence in distribution of the Bernstein-Durrmeyer kernel and pointwise convergence of a generalised operator for functions of bounded variation*
- **Author(s)**: Mohammed Taariq Mowzer
- **Copyright**: Copyright © 2024 Mohammed Taariq Mowzer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.11061 (`arXiv:2303.11061v2`); DOI: https://doi.org/10.1016/j.jat.2024.106086; Journal of Approximation Theory
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Canonical Carriers

This Lean 4 formalization covers every definition, lemma, theorem, and corollary in `Manuscript.tex` (corresponding to `arXiv:2303.11061`, DOI `10.1016/j.jat.2024.106086`). All theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms.

All declarations live inside `namespace Papers.arxiv_2303_11061` and are stated on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:
- `Polynomial.bernsteinDurrmeyerKernel` and `Polynomial.bernsteinDurrmeyer` (`PaperLib.Analysis.Approximation.Durrmeyer.Bernstein`), plus `bernsteinPolynomial` (`Mathlib.RingTheory.Polynomial.Bernstein`), with `bernsteinDurrmeyerKernel` and `bernsteinDurrmeyerOp` exposed as transparent `abbrev`s;
- `MeasureTheory.TendstoInDistribution.exists_identDistrib_ae_tendsto` (`PaperLib.Probability.WeakConvergence.SkorokhodRepresentation`);
- `MeasureTheory.Measure`, `MeasureTheory.ProbabilityMeasure`, `ProbabilityTheory.HasLaw`, `MeasureTheory.TendstoInDistribution`, `ProbabilityTheory.binomial`, `ProbabilityTheory.betaMeasure`, `ProbabilityTheory.betaPDFReal`, `ProbabilityTheory.gaussianReal`, `ProbabilityTheory.cdf`, `BoundedVariationOn`, `Function.leftLim`, and `Function.rightLim`.

## Formalization Notes

- **Theorem 1.4 (prose remark, `Manuscript.tex` line 104)**: In the context of Theorem 1.4, the standing non-vanishing limit assumption `w(x-) ≠ 0 ∨ w(x+) ≠ 0` is in force, so `w(x+) = w(x-)` implies `w(x-) = w(x+) ≠ 0`; this hypothesis is stated explicitly in `weightedBernsteinDurrmeyerOp_tendsto_of_leftLim_eq_rightLim` and `weightedBernsteinDurrmeyerOp_tendsto_of_continuousAt`.

## Module & Section Map

| Source section | Module | Main declarations |
|:--- |:--- |:--- |
| Sections 1, 2, 4 (operators & basis) | [`Operators.lean`](Papers/arxiv_2303_11061/Operators.lean) | `bernsteinBasis`, `bernsteinDurrmeyerKernel`, `bernsteinDurrmeyerOp`, `integral_bernsteinDurrmeyerKernel_eq_one`, `weightedBernsteinDurrmeyerOp`, `weightedBernsteinDurrmeyerOp_one_eq`, `lupasBetaOp`, `lupasBetaOp_eq_integral_betaMeasure`, `lupasBetaOp_eq_expectation`, `weightedBernsteinDurrmeyerOp_eq_sum_lupasBetaOp`, `weightedBernsteinDurrmeyerOp_zero_eq_lupasBetaOp`, `integral_eval_bernsteinPolynomial_mul_pos_of_bv`, `lupasBetaOp_pos_of_bv` |
| Section 2 & Appendix A (Theorem 2.1, Theorem 2.2, Corollary 2.3) | [`BetaNormalApprox.lean`](Papers/arxiv_2303_11061/BetaNormalApprox.lean) | `binomial_tendstoInDistribution_normal`, `betaStdPDF`, `hasLaw_std_betaMeasure`, `tendsto_log_betaStdPDF`, `tendsto_betaStdPDF`, `beta_tendstoInDistribution_normal`, `beta_nat_tendstoInDistribution_normal`, `beta_nat_eventually_tendstoInDistribution_normal` |
| Section 2 & Section 4 BV helpers (Lemma 2.4, Theorem 2.5) | [`CompactAndBoundedConvergence.lean`](Papers/arxiv_2303_11061/CompactAndBoundedConvergence.lean) | `tendstoUniformlyOn_and_continuousOn_iff_seq`, `tendsto_integral_comp_of_tendstoInDistribution`, `tendsto_integral_comp_of_tendstoInDistribution'`, `exists_bound_of_boundedVariationOn_Icc`, `measurable_indicator_Icc_of_boundedVariationOn`, `intervalIntegrable_of_boundedVariationOn_Icc`, `tendsto_leftLim_of_boundedVariationOn_Icc`, `tendsto_rightLim_of_boundedVariationOn_Icc` |
| Section 1 & Section 3 (Theorem 1.2, Theorem 3.1) | [`KernelNormality.lean`](Papers/arxiv_2303_11061/KernelNormality.lean) | `bernsteinDurrmeyerMixture`, `kernelMeasure`, `hasLaw_bernsteinDurrmeyerMixture`, `probReal_bernsteinDurrmeyerMixture_le`, `probReal_bernsteinDurrmeyerMixture_le_of_mem_Icc`, `exists_bernsteinDurrmeyerMixture`, `mixture_tendstoInDistribution_normal`, `kernel_rv_tendstoInDistribution_normal`, `rescaledKernelDensity`, `rescaledKernelMeasure`, `kernel_normal_convergence_iff`, `rescaledKernelMeasure_tendsto_gaussianReal`, `rescaledKernelMeasure_half_tendsto_gaussianReal` |
| Section 1 & Section 4 (Lemma 4.1, Theorem 1.4, Eq. (2)) | [`GeneralizedConvergence.lean`](Papers/arxiv_2303_11061/GeneralizedConvergence.lean) | `lupasBetaOp_tendstoUniformlyOn`, `lupasBetaOp_div_nat_tendstoUniformlyOn`, `weightedLimitNu`, `weightedLimitNu_eq_half_of_eq`, `weightedLimitNu_of_left_zero`, `weightedLimitNu_of_right_zero`, `weightedLimitNu_eq_log_formula`, `weightedBernsteinDurrmeyerOp_tendsto`, `weightedBernsteinDurrmeyerOp_tendsto_log_formula`, `weightedBernsteinDurrmeyerOp_tendsto_of_leftLim_eq_rightLim`, `weightedBernsteinDurrmeyerOp_tendsto_of_continuousAt`, `bernsteinDurrmeyerOp_tendsto_bv`, `stepWeight_weightedBernsteinDurrmeyerOp_tendsto_witness` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2303_11061
```
