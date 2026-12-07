# On the Convergence of an Inertial Proximal Algorithm with a Tikhonov Regularization Term

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Szilárd Csaba László's paper *On the convergence of an inertial proximal algorithm with a Tikhonov regularization term* (`arXiv:2302.02115v4`, `arXiv:2302.02115v4`, submitted 2023-02-04).

## Source & Attribution

- **Title**: *On the convergence of an inertial proximal algorithm with a Tikhonov regularization term*
- **Author(s)**: Szilárd Csaba László
- **Copyright**: Copyright © 2023 Szilárd Csaba László (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2302.02115 (`arXiv:2302.02115v4`, `arXiv:2302.02115v4`); arXiv math.OC (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable definition, intermediate lemma, theorem, and remark of `arXiv:2302.02115v4` is formalized and proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero extra axioms, zero megatheorems, and zero open-conjecture hypotheses.

All results are stated universe-polymorphically on canonical real Hilbert spaces (`{H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]`) and proper, convex, lower semicontinuous extended-real potentials `f : H → EReal` (`VariationalAnalysis.IsProperPotential f`, `Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}`, `LowerSemicontinuous f`), using the proximal operator `VariationalAnalysis.proximalOp`, Fenchel–Moreau subdifferential `TauCeti.subdifferential`, weak topology `WeakSpace ℝ H`, Opial's weak-convergence lemma (`Optimization.existsUnique_mem_and_tendsto_toWeakSpace_of_forall_tendsto_norm_sub`), and Tikhonov regularization path (`VariationalAnalysis.tikhonovFunc`, `VariationalAnalysis.tikhonovMin`).

## Paper-to-Lean Correspondence

| Source item (`main.tex`) | Module | Main Lean declaration(s) |
| :--- | :--- | :--- |
| `(PIATR)` (`\label{algo}`, L199–206) & `(SDI)` (`\label{formx}`, L212–214) | `Algorithm.lean` | `alphaSeq`, `tikhSeq`, `stepSeq`, `piatrNext`, `piatrSeq`, `sdiSubgrad`, `sdiSubgrad_mem_subdifferential`, `piatrSeq_eq_sdi`, `existsUnique_mem_subdifferential_sdi` |
| Model Theorem (`\label{tmodel}`, L217–246) | `ModelResult.lean` | `model_convergence_result`, `witness_real_indicatorIciOne`, `witness_lp2_indicatorIciOne` |
| Convergence rates for $q + 1 \le p$ (`\label{convergencealgorithm}`, L269–282) | `WeakConvergence.lean` | `convergence_algorithm_part_one`, `convergence_algorithm_part_two` |
| Unregularized ($c = 0$) rates remark (`\label{comACR1}`, L607–610) | `UnregularizedWeakConvergence.lean` | `unregularized_convergence_rates_part_one`, `unregularized_convergence_rates_part_two` |
| Forward summability lemma (`\label{lforwconv}`, L616–621) | `Algorithm.lean` | `summable_of_le_one_sub_div_rpow_add`, `summable_of_le_alphaSeq_mul_add` |
| Weak convergence for $q + 1 < p$ (`\label{weakconvergencealgorithm}`, L646–648) | `WeakConvergence.lean` | `weak_convergence_algorithm` |
| Unregularized ($c = 0$) weak convergence remark (L682–683) | `UnregularizedWeakConvergence.lean` | `unregularized_weak_convergence` |
| Subcritical iterate boundedness (`\label{boundedness}`, L687–689) | `WeakConvergence.lean` | `boundedness_piatrSeq` |
| Rates & ergodic bounds for $1 < p \le q + 1$ (`\label{strconvergencerates}`, L758–780) | `StrongRates.lean` | `strong_convergence_rates_subcritical`, `strong_convergence_rates_critical` |
| Strong convergence for $\lambda_k < 1$ (`\label{strconvergencealgorithm}`, L1180–1182) | `StrongConvergence.lean` | `strong_convergence_algorithm` |
| Full strong convergence for $\lambda_k \equiv 1$ (`\label{strconvergencelambda1}`, L1267–1290) | `UnitStepConvergence.lean` | `strong_convergence_unit_step` |
| Tikhonov regularization path lemma (`\label{lfosapen}`, L1433–1449) | `PaperLib/.../TikhonovRegularization.lean` & `TikhonovPath.lean` | `VariationalAnalysis.mul_inner_tikhonovMin_sub_ge_right`, `mul_inner_tikhonovMin_sub_ge_left`, `norm_tikhonovMin_le_of_le`, `inner_tikhonovMin_nonneg`, `norm_sq_sub_ge_of_tikhonovMin`, `inner_tikhonovMin_bounds`, `norm_tikhonovMin_sub_le`, `tendsto_tikhonovMin`, and sequence/schedule specializations in `TikhonovPath.lean` |
| Integrating-factor product lemma (`\label{pkstuff}`, L1489–1497) | `Algorithm.lean` | `piSeq`, `piSeq_pos`, `piSeq_monotone`, `piSeq_rpow_bounds`, `piSeq_one_isBigO`, `sum_Icc_rpow_mul_piSeq_bounds`, `sum_Icc_piSeq_mul_sub_le` |

## Shared Variational-Analysis Extraction

General, paper-independent properties of Tikhonov regularization $f_\varepsilon(x) = f(x) + \frac{\varepsilon}{2} \|x\|^2$ on complete real Hilbert spaces (existence, uniqueness, resolvent characterization $J_{\varepsilon^{-1}} f(0) = \{\bar{x}_\varepsilon\}$, subdifferential optimality $-\varepsilon \bar{x}_\varepsilon \in \partial f(\bar{x}_\varepsilon)$, quadratic growth, minimal-norm solution existence/uniqueness, parameter-variation inequalities, and Attouch–Cominetti strong convergence $\bar{x}_\varepsilon \to \mathrm{proj}_{\mathrm{argmin}\, f}(0)$ as $\varepsilon \to 0^+$), together with weak lower semicontinuity of convex lower semicontinuous extended-real functions and the Hilbert-space Radon–Riesz lemma, are provided in `PaperLib/Optimization/VariationalAnalysis/TikhonovRegularization.lean`.

## Formalization Notes

### Typographical Convention Note (Non-Substantive)

- In the introductory summary display of the unit-stepsize recursion (`main.tex:218`, inside `\label{tmodel}`), the Tikhonov term is printed as $-\frac{c}{k^p}$ rather than $-\frac{c}{k^p} x_k$ (`arXiv:2302.02115v4`). Both the referenced algorithm definition `(PIATR)` (`main.tex:203`) and the immediately following subgradient display (`main.tex:220`, referencing `\label{formx}`) write the vector term $c_k x_k = \frac{c}{k^p} x_k$ explicitly; indeed, subtracting a scalar from a vector in a general Hilbert space $\mathcal{H}$ would not be type-correct. `Papers.arxiv_2302_02115.model_convergence_result` uses `piatrSeq f α q c p 1 0 x₀ x₁` directly as specified by `\eqref{algo}` and `\eqref{formx}`.
