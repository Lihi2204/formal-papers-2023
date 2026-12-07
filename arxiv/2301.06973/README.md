# Formalization of `arXiv:2301.06973`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Almost sure and in-probability weak convergence of the empirical distribution of the critical points of complex random polynomials with i.i.d. roots, formalized in Lean 4 (`v4.36.0`).

## Formalization Notes

All items below refer to the compiled text of `main.tex` (`arXiv:2301.06973`, DOI `10.1112/blms.12963`).

### Statement Discrepancy in Section 2.2, Lemma 2.2

- **Location**: `main.tex`, lines 252–263 (`arXiv:2301.06973`).
- **Source statement**: Lemma 2.2 asserts that for a $\mathbb{C}^d$-valued random vector $X = (X_1, \dots, X_d)$, the following are equivalent:
  1. $X_1, \dots, X_d$ are linearly dependent over $\mathbb{C}$;
  2. for every $a, b \in \mathbb{R}$, the real random variables $a \mathrm{Re}(X_1) + b \mathrm{Im}(X_1), \dots, a \mathrm{Re}(X_d) + b \mathrm{Im}(X_d)$ are linearly dependent over $\mathbb{R}$.
- **Note**:
  - The implication $(2) \implies (1)$ holds unconditionally for all $d$, and in fact a finite set of real ratios $(1, k)$ for $0 \le k \le d$ already suffices (`Papers.arxiv_2301_06973.linearDep_complex_of_fin_real_comb` and `Papers.arxiv_2301_06973.linearDep_complex_of_forall_real_comb` in [`NonDegeneracy.lean`](Papers/arxiv_2301_06973/NonDegeneracy.lean)).
  - The forward implication $(1) \implies (2)$ holds when $d = 1$ (since $\alpha_1 X_1 = 0$ with $\alpha_1 \neq 0$ gives $X_1 = 0$ a.s.), but it fails for $d \ge 2$ even for $(a, b) = (1, 0)$. The obstruction is that a nontrivial $\mathbb{C}$-linear dependence $\sum_{j=1}^d \alpha_j X_j = 0$ allows non-real complex coefficients $\alpha_j$, whose real and imaginary parts couple $\mathrm{Re}(X_j)$ and $\mathrm{Im}(X_j)$ with distinct weights; knowing $X_1, \dots, X_d$ are $\mathbb{C}$-linearly dependent does not force each fixed real projection $a \mathrm{Re}(X_j) + b \mathrm{Im}(X_j)$ to satisfy a real linear relation with coefficients independent of whether we test $\mathrm{Re}$ or $\mathrm{Im}$.
- **Formalized counterexample**: `Papers.arxiv_2301_06973.not_forall_real_comb_linearDep_of_linearDep_complex` in [`NonDegeneracy.lean`](Papers/arxiv_2301_06973/NonDegeneracy.lean). On the two-point uniform probability space $(\{\mathrm{false}, \mathrm{true}\}, \frac{1}{2}(\delta_{\mathrm{false}} + \delta_{\mathrm{true}}))$, define measurable $Z : \{\mathrm{false}, \mathrm{true}\} \to \mathbb{C}$ by $Z(\mathrm{false}) = 1$ and $Z(\mathrm{true}) = i$, and set $X = (Z, i Z) \in \mathbb{C}^2$.
  - $X$ satisfies condition $(1)$: $i X_0 - X_1 = 0$ everywhere with $(i, -1) \neq (0, 0)$.
  - Condition $(2)$ fails at $(a, b) = (1, 0)$: $\mathrm{Re}(X)(\mathrm{false}) = (1, 0)$ and $\mathrm{Re}(X)(\mathrm{true}) = (0, -1)$, each with probability $1/2$, so $\gamma_0 \mathrm{Re}(X_0) + \gamma_1 \mathrm{Re}(X_1) = 0$ a.s. implies $\gamma_0 = \gamma_1 = 0$.
- **Amended statement & impact on downstream results**: Replacing the "iff" equivalence in Lemma 2.2 by the one-way implication $(2) \implies (1)$ (and its strengthened finite form `linearDep_complex_of_fin_real_comb`) yields `Papers.arxiv_2301_06973.exists_real_comb_isNonDegenerate`, which is the sole consequence used in the proof of Proposition 2.1. All subsequent propositions, lemmas, and main theorems (Theorems 1.1 and 1.2) hold unconditionally as stated.

## Source & Attribution

- **Title**: *Almost sure behavior of the critical points of random polynomials*
- **Author(s)**: Jürgen Angst, Dominique Malicet, Guillaume Poly
- **Copyright**: Copyright © 2023 Jürgen Angst, Dominique Malicet, Guillaume Poly (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.06973v1 (`arXiv:2301.06973v1`); DOI: https://doi.org/10.1112/blms.12963; Bulletin of the London Mathematical Society
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Covers the complete compiled text of `main.tex` (lines 1–647 ending at `\end{document}`, excluding the three `\if{...}\fi` draft blocks) and formalizes every definition, theorem, proposition, lemma, and applicable remark in `namespace Papers.arxiv_2301_06973`.
- **Discrepancies**: See `## Formalization Notes` for a minor statement discrepancy in Lemma 2.2: the `(1) ⇒ (2)` direction can fail for `d ≥ 2`, while `(2) ⇒ (1)`—the only direction used in Proposition 2.1 and all main results—holds unconditionally.

## Modules & Source Correspondence

| Module | Source Sections & Items | Key Formalized Declarations |
|:--- |:--- |:--- |
| [`DiscreteAndEstimates.lean`](Papers/arxiv_2301_06973/DiscreteAndEstimates.lean) | Sec. 1, Sec. 2.1, Lem. 2.3 | `randPoly`, `rootEmpiricalMeasure`, `critEmpiricalMeasure`, `logDerivRand`, `discreteAuxPoly`, `ae_tendsto_critEmpiricalMeasure_of_finite_support`, `ae_iSup_logPos_logDeriv_isBigO_log` |
| [`NonDegeneracy.lean`](Papers/arxiv_2301_06973/NonDegeneracy.lean) | Def. 2.1, Rmk. 2.1, Lem. 2.1, Lem. 2.2 | `IsNonDegenerate`, `isNonDegenerate_iff_posDef_covarianceMatrix`, `petrov_charFun_bound`, `linearDep_complex_of_forall_real_comb`, `exists_real_comb_isNonDegenerate`, `not_forall_real_comb_linearDep_of_linearDep_complex` |
| [`EsseenKolmogorovRogozin.lean`](Papers/arxiv_2301_06973/EsseenKolmogorovRogozin.lean) | Eq. (1), Prop. 2.1 | `esseen_concentration_inequality`, `kolmogorov_rogozin_real`, `kolmogorov_rogozin_complex` |
| [`JensenInequality.lean`](Papers/arxiv_2301_06973/JensenInequality.lean) | Sec. 1 (`log⁻`), Prop. 2.2 (Eq. (2)) | `negLog`, `negLogOnePoint`, `logDerivPoly`, `extNormLogDeriv`, `circleSupLogDeriv`, `IsLogDerivRegularAt`, `jensen_logDeriv_le`, `jensen_logDeriv_ereal_le` |
| [`WeakConvergenceBridge.lean`](Papers/arxiv_2301_06973/WeakConvergenceBridge.lean) | Rmk. 1.1, Sec. 2.4 ($\widehat{\mathbb{C}}$ compactness) | `toOnePointProb`, `tendsto_of_forall_mapClusterPt_toOnePointProb_eq`, `ae_tendsto_probabilityMeasure_iff_forall_boundedContinuous`, `tendstoInMeasure_levyProkhorov_iff_nhds` |
| [`MobiusEquidistribution.lean`](Papers/arxiv_2301_06973/MobiusEquidistribution.lean) | Sec. 2.4 ($\mathcal{A}$, $\mathcal{M}$), Lem. 2.6, Lem. 2.7 | `affineToGL`, `affineMeasure`, `mobiusMeasure`, `quasiMeasurePreserving_mobiusCircleParam`, `le_of_ae_lintegral_negLogOnePoint_affine_le`, `eq_of_ae_lintegral_negLogOnePoint_mobius_le_of_isProbabilityMeasure` |
| [`MainConvergence.lean`](Papers/arxiv_2301_06973/MainConvergence.lean) | Lem. 2.4, Lem. 2.5, Thm. 1.1, Thm. 1.2, Rmk. 1.1 | `ae_minor_logDerivRand`, `ae_minor_extNormLogDeriv`, `ae_forall_mapClusterPt_lintegral_negLogOnePoint_le`, `ae_tendsto_critEmpiricalMeasure`, `tendstoInProbability_critEmpiricalMeasure_nhds`, `diskUniform_satisfies_main_theorems`, `bernoulliTwoPoint_satisfies_main_theorems` |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2301_06973'
```
