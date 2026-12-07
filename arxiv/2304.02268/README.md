# Improved Applications of Arak's Inequalities to the Littlewood–Offord Problem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Friedrich Götze and Andrei Yu. Zaitsev, *"Improved applications of Arak's inequalities to the Littlewood--Offord problem"* (`arXiv:2304.02268`, 2023).

## Overview & Verification Scope

All declarations in `Papers/arxiv_2304_02268/` live inside `namespace Papers.arxiv_2304_02268`, build on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, and are verified unconditionally with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Every definition, lemma, proposition, theorem, corollary, and numbered remark in Sections 1–3 of `main.tex` is formalized:

* **Section 1 — Concentration Bounds, GAP Dilation, Symmetrization, and Arak–Zaitsev Bounds (`Section1.lean`)**:
  * Concentration covering inequalities `(2)` (`concFunc_covering_one_dim` for $d = 1$; Euclidean repair `concFunc_covering_euclidean` for general $d$, accompanied by the $d = 2$ Euclidean counterexample `not_concFunc_covering_euclidean_without_sqrt_d` documented in [`## Formalization Notes`](#formalization-notes)) and `(3)` (`concFunc_scale_upper`, `concFunc_scale_lower`, `concFunc_scale_asymp`),
  * **Lemma 1** (`lemma1_john_gap`) and **Corollary 1** (`corollary1_gap_dilation_bound`): Tao–Vu John-type progression containment and dilation cardinality bound in full-rank lattices (proved under standard Lean axioms),
  * **Lemma 2** (`lemma2_tail_reduction`), **Corollary 2** (`corollary2_tail_reduction_delta`), and **Lemma 3** (`lemma3_lambda_reduction`): compound Poisson symmetrization reductions via $p(\tau/\varkappa)$ and $\lambda_d(\tau/\varkappa)$,
  * Functional comparison $p(\tau/\varkappa) \le \lambda_d(\tau/\varkappa)$ and companion-law monotonicity (`symmTailProb_le_symmLambda_ratio`, `concFunc_companion_lambda_le_tail`),
  * Equation `(18)` symmetrized Poisson realization $H^1 = e(\tfrac{1}{4}\delta_1) \ast e(\tfrac{1}{4}\delta_{-1})$ (`symmPoissonQuarter`, `charFun_weightedSumLaw_symmPoissonQuarter`),
  * Empirical spectral measure domination $M \le M^*$, $\beta_{r,m}(M, \delta) \le \beta_{r,m}(M^*, \delta)$, and CGAP exterior counting (`diracSpectralMeasure_le_symmSpectralMeasure`, `arakBeta_diracSpectral_le_symmSpectral`, `symmSpectralMeasure_compl_count`),
  * **Theorem 1** (`theorem1_arak_cgap_bound`), **Theorem 2** (`theorem2_weightedSum_cgap_tail`), **Theorem 3** (`theorem3_weightedSum_cgap_lambda`), **Theorem 4** (`theorem4_zaitsev_gap_bound`), and **Theorem 5** (`theorem5_weightedSum_gap_lambda`).
* **Section 2 (Part I) — Fixed-Rank and Polynomial-Regime Inverse Principles (`InversePrinciples.lean`)**:
  * **Theorem 6** (`theorem6_nguyen_vu_inverse`): Nguyen–Vu continuous optimal inverse Littlewood–Offord theorem (proved under standard Lean axioms),
  * **Theorem 7** (`theorem7_cgap_gap_inverse_tail`) and **Theorem 8** (`theorem8_cgap_gap_inverse_lambda`): non-asymptotic 1D CGAP and proper symmetric GAP inverse theorems (Parts 1–6, with generator bounds $\le 2 r \|a\| / \sqrt{n'}$) via $p(\tau/\varkappa)$ and $\lambda_1(\tau/\varkappa)$,
  * **Theorem 9** (`theorem9_multivariate_cgap_gap_inverse_tail`) and **Theorem 10** (`theorem10_multivariate_cgap_gap_inverse_lambda`): multivariate coordinatewise CGAP and proper symmetric GAP inverse theorems (Parts 1–6),
  * **Theorem 11** (`theorem11_asymptotic_proper_gap_tail`) and **Theorem 12** (`theorem12_asymptotic_proper_gap_lambda`): polynomial-regime multivariate proper GAP inverse theorems in the $\ell^\infty$ norm via $p(\tau_n/\varkappa_n)$ and $\lambda_1(\tau_n/\varkappa_n)$.
* **Section 2 (Part II) — Logarithmic-Rank Unit-Cube Inverse Principles (`LogarithmicRankInverse.lean`)**:
  * **Theorem 13** (`theorem13_unitCube_inverse_tail`), **Theorem 14** (`theorem14_multivariate_unitCube_inverse_tail`), and **Theorem 15** (`theorem15_sequence_unitCube_inverse_tail`): 1D, multivariate block-generator, and sequence unit-cube GAP inverse bounds via $p(\cdot)$,
  * **Theorem 16** (`theorem16_unitCube_inverse_lambda`), **Theorem 17** (`theorem17_multivariate_unitCube_inverse_lambda`), **Theorem 18** (`theorem18_sequence_unitCube_inverse_lambda`), and **Remark 1** (`remark1_unitCube_inverse_const_one`, `remark1_multivariate_unitCube_inverse_const_one`, `remark1_sequence_unitCube_inverse_const_one`): improved unit-cube GAP inverse bounds via $\lambda_1(\cdot) \ge \lambda_0 > 0$, all proved under standard Lean axioms.
* **Section 3 — The Method of the Least Common Denominator (`LeastCommonDenominator.lean`)**:
  * **Lemma 4** (`lemma4_esseen_multivariate`): multivariate Esseen concentration inequality (proved under standard Lean axioms),
  * Essential LCD implication `(55)` $\implies$ `(53)` (`lcdCondition_of_le_essentialLCD`),
  * **Theorem 19** (`theorem19_companion_lcd_bound`), **Theorem 20** (`theorem20_lcd_lambda_bound`), **Theorem 21** (`theorem21_lcd_tail_bound`), and **Theorem 22** (`theorem22_eliseeva_truncMoment_lcd_bound`), all proved under standard Lean axioms, together with $M(\tau D) \ge p(\tau D)$ (`symmTruncMoment_ge_symmTailProb`) and concrete witness `theorem20_orthonormal_basis_witness`.

## Module Map

* [`Papers/arxiv_2304_02268/Defs.lean`](Papers/arxiv_2304_02268/Defs.lean): Inner-product vector $t \cdot a$, rank-one and total weight Gram matrices $\mathbb{A}_k, \mathbb{A}$, integer lattice distance, LCD condition, essential LCD $D_{\gamma, \alpha}(a)$, and empirical spectral measure $M$.
* [`Papers/arxiv_2304_02268/Section1.lean`](Papers/arxiv_2304_02268/Section1.lean): Covering and rescaling inequalities and $d = 2$ Euclidean counterexample, Lemma 1, Corollary 1, Lemma 2, Corollary 2, Lemma 3, equation `(18)`, spectral measure bounds, and Theorems 1–5.
* [`Papers/arxiv_2304_02268/InversePrinciples.lean`](Papers/arxiv_2304_02268/InversePrinciples.lean): Theorems 6–12 (Nguyen–Vu inverse principle, 1D and multivariate CGAP/proper GAP inverse theorems, and polynomial-regime proper GAP inverse theorems).
* [`Papers/arxiv_2304_02268/LogarithmicRankInverse.lean`](Papers/arxiv_2304_02268/LogarithmicRankInverse.lean): Theorems 13–18 and Remark 1 (logarithmic-rank unit-cube GAP inverse theorems).
* [`Papers/arxiv_2304_02268/LeastCommonDenominator.lean`](Papers/arxiv_2304_02268/LeastCommonDenominator.lean): Lemma 4, essential LCD implication, and Theorems 19–22 (least common denominator concentration bounds).

## Formalization Notes

### Source Details: `arXiv:2304.02268`

* **Title**: *Improved applications of Arak's inequalities to the Littlewood--Offord problem*
* **Authors**: Friedrich Götze, Andrei Yu. Zaitsev
* **Source**: `arXiv:2304.02268v1` (<https://arxiv.org/abs/2304.02268>), `main.tex`

### 1. Euclidean Geometric Factor $\sqrt{d}$ in Covering Inequality `(2)`

* **Source location**: Section 1, equation `(2)` (`main.tex:334-336`), read together with the Euclidean ball definition of the Lévy concentration function $Q(F, \tau) = \sup_{x \in \mathbb{R}^d} F(x + \tau B)$ for $B = \{y \in \mathbb{R}^d : \|y\| \le 1/2\}$ (`main.tex:237-242`).
* **Literal statement in paper**: For any distribution $F$ on $\mathbb{R}^d$ and any $\mu, \lambda > 0$,
  $$Q(F, \mu) \le \bigl(1 + \lfloor \mu / \lambda \rfloor\bigr)^d Q(F, \lambda).$$
* **Analysis**: The stated prefactor $(1 + \lfloor \mu / \lambda \rfloor)^d$ is the exact covering count for $\ell^\infty$ cubes (and is exact for Euclidean balls in dimension $d = 1$, formalized as `Papers.arxiv_2304_02268.concFunc_covering_one_dim`). For Euclidean balls in dimensions $d \ge 2$, covering a ball of diameter $\mu$ by balls of diameter $\lambda$ requires accounting for the $\ell^2$-to-$\ell^\infty$ ratio $\sqrt{d}$. Specifically, in dimension $d = 2$ at scales $\mu = 19/10$ and $\lambda = 1$ (so $(1 + \lfloor \mu / \lambda \rfloor)^2 = 4$), the five rational points
  $$(19/20, 0), \quad (3/10, \pm 9/10), \quad (-3/4, \pm 11/20) \in \overline{B}(0, 19/20)$$
  have all pairwise squared Euclidean distances $\ge 121/100 > 1$, so no closed Euclidean disk of radius $1/2$ contains more than one of them. Taking $F$ to be the uniform probability measure on these five points gives $Q(F, 19/10) = 1$ and $Q(F, 1) = 1/5$, whereas $(1 + \lfloor 19/10 \rfloor)^2 Q(F, 1) = 4/5 < 1$.
* **Formal counterexample and repair**:
  * **Counterexample**: `Papers.arxiv_2304_02268.not_concFunc_covering_euclidean_without_sqrt_d` (`Papers/arxiv_2304_02268/Section1.lean`).
  * **Exact 1D statement**: `Papers.arxiv_2304_02268.concFunc_covering_one_dim` (`Q(F, μ) ≤ (1 + ⌊μ / λ⌋) Q(F, λ)`).
  * **Multivariate Euclidean repair**: `Papers.arxiv_2304_02268.concFunc_covering_euclidean` (`Q(F, μ) ≤ (max(1, ⌈√d⌉) (1 + ⌊μ / λ⌋))^d Q(F, λ)`), derived from `ProbabilityTheory.concFunc_le_mul_euclidean` (`Q(F, μ) ≤ (1 + ⌊√d μ / λ⌋)^d Q(F, λ)`). Because every multivariate application in the paper absorbs dimensional constants into $c(d)$ (such as `(3)` and Corollary 2), all downstream lemmas, corollaries, and theorems in Sections 1–3 hold as stated without any change in asymptotic dependence.

### 2. Constant Index $c_6 \to c_{11}$ in Theorem 9, Part 4

* **Source location**: Section 2, Theorem 9, Part 4 (`main.tex:872`).
* **Analysis**: In Theorem 9 (`main.tex:829`), the authors introduce the absolute constants $c_9$–$c_{12}$ from Theorem 7, where Part 4 uses $(c_{11} r)^{15 r^2 / 2} m$ (`main.tex:786`). In `main.tex:872`, Theorem 9 Part 4 writes $(c_6 r_j)^{15 r_j^2 / 2} m_j$, which is a typographical slip for $c_{11}$ (since $c_6$ belongs to Theorem 4 in Section 1). Both `theorem9_multivariate_cgap_gap_inverse_tail` and `theorem10_multivariate_cgap_gap_inverse_lambda` use $c_{11}$.

### 3. Positivity and Asymptotic-Threshold Guards

* In Lean, totalized real operations (`x / 0 = 0`, `0⁻¹ = 0`) and unbounded small indices in asymptotic $b_n \to \infty$ statements require explicit well-definedness hypotheses:
  * **Non-empty weight vectors ($0 < n$) and positive rank ($1 \le r$)**: `main.tex:245` assumes $a = (a_1, \dots, a_n) \ne 0$, forcing $n \ge 1$; Corollary 1 includes `1 ≤ r` so $(c_1 r)^{3r/2}$ has strictly positive base.
  * **Positivity of functionals in Sections 1–2**: Lemma 3 includes $0 < \lambda_d(\tau/\varkappa)$; Theorems 1–3 include $0 < \beta_{r,m}(\cdot, \cdot)$; Theorems 4–5 include $0 < \gamma_{r,s}(\cdot, \cdot)$; and Theorems 2, 7, 9, 13–15 include $0 < p(\cdot)$ so inverse and denominator expressions are nonzero.
  * **Non-degeneracy in Section 3 (Theorems 19–22)**: Theorems 19–22 require $0 < \det \mathbb{A}$ (so $\mathbb{A}$ is positive definite and $1/\sqrt{\det \mathbb{A}}$ is finite), and Theorems 20, 21, and 22 include $0 < \lambda_d(\tau D)$, $0 < p(\tau D)$, and $0 < M(\tau D)$ respectively to avoid division by zero in the right-hand side bounds.
  * **Lower bound $\lambda_1(\cdot) \ge \lambda_0 > 0$**: The informal hypothesis $\lambda_1(\cdot) \gg 1$ in Theorems 3, 5, 8, 10, 12, 16–18, and Remark 1 is formalized with an explicit lower bound parameter $\lambda_0 > 0$ satisfying $\lambda_0 \le \lambda_1(\cdot)$.
  * **Asymptotic thresholds ($\exists N_0,\, \forall n \ge N_0$)**: Theorems 11, 12, 15, 18, and Remark 1 (sequence case) formalize the asymptotic regime $b_n \to \infty$ (`Tendsto b atTop atTop`) with an explicit threshold $N_0 \in \mathbb{N}$ such that the conclusion holds for all $n \ge N_0$.

## Source & Attribution

* **Title**: *Improved applications of Arak's inequalities to the Littlewood--Offord problem*
* **Authors / Creators**: Friedrich Götze, Andrei Yu. Zaitsev
* **Copyright Notice**: Copyright © 2023 Friedrich Götze, Andrei Yu. Zaitsev
* **Source Identifier & URL**: `arXiv:2304.02268` (<https://arxiv.org/abs/2304.02268>)
* **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), canonical deed at <https://creativecommons.org/licenses/by/4.0/> and full legal text at <https://creativecommons.org/licenses/by/4.0/legalcode>.
* **Disclaimer of Warranties**: Pursuant to Section 5 of CC BY 4.0 (<https://creativecommons.org/licenses/by/4.0/legalcode>), the original work and this adapted formalization are provided "as-is" without warranties of any kind.
* **Adaptation / Modification Notice**: This repository directory contains an AI-generated Lean 4 formalization and accompanying documentation adapted from the original LaTeX source (`main.tex`).
* **Non-Endorsement Notice**: Adaptation and formalization in Lean 4 do not imply endorsement by the original authors or copyright holders.
