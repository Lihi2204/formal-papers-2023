# A useful inequality of inverse hyperbolic tangent (`arXiv:2305.18348v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kunal Marwaha's preprint *A useful inequality of inverse hyperbolic tangent* (`arXiv:2305.18348v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A useful inequality of inverse hyperbolic tangent*
- **Author(s)**: Kunal Marwaha
- **Copyright**: Copyright © 2023 Kunal Marwaha (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.18348 (`arXiv:2305.18348v1`); arXiv math.GM (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

For $t_1, t_2, t_3 \in (-1, 1)$ and $\lambda \in [0, 1]$, define
$$f(t_1, t_2, t_3) = \mathrm{artanh}(t_1) + \mathrm{artanh}(t_2) + \mathrm{artanh}(t_3), \qquad g(t_1, t_2, t_3) = (t_1 + t_2 + t_3 + t_1 t_2 t_3)\, f(t_1, t_2, t_3),$$
$$F_\lambda(t_1, t_2, t_3) = \mathrm{artanh}\!\left(\frac{\lambda(t_1 + t_2 + t_3 + t_1 t_2 t_3)}{1 + \lambda(t_1 t_2 + t_2 t_3 + t_3 t_1)}\right), \qquad G_\lambda(t_1, t_2, t_3) = (t_1 + t_2 + t_3 + t_1 t_2 t_3)\, F_\lambda(t_1, t_2, t_3).$$
The main theorem proves that
$$G_\lambda(t_1, t_2, t_3) \le \lambda\, g(t_1, t_2, t_3).$$
Averaging over the four sign patterns $(\theta_1, \pm \theta_2, \pm \theta_3)$ yields
$$\frac{1}{4}\bigl(G_\lambda(\theta_1, \theta_2, \theta_3) + G_\lambda(\theta_1, -\theta_2, \theta_3) + G_\lambda(\theta_1, \theta_2, -\theta_3) + G_\lambda(\theta_1, -\theta_2, -\theta_3)\bigr) \le \lambda \sum_{i=1}^3 \theta_i\, \mathrm{artanh}(\theta_i),$$
resolving Conjecture 9 of Gu and Polyanskiy (*Weak Recovery Threshold for the Hypergraph Stochastic Block Model*, `arXiv:2303.14689`). Because Lean's `Real.artanh` is totalized with `Real.artanh (±1) = 0` rather than $\pm\infty$, Corollary 3 is formalized both over $\mathbb{R}$ for $\theta_1, \theta_2, \theta_3 \in [0, 1)$ (`gu_polyanskiy_conjecture_nine`) and over $\mathrm{EReal}$ for all $\lambda, \theta_1, \theta_2, \theta_3 \in [0, 1]$ (`gu_polyanskiy_conjecture_nine_ereal`) using `extendedArtanh` ($\mathrm{artanh}(1) = \top$, $\mathrm{artanh}(-1) = \bot$) consistently on both sides (`extendedWeightedMobiusArtanh` on the left-hand side and `extendedArtanh` on the right-hand side).

## Module Structure

All declarations live in `namespace Papers.arxiv_2305_18348` across the modules under [`Papers/arxiv_2305_18348/`](Papers/arxiv_2305_18348/).

| Source Item (`arXiv:2305.18348v1`) | Lean Module | Primary Declarations |
|:--- |:--- |:--- |
| Definitions $f, g, F_\lambda, G_\lambda$ | [`LogConvexity.lean`](Papers/arxiv_2305_18348/LogConvexity.lean) | `artanhSum`, `weightedArtanhSum`, `mobiusArtanh`, `weightedMobiusArtanh` |
| Facts 4–6 & Corollary 7 (`f`, `F_\lambda` log forms) | [`LogConvexity.lean`](Papers/arxiv_2305_18348/LogConvexity.lean) | `artanh_div_eq_half_log`, `prod_one_add_add_prod_one_sub`, `prod_one_add_sub_prod_one_sub`, `artanhSum_eq_half_log`, `mobiusArtanh_eq_artanh_prod`, `mobiusArtanh_eq_half_log` |
| Lemma 8 | [`LogConvexity.lean`](Papers/arxiv_2305_18348/LogConvexity.lean) | `log_convex_comb_ratio_le` |
| Corollary 9 | [`LogConvexity.lean`](Papers/arxiv_2305_18348/LogConvexity.lean) | `mobiusArtanh_le_mul_artanhSum` |
| Lemma 10 | [`MainInequality.lean`](Papers/arxiv_2305_18348/MainInequality.lean) | `self_add_cube_div_three_lt_artanh`, `poly_lt_artanhSum_of_pos` |
| Theorem 1 | [`MainInequality.lean`](Papers/arxiv_2305_18348/MainInequality.lean) | `weightedMobiusArtanh_le_mul_weightedArtanhSum`, `main_inequality` |
| Proposition 2 | [`MainInequality.lean`](Papers/arxiv_2305_18348/MainInequality.lean) | `sum_mul_artanh_eq_quarter_sum_weightedArtanhSum` |
| Corollary 3 (Gu–Polyanskiy Conjecture 9) | [`MainInequality.lean`](Papers/arxiv_2305_18348/MainInequality.lean) | `gu_polyanskiy_conjecture_nine`, `extendedArtanh`, `extendedMobiusArtanh`, `extendedWeightedMobiusArtanh`, `gu_polyanskiy_conjecture_nine_ereal`, `gu_polyanskiy_conjecture_nine_ereal_lhs_eq_top` |

## Formalization Notes

- **Extended-real totalization at $\theta_i = 1$ (Corollary 3)**: In Mathlib, `Real.artanh (±1) = 0`, so `gu_polyanskiy_conjecture_nine` states the real-valued inequality on $\lambda \in [0, 1]$ and $\theta_1, \theta_2, \theta_3 \in [0, 1)$. To cover the full closed domain $[0, 1]^4$ faithfully without real-valued boundary collapse, `gu_polyanskiy_conjecture_nine_ereal` uses `extendedArtanh` ($\mathrm{artanh}(1) = \top$, $\mathrm{artanh}(-1) = \bot$) consistently on both sides via `extendedWeightedMobiusArtanh` and `extendedArtanh`.
- **Boundary conventions in `EReal`**:
  - When $\lambda = 0$ and some $\theta_i = 1$, the right-hand side evaluates to $0$ under Lean's `EReal` convention $0 \cdot \top = 0$, matching the left-hand side $0$.
  - When $\lambda = 1$ and some $\theta_i = 1$, `gu_polyanskiy_conjecture_nine_ereal_lhs_eq_top` verifies that the left-hand side evaluates to $\top$ (matching the right-hand side $\top$), with every sign-pattern term nonnegative in `EReal`; when at least two $\theta_i = 1$, mixed-sign patterns such as $(1, -1, \theta_3)$ yield $0 \cdot \mathrm{extendedArtanh}(0 / 0) = 0$ in `EReal` while the $(+, +)$ term yields $\top$.
