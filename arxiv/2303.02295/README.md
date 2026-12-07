# Some identities on degenerate hyperbolic functions arising from $p$-adic integrals on $\mathbb{Z}_p$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Taekyun Kim, Dae San Kim, and Hye Kyung Kim, *"Some identities on degenerate hyperbolic functions arising from $p$-adic integrals on $\mathbb{Z}_p$"*, `arXiv:2303.02295v1` (`main.tex`).

All definitions, propositions, and theorems in Sections 1–2 of the paper are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with two domain repairs in Sections 1 and 2 documented below under `## Formalization Notes`; Section 3 (`main.tex`, lines 509–513) is a prose-only conclusion containing no mathematical claims.

## Source & Attribution

- **Title**: *Some identities on degenerate hyperbolic functions arising from $p$-adic integrals on $\mathbb{Z}_p$*
- **Author(s)**: Taekyun Kim, Dae San Kim, Hye Kyung Kim
- **Copyright**: Copyright © 2023 Taekyun Kim, Dae San Kim, Hye Kyung Kim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.02295 (`arXiv:2303.02295v1`); arXiv math.NT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` notes are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

- **Convergence domain of the $p$-adic generating series for Cauchy numbers of the first kind (`main.tex`, lines 124–129, `arXiv:2303.02295v1`)**:
  - In Section 1 (`main.tex`, lines 125–129), the generating identity
    $$\frac{t}{\log(1 + t)} = \sum_{n=0}^{\infty} C_n \frac{t^n}{n!}$$
    is stated over $\mathbb{C}_p$ for $|t|_p < 1, t \neq 0$. Over $\mathbb{C}_p$, the $p$-adic logarithm $\log(1 + t)$ converges on $|t|_p < 1$ and vanishes at $t = \zeta_{p^k} - 1$ for $k \ge 1$ (where $|t|_p = p^{-1 / (p^{k-1}(p - 1))} \in [p^{-1/(p-1)}, 1)$), while the exponential generating series $\sum_{n=0}^{\infty} C_n t^n / n!$ converges only on the open disc $|t|_p < r_p = p^{-1 / (p - 1)}$.
  - **Formalized counterexample and sharp repair**:
    1. `Papers.arxiv_2303_02295.cauchyFirstSeries_counterexample_of_norm_lt_one` (proved in `Papers/arxiv_2303_02295/CauchyNumbers.lean` under standard Lean axioms) exhibits an explicit element $t \in \mathbb{C}_3$ satisfying $t^3 = 3$, $t \neq 0$, and $\|t\|_3 = 3^{-1/3} < 1$ such that $\log(1 + t)$ converges to a nonzero value while $\sum_{n=0}^{\infty} C_n t^n / n!$ diverges, refuting the unguarded domain $|t|_p < 1, t \neq 0$. In addition, `Papers.arxiv_2303_02295.exists_primitive_cube_root_sub_one_log_zero` exhibits $s = \zeta_3 - 1 \in \mathbb{C}_3$ ($s^2 + 3s + 3 = 0$) with $s \neq 0$, $\|s\|_3 = 3^{-1/2} < 1$, and $\log(1 + s) = 0$.
    2. `Papers.arxiv_2303_02295.ultrametricEval_cauchyFirstSeries` and `Papers.arxiv_2303_02295.tsum_cauchyFirst_div_factorial` establish the generating identity on the sharp convergence domain $0 < \|t\|_p < r_p = p^{-1 / (p - 1)}$. In all downstream applications in Section 2 (specifically Theorem 5, `main.tex`, lines 403–406), the series is evaluated at $t = \lambda a$ with $a \in \frac{1}{\lambda} E$, which satisfies $|\lambda a|_p < r_p$, so every downstream theorem holds intact.
- **Boundary domain of the logarithm expansion `\eqref{eq29}` (`main.tex`, line 385, `arXiv:2303.02295v1`)**:
  - In Section 2 (`main.tex`, line 385), the expansion $-\frac{1}{2\lambda}\log(1 + \lambda a) = -\frac{1}{2}\sum_{n=1}^{\infty} (n-1)!(-1)^{n-1}\lambda^{n-1} a^n / n!$ is stated with $|\lambda a|_p \le 1$. At $|\lambda a|_p = 1$, the $p$-adic logarithm series diverges because $|1/n|_p = p^{v_p(n)}$ is unbounded. `Papers.arxiv_2303_02295.degLog_counterexample_of_norm_eq_one` exhibits $\lambda = a = 1 \in \mathbb{C}_3$ ($|\lambda a|_3 = 1$) where the series diverges, and `Papers.arxiv_2303_02295.neg_half_div_lam_mul_degLog_eq_tsum` establishes the expansion on the sharp convergence domain $\|\lambda a\|_p < 1$ (which covers all applications in Theorem 5 where $a \in \frac{1}{\lambda} E$).

## Module Overview

| Module | Paper Section | Key Formalized Results |
| :--- | :--- | :--- |
| `Papers.arxiv_2303_02295.CauchyNumbers` | Section 1 (lines 124–129) | Cauchy numbers of the first kind $C_n$, sharp $p$-adic generating identity on $0 < \|t\|_p < r_p$, and $\mathbb{C}_3$ counterexamples on $0 < \|t\|_3 < 1$ |
| `Papers.arxiv_2303_02295.GeneratingNumbers` | Section 1 (`eq03`–`eq10`) | Fully degenerate Bernoulli numbers $\beta_{n,\lambda}$, degenerate Euler numbers $\mathcal{E}_{n,\lambda}$, $\lambda \to 0$ classical limits, and Volkenborn (`PadicInt.volkenbornIntegral`) and fermionic (`PadicInt.fermionicIntegral`) integral representations |
| `Papers.arxiv_2303_02295.DegenerateHyperbolic` | Section 2 (`eq12`–`eq17`, `eq24`, `eq27`, Propositions 1–3) | Degenerate hyperbolic functions $\cosh_\lambda(x:a)$, $\sinh_\lambda(x:a)$, $\tanh_\lambda(x:a)$, $\coth_\lambda(x:a)$, $\lambda \to 0$ limits, double-argument identities, addition formulas, Taylor expansions, and $C^1$ derivatives on $\mathbb{Z}_p$ |
| `Papers.arxiv_2303_02295.VolkenbornIdentities` | Section 2 (`eq18`–`eq29`, Theorems 4–5) | Coupled Volkenborn shift equations, closed-form Volkenborn integrals of $\cosh_\lambda$ and $\sinh_\lambda$, reflection identity $-(n-1)!(-\lambda)^{n-1} = \beta_{n,\lambda} - (-1)^n \beta_{n,-\lambda}$, and Cauchy-product expansion of $\frac{a}{2}\coth_\lambda(\frac{1}{2}:a)$ |
| `Papers.arxiv_2303_02295.FermionicIdentities` | Section 2 (`eq30`–`eq41`, Theorems 6–7) | Coupled fermionic shift equations, closed-form fermionic $p$-adic integrals of $\cosh_\lambda$ and $\sinh_\lambda$, parity symmetry $\mathcal{E}_{n,\lambda} = (-1)^{n-1}\mathcal{E}_{n,-\lambda}$, Taylor series of $-\tanh_\lambda(\frac{1}{2}:a)$, and joint non-vacuity witness on $\mathbb{C}_3$ |
| `Papers.arxiv_2303_02295` | Full paper | Top-level umbrella importing all paper modules |
