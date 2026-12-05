# An Explicit Expansion of the Kullback–Leibler Divergence along its Fisher–Rao Gradient Flow

## Source & Attribution

- **Title**: *An Explicit Expansion of the Kullback-Leibler Divergence along its Fisher-Rao Gradient Flow*
- **Author(s)**: Carles Domingo-Enrich, Aram-Alexandre Pooladian
- **Copyright**: Copyright © 2023 Carles Domingo-Enrich, Aram-Alexandre Pooladian (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2302.12229 (`arXiv:2302.12229v1`); arXiv math.OC (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all analytical definitions, propositions, lemmas, and theorems of `arXiv:2302.12229v1` (Sections 2.1, 2.2.2, 2.3, 2.4, 3, and Appendix A) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with all declarations isolated inside `namespace Papers.arxiv_2302_12229`:

- **Section 2.1 (Background — Definitions)**: Gibbs measures $\pi \propto e^{-V_*}$ on $\mathbb{R}^d$, first variation $\frac{\delta \mathrm{KL}(\rho \Vert \pi)}{\delta \rho} = \log(\rho / \pi)$ and its Gâteaux derivative along mean-zero perturbations (Eq. 5, `hasDerivAt_toReal_klDiv_add_mul`), $q$-Rényi divergence and its $q \to 1^+$ limit (`tendsto_toReal_renyiDiv_withDensity_gibbsMeasure_nhdsWithin_one`), and chi-squared / Rényi-2 identities $\chi^2(\rho \Vert \pi) = \mathrm{Var}_\pi(\rho / \pi)$ and $\mathcal{R}_2(\rho \Vert \pi) = \log(1 + \mathrm{Var}_\pi(\rho / \pi))$ (Eq. 6).
- **Sections 2.2.2 & 2.3 (Fisher–Rao Gradient Flow & Simulated Annealing)**:
  - **Proposition 1**: Explicit solution $\rho_t^{\mathrm{FR}} = \mu_{1 - e^{-t}}$ to the Fisher–Rao gradient flow of $\mathrm{KL}(\cdot \Vert \pi)$ initialized at $\rho_0 \propto e^{-V_0}$, proved via the linearly scaled simulated annealing ODEs (Eqs. 9–11).
- **Sections 2.4 & 3 (Main Results — Explicit Expansion & Cumulant Series)**:
  - **Proposition 2**: Exact representations $\mathrm{KL}(\mu_\tau \Vert \pi) = (1 - \tau) K_Y'(1 - \tau) - K_Y(1 - \tau)$ (Eq. 17) and $\mathcal{R}_q(\mu_\tau \Vert \pi) = \frac{1}{q - 1} K_Y(q(1 - \tau)) - \frac{q}{q - 1} K_Y(1 - \tau)$ (Eq. 18), together with the log-partition relation (Eq. 19).
  - **Proposition 3 & Lemma 1**: Local finiteness of $K_Y$ on $(-\varepsilon_0, \varepsilon_0)$, holomorphy of $K_Y(z)$ on $B_\varepsilon(0) \subseteq \mathbb{C}$, and convergent cumulant power series $K_Y(z) = \sum_{n=1}^\infty \frac{\kappa_n}{n!} z^n$ under Assumption **(B)** ($\alpha = 0$) or Assumptions **(A1)**–**(A2)** together with a subcritical partition-tail hypothesis (`HasSubcriticalPartitionTail`), plus a 1D counterexample (`Counterexample.lean`) showing that when $\alpha > 0$ the subcritical tail hypothesis cannot be omitted.
  - **Theorem 1, Remark 1, & Lemma 2**: Infinite cumulant series $\mathrm{KL}(\rho_t^{\mathrm{FR}} \Vert \pi) = \sum_{n=2}^\infty \frac{\kappa_n}{n(n-2)!} e^{-nt}$ (Eq. 24) and $\mathcal{R}_q(\rho_t^{\mathrm{FR}} \Vert \pi) = \sum_{n=2}^\infty \frac{q^n - q}{q - 1} \frac{\kappa_n}{n!} e^{-nt}$ (Eq. 25) for all sufficiently large $t$, yielding $\mathrm{KL}(\rho_t^{\mathrm{FR}} \Vert \pi) - \frac{\kappa_2}{2} e^{-2t} = O(e^{-3t})$ and $\mathcal{R}_q(\rho_t^{\mathrm{FR}} \Vert \pi) - \frac{q \kappa_2}{2} e^{-2t} = O(e^{-3t})$.
- **Appendix A (Uniqueness of the Fisher–Rao Flow)**:
  - **Proposition 4**: Pointwise uniqueness among positive solutions of the Fisher–Rao KL gradient flow PDE (`IsFisherRaoKLFlow.eq_of_nonneg`, `IsFisherRaoKLFlow.eqOn_Ici`).

Out of scope: the background overview of Wasserstein and Wasserstein–Fisher–Rao gradient flows in Sections 2.2.1 and 2.2.3 (included in the preprint solely as expository context), the synthetic numerical simulations in Section 4 and Appendix B, and the concluding remarks in Section 5.

## Module Structure

| Module | Paper Section | Key Declarations |
| --- | --- | --- |
| [`Papers/arxiv_2302_12229/GibbsFirstVariation.lean`](Papers/arxiv_2302_12229/GibbsFirstVariation.lean) | Sections 1, 2.1, 3 | `gibbsPartition`, `gibbsDensity`, `gibbsMeasure`, `gibbsLogRatio`, `firstVarKL_gibbsDensity`, `variance_firstVarKL_gibbsDensity`, `hasDerivAt_integral_mul_log_div_gibbsDensity`, `toReal_klDiv_withDensity_gibbsMeasure`, `hasDerivAt_toReal_klDiv_add_mul`, `toReal_chiSqDiv_withDensity_gibbsMeasure`, `toReal_renyiDiv_withDensity_gibbsMeasure`, `tendsto_toReal_renyiDiv_withDensity_gibbsMeasure_nhdsWithin_one` |
| [`Papers/arxiv_2302_12229/AnnealingFlow.lean`](Papers/arxiv_2302_12229/AnnealingFlow.lean) | Sections 2.2.2, 2.3, Appendix A | `annealedPotential`, `annealedPartition`, `annealedDensity`, `annealedMeasure`, `hasDerivAt_annealedDensity_eq_div_one_sub`, `IsFisherRaoKLFlow`, `IsFisherRaoKLFlow.hasDerivAt_birthDeath`, `fisherRaoDensity`, `isFisherRaoKLFlow_fisherRaoDensity` (Proposition 1), `IsFisherRaoKLFlow.eq_of_nonneg` (Proposition 4), `fisherRaoKLFlow_eq_annealedDensity` |
| [`Papers/arxiv_2302_12229/CumulantExpansion.lean`](Papers/arxiv_2302_12229/CumulantExpansion.lean) | Sections 2.4, 3, Appendix A | `cgf_gibbsLogRatio_eq`, `log_annealedPartition_eq_cgf`, `toReal_klDiv_annealedMeasure_eq` & `toReal_renyiDiv_annealedMeasure_eq` (Proposition 2), `SatisfiesAssumptionA1`, `SatisfiesAssumptionA2`, `SatisfiesAssumptionB`, `HasSubcriticalPartitionTail`, `exists_Ioo_subset_integrableExpSet_gibbsLogRatio` (Proposition 3), `exists_ball_hasSum_complexCGF_gibbsLogRatio` (Lemma 1), `hasSum_toReal_klDiv_fisherRaoKLFlow`, `hasSum_toReal_renyiDiv_fisherRaoKLFlow`, `main_expansion_of_assumptionA2` & `main_expansion_of_assumptionB` (Theorem 1 & Lemma 2), `exists_gaussian_assumptionA1_assumptionA2_subcriticalTail` |
| [`Papers/arxiv_2302_12229/Counterexample.lean`](Papers/arxiv_2302_12229/Counterexample.lean) | Section 3, Appendix A | `counterexampleVstar`, `counterexampleV₀`, `exists_counterexample_assumptionA1_assumptionA2_not_integrableExpSet`, `not_memLp_two_gibbsLogRatio_counterexample` |
| [`Papers/arxiv_2302_12229.lean`](Papers/arxiv_2302_12229/) | All | Top-level module exporting the four submodules |

## Formalization Notes

1. **Subcritical partition-tail hypothesis in Proposition 3 and Theorem 1 ($\alpha > 0$)**:
   - **Source location**: `main.tex:297` (Theorem 1, ), `main.tex:349` (Proposition 3, ), and `main.tex:500` (Appendix A proof of Proposition 3), in `arXiv:2302.12229v1`.
   - **Note**: Proposition 3 states that under Assumptions **(A1)** ($V_* \in L^1(\pi)$) and **(A2)** ($\exists \alpha \ge 0,\; \inf_{x \in \mathbb{R}^d} \rho_0(x) / \pi(x)^{1 + \alpha} > 0$), the function $F(t) = \int_{\mathbb{R}^d} e^{-t V_*(x)} \, dx$ is differentiable at $t = 1$ and hence finite on $(1 - 2\varepsilon_1, 1]$ for some $\varepsilon_1 > 0$, yielding $0 \in \mathrm{interior}(\mathrm{integrableExpSet}\;Y\;\pi)$ and finite cumulants $\kappa_n$ of $Y = \log(\rho_0 / \pi)$ under $\pi$. When $\alpha = 0$ (Assumption **(B)**), this holds unconditionally. When $\alpha > 0$, however, finiteness of the derivative $F'(1^-) = -\int_{\mathbb{R}^d} V_*(x) \, d\pi(x)$ does not preclude $F(t) = +\infty$ for all $t < 1$; indeed, **(A2)** gives a lower bound $(1 + \alpha) V_*(x) - V_0(x) \ge \xi$, so for $s = -\varepsilon < 0$ the annealed exponent satisfies
     $$-((1 - s) V_*(x) + s V_0(x)) = -\varepsilon \bigl((1 + \alpha) V_*(x) - V_0(x)\bigr) - (1 - \varepsilon \alpha) V_*(x),$$
     which requires $\int_{\mathbb{R}^d} e^{-(1 - \varepsilon_1) V_*(x)} \, dx < \infty$ for some $\varepsilon_1 > 0$.
   - **Counterexample**: Formalized in [`Papers/arxiv_2302_12229/Counterexample.lean`](Papers/arxiv_2302_12229/Counterexample.lean) (`Papers.arxiv_2302_12229.exists_counterexample_assumptionA1_assumptionA2_not_integrableExpSet` and `Papers.arxiv_2302_12229.not_memLp_two_gibbsLogRatio_counterexample`). On $d = 1$ with
     $$V_*(x) = \begin{cases} x^2 & x \le e, \\ \log x + 3 \log(\log x) & x > e, \end{cases} \qquad V_0(x) = 2 V_*(x),$$
     both $e^{-V_*}$ and $e^{-V_0}$ are Lebesgue-integrable on $\mathbb{R}$, Assumption **(A1)** holds ($\int_{\mathbb{R}} |V_*(x)| \, d\pi(x) < \infty$), and Assumption **(A2)** holds with $\alpha = 1 > 0$ ($\rho_0(x) / \pi(x)^2 = Z_1^2 / Z_0 > 0$), yet for every $\varepsilon > 0$,
     $$\int_e^\infty e^{-(1 - \varepsilon) V_*(x)} \, dx = \int_e^\infty x^{-(1 - \varepsilon)} (\log x)^{-3(1 - \varepsilon)} \, dx = +\infty,$$
     so $0 \notin \mathrm{interior}(\mathrm{integrableExpSet}\;Y\;\pi)$ and $Y \notin L^2(\pi)$ (whence $\kappa_2 = \mathrm{Var}_\pi(Y)$ is infinite).
   - **Repaired formulation**: Formalized in [`Papers/arxiv_2302_12229/CumulantExpansion.lean`](Papers/arxiv_2302_12229/CumulantExpansion.lean) (`exists_Ioo_subset_integrableExpSet_gibbsLogRatio` and `main_expansion_of_assumptionA2`), adding the sharp hypothesis `HasSubcriticalPartitionTail Vstar` ($\exists \varepsilon_1 > 0,\; \int_{\mathbb{R}^d} e^{-(1 - \varepsilon_1) V_*(x)} \, dx < \infty$) when $\alpha > 0$, while retaining the unconditional result when $\alpha = 0$ (`main_expansion_of_assumptionB`) and verifying joint satisfiability with $\kappa_2 > 0$ on shifted 1D Gaussians (`exists_gaussian_assumptionA1_assumptionA2_subcriticalTail`).
2. **Explicit normalizing constants in Proposition 2 (Eq. 19)**:
   - **Source location**: `main.tex:327`, in `arXiv:2302.12229v1`.
   - **Note**: The source derivation assumes unit-normalized potentials ($Z_0 = Z_1 = 1$, obtained by shifting $V_0, V_*$ by constants) when writing $\log Z_\tau = K_Y(1 - \tau) + \log Z_1$. The formalization retains general $Z_0, Z_1 > 0$ explicitly (`log_annealedPartition_eq_cgf`), yielding $\log Z_\tau = K_Y(1 - \tau) + \log Z_1 - (1 - \tau)(\log Z_1 - \log Z_0)$; the linear offset cancels identically in `toReal_klDiv_annealedMeasure_eq` and `toReal_renyiDiv_annealedMeasure_eq`.
