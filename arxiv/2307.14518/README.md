# Bifurcation Structure of Interval Maps with Orbits Homoclinic to a Saddle-Focus

Lean 4 formalization of the analytical theory in `arXiv:2307.14518v1`.

## Formalization Notes

The notes below record two sign discrepancies found in auxiliary displayed formulas in Section III.A
of Carter Hinsley, James Scully, and Andrey L. Shilnikov, *Bifurcation structure of interval maps
with orbits homoclinic to a saddle-focus*, `arXiv:2307.14518v1` (`sharkovsky_submission.tex`,
submitted 2023-07-26). Neither discrepancy affects the invariant-interval, contraction, or
fixed-point convergence results established later in Section III.A.

---

### 1. Negative-Branch Sign in the Derivative Formula

- **Source location**: Section III.A, Equation (6) (`\label{eqn:1dmapderivative}`,
  `sharkovsky_submission.tex`, lines 310–313, `arXiv:2307.14518v1`).
- **Displayed statement**: For the $\mathbb{Z}_2$-symmetric return map
  $$x_{n+1} = \mathrm{sign}(x_n)\left[\mu + |x_n|^\rho \cos(\omega \ln |x_n| + \phi)\right]$$
  (`\label{eqn:1dmaps}`, line 119, specialized to $\phi = 0$ in Section III.A), Equation (6) writes
  $$\frac{\mathrm{d}x_{n+1}}{\mathrm{d}x_n} = \frac{|x_n|^\rho}{x_n}\sqrt{\rho^2+\omega^2}\cos\left(\omega\ln|x_n| + \tan^{-1}\frac{\omega}{\rho}\right).$$
- **Mathematical note**: Because $g(x) = \mathrm{sign}(x)\left[\mu + |x|^\rho \cos(\omega \ln |x| + \phi)\right]$
  satisfies $g(-x) = -g(x)$, its derivative on $\mathbb{R} \setminus \{0\}$ is an even function of
  $x$. Differentiating $|x|^\rho \cos(\omega \ln |x| + \phi)$ on $x \neq 0$ produces a factor
  $\frac{\mathrm{d}}{\mathrm{d}x}|x| = \mathrm{sign}(x) = \frac{|x|}{x}$, which cancels the outer
  $\mathrm{sign}(x)$ factor in Equation (3) to yield $|x|^{\rho - 1}$ rather than
  $\frac{|x|^\rho}{x} = \mathrm{sign}(x)|x|^{\rho - 1}$. Consequently, Equation (6) agrees with the
  derivative for all $x_n > 0$ (when $\phi = 0$), and its absolute value and zeros agree on all of
  $\mathbb{R} \setminus \{0\}$, so the critical-point and derivative-magnitude bounds in
  Section III.A remain valid; however, for $x_n < 0$ where the cosine factor is nonzero, Equation (6)
  has the opposite sign.
- **Lean counterexample**: At the admissible parameter values $\mu = 0$, $\rho = 2 > 0$,
  $\omega = 1 > 0$, $\phi = 0$, and $x_n = -1 < 0$, the actual derivative equals $+2$ whereas the
  right-hand side of Equation (6) evaluates to $-2$:
  - `Papers.arxiv_2307_14518.deriv_saddleFocusMap_zero_two_one_neg_one`
  - `Papers.arxiv_2307_14518.paperDerivFormula_two_one_neg_one`
  - `Papers.arxiv_2307_14518.deriv_saddleFocusMap_ne_paperDerivFormula_neg_one`
    (`Papers/arxiv_2307_14518/SaddleFocusMap.lean`).
- **Formalized statement**: For all $\rho > 0$, $\mu, \omega, \phi \in \mathbb{R}$, and $x \neq 0$,
  $$g'(x) = |x|^{\rho - 1}\sqrt{\rho^2 + \omega^2}\cos\left(\omega \ln |x| + \phi + \arctan\frac{\omega}{\rho}\right),$$
  proved in `Papers.arxiv_2307_14518.hasDerivAt_saddleFocusMap` and
  `Papers.arxiv_2307_14518.deriv_saddleFocusMap`, with positive-branch agreement at $\phi = 0$
  proved in `Papers.arxiv_2307_14518.deriv_saddleFocusMap_eq_paperDerivFormula_of_pos`.

---

### 2. Relative Sign of $(-1)^k \mu$ in the Second-Iterate Critical-Zero System

- **Source location**: Section III.A, unlabelled aligned display (Equation (8),
  `sharkovsky_submission.tex`, lines 325–333, `arXiv:2307.14518v1`).
- **Displayed statement**: For the system $\frac{\mathrm{d}x_{n+1}}{\mathrm{d}x_n}(x_1) = x_3 = 0$
  (with $\phi = 0$, $x_2 = g(x_1)$, $x_3 = g(x_2)$), lines 328–331 write
  $$\begin{aligned}
  x_2 &= (-1)^k \mu + \frac{\omega}{\sqrt{\rho^2+\omega^2}}\exp\left(\frac{\rho}{\omega}\left(\pi\left(-k-\frac{1}{2}\right)-\tan^{-1}\frac{\omega}{\rho}\right)\right), \\
  0 &= \mu + |x_2|^\rho \cos\left(\omega \ln(|x_2|)\right).
  \end{aligned}$$
- **Mathematical note**: At the $k$-th positive critical point
  $c_k = \exp\left(\frac{1}{\omega}\left(\pi(-k - \frac{1}{2}) - \arctan\frac{\omega}{\rho}\right)\right) > 0$
  ($\rho, \omega > 0$), one has
  $\cos(\omega \ln c_k) = -(-1)^k \frac{\omega}{\sqrt{\rho^2 + \omega^2}}$, so
  $$g(c_k) = \mu - (-1)^k t_k \qquad \text{and} \qquad g(-c_k) = -\mu + (-1)^k t_k,$$
  where $t_k = \frac{\omega}{\sqrt{\rho^2+\omega^2}}\exp\left(\frac{\rho}{\omega}\left(\pi(-k-\frac{1}{2})-\arctan\frac{\omega}{\rho}\right)\right)$.
  Multiplying by $(-1)^{k+1}$ preserves $|x_2|$ in the second equation and gives
  $\tilde{x}_2 = (-1)^{k+1}\mu + t_k = -(-1)^k \mu + t_k$, whereas line 329 writes
  $(-1)^k \mu + t_k$. With the amended sign $(-1)^{k+1}\mu + t_k$, the small-$|\mu|$ solutions lie
  in $\mu < 0$ for $k$ even and $\mu > 0$ for $k$ odd, matching the text on line 333.
- **Lean counterexample**: At $\rho = 1 > 0$, $\omega = 1 > 0$, and $\phi = 0$, there exists
  $\mu < 0$ such that the $k = 0$ critical point $c_0 = e^{-3\pi / 4} > 0$ satisfies both
  $g'(c_0) = 0$ and $g(g(c_0)) = 0$, while for every $k \in \mathbb{N}$ the expression
  $x_{2,\mathrm{disp}}(k) = (-1)^k \mu + t_k$ fails to satisfy
  $0 = \mu + |x_{2,\mathrm{disp}}(k)|^\rho \cos(\omega \ln |x_{2,\mathrm{disp}}(k)|)$:
  - `Papers.arxiv_2307_14518.exists_critical_second_zero_not_paperGammaBSecond`
    (`Papers/arxiv_2307_14518/CriticalAndHomoclinicCurves.lean`).
- **Formalized statement**: For all $\rho > 0$, $\omega > 0$, $\mu \in \mathbb{R}$, and
  $k \in \mathbb{N}$ with $g(c_k) \neq 0$, the condition $g(g(c_k)) = 0$ holds if and only if
  $0 = \mu + |\tilde{x}_2|^\rho \cos(\omega \ln |\tilde{x}_2|)$ with
  $\tilde{x}_2 = (-1)^{k+1}\mu + t_k$, proved in
  `Papers.arxiv_2307_14518.saddleFocusMap_criticalPoint`,
  `Papers.arxiv_2307_14518.abs_gammaBSecondX2_eq_abs_saddleFocusMap_criticalPoint`, and
  `Papers.arxiv_2307_14518.saddleFocusMap_criticalPoint_second_eq_zero_iff`
  (`Papers/arxiv_2307_14518/CriticalAndHomoclinicCurves.lean`).

## Source & Attribution

- **Title**: *Bifurcation structure of interval maps with orbits homoclinic to a saddle-focus*
- **Authors**: Carter Hinsley, James Scully, and Andrey L. Shilnikov
- **Copyright**: Copyright © 2023 Carter Hinsley, James Scully, and Andrey L. Shilnikov (retained
  under the source license)
- **Source**: [https://arxiv.org/abs/2307.14518](https://arxiv.org/abs/2307.14518), formalized from
  version `arXiv:2307.14518v1` (submitted 2023-07-26; `sharkovsky_submission.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original paper is licensed as-is and provided without warranties
  of any kind, as set forth in Section 5 of the `CC BY 4.0` legal code
  ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2307_14518/`,
  `Papers/arxiv_2307_14518.lean`, and `README.md` constitute an AI-generated Lean 4
  mathematical formalization adapted and translated from `arXiv:2307.14518v1`. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: All analytical definitions, derivations, inequalities, fixed-point and
  periodic-orbit theorems, symbolic-coding invariants, Lempel–Ziv complexity properties, worked
  examples, and Sharkovskii multistability arguments for the one-dimensional saddle-focus return
  maps in Sections I–III of `sharkovsky_submission.tex` (`arXiv:2307.14518v1`) are formalized,
  together with the motivating $\mathbb{Z}_2$-symmetric three-dimensional Arneodo–Coullet–Tresser
  ODE vector field. The qualitative flow-box overview of three-dimensional
  Poincaré return maps $\Pi_1 \to \Pi_2 \to \Pi_1$ in Section I, the two-parameter
  $4000 \times 4000$ and $8000 \times 8000$ pixel scans in Figures 2, 4, and 8–13, and the
  concluding outlook remarks in Section IV serve as expository background and numerical
  illustrations rather than analytical theorem statements.

## Section-to-Module Mapping

| Source section (`sharkovsky_submission.tex`) | Lean module | Main formalized content |
|:--- |:--- |:--- |
| Section I (lines 68–179) & Section III.A (lines 310–315, 339–341, 352) | `Papers/arxiv_2307_14518/SaddleFocusMap.lean` | 3D $\mathbb{Z}_2$-symmetric vector field (`actVectorField`), equilibria, saddle index $\rho = \lambda_3 / \alpha$, Belyakov parameter $\mu_1 = 1 - \rho$, one-sided and discontinuous $\mathbb{Z}_2$-symmetric 1D return maps (`oneSidedSaddleFocusMap`, `saddleFocusMap`), symmetries, $\mu \mapsto -\mu$ phase-shift conjugation, continuity at $0$ iff $\mu = 0$, exact derivative on $\mathbb{R} \setminus \{0\}$, and primary homoclinic ($\mu = 0$) dichotomy between superstable contraction ($\rho > 1$) and infinitely many repelling fixed points ($0 < \rho < 1$, $\omega > 0$). |
| Section II.B (lines 223–228) & Section III.B (lines 383–389) | `Papers/arxiv_2307_14518/LempelZiv.lean` | Truncated dyadic embedding $K(w) = \sum_{i=1}^N S_i / 2^i \in [0, 1]$, strict lexicographic monotonicity and injectivity on fixed-length binary words, greedy Lempel–Ziv distinct-phrase partition and complexity (`lzPhrasePartition`, `lzComplexity`), benchmark word `[010110010111]` of complexity $6$, normalized complexity $\overline{C}(N) = \frac{\ln N}{N} C(N)$, and $O(\sqrt{N})$ complexity growth and $\overline{C}(N) \to 0$ for eventually periodic binary sequences. |
| Sections I & II.A–B (lines 166–228) | `Papers/arxiv_2307_14518/HomoclinicCoding.lean` | Separatrix iterates (`separatrixIter`), one-sided and two-sided degree-$n$ homoclinic orbits (`IsHomoclinicOrbit`, `IsOneSidedHomoclinic`, `IsTwoSidedHomoclinic`), zero-truncating symbolic excursion words (`symbolicSequence`), third-symbol dichotomy across secondary homoclinic curves, and dyadic parameter codes (`parameterCodeK`). |
| Section II.C (lines 238–262) & Section III.A (lines 317–334) | `Papers/arxiv_2307_14518/CriticalAndHomoclinicCurves.lean` | Analytical organization of secondary homoclinic U-curves (`secondaryHomoclinicRho`, non-existence for $\rho > 1$ when $0 < |\mu| < 1$, branch parameterization $\rho \le 1$, countable $\rho = 1$ peaks `secondaryPeakMu` accumulating at $\mu = 0^+$, orientation reversal $\rho \ge 1$ for $|\mu| > 1$), and critical-zero curves $\gamma_b$ (`criticalPoint`, `gammaBFirst`, `gammaBSecondX2`) for first and second iterates. |
| Section III.A–B (lines 273–274, 344–359, 387) | `Papers/arxiv_2307_14518/InvariantWindows.lean` | Envelope function $F(x) = x^\rho - x + \mu$ (`envelopeFunc`), green curve $\gamma_g(\rho)$ (`gammaG`), smallest positive root $\beta$ (`envelopeRoot`), chord bound $\beta \le \mu / (1 - 1/\rho)$, compact invariant interval $[-\beta, \beta]$, purple contraction curve $\gamma_p(\rho, \omega)$ (`gammaP`), unique stable positive fixed point and geometric convergence for $0 < \mu < \gamma_p(\rho, \omega)$, symmetric attracting period-$2$ orbit and convergence for $\mu < 0$ with $|\mu| < \gamma_p(\rho, \omega)$, and global invariant bound $(|\mu| + 1)^{1/(1-\rho)}$ (`shilnikovBound`) for $0 \le \rho < 1$. |
| Section I (lines 97, 136–138) & Section III.A–B (lines 283, 372, 378–380) | `Papers/arxiv_2307_14518/LyapunovAndHorseshoes.lean` | Finite-time Lyapunov exponent (`finiteLyapunovExponent`) and strict negativity inside the purple window, Shilnikov topological horseshoes at $\mu = 0$ ($0 < \rho < 1$), persistent period-$3$ orbit and Sharkovskii ordering above $1$ for $\rho > 1$, multistable coexistence of stable fixed points with period-$3$ and all-period orbits, and concrete intended-domain non-vacuity witnesses. |
| Abstract (line 40) & Section III.A–B (lines 309, 349–355, 387) | `Papers/arxiv_2307_14518/SymbolicStability.lean` | Cross-section synthesis inside the purple stability window $0 < |\mu| < \gamma_p(\rho, \omega)$: exclusion of homoclinic orbits of all degrees, local symbolic constancy (`symbolicSequence = replicate N true`) and closed-form dyadic invariant $K(\rho, \mu) = 1 - 2^{-N}$ for $\mu > 0$, and vanishing normalized Lempel–Ziv complexity on `symbolicSequence` for both $\mu > 0$ and $\mu < 0$. |
| Umbrella | `Papers/arxiv_2307_14518.lean` | Public re-export of all modules for `arXiv:2307.14518v1`. |
