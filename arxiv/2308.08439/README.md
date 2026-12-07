# On Recovering Dirac Operators with Two Delays (`arXiv:2308.08439v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the inverse spectral theory for $2 \times 2$ Dirac-type functional-differential operators with two constant delays on $[0, \pi]$.

## Formalization Notes

All findings below refer to the compiled LaTeX source `DiracTwoDelays.tex` of `arXiv:2308.08439v1` (*On recovering Dirac operators with two delays*, by Biljana Vojvodić, Nebojša Djurić, and Vladimir Vladičić). Every mathematical theorem and construction in the paper holds as intended once minor typographical slips in several intermediate display formulas are corrected; each substantive formula discrepancy (Notes 1–4 and the boundary description of $S_2$ in Note 5) is accompanied by a compiling Lean 4 counterexample on genuine standing-assumption Dirac potentials or delay parameters together with a proof of the amended formula, while the three purely typographical symbol/sign misprints in Note 5 are corrected directly in the corresponding definitions and lemmas.

1. **Swapped $\sin$ and $\cos$ factors in the eigenvalue asymptotic display (Section 2, Theorem 2.1, lines 296–299)**
   - **Note**: In Theorem 2.1, the first-order asymptotic formulas for $\varkappa_{n,1}^m$ and $\varkappa_{n,2}^m$ write
     $$\varkappa_{n,1}^m = \frac{1}{\pi}\int_{a_1/2}^{\pi - a_1/2} K^m(x)\sin(2nx)\,dx + \frac{1}{\pi}\int_{a_1/2}^{\pi - a_1/2} G^m(x)\cos(2nx)\,dx + o(\varkappa_{n,1}^m)$$
     and similarly with $\sin((2n-1)x)$ on $K^m$ and $\cos((2n-1)x)$ on $G^m$ for $\varkappa_{n,2}^m$. Expanding $\Delta_1^m(n + \varkappa) = 0$ and $\Delta_2^m(n - \tfrac{1}{2} + \varkappa) = 0$ from Eqs. (2.3)–(2.4) instead pairs $K^m(x)$ with $\cos$ and $G^m(x)$ with $\sin$:
     $$\varkappa_{n,1}^m = -\frac{1}{\pi}\int_{a_1/2}^{\pi - a_1/2} K^m(x)\cos(2nx)\,dx - \frac{1}{\pi}\int_{a_1/2}^{\pi - a_1/2} G^m(x)\sin(2nx)\,dx + o(\varkappa_{n,1}^m),$$
     $$\varkappa_{n,2}^m = -\frac{1}{\pi}\int_{a_1/2}^{\pi - a_1/2} K^m(x)\cos((2n-1)x)\,dx - \frac{1}{\pi}\int_{a_1/2}^{\pi - a_1/2} G^m(x)\sin((2n-1)x)\,dx + o(\varkappa_{n,2}^m).$$
   - **Lean formalization & counterexample**: `Papers.arxiv_2308_08439.eigenvalue_remainder_asymptotic` proves the exact asymptotic formulas; `Papers.arxiv_2308_08439.theorem2_1_swapped_trig_counterexample` constructs a standing-assumption potential $P = 0$, $Q = \mathbf{1}_{(\pi/2, \pi)}\begin{bmatrix}1 & 0 \\ 0 & -1\end{bmatrix}$ at $a_1 = 3\pi / 8$, $a_2 = \pi / 2$ (satisfying $\pi / 3 \le a_1 < 2\pi / 5$, $\pi / 3 \le a_2 < \pi$, $a_1 < a_2$, and $(a_1, a_2) \in R_1$), $m = 0$, $j = 0$ for which the swapped display fails to match $\varkappa_{n,1}^0$ up to $o(\varkappa_{n,1}^0)$.

2. **Overall sign in the canonical product displays for $\Delta_1^m(\lambda)$ and $\Delta_2^m(\lambda)$ (Section 3, Lemma 3.1, lines 313–314)**
   - **Note**: Lemma 3.1 writes
     $$\Delta_1^m(\lambda) = \pi(\lambda_{0,1}^m - \lambda)\prod_{|n| \in \mathbb{N}} \frac{\lambda_{n,1}^m - \lambda}{n} e^{\frac{\lambda}{n}}, \qquad \Delta_2^m(\lambda) = \prod_{n \in \mathbb{Z}} \frac{\lambda_{n,2}^m - \lambda}{n - \frac{1}{2}} e^{\frac{\lambda}{n - \frac{1}{2}}}.$$
     Because $\Delta_1^m(\lambda) = \sin(\lambda\pi) + o(e^{|\mathrm{Im}\,\lambda|\pi})$ with $\sin(\lambda\pi) = -\pi(0-\lambda)\prod_{n \in \mathbb{Z} \setminus \{0\}} \frac{n - \lambda}{n} e^{\lambda/n}$ and $\Delta_2^m(\lambda) = -\cos(\lambda\pi) + o(e^{|\mathrm{Im}\,\lambda|\pi})$ with $-\cos(\lambda\pi) = -\prod_{n \in \mathbb{Z}} \frac{n - 1/2 - \lambda}{n - 1/2} e^{\lambda/(n - 1/2)}$, both normalized canonical products carry an overall minus sign:
     $$\Delta_1^m(\lambda) = -\pi(\lambda_{0,1}^m - \lambda)\prod_{n \in \mathbb{Z} \setminus \{0\}} \frac{\lambda_{n,1}^m - \lambda}{n} e^{\frac{\lambda}{n}}, \qquad \Delta_2^m(\lambda) = -\prod_{n \in \mathbb{Z}} \frac{\lambda_{n,2}^m - \lambda}{n - \frac{1}{2}} e^{\frac{\lambda}{n - \frac{1}{2}}}.$$
     When $P = Q = 0$, the printed $\Delta_1^m$ formula evaluates to $-\sin(\lambda\pi)$ (giving $-1 \ne 1 = \Delta_1^m(1/2)$ at $\lambda = 1/2$) and the printed $\Delta_2^m$ formula evaluates to $\cos(\lambda\pi)$ (giving $1 \ne -1 = \Delta_2^m(0)$ at $\lambda = 0$).
   - **Lean formalization & counterexamples**: `Papers.arxiv_2308_08439.charFun_eq_of_divisor_eq`, `Papers.arxiv_2308_08439.charFun_eq_of_spectral_divisor_eq`, `Papers.arxiv_2308_08439.charFun_eq_canonicalProductGenusOne_mul_exp` (establishing vanishing quadratic exponent $q_2 = 0$), `Papers.arxiv_2308_08439.charFun_zero_eq_neg_pi_mul_tprod`, `Papers.arxiv_2308_08439.charFun_one_eq_neg_tprod`, and `Papers.arxiv_2308_08439.exists_spectral_charFun_prod` establish uniqueness and both explicit normalized infinite-product representations; `Papers.arxiv_2308_08439.lemma3_1_charFun1_sign_counterexample` and `Papers.arxiv_2308_08439.lemma3_1_charFun2_sign_counterexample` disprove the overall signs in the printed Lemma 3.1 displays at $(P, Q) = (0, 0)$.

3. **Transposed $\Theta_3^m$ and $\Theta_4^m$ coefficients in the Fourier series for $G^m(x)$ (Section 3, Eq. (3.2), lines 333–337)**
   - **Note**: Equation (3.2) writes $G^m(x) = \sum_{n \in \mathbb{Z}} \left(\frac{(-1)^n}{\pi}\Theta_3^m(n) + i\frac{(-1)^n}{\pi}\Theta_4^m(n)\right) e^{2inx}$. Because $\Theta_4^m(n) = (-1)^n \int_{a_1/2}^{\pi - a_1/2} G^m(x)\cos(2nx)\,dx$ is the cosine coefficient and $\Theta_3^m(n) = (-1)^{n+1} \int_{a_1/2}^{\pi - a_1/2} G^m(x)\sin(2nx)\,dx$ is minus the sine coefficient, the $n$-th Fourier coefficient of $G^m(x)$ is $\frac{(-1)^n}{\pi}\left(\Theta_4^m(n) + i\Theta_3^m(n)\right)$ (whereas $\Theta_3^m(n) + i\Theta_4^m(n)$ converges in $L^2((0, \pi))$ to $x \mapsto i\,G^m(\pi - x)$).
   - **Lean formalization & counterexample**: `Papers.arxiv_2308_08439.tendsto_fourier_kernelG_L2` proves $L^2((0, \pi))$ convergence with $\Theta_4^m(n) + i\Theta_3^m(n)$; `Papers.arxiv_2308_08439.eq_20j_transposed_theta_counterexample` exhibits a standing-assumption potential $P = \mathbf{1}_{(a_1, \pi)}\begin{bmatrix}0 & 1 \\ 1 & 0\end{bmatrix}$, $Q = 0$ where the printed sum converges in $L^2((0, \pi))$ to $x \mapsto i\,G^m(\pi - x) \ne G^m(x)$.

4. **Extraneous $\frac{1}{2}$ factor on $A_k$ and $B_k$ in the recovery formulas (Section 3, Eqs. (3.3) and (3.4), lines 359–360 and 381–382)**
   - **Note**: Equations (3.3) and (3.4) write
     $$p_k(x) = \frac{1}{2}\left(K^0(x - \tfrac{a_1}{2}) - K^1(x - \tfrac{a_1}{2})\right) + \frac{1}{2} A_k(x - \tfrac{a_1}{2})$$
     (and analogously for $p_2, q_1, q_2$ with $B_k$). Because $K^0 - K^1$, $G^0 - G^1$, $K^0 + K^1$, and $G^0 + G^1$ already carry a factor of $2$ in front of $A_k$ and $B_k$, dividing by $2$ yields $+ A_k(x - \tfrac{a_1}{2})$ and $+ B_k(x - \tfrac{a_2}{2})$ with coefficient $1$.
   - **Lean formalization & counterexample**: `Papers.arxiv_2308_08439.potEntry1_eq_recovery` through `Papers.arxiv_2308_08439.potEntry2_second_eq_recovery` prove the exact recovery identities; `Papers.arxiv_2308_08439.potEntry2_ne_half_recoveryA2` and `Papers.arxiv_2308_08439.potEntry2_second_ne_half_recoveryB2` provide standing-assumption counterexamples in $R_1$ to the $\frac{1}{2} A_2$ and $\frac{1}{2} B_2$ coefficients.

5. **Minor typographical misprints in unnumbered intermediate displays (Section 2 line 264, Section 3 lines 404, 685, and 820)**
   - **Line 264 ($G_2(x)$)**: $\alpha_{q_1 q_1}^1(x) + \alpha_{q_2 q_q}^2(x)$ is a typographical misprint for $\alpha_{q_1 q_1}^2(x) + \alpha_{q_2 q_2}^2(x)$ (written in its intended form in Eq. (3.10), line 637; formalized in `Papers.arxiv_2308_08439.kernelG2`).
   - **Line 404 ($B_2(x)$ on $(a_2, \pi - a_2)$)**: $\alpha_{p_2 p_1}^1(x)$ is a typographical misprint for $\alpha_{p_2 p_2}^1(x)$ (matching line 392 and Eq. (3.10), line 637; formalized in `Papers.arxiv_2308_08439.recoveryB2`).
   - **Line 685 (self-adjointness calculation for $M$)**: The inner upper integration limit $\pi - t - \frac{a_2}{2}$ is a sign misprint for $\pi - t + \frac{a_2}{2}$ (proved with $\pi - t + \frac{a_2}{2}$ in `Papers.arxiv_2308_08439.integral_hankelDelayOp_mul_eq`).
   - **Line 820 (Remark 3.1, $S_2 = S \setminus S_1$)**: Since $S$ has $\frac{\pi}{3} \le a_2$ (line 816) and $S_1$ has $\frac{2\pi}{5} \le a_2$ (line 818), the set difference $S_2 = S \setminus S_1$ includes the boundary $a_2 = \frac{\pi}{3}$ rather than strict $\frac{\pi}{3} < a_2$ (`Papers.arxiv_2308_08439.mem_delayRegionS_sdiff_delayRegionS1_not_lt` and `Papers.arxiv_2308_08439.inverse_problem_nonuniqueness_of_mem_delayRegionS2`).

## Source & Attribution

- **Title**: *On recovering Dirac operators with two delays*
- **Author(s)**: Biljana Vojvodić, Nebojša Djurić, Vladimir Vladičić
- **Copyright**: Copyright © 2023 Biljana Vojvodić, Nebojša Djurić, Vladimir Vladičić (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.08439 (`arXiv:2308.08439v1`); arXiv math.SP (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, integral representations, spectral asymptotics, Hadamard uniqueness results, Fourier kernel recovery formulas, constructive potential recovery identities, uniqueness theorems, and non-uniqueness constructions in `arXiv:2308.08439v1` (`DiracTwoDelays.tex`, lines 1–937), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Two-Delay Dirac System & Volterra Representation (Sections 1–2)**:
   - Symmetric trace-free $L^2([0, \pi]; M_2(\mathbb{C}))$ potentials $P(x)$ (vanishing on $(0, a_1)$) and $Q(x)$ (vanishing on $(0, a_2)$) for the boundary value problems $D_j(P, Q, m)$ ($j \in \{1, 2\}$, $m \in \{0, 1\}$):
     $$B Y'(x) + (-1)^m P(x) Y(x - a_1) + Q(x) Y(x - a_2) = \lambda Y(x), \quad y_1(0) = y_j(\pi) = 0.$$
   - Equivalence between Carathéodory differential solutions and Volterra delay integral solutions, exactness of two Picard iterations when $a_1, a_2 \ge \pi / 3$, characterization of BVP eigenvalues as zeros of the entire characteristic functions $\Delta_j^m(\lambda)$, integral representations in terms of $L^2$ kernels $K^m(x)$ and $G^m(x)$, and exponential-type growth order at most $1$.
2. **Spectral Asymptotics & Hadamard Uniqueness (Section 2 & Lemma 3.1)**:
   - Rouché zero-counting on disks, multiplicity-preserving enumeration of the eigenvalues $\lambda_{n,j}^m = n + \frac{1-j}{2} + \varkappa_{n,j}^m$ ($n \in \mathbb{Z}$), $\ell^2(\mathbb{Z})$ square-summability of $(\varkappa_{n,j}^m)$, and first-order Fourier asymptotics as $|n| \to \infty$ (Theorem 2.1).
   - Hadamard factorization and uniqueness of $\Delta_1^m(\lambda)$ and $\Delta_2^m(\lambda)$ from their zero divisors / enumerated spectra (Lemma 3.1).
3. **Fourier Kernel Recovery, Uniqueness Including Boundary $a_1 = \pi / 3$, and Iso-Quadrispectral Non-Uniqueness (Section 3)**:
   - $L^2((0, \pi))$ recovery of $K^m$ and $G^m$ from $\Theta_1^m, \Theta_2^m, \Theta_3^m, \Theta_4^m$.
   - Constructive stepwise recovery of $P(x)$ on $(a_1, \pi)$ and $Q(x)$ on $(a_2, \pi)$ proving inverse spectral uniqueness across the full Theorem 3.2 domain $\pi / 3 \le a_1 < 2\pi / 5 < a_2 < \pi$ with $2a_1 + a_2 / 2 \ge \pi$ (including the boundary $a_1 = \pi / 3$ as well as $R_1$ and general ordered delays $\pi / 3 \le a_1 \le a_2 < \pi$ with $2a_1 + a_2 / 2 \ge \pi$) and on $S_1 = \{(a_1, a_2) : 2\pi / 5 \le a_2 < a_1 < \pi\}$ (Remark 3.1).
   - Hilbert-space self-adjointness of the Hankel-type delay operator $M$, $\beta$-independence of characteristic functions and BVP spectra for the general $(P_\beta, Q_\beta)$ family associated to any $L^2$ solution $(h, e_1)$ of $M(e_1) = e_1$, an explicit closed-form $L^2$ eigenpair $(h, e_1)$ yielding unconditional BVP non-uniqueness across the full Theorem 3.3 domain $\pi / 3 \le a_1 < 2\pi / 5$, $\pi / 3 \le a_2 < 2\pi / 3$, $a_1 < a_2$, $2a_1 + a_2 / 2 < \pi$ (including $a_1 = \pi / 3$ and $R_2$), the sharp dichotomy $2a_1 + a_2 / 2 \ge \pi$ across $\pi / 3 \le a_1 < a_2 < \pi$, and the one-delay ($P = 0$) iso-quadrispectral family on $S_2 = S \setminus S_1$ and the lower triangle $\pi / 3 \le a_2 < a_1 < 2\pi / 5$ (Remark 3.1).

## Module Map

All declarations are isolated inside `namespace Papers.arxiv_2308_08439`:

| Module | Source Reference (`DiracTwoDelays.tex`) | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2308_08439/Defs.lean` | Sections 1–3 (Eqs. (1.1), (2.1), (2.3)–(2.4), (3.3)–(3.4), (3.11), (3.13)–(3.14)) | Matrices, `IsDiracPotential`, `IsDiracDelaySol`, `IsDiracBVPSol`, `IsDiracBVPEigenvalue`, Volterra operators, `fundamentalSol`, `charFun`, kernels `kernelK`/`kernelG`, `charIntegral`, delay regions, recovery terms, Hankel operator, and non-uniqueness families. |
| `Papers/arxiv_2308_08439/CharacteristicIntegral.lean` | Sections 1–2 (Eqs. (1.1), (2.1), (2.2)) | Carathéodory ODE $\leftrightarrow$ Volterra integral equation equivalence, 2-step Picard exactness for $a_1, a_2 \ge \pi / 3$, and BVP eigenvalue $\leftrightarrow$ `charFun` root equivalence. |
| `Papers/arxiv_2308_08439/CharacteristicKernel.lean` | Section 2 (Eqs. (2.5), (2.6)) | First and second Picard iterate evaluations at $x = \pi$ and $L^2([0, \pi])$ regularity of `kernelK` and `kernelG`. |
| `Papers/arxiv_2308_08439/CharacteristicFunction.lean` | Section 2 (Eqs. (2.3), (2.4)) | Integral representations of $\Delta_1^m$ and $\Delta_2^m$, entirety on $\mathbb{C}$, exponential bounds, and growth order $\le 1$. |
| `Papers/arxiv_2308_08439/RoucheZeroCount.lean` | Section 2 (Theorem 2.1 setup) | Rouché zero-counting on disks via continuous logarithms and uniform strip/circle perturbation bounds. |
| `Papers/arxiv_2308_08439/SpectrumEnumeration.lean` | Section 2 (Theorem 2.1) | Asymptotic localization of eigenvalues near $n - j / 2$ and global multiplicity-preserving enumeration $(\lambda_{n,j}^m)_{n \in \mathbb{Z}}$. |
| `Papers/arxiv_2308_08439/SpectralAsymptotics.lean` | Section 2 (Theorem 2.1) | $\ell^2(\mathbb{Z})$ summability and first-order Fourier asymptotic formula for $\varkappa_{n,j}^m$, plus counterexample to the swapped $\sin/\cos$ display. |
| `Papers/arxiv_2308_08439/InfiniteProduct.lean` | Section 3 (Lemma 3.1 infrastructure) | Order-one exponential rigidity ($q_2 = 0$), Euler sine/cosine `tprod` identities, locally uniform convergence, divisor orders, and ray/lattice ratio limits for $\ell^2$-perturbed genus-one products. |
| `Papers/arxiv_2308_08439/CharacteristicAsymptotics.lean` | Section 3 (Lemma 3.1 setup) | Imaginary-axis, diagonal-ray, and real-lattice asymptotic normalization limits for $\Delta_1^m$ and $\Delta_2^m$ via the Riemann–Lebesgue lemma. |
| `Papers/arxiv_2308_08439/HadamardFactorization.lean` | Section 3 (Lemma 3.1) | Hadamard divisor uniqueness, linear-exponent genus-one factorization ($q_2 = 0$), explicit normalized infinite-product formulas for $\Delta_1^m, \Delta_2^m$, and overall sign counterexamples. |
| `Papers/arxiv_2308_08439/FourierRecovery.lean` | Section 3 (Eqs. (3.1), (3.2)) | $L^2((0, \pi))$ Fourier series recovery of $K^m$ and $G^m$ from $\Theta_1^m, \dots, \Theta_4^m$, plus counterexample to the transposed $\Theta_3^m, \Theta_4^m$ display in Eq. (3.2). |
| `Papers/arxiv_2308_08439/PotentialRecovery.lean` | Section 3 (Eqs. (3.3), (3.4), (3.5)–(3.10), Theorem 3.2, Remark 3.1) | Constructive recovery formulas, piecewise kernel expansions, kernel-to-potential uniqueness on $R_1$ and $S_1$, and recovery-coefficient counterexamples. |
| `Papers/arxiv_2308_08439/NonUniqueness.lean` | Section 3 (Eqs. (3.11), (3.12), (3.13)–(3.16), Theorem 3.3, Remark 3.1) | Self-adjointness of `hankelDelayOp`, closed-form $L^2$ eigenpair $(h, e_1)$, and $\beta$-independent characteristic integrals on $R_2$ and $S_2$. |
| `Papers/arxiv_2308_08439/InverseProblem.lean` | Section 3 (Theorems 3.2, 3.3, Remark 3.1) | End-to-end BVP inverse spectral uniqueness and non-uniqueness theorems across the full closed-at-$\pi / 3$ Theorem 3.2 and Theorem 3.3 domains (including general $(h, e_1)$ Hankel eigenpair families and the sharp $2a_1 + a_2 / 2 \ge \pi$ dichotomy), $R_1, R_2, S_1, S_2$, and intended-domain joint non-vacuity witnesses. |
