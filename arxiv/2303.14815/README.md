# Formalization of `arXiv:2303.14815v2`

**Title:** Mapping dynamical systems with distributed time delays to sets of ordinary differential equations
**Authors:** Daniel Henrik Nevermann and Claudius Gros (`arXiv:2303.14815v2`)
**Source:** `paper.tex`
**Umbrella module:** `Papers.arxiv_2303_14815` (`Papers/arxiv_2303_14815.lean`)

## Source & Attribution

- **Title**: *Mapping dynamical systems with distributed time delays to sets of ordinary differential equations*
- **Author(s)**: Daniel Henrik Nevermann, Claudius Gros
- **Copyright**: Copyright © 2023 Daniel Henrik Nevermann, Claudius Gros (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.14815 (`arXiv:2303.14815v2`); DOI: https://doi.org/10.1088/1751-8121/acea06
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Three minor formalization notes were observed against `paper.tex` (`arXiv:2303.14815v2`); each has a counterexample disproof and sharp repair proved in Lean 4 using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and all downstream results hold and are proved unconditionally:

1. **Section 2 inverse gamma-shape note (`paper.tex:318–324`, `arXiv:2303.14815v2`)**:
   - The prose writes $K(\tau) \propto \tau^x \mathrm{e}^y$ (omitting $-\tau$ in the exponent) when stating the inverse relations $T = (x + 1) / y$ and $N = x + 1$.
   - Literally, $\tau \mapsto c \tau^x \mathrm{e}^y \mathbf{1}_{[0, \infty)}(\tau)$ (or $c \tau^x \mathrm{e}^{y \tau} \mathbf{1}_{[0, \infty)}(\tau)$ with $y > 0$) is not integrable on $(0, \infty)$ for $c > 0, x \ge 0$ and hence cannot define a normalized `Dynamics.IsTimeDelayKernel` (`Papers.arxiv_2303_14815.not_isTimeDelayKernel_rpow_mul_exp_const`, `Papers.arxiv_2303_14815.not_isTimeDelayKernel_rpow_mul_exp_pos` in `KernelSeries.lean`).
   - Replacing $\mathrm{e}^y$ with $\mathrm{e}^{-y \tau}$ ($y > 0$, $x = n \in \mathbb{N}$) gives the normalized Erlang kernel `Dynamics.erlangKernel (n + 1) ((n + 1) / y) (n + 1)` with exact mean $(n + 1) / y$ and variance $(n + 1) / y^2$ (`Papers.arxiv_2303_14815.erlangKernel_of_proportional_gamma`, `Papers.arxiv_2303_14815.gammaShape_inverse_relations` in `KernelSeries.lean`).

2. **Section 5 equilibrium parity note (`paper.tex:1124–1137`, `arXiv:2303.14815v2`)**:
   - For the sinusoidal DDE $\dot{x}(t) = \sin(x(t - T))$ (Eq. (24)), the text states that the fixpoints $x^* = k\pi$ ($k \in \mathbb{N}$) lose stability in a Hopf bifurcation and linearize to Eq. (12) with $a = 1$ and $b = c = 0$.
   - Because $\frac{\mathrm{d}}{\mathrm{d}x}\sin(x)\big|_{x = k\pi} = \cos(k\pi) = (-1)^k$, linearizing around $x^* = k\pi$ ($k \in \mathbb{Z}$) gives $a = -(-1)^k$ and $b = c = 0$ (`Papers.arxiv_2303_14815.hasFDerivAt_sinusoidalVectorField_pi_mul` in `ChaoticDiffusion.lean`).
   - For even $k = 2m$ (including $k = 0 \in \mathbb{N}$), $a = -1$ (`Papers.arxiv_2303_14815.hasFDerivAt_sinusoidalVectorField_even_pi_mul`), and both the single-delay DDE and the $(N+1)$-ODE system admit a strictly positive real characteristic root $\mu > 0$ for every $T \ge 0$ (`Papers.arxiv_2303_14815.exists_pos_root_sinusoidalEvenEquilibrium_dde`) and every $N \ge 1, T > 0$ (`Papers.arxiv_2303_14815.exists_pos_eigenvalue_sinusoidalEvenEquilibrium_ode`); hence even equilibria are unconditionally unstable rather than losing stability at a Hopf threshold.
   - Restricting to odd $k = 2m + 1$ yields $a = 1, b = c = 0$ (`Papers.arxiv_2303_14815.hasFDerivAt_sinusoidalVectorField_odd_pi_mul`), where the stated subcritical stability ($0 \le T < \pi/2$), Hopf bifurcation at $T_{\mathrm{Hopf}} = \pi/2$, supercritical instability ($T > \pi/2$), finite-$N$ Hopf curves ($N \ge 2$), and $1/N$ shift $\pi^3 / 16$ all hold and are proved in `ChaoticDiffusion.lean`.

3. **Appendix rescaling note (`paper.tex:1291–1295`, `arXiv:2303.14815v2`)**:
   - Immediately after Eq. (25), the unnumbered perturbation display writes
     $$P_N(\lambda) = \lambda + b + a \mathrm{e}^{-\lambda T} - \epsilon \left[(b + \lambda) \frac{T^2 \lambda^2}{2}\right] =: P_\infty(\lambda) + C(\lambda, \epsilon) = 0, \qquad \epsilon = \frac{1}{N},$$
     omitting the non-vanishing factor $\mathrm{e}^{-\lambda T}$ on the left-hand side (writing $P_N(\lambda)$ instead of $\mathrm{e}^{-\lambda T} P_N(\lambda)$).
   - Disproved at $a = 2/5, b = 1/10, T = 1, \lambda = 1$ in `Papers.arxiv_2303_14815.not_tendsto_odeCharPolyFun_linearDDECharFun` (`HopfBifurcation.lean`), and sharply repaired by multiplying $P_N(\lambda)$ by $\mathrm{e}^{-\lambda T}$ (`Papers.arxiv_2303_14815.tendsto_exp_mul_odeCharPolyFun` in `HopfBifurcation.lean`, `Papers.arxiv_2303_14815.tendsto_mul_exp_mul_odeCharPolyFun_sub` in `HopfAsymptotics.lean`). Since $\mathrm{e}^{-\lambda T} \ne 0$, the characteristic roots are unchanged and all downstream Appendix perturbation results hold identically.

## Shared `PaperLib` Infrastructure

Reusable domain-agnostic theory imported from `PaperLib`:

- `PaperLib/Dynamics/DistributedDelay/ErlangChain.lean`: Borel time-delay kernels (`Dynamics.IsTimeDelayKernel`), Banach-space Bochner distributed memory functionals (`Dynamics.distributedMemory`), Erlang kernels (`Dynamics.erlangKernel`), identification with `ProbabilityTheory.gammaPDFReal`, raw/central moments and coefficient of variation $1 / \sqrt{m}$, causal convolution semigroup, weak Dirac-delta concentration on Banach spaces ($m_N / N \to r$), quantitative $O(1 / N)$ Hille–Taylor bound and exact $\frac{T^2}{2} x''(t - T)$ leading $1 / N$ asymptotic, and the bidirectional Banach-space linear chain trick (`Dynamics.forall_hasDerivAt_erlangChain_iff`) with past-boundedness sharpness counterexample (`Dynamics.unboundedPastChainWitness`).
- `PaperLib/Dynamics/DistributedDelay/ExponentialShapelet.lean`: half-line orthonormal Laguerre functions (`Dynamics.halfLineLaguerreFun`), Bergé's exponential shapelets (`Dynamics.exponentialShapelet`), unitary weight-stripping isomorphism `Dynamics.gammaToHalfLineL2Equiv` from Gamma-weighted $L^2$ onto unweighted $L^2((0, \infty))$, complete Hilbert bases (`Dynamics.halfLineLaguerreHilbertBasis`, `Dynamics.exponentialShapeletHilbertBasis`), Parseval's identity, finite Gamma/Erlang kernel superpositions, mode-independent constant integral $\sqrt{2\beta}$, scale-matching sparsity, and Cauchy–Schwarz $L^2$ convergence of truncated memory integrals.
- `PaperLib/Dynamics/DistributedDelay/CharacteristicStability.lean`: rescaled delay characteristic functions (`Dynamics.delayCharFun`), spectral stability (`Dynamics.IsSpectrallyStable`), and supercritical right-half-plane root existence (`Dynamics.HasPosRealRoot`, `Dynamics.hasPosRealRoot_exp_neg_of_pi_div_two_lt`).
- `PaperLib/Probability/StochasticProcess/ProjectiveLimit/Gaussian.lean`: existence of nontrivial pre-Brownian motion (`ProbabilityTheory.BrownianReal.exists_nontrivial_isPreBrownianReal`).

## Paper Modules (`Papers/arxiv_2303_14815/`)

All declarations in `Papers/arxiv_2303_14815/` reside strictly inside `namespace Papers.arxiv_2303_14815`:

| Module | Lines | Scope in `paper.tex` (`arXiv:2303.14815v2`) |
| :--- | ---: | :--- |
| `KernelSeries.lean` | 1,072 | Section 2 (lines 220–482): general DDE (Eqs. (1)–(2)), inverse gamma-shape recovery & literal-formula disproof (lines 318–324), auxiliary chain & integration by parts (Eqs. (6)–(8)), bidirectional $(N+1)$-ODE equivalence (Eq. (9)) & past-boundedness sharpness (`Papers.arxiv_2303_14815.erlangChain_pastBoundedness_sharp`), $N \to \infty$ recovery & $1/N$ scaling (Eqs. (5), (10)), infinite-dimensional classical history vs $\mathbb{R}^{N+1}$ (Eq. (11)). |
| `HopfBifurcation.lean` | 1,150 | Section 3.1 (lines 533–690): linear DDE & characteristic function (Eqs. (12)–(13)), primary Hopf critical delay $T_{\mathrm{Hopf}}$ (Eq. (14), including $b = 0$) & crossing velocity, $(N+1) \times (N+1)$ Jacobian & characteristic polynomial $P_N(\lambda)$ (Eqs. (15)–(16)), $N \to \infty$ limit, $N = 1$ / $b \ge a$ stability, and unrescaled-limit disproof `Papers.arxiv_2303_14815.not_tendsto_odeCharPolyFun_linearDDECharFun`. |
| `HopfKernelCurve.lean` | 954 | Section 3.1 (lines 612–690) & Section 5 (lines 1135–1145): finite-$N$ primary Hopf curve ($\theta_N, q_N, T_{\mathrm{Hopf}}^{(N)}$) for all $0 \le b < a$, closed forms at $b = 0$, relative deviation $\mu(T_{\mathrm{Hopf}})$ (Eq. (17)), Hurwitz stability for $b / a > \cos^{N+1}(\pi / (N+1))$ and $0 < T < T_{\mathrm{Hopf}}^{(N)}$, and benchmarks $T_{\mathrm{Hopf}}^{(3)}(0.4, 0.1) = 30$, $T_{\mathrm{Hopf}}^{(2)}(1, 0) = 4$. |
| `HopfAsymptotics.lean` | 1,211 | Section 3.1, Section 5, & Appendix (Section 7, lines 1264–1330): $(1 + x/k)^k = e^x(1 - x^2/(2k) + o(1/k))$ (Eq. (25)), sharply repaired characteristic-polynomial perturbation (`Papers.arxiv_2303_14815.tendsto_mul_exp_mul_odeCharPolyFun_sub`), polynomial perturbation (Eq. (26)), $\lim_{N \to \infty} T_{\mathrm{Hopf}}^{(N)} = T_{\mathrm{Hopf}}$, exact $1/N$ shift $\lim_{N \to \infty} N(T_{\mathrm{Hopf}}^{(N)} - T_{\mathrm{Hopf}}) = k_1(a, b)$ (Eq. (27)) for all $0 \le b < a$, $k_1(a, 0) = \pi^3 / (16a)$, and benchmark $k_1(0.4, 0.1) \approx 9.458$. |
| `MackeyGlass.lean` | 1,084 | Sections 3.2–3.3 (lines 716–997): Mackey–Glass DDE & $(N+1)$-ODE system (Eq. (18)), equilibria $x_1^* = 0$ and $x_2^* = (\alpha/\beta - 1)^{1/\gamma}$, delay-independent instability of $x_1^* = 0$, Fréchet linearization & Hopf onset around $x_2^*$ ($N = 1, 2$ stability vs $N \ge 3$ Hopf curve at standard parameters), strict dissipativity $\mathrm{div}\,V = -\beta - N^2/T < 0$ on $y_N \ge 0$, and ensemble cross-correlation $C_{12}(t) = 1 - D_{12}(t)/(2s^2)$ & four attractor regimes (Eq. (19)). |
| `GenericDelays.lean` | 1,029 | Section 4 (lines 999–1074): $M$-delay discrete mixtures, $(1 + \sum_j N_j)$-ODE equivalence & $\min_j N_j \to \infty$ Dirac limit (Eqs. (20)–(21)), continuous delay distributions & exponential shapelet expansion (Eqs. (22)–(23)), exact $(N+2)$-ODE conversion via single-chain Erlang superposition, $L^2$ convergence, and uniqueness of the sparsity-optimal scale $\beta = T$. |
| `ChaoticDiffusion.lean` | 626 | Section 5 (lines 1076–1195): sinusoidal DDE (Eq. (24)), $(N+1)$-ODE mapping & $1/N$ recovery, parameter rescaling, $2\pi$-shift invariance, equilibrium classification $x^* = k\pi$, even-parity disproof at even $k\pi$ ($a = -1$), sharp odd-$k\pi$ Hopf ($a = 1, b = c = 0$, $T_{\mathrm{Hopf}} = \pi/2$, supercritical root for $T > \pi/2$, finite-$N$ Hopf & $1/N$ shift $\pi^3/16$), and 1D Brownian diffusion (`ProbabilityTheory.IsPreBrownianReal`, `ProbabilityTheory.gaussianReal`). |
| `Papers/arxiv_2303_14815.lean` | 270 | Top-level paper umbrella module. |

## Numerical Figures

Figures 1–7 in `paper.tex` (`figure1.png`, `figure2a_2b.png`, `figure3a_3b.png`, `figure4.png`, `figure5a_5b.png`, `figure6.png`, and `figure7.png`) are numerical ODE/DDE simulation and density-fit plots; their underlying analytical definitions, critical bifurcation thresholds, $1/N$ asymptotic scalings, cross-correlation identities, $2\pi$-shift invariance, and Gaussian diffusion variance-time laws are formalized in Lean 4 above.
