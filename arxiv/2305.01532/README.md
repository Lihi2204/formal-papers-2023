# Maximal Polarization for Periodic Configurations on the Real Line (`arXiv:2305.01532v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, propositions, corollaries, and main theorems of Markus Faulhuber and Stefan Steinerberger, *"Maximal Polarization for Periodic Configurations on the Real Line"*, *International Mathematics Research Notices* (2024), `arXiv:2305.01532v2`.

## Formalization Notes

### Statement and Proof Notes for `arXiv:2305.01532v2`

Source: Markus Faulhuber and Stefan Steinerberger, *"Maximal Polarization for Periodic Configurations on the Real Line"*, *International Mathematics Research Notices* (2024), `arXiv:2305.01532v2` (`polarization_final_arxiv.tex`), DOI: `https://doi.org/10.1093/imrn/rnae003`.

The Main Result and all main conclusions of the paper hold as stated. While formalizing the arguments in Lean 4, two minor boundary-case discrepancies in intermediate steps were identified and resolved:

1. **Section 5.9 (`polarization_final_arxiv.tex:885`) — Even-`n` Nyquist boundary mode in `\|g_1\|_{L^2}`.**
   In Section 5.7 (lines 813–819), the low-frequency trigonometric polynomial $g_1$ sums over $1 \le |k| \le (n - 1) / 2$, while $g_2$ sums over $(n - 1) / 2 < |k| \le n - 1$. In Section 5.9 (line 885), the uniform lower bound
   $$\|g_1\|_{L^2} \ge \frac{e^{-\pi\alpha ((n-1)/2)^2}}{2} \left(\sum_{j=1}^n \varepsilon_j^2\right)^{1/2}$$
   implicitly assumes that a maximizing Discrete Fourier Transform mode $1 \le k \le n - 1$ from Section 5.8 (line 862) either lies in $1 \le k \le (n - 1) / 2$ or reflects into that range via $k \mapsto n - k$ (line 852). When $n = 2m$ ($m \ge 1$) is even, $\lfloor(n - 1)/2\rfloor = m - 1$, whereas the Nyquist frequency $k = m = n / 2$ is fixed under $k \mapsto 2m - k$ and sits in $g_2$ rather than $g_1$. For the alternating zero-sum perturbation $\varepsilon_j = (-1)^j \delta$ with $0 < \delta \le 2000 n^2 e^{-\pi\alpha(2n - 1)}$, every mode $1 \le |k| \le m - 1$ has vanishing perturbed Fourier coefficient, so $g_1 \equiv 0$ and $\|g_1\|_{L^2([0,1])} = 0$ while $\sum_j \varepsilon_j^2 = 2m\delta^2 > 0$.
   - *Formal witness*: `Papers.arxiv_2305_01532.pertTrigG1_even_alternating_eq_zero` and `Papers.arxiv_2305_01532.errata_even_nyquist_pertTrigG1_l2_zero` in `Papers/arxiv_2305_01532/PartTwoMain.lean`.
   - *Resolution*: Splitting into two cases — Branch 1, where some mode $1 \le k \le \lfloor(n - 1)/2\rfloor$ has DFT norm at least $\frac{1}{2}(\sum_j \varepsilon_j^2)^{1/2}$ (establishing the lower bound on $\|g_1\|_{L^2}$ via `Papers.arxiv_2305_01532.l2_pertTrigG1_ge_of_dftPert` and applying the midpoint Poincaré bound to $g_1$), and Branch 2, where $n = 2r$ is even and DFT energy concentrates at $k = r$ (where an alternating sum over equispaced midpoints cancels all modes $1 \le |k| \le 2r - 1$ except $k = \pm r$ in $g_1 + g_2$) — establishes strict decrease at an equispaced midpoint (`Papers.arxiv_2305_01532.perturbedThetaSum_midpoint_lt_equispaced`) and completes the proof of the Main Result without change to its statement.

2. **Section 6 (Lemma 6.1, `polarization_final_arxiv.tex:934-936`) — Condition $2 \le n$ when shifting a single point.**
   Lemma 6.1 fixes $x_k = (k - 1)/n$ for $k = 2, \dots, n$, lets $x_1 \in [0, 1)$ vary, and asserts that $\min_x p_\alpha(x)$ (equivalently $\min_x f_\alpha(x)$) is maximal if and only if $x_1 = 0$. When $n = 1$, the index set $\{2, \dots, n\}$ is empty, so shifting $x_1 \in (0, 1)$ translates the entire $1$-periodic lattice $\mathbb{Z} + x_1$ and leaves $\min_x p_\alpha(x)$ and $\min_x f_\alpha(x)$ invariant (every $1$-point periodic configuration is equispaced even when $x_1 \ne 0$). In addition, at $n = 2$, the open intervals $(0, 1 - 1/n) = (0, 1/2)$ and $(1/n, 1) = (1/2, 1)$ in the proof (lines 950–952) omit the coalesced midpoint $x_1 = 1/2$.
   - *Formal witness*: `Papers.arxiv_2305_01532.shiftFirstPoint_fin_one_eq`, `Papers.arxiv_2305_01532.not_shiftFirstPoint_iff_fin_one`, `Papers.arxiv_2305_01532.shiftFirstPoint_periodicConfig_fin_one_eq`, and `Papers.arxiv_2305_01532.not_shiftFirstPoint_periodicConfig_iff_fin_one` in `Papers/arxiv_2305_01532/SmallNShift.lean`.
   - *Resolution*: Including the hypothesis $2 \le n$ and treating the coalesced $n = 2, x_1 = 1/2$ case directly yields the sharp equivalence (`Papers.arxiv_2305_01532.shiftFirstPoint_circleThetaSum_max_min_iff`, `Papers.arxiv_2305_01532.shiftFirstPoint_realGaussSum_max_min_iff`, `Papers.arxiv_2305_01532.shiftFirstPoint_periodicConfig_max_min_iff`), from which the global $n = 2$ polarization theorem (`Papers.arxiv_2305_01532.circleThetaSum_min_maximized_fin_two`) follows for all $\alpha > 0$.

## Source & Attribution

- **Title**: *Maximal Polarization for Periodic Configurations on the Real Line*
- **Author(s)**: Markus Faulhuber, Stefan Steinerberger
- **Copyright**: Copyright © 2024 Markus Faulhuber, Stefan Steinerberger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.01532 (`arXiv:2305.01532v2`); DOI: https://doi.org/10.1093/imrn/rnae003; *International Mathematics Research Notices* (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2305_01532/*.lean`) and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint `arXiv:2305.01532v2`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All paper-specific declarations are scoped inside `namespace Papers.arxiv_2305_01532` and built on canonical shared carriers (`UnitAddCircle`, `AddCircle.haarAddCircle`, `AddCircle.periodicTheta`, `AddCircle.heatSemigroup`, `AddCircle.IsEquispaced`, and `AddCircle.periodicThetaEnergy`). Every theorem in the formalization is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Main Result (`PartTwoMain.lean`)**: For every $\alpha > 0$ (and period $P > 0$), there exists $N$ such that for all $n \ge N$, minimum polarization is maximized if and only if the configuration is equispaced — formalized on `UnitAddCircle` (`circleThetaSum_min_maximized_eventually`), on indexed real periodic Gaussian sums (`realGaussSum_one_min_maximized_eventually`, `realGaussSum_min_maximized_eventually`), and on periodic point sets $\Gamma \subset \mathbb{R}$ (`periodicConfig_one_min_maximized_eventually`, `periodicConfig_min_maximized_eventually`).
- **Minimization of Maximal Polarization (`CohnKumarPolarization.lean`)**: Proposition 1.1 (`circleThetaSum_max_minimized_iff_isEquispaced`, `realGaussSum_max_minimized_iff_isEquispaced`, `periodicConfig_max_minimized_iff_isEquispaced`), proved unconditionally from `AddCircle.cohnKumar_periodicThetaEnergy_le` in `PaperLib.Analysis.Fourier.UniversalOptimality` (via the Jacobi triple product and Chebyshev-cone polynomial universal optimality on `UnitAddCircle`), together with direct $n = 1, 2$ cases (`circleThetaSum_max_minimized_fin_one`, `circleThetaSum_max_minimized_fin_two`).
- **Heat Equation Sampling (`HeatSampling.lean`)**: Heat conservation, $L^1$–$L^\infty$ duality, the theta doubling identity, and equispaced sampling optimality for all $n \ge 1$ (`worstCaseHeatSamplingError_minimized_all_n`), eventually in $n$ (`worstCaseHeatSamplingError_minimized_eventually`), and for $n = 1, 2$ (`worstCaseHeatSamplingError_minimized_fin_one`, `worstCaseHeatSamplingError_minimized_fin_two`).
- **Part 1 — Global Fourier & Fejér Stability (`PartOneFourier.lean`)**: Midpoint attainment of the equispaced minimum (`minCircleThetaSum_equispaced_eq_midpoint`), asymptotic expansion (`minCircleThetaSum_equispaced_asymptotic`), zero-mean $L^1$ minimum bound, quantitative McGehee–Pigno–Smith and referee $1/n$ $L^1$ lower bounds (`l1_lower_bound_circleThetaSum_mcGPS`, `l1_lower_bound_circleThetaSum_referee`), exponential decay of sub-grid Fourier modes, and Fejér gap regularity (`optimal_config_exp_close_to_equispaced`).
- **Part 2 — Modified Poincaré & Perturbative Fourier Analysis (`PartTwoTrigPoincare.lean`, `PerturbativeFourier.lean`, `PartTwoMain.lean`)**: Modified Poincaré inequality with endpoint bounds, equispaced midpoint negativity for trigonometric polynomials (`trigPoly_midpoint_min_le`), even-$n$ tightness (`trigPoly_midpoint_even_tightness`), four-part Fourier decomposition (`perturbedThetaSum_eq_add_four`), Discrete Fourier Transform linearization and Plancherel identity (`sum_norm_dftPert_sq_eq`), uniform $L^2$ and $L^\infty$ bounds on intermediate and tail modes, and two-branch midpoint decrease (`perturbedThetaSum_midpoint_lt_equispaced`).
- **Small-$n$ Polarization (`SmallNShift.lean`)**: Single-point shift optimality for $2 \le n$ (`shiftFirstPoint_circleThetaSum_max_min_iff`, `shiftFirstPoint_periodicConfig_max_min_iff`) and global $n = 2$ minimum-maximization for all $\alpha > 0$ (`circleThetaSum_min_maximized_fin_two`, `periodicConfig_min_maximized_fin_two`).

Narrative literature surveys in Sections 2.1–2.3 and Section 2.5 (discussing $\mathsf{E}_8$/Leech lattices, Riesz potentials, 2D lattices, and shift-invariant sampling background without stating new theorems) are outside theorem scope.

## Module Structure

| Module | Paper Section(s) | Key Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2305_01532/Defs.lean` | §1, §3 | `phiGauss`, `realGaussSum`, `realThetaSum`, `circleThetaSum`, `periodicConfig`, scaling, and Poisson summation duality |
| `Papers/arxiv_2305_01532/CohnKumarPolarization.lean` | §1 (Prop. 1.1), §4 | Reduction of maximum polarization to `AddCircle.periodicThetaEnergy`, general-$n$ optimality from Cohn–Kumar, and $n = 1, 2$ cases under standard Lean axioms |
| `Papers/arxiv_2305_01532/PartOneFourier.lean` | §5.1–5.4 | Equispaced midpoint minimum, asymptotics, McGehee–Pigno–Smith & referee $L^1$ bounds, and Fejér stability (`optimal_config_exp_close_to_equispaced`) |
| `Papers/arxiv_2305_01532/PartTwoTrigPoincare.lean` | §5.6 | Modified Poincaré inequality, `trigPoly_midpoint_min_le`, even-$n$ tightness, and unconstrained minimum bound |
| `Papers/arxiv_2305_01532/PerturbativeFourier.lean` | §5.5, §5.7–5.9 | `pertTermA`, `pertTrigG1`, `pertTrigG2`, `pertTailH`, `dftPert` Taylor approximation, and uniform $L^\infty$ bounds |
| `Papers/arxiv_2305_01532/PartTwoMain.lean` | §1 (Main Result), §5.8–5.9 | DFT Plancherel identity, even-$n$ Nyquist witness, two-branch midpoint decrease, and Main Result |
| `Papers/arxiv_2305_01532/HeatSampling.lean` | §2.4 | Heat conservation, $L^1$–$L^\infty$ duality, theta doubling identity, and heat-sampling optimality |
| `Papers/arxiv_2305_01532/SmallNShift.lean` | §6 | `shiftFirstPointConfig` lemma for $2 \le n$, $n = 1$ invariance witnesses, and global $n = 2$ maximal polarization |

Reusable paper-independent background developed for this formalization lives in `PaperLib/NumberTheory/ModularForms/JacobiTheta/PeriodicTheta.lean`, `PaperLib/Analysis/Fourier/FejerStability.lean`, `PaperLib/Analysis/OrthogonalPolynomials/DiscreteCone.lean`, `PaperLib/Analysis/Fourier/ChebyshevOptimality.lean`, `PaperLib/Analysis/Fourier/UniversalOptimality.lean`, and `PaperLib/Analysis/Sobolev/DirichletPoincare.lean`. See `## Formalization Notes` for notes on two boundary-case nuances resolved in Sections 5.9 and 6.
