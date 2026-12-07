# Hopf-Like Bifurcation in a Wave Equation at a Removable Singularity (`arxiv-2302.12092`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of N. Kosovalić & B. Pigott,
*Hopf-like bifurcation in a wave equation at a removable singularity*,
Journal of Differential Equations (2023),
`revision_2023.tex`.

## Source & Attribution

- **Title**: *Hopf-Like Bifurcation in a Wave Equation at a Removable Singularity*
- **Author(s)**: Nemanja Kosovalic, Brian Pigott
- **Copyright**: Copyright © 2023 Nemanja Kosovalic, Brian Pigott (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2302.12092 (`arXiv:2302.12092v2`); Journal of Differential Equations (2023), DOI: https://doi.org/10.1016/j.jde.2023.06.026
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source article. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The formalization proves existence of nontrivial small-amplitude, $C^{k_0}$,
$\frac{2\pi}{\omega}$-time periodic Dirichlet solutions
$$u(t,x) = \rho\cos(\omega t)\sin(x) + v(\omega t, x)$$
of the damped nonlinear wave equation
$$\partial_t^2 u - \partial_x^2 u - \alpha\partial_t\partial_x^2 u + mu = (\partial_t u)^{2p+1}, \qquad u(t, 0) = u(t, \pi) = 0,$$
for arbitrary irrational mass $m > 0$, integer $p \ge 1$, regularity $k_0 \ge 2$, and all
sufficiently small amplitudes $\rho \in (0, M)$, with linear Kelvin–Voigt damping
$\alpha(\rho) \sim \rho^{2p} \to 0^+$ and frequency $\omega(\rho) \to \sqrt{1+m}$ without
Diophantine exclusions or Nash–Moser iteration.

## Architecture & Module Map

### Supporting Sobolev Infrastructure (`PaperLib`)

* [`PaperLib.Analysis.Sobolev.PeriodicBox.Regularity`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Sobolev/PeriodicBox/Regularity.lean):
  generalized periodic-box Sobolev regularity theory (`PeriodicBoxSobolev L s ↪ C^m`, quantitative
  weighted $\ell^1$ bounds, Euclidean Laplacian compatibility, smooth periodic converse
  $C^\infty_{\mathrm{per}} = \bigcap_s H^s_{\mathrm{per}}$, and space-time PDE compatibility).

### Paper Formalization (`Papers.arxiv_2302_12092`)

Umbrella module: [`Papers.arxiv_2302_12092`](Papers/arxiv_2302_12092/).

1. [`Trig.lean`](Papers/arxiv_2302_12092/Trig.lean): 2D torus box `twoPiBox`, Fourier orthogonality, Wallis-type integrals
   `thetaUnnorm` / normalized `thetaNorm`, high-mode Fourier vanishing (`kpVal`,
   , ), and Cauchy–Schwarz bounds.
2. [`Space.lean`](Papers/arxiv_2302_12092/Space.lean): real $x$-odd periodic Sobolev Hilbert space `WaveX s` on
   `PeriodicBoxSobolev box2PiLen s`, kernel orthogonal complement `WaveV s`, basis modes
   `cosSinMode` / `sinSinMode`, projections `projV`, `projSpatialLe`, `projSpatialGt`, and
   Lyapunov–Schmidt splitting `waveX_decomp`.
3. [`Algebra.lean`](Papers/arxiv_2302_12092/Algebra.lean): uniform Sobolev/algebra constant `waveAlgBound`, $x$-parity
   multiplication rules, parity-closed odd-power nonlinearity `waveOddPow`, binomial remainder
   `waveBinomialRest`, and Fréchet `HasDerivAt` chain rules.
4. [`Operators.lean`](Papers/arxiv_2302_12092/Operators.lean): differential multipliers `waveDt`, `waveDxx`, `waveDtxx`,
   linearized wave operator `linWaveOp` / `linWaveOpV`, kernel classification,
   real classical synthesis `evalReal`, Dirichlet boundary conditions, PDE bridge
   `rescaled_classical_pde_of_linWaveOp`, and $L^2((0,2\pi)^2)$ coefficient projections.
5. [`LinearInverse.lean`](Papers/arxiv_2302_12092/LinearInverse.lean): inverse multiplier `linWaveInv`, global and
   high-mode bounds (`invlemma_global`, `invlemma_high` corresponding to ),
   Diophantine small-$k$ bounds (`qrBound_small_k`, `small_inv_lemma`, `small_inv_dAlpha_lemma`),
   joint $(\omega, \alpha)$ continuity, and parameter derivative `linWaveInvDAlpha`.
6. [`RangeEquation.lean`](Papers/arxiv_2302_12092/RangeEquation.lean): Lyapunov–Schmidt range map `rangeMap`, zero
   estimate `nonlinear_zero`, contraction `contraction`, Banach fixed point `rangeSol` and
   `good_re_sol`, joint continuity, and $\alpha$-derivative bound
   `est_der_rangeeq`.
7. [`Bifurcation.lean`](Papers/arxiv_2302_12092/Bifurcation.lean): bifurcation remainder `bifF`, damping
   contraction map `bifMapB` / fixed point `bifAlpha`, continuity of $\alpha(\omega, \rho)$,
   frequency map `bifMapG`, and intermediate-value bifurcation branch `bes_sol`.
8. [`MainTheorem.lean`](Papers/arxiv_2302_12092/MainTheorem.lean): main bifurcation theorems
   `Papers.arxiv_2302_12092.aux_maintheorem` and
   `Papers.arxiv_2302_12092.maintheorem`, concrete irrational-mass
   witness `Papers.arxiv_2302_12092.maintheorem_sqrt_two_witness` ($m = \sqrt{2}, p = 1, k_0 = 2$),
   undamped kernel-mode non-solution witnesses (`cosSinMode_not_undamped_solution`,
   `pure_cosSin_not_undamped_solution`), rational-mass inverse witness
   (`invlemma_global_rational_witness`), and committed counterexamples (`approx_rel_vacuous`,
   `thetaUnnorm_zero_ne_thetaNorm_zero`, `est_der_nonlinear_map_R_sq_counterexample`,
   `est_der_nonlinear_map_sqrt_two_counterexample`).

## Formalization Notes

Every numbered theorem, proposition, lemma, and assumption in
`revision_2023.tex`
(`arXiv:2302.12092v2`) is proved in full under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). Four intermediate formulas and notations in the source text
required sharp mathematical repairs alongside explicit Lean counterexamples:

### 1. Spatial Parity and Banach Algebra Constant in `\eqref{algebra}` (`revision_2023.tex:177-181`, `arXiv:2302.12092v2`)

* **Source claim**: Line 178 states that for $s > 1$, multiplication on $H^s(\mathbb{T}^2)$ is
  inherited by $X^s$ with $\|vw\|_{X^s} \le 2^{2s} \|v\|_{X^s} \|w\|_{X^s}$. Because elements of
  $X^s$ are odd in $x$ ($u(t, -x) = -u(t, x)$), the binary pointwise product of two elements of
  $X^s$ is even in $x$ and generically leaves $X^s$: for $v(t,x) = \cos(t)\sin(x) \in X^s$,
  $v(t,x)^2 = \tfrac{1}{4}(1 + \cos(2t))(1 - \cos(2x))$ has $(0,0)$-Fourier coefficient
  $\tfrac{1}{4} \neq 0$ and does not lie in $X^s$.
* **Committed Lean counterexample**:
  `Papers.arxiv_2302_12092.not_mem_waveXSubmodule_mul_cosSinMode` ([`Algebra.lean`](Papers/arxiv_2302_12092/Algebra.lean))
  proves under all standing hypotheses ($s > 1$) that
  `PeriodicBox.mul _ (cosSinMode s 1 1).1 (cosSinMode s 1 1).1 ∉ waveXSubmodule s`.
* **Repaired formulation and downstream theorems**: Multiplication in `WaveX s` closes under
  odd-arity powers `Papers.arxiv_2302_12092.waveOddPow` (used for $(\partial_t u)^{2p+1}$) and
  products of even and odd powers
  `Papers.arxiv_2302_12092.sobolevPow_mul_sobolevPow_mem_waveXSubmodule` ([`Algebra.lean`](Papers/arxiv_2302_12092/Algebra.lean)),
  using the explicitly proved ambient Banach algebra constant `PeriodicBox.algConst box2PiLen s`
  $= 2^{s+1} \cdot \mathrm{embeddingConst}(L, s)$ and its uniform bound
  `Papers.arxiv_2302_12092.waveAlgBound` on $s \in [k_0 + 10, k_0 + 20]$ across all downstream
  estimates (`nonlinear_zero`, `contraction`, `good_re_sol`, `est_der_nonlinear_map`,
  `est_der_rangeeq`, `Fest`, `bes_sol`, `aux_maintheorem`, `maintheorem`).

### 2. $L^2((0, 2\pi)^2)$ Normalization $\pi^{-2}$ in `\eqref{bifeqRHS}`–`\eqref{be2}` (`revision_2023.tex:731-786`, `arXiv:2302.12092v2`)

* **Source claim**: Equations `\eqref{bifeqRHS}`–`\eqref{bifeq4}`, line 780, and `\eqref{be2}`
  write the $L^2((0, 2\pi)^2)$ orthogonal projection coefficients onto $\sin(t)\sin(x)$ and
  $\cos(t)\sin(x)$ and $\theta(p) = \int_{\mathbb{T}^2}\sin^{2p+2}(t)\sin^{2p+2}(x)\,dt\,dx = (\binom{2p+1}{p}\pi/2^{2p})^2$
  without dividing by $\int_{(0,2\pi)^2}(\sin t\sin x)^2\,dt\,dx = \int_{(0,2\pi)^2}(\cos t\sin x)^2\,dt\,dx = \pi^2$.
* **Committed Lean counterexamples**:
  `Papers.arxiv_2302_12092.integral_twoPiBox_sin_sin_sq`,
  `Papers.arxiv_2302_12092.integral_twoPiBox_cos_sin_sq` ([`Trig.lean`](Papers/arxiv_2302_12092/Trig.lean)), and
  `Papers.arxiv_2302_12092.thetaUnnorm_zero_ne_thetaNorm_zero` ([`MainTheorem.lean`](Papers/arxiv_2302_12092/MainTheorem.lean),
  proving `thetaUnnorm 0 = Real.pi ^ 2 ≠ 1 = thetaNorm 0`).
* **Repaired formulation and downstream theorems**:
  `Papers.arxiv_2302_12092.cosSinCoeff_eq_integral` and
  `Papers.arxiv_2302_12092.sinSinCoeff_eq_integral` ([`Operators.lean`](Papers/arxiv_2302_12092/Operators.lean)) include the
  $(\pi^2)^{-1}$ factor, `Papers.arxiv_2302_12092.thetaNorm` ([`Trig.lean`](Papers/arxiv_2302_12092/Trig.lean)) defines
  $\theta_{\mathrm{norm}}(p) = \theta_{\mathrm{unnorm}}(p)/\pi^2 = (\binom{2p+1}{p}/2^{2p})^2$,
  and `Papers.arxiv_2302_12092.bifEq_iff_integral` ([`Bifurcation.lean`](Papers/arxiv_2302_12092/Bifurcation.lean))
  establishes the exact equivalence with the operator-level bifurcation equations (`Fest`,
  `bes_sol`, `aux_maintheorem`, `maintheorem`).

### 3. Rational Multiplier Ratio Bound in Lemma `\ref{est_der_nonlinear_map}` (`revision_2023.tex:661-664, 680`, `arXiv:2302.12092v2`)

* **Source claim**: In proving Lemma `\ref{est_der_nonlinear_map}`, line 680 states that for
  $(n, k) \in A$ with $k \le K_p + 1$, the second ratio in `\eqref{alpha_rational_exp}`,
  $k^2 \omega^2 n^2 k^4 / |\vartheta(n, k, m, \omega, \alpha)|^4$, is bounded by
  $D(p, m) R(n, k)^2$ where $R(n, k) = k^2 / (k^2 + m - \omega^2 n^2)^2$. For fixed $k \ge 1$ and
  $\omega \neq 0$, as $|n| \to \infty$ the left-hand side behaves like $\Theta(n^{-6})$ while
  $R(n, k)^2 = \Theta(n^{-8})$, so no uniform constant $D$ exists—even under all remaining
  hypotheses of Lemma `\ref{est_der_nonlinear_map}` ($m = \sqrt{2}$ irrational, $p = 1$,
  $W_0 = 5/4 \le \omega = 3/2 \le W_1 = 5/3$, $\rho = 1/2$, $\alpha = 1$).
* **Committed Lean counterexamples**:
  `Papers.arxiv_2302_12092.est_der_nonlinear_map_R_sq_counterexample` (all $m, \alpha \in \mathbb{R}$,
  $\omega \neq 0$, $k \ge 1$) and
  `Papers.arxiv_2302_12092.est_der_nonlinear_map_sqrt_two_counterexample` (concrete instance under
  all hypotheses of Lemma `\ref{est_der_nonlinear_map}`) ([`MainTheorem.lean`](Papers/arxiv_2302_12092/MainTheorem.lean)).
* **Repaired formulation and downstream theorems**:
  `Papers.arxiv_2302_12092.small_inv_dAlpha_lemma` ([`LinearInverse.lean`](Papers/arxiv_2302_12092/LinearInverse.lean))
  bounds $(1 + n^2 + k^2)\omega^2 n^2 k^4 / |\vartheta|^4$ sharply by
  $\omega^2 K^4 (Q(n,k) + 2 R(n,k)) Q(n,k)$ for $1 \le k \le K$, yielding
  `Papers.arxiv_2302_12092.est_der_nonlinear_map`, `Papers.arxiv_2302_12092.est_der_rangeeq`
  ([`RangeEquation.lean`](Papers/arxiv_2302_12092/RangeEquation.lean)), `Papers.arxiv_2302_12092.bes_sol`
  ([`Bifurcation.lean`](Papers/arxiv_2302_12092/Bifurcation.lean)), `Papers.arxiv_2302_12092.aux_maintheorem`, and
  `Papers.arxiv_2302_12092.maintheorem` ([`MainTheorem.lean`](Papers/arxiv_2302_12092/MainTheorem.lean)).

### 4. Asymptotic Relation $x \approx y$ in `revision_2023.tex:141`,  (`revision_2023.tex:121`), and  (`revision_2023.tex:204`) (`arXiv:2302.12092v2`)

* **Source claim**: Line 141 defines `$x \approx y$ means that there is an $\epsilon > 0$ for which $|x - y| < \epsilon$`,
  which holds for every $(x, y) \in \mathbb{R}^2$ (taking $\epsilon = |x - y| + 1$) and thus places
  no constraint on $\omega$ relative to $\sqrt{1 + m}$ in  and
  .
* **Committed Lean counterexample**:
  `Papers.arxiv_2302_12092.approx_rel_vacuous` ([`MainTheorem.lean`](Papers/arxiv_2302_12092/MainTheorem.lean)).
* **Repaired formulation**:
  `Papers.arxiv_2302_12092.aux_maintheorem` and `Papers.arxiv_2302_12092.maintheorem`
  ([`MainTheorem.lean`](Papers/arxiv_2302_12092/MainTheorem.lean)) prove both the quantitative estimate
  `|ω_fn ρ ^ 2 - (1 + m)| ≤ C * ρ ^ (2 * p + 1)` and the convergence
  `Tendsto ω_fn (𝓝[>] 0) (𝓝 (Real.sqrt (1 + m)))`.

## Verification

* Zero `sorry`, zero custom axioms (`#print axioms`: only `[propext, Classical.choice, Quot.sound]`).
* Scoped build, linter, module-system, and static quality checks pass on the final commit.
