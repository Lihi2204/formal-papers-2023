# Synthesis of Data-Driven Nonlinear State Observers using Lipschitz-Bounded Neural Networks (`arXiv:2310.03187v1`)

Formalization in Lean 4 (`v4.36.0`) with standard axioms (`propext`, `Classical.choice`, `Quot.sound`) of Wentao Tang, *"Synthesis of Data-Driven Nonlinear State Observers using Lipschitz-Bounded Neural Networks"* (`arXiv:2310.03187v1`).

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source (`LipschitzNeuralObserver_20230911.tex`, `arXiv:2310.03187v1`) during formalization, together with the repaired Lean 4 statements in [`Preliminaries.lean`](Papers/arxiv_2310_03187/Preliminaries.lean) and [`GeneralizationBound.lean`](Papers/arxiv_2310_03187/GeneralizationBound.lean) and compiling Lean counterexamples on genuine carriers in [`ErrataCounterexamples.lean`](Papers/arxiv_2310_03187/ErrataCounterexamples.lean).

---

### 1. Markov Inequality Confidence Quantile (Section 3, Eq. (15), lines 242–245)

#### Compiled Source Statement
For the empirical average of squared observer noise $Y = \frac{1}{m}\sum_{i=1}^m \|v_i\|^2 \ge 0$ satisfying $\mathbb{E}[Y] = h^2 \sigma^2$ and confidence level $\alpha \in (0, 1)$, Eq. (15) asserts that with probability at least $1 - \alpha/2$,
$$
\frac{1}{m}\sum_{i=1}^m \|v_i\|^2 \le \frac{1}{1 - \alpha/2} h^2 \sigma^2.
$$

#### Note
By Markov's inequality, for a nonnegative integrable random variable $Y$ with $\mathbb{E}[Y] \le \mu_0$ and threshold $c > 0$, $\mathbb{P}(Y > c) \le \mathbb{E}[Y] / c$. Equating $\mu_0 / c = \alpha / 2$ yields the threshold
$$
c = \frac{2}{\alpha} \mu_0 = \frac{2}{\alpha} h^2 \sigma^2,
$$
whereas $\frac{1}{1 - \alpha/2} h^2 \sigma^2$ approaches $h^2 \sigma^2$ (rather than growing like $2/\alpha$) as $\alpha \to 0^+$.

#### Lean Counterexamples and Amended Statement
- **Discrete counterexample** (`Papers.arxiv_2310_03187.markov_paper_quantile_counterexample` in [`ErrataCounterexamples.lean`](Papers/arxiv_2310_03187/ErrataCounterexamples.lean)): On `Bool` with the fair Bernoulli distribution (`fairCoinPMF`), the nonnegative variable $Y(\text{true}) = 2$, $Y(\text{false}) = 0$ satisfies $\mathbb{E}[Y] = 1 = h^2 \sigma^2$ ($h = \sigma = 1$), yet at $\alpha = 1/5$ ($0 < \alpha < 1$),
  $$
  \mathbb{P}\!\left(Y \le \frac{1}{1 - \alpha/2} h^2 \sigma^2\right) = \mathbb{P}\!\left(Y \le \frac{10}{9}\right) = \frac{1}{2} < \frac{9}{10} = 1 - \frac{\alpha}{2}.
  $$
- **Continuous Gaussian counterexample** (`Papers.arxiv_2310_03187.markov_gaussian_quantile_counterexample` in [`ErrataCounterexamples.lean`](Papers/arxiv_2310_03187/ErrataCounterexamples.lean)): For $v \sim \mathcal{N}(0, 1)$ (`gaussianReal 0 1`) at $\alpha = 1/5$, $\mathbb{E}[v] = 0$ and $\mathbb{E}[v^2] = 1$, while $\mathbb{P}(v^2 \le (1 - \alpha/2)^{-1}) < 1 - \alpha/2$.
- **Amended theorem** (`Papers.arxiv_2310_03187.prob_mean_noiseSq_gt_le` in [`GeneralizationBound.lean`](Papers/arxiv_2310_03187/GeneralizationBound.lean)): Proves $\mathbb{P}(Y > \frac{2}{\alpha} \mu_0) \le \alpha / 2$ for every $\alpha > 0$ and nonnegative integrable $Y$ with $\mathbb{E}[Y] \le \mu_0$.

---

### 2. Observer Perturbation Lipschitz Bound and Origin Normalization (Section 3, Eq. (9) & line 215)

#### Compiled Source Statement
Following Assumption 4, Eq. (9) writes
$$
\|S(T(x_i) + \delta_i + \delta_i' \mid \theta) - S(T(x_i) \mid \theta)\| \le L_S(\theta) L_T (\|v_i\| + \epsilon),
$$
and line 215 states: *"Denote $D$ as the essential upper bound of $\|x\|$ on the distribution $\mathcal{F}$. As such, without loss of generality, let $S(T(0)) = 0$."*

#### Note
1. **Extraneous factor $L_T$**: Since $S(\cdot \mid \theta) : \mathbb{R}^{n_z} \to \mathbb{R}^n$ is $L_S(\theta)$-Lipschitz on the observer state space $\mathbb{R}^{n_z}$ and the perturbation $v_i + v_i'$ enters directly in $\mathbb{R}^{n_z}$ rather than through $T$, Lipschitz continuity gives
   $$
   \|S(T(x_i) + v_i + v_i' \mid \theta) - S(T(x_i) \mid \theta)\| \le L_S(\theta) \|v_i + v_i'\| \le L_S(\theta) (\|v_i\| + \epsilon),
   $$
   without multiplying by $L_T$. When $L_T < 1$, multiplying by $L_T$ underestimates the perturbation.
2. **Non-invariance under $S(T(0)) = 0$**: Translating $S$ by $-S(T(0))$ changes the loss $\|x - S(z)\|^2$ unless the target state $x$ is translated by the same offset, which alters the norm bound $\|x\| \le D$. Hence $S(T(0)) = 0$ does not hold without loss of generality.
3. **Perturbation expansion and Cauchy–Schwarz factor (Eqs. (11)–(13), lines 216–236)**: Expanding $\|x_i - S(T(x_i) \mid \theta)\|^2 \le (\|x_i - S(z_i \mid \theta)\| + \|S(z_i \mid \theta) - S(T(x_i) \mid \theta)\|)^2$ produces the cross-term factor $2$ (omitted in Eqs. (11)–(12)) and scales with $L_S(\theta)$ rather than $(L_S(\theta) L_T + 1)^2$. In addition, Eq. (13) omits the $1/m$ factor inside $(\sum_{i=1}^m \|v_i\|^2)^{1/2}$ (which is a valid weakening for $m \ge 1$, though subsequent substitution of $\mathbb{E}[\frac{1}{m}\sum_{i=1}^m \|v_i\|^2] = h^2 \sigma^2$ requires the normalized root $(\frac{1}{m}\sum_{i=1}^m \|v_i\|^2)^{1/2}$).

#### Lean Counterexamples and Amended Statements
- **Spurious $L_T$ counterexample** (`Papers.arxiv_2310_03187.line213_spurious_lt_counterexample` in [`ErrataCounterexamples.lean`](Papers/arxiv_2310_03187/ErrataCounterexamples.lean)): Constructs a valid `(1, 1, 3)` KKL observer, smooth 1D plant, exact KKL immersion $T$ with $L_T = 1/10$, linear readout $S$ with $L_S = 10$, and unit perturbation $v \in \mathbb{R}^3$ where $\|S(T(0) + v) - S(T(0))\| = 10 > 1 = L_S L_T \|v\|$.
- **Origin-normalization counterexample** (`Papers.arxiv_2310_03187.line215_nonzero_origin_counterexample` in [`ErrataCounterexamples.lean`](Papers/arxiv_2310_03187/ErrataCounterexamples.lean)): Constructs a valid `(1, 1, 3)` KKL observer, smooth 1D plant on $\mathcal{X} = \overline{B}(0, 1)$ ($D = 1$), exact $1$-Lipschitz immersion $T$ with $T(0) = 0$, and affine $1$-Lipschitz readout $S$ with $S(T(0)) \neq 0$ such that $\|x - S(T(x))\| = 5 > 2 = (L_S L_T + 1) D$ for all $x \in \mathcal{X}$.
- **Amended lemmas** (`norm_sub_comp_le_of_lipschitz`, `cleanEmpiricalLoss_le_of_perturbation`, `mean_norm_le_sqrt_mean_sq_norm`, and `cleanEmpiricalLoss_le_of_perturbation_cs` in [`GeneralizationBound.lean`](Papers/arxiv_2310_03187/GeneralizationBound.lean)): Retain the explicit offset $b_0 = \|S(T(0) \mid \theta)\|$ in $M = (L_S(\theta) L_T + 1) D + \|S(T(0) \mid \theta)\|$, use $L_S(\theta)(\|v_i\| + \epsilon)$ with the exact cross-term coefficient $2 L_S(\theta)(M + L_S(\theta)\epsilon)$, and apply Cauchy–Schwarz with the $m^{-1}$ normalization factor.

---

### 3. Theorem 1 Generalization Error Bound (Section 3, Eqs. (18)–(19), lines 269–284)

#### Compiled Source Statement
Theorem 1 states that with confidence $1 - \alpha$ ($\alpha \in (0, 1)$),
$$
R_S(\theta) < \hat{R}_S(\theta) + (L_S(\theta) L_T + 1)^2 \Delta(h, \sigma, \alpha, \epsilon),
$$
where
$$
\Delta(h, \sigma, \alpha, \epsilon) = D^2 \sqrt{\frac{\ln(4/\alpha)}{2m}} + \frac{h^2\sigma^2}{1-\alpha/2} + (D + 2\epsilon)\frac{h\sigma}{\sqrt{1-\alpha/2}} + (D+\epsilon)\epsilon.
$$

#### Note
Combining the inverted Markov quantile $(1 - \alpha/2)^{-1}$ and the perturbation scaling $(L_S(\theta) L_T + 1)^2$ produces an invalid bound: when $L_T \ll 1$ and $L_S(\theta)$ is large, $L_S(\theta) L_T$ stays $O(1)$ while the actual noise amplification scales with $L_S(\theta)^2$, so the right-hand side can fall strictly below $R_S(\theta)$ with probability $1 > 1 - \alpha$. Additionally, strict inequality `$<$' fails in noiseless deterministic configurations ($h \sigma = \epsilon = 0$ and zero state variance), and the one-sided Hoeffding tail for $R_S(\theta) - \hat{R}_{S,\text{clean}}(\theta)$ yields $\ln(2/\alpha)$ (with $\ln(4/\alpha)$ also valid by weakening).

#### Lean Counterexample and Amended Theorems
- **Theorem 1 counterexample** (`Papers.arxiv_2310_03187.theorem1_paper_formula_counterexample` in [`ErrataCounterexamples.lean`](Papers/arxiv_2310_03187/ErrataCounterexamples.lean)): Exhibits a valid `(1, 1, 3)` KKL observer `obs` (`obs.h2Norm ^ 2 = 1 / 2`), smooth 1D plant `sys` on $\mathcal{X} = \overline{B}(0, 1)$ ($D = 1$), exact immersion $T$ with $L_T = 1/1000$ and $T(0) = 0$, explicit 1-hidden-layer ReLU network $S$ with $L_S = 1000$ and $S(T(0)) = 0$, and $m = 64$ i.i.d. Rademacher noise samples at $\sigma = \sqrt{2}/500$, $\epsilon = 0$, $\alpha = 1/2$, for which every sample $\omega \in \{0, 1\}^{64}$ violates the literal bound in Eqs. (18)–(19) (so the event where the bound holds has probability $0 < 1/2 = 1 - \alpha$).
- **Amended theorems** (`generalizationExcess`, `generalization_loss_bound`, `wangManchester_kkl_generalization_loss_bound`, and `wangManchester_kkl_ltiH2_generalization_loss_bound` in [`GeneralizationBound.lean`](Papers/arxiv_2310_03187/GeneralizationBound.lean)): Prove with confidence at least $1 - \alpha$ that
  $$
  R_S(\theta) \le \hat{R}_S(\theta) + M^2 \sqrt{\frac{\ln(2/\alpha)}{2m}} + L_S(\theta)^2 \frac{2 h^2 \sigma^2}{\alpha} + 2 L_S(\theta)(M + L_S(\theta)\epsilon)\sqrt{\frac{2}{\alpha}} h\sigma + 2 L_S(\theta) M \epsilon + L_S(\theta)^2 \epsilon^2,
  $$
  where $M = (L_S(\theta) L_T + 1) D + \|S(T(0) \mid \theta)\|$.

---

### 4. Fact 1 Domain Conditions and Backward Escape Time (Section 2.1, Definition 1 & Fact 1, lines 95–101)

#### Compiled Source Statement
In Section 2.1:
1. Definition 1 defines $\varsigma_{\mathcal{O}}(\xi) = \inf \{ t \mid \Phi_t(\xi) \in \mathcal{O} \}$ and calls system (1) $(\mathcal{O}, \epsilon)$-backward distinguishable if for any distinct $\xi, \xi' \in \mathcal{X}$, there exists a negative $t > \varsigma_{\mathcal{O}+\epsilon}(\xi) \wedge \varsigma_{\mathcal{O}+\epsilon}(\xi')$ such that $h(\Phi_t(\xi)) \neq h(\Phi_t(\xi'))$.
2. Fact 1 (citing Brivadis et al., 2023) states that if there exist an open set $\mathcal{O} \subseteq \bar{\mathcal{X}}$ and $\epsilon > 0$ such that system (1) is $(\mathcal{O}, \epsilon)$-backward distinguishable, then there exists $\rho > 0$ such that for Lebesgue-almost every $(A, B) \in \mathbb{R}^{(2n+1)\times(2n+1)} \times \mathbb{R}^{(2n+1)}$ with $A + \rho I$ Hurwitz, there exists an immersion $T : \mathcal{O} \to \mathbb{R}^{2n+1}$ solving the PDE (3).

#### Note
1. **Unrestricted infimum and lattice connective in Definition 1**: Writing $\inf \{ t \mid \Phi_t(\xi) \in \mathcal{O} \}$ over all $t \in \mathbb{R}$ rather than the backward escape instant $\inf \{ t \le 0 \mid \forall s \in [t, 0],\; \Phi_s(\xi) \in \mathcal{O} \}$ allows trajectories that leave $\mathcal{O}$ in backward time and later re-enter $\mathcal{O}$ to yield a strictly earlier time (`paperLiteralInfTime_le_backwardEscapeTime` and `exists_paperLiteralInfTime_lt_backwardEscapeTime` in [`Preliminaries.lean`](Papers/arxiv_2310_03187/Preliminaries.lean)). Moreover, combining the two trajectories' escape instants with $\wedge$ ($\min$) instead of $\vee$ ($\max$) would require $t$ to postdate only the earlier of the two exit times rather than keeping both trajectories $\Phi_s(\xi)$ and $\Phi_s(\xi')$ inside $\mathcal{O} + \epsilon$ on $[t, 0]$.
2. **Closure domain $\mathcal{O} \subseteq \bar{\mathcal{X}}$**: Because backward distinguishability only tests points $\xi, \xi' \in \mathcal{X}$, allowing $\mathcal{O} \subseteq \overline{\mathcal{X}}$ instead of $\mathcal{O} \subseteq \mathcal{X}$ permits boundary points in $\mathcal{O} \setminus \mathcal{X}$ where the immersion condition fails (`fact1_closure_domain_counterexample` in [`ErrataCounterexamples.lean`](Papers/arxiv_2310_03187/ErrataCounterexamples.lean) gives a polynomial system on $\mathcal{X} = \{x \in \mathbb{R}^2 : \|x\| < 1/2,\; x_1 \neq 0\}$ and $\mathcal{O} = B(0, 1/2) \subseteq \overline{\mathcal{X}}$ that is $(\mathcal{O}, 1)$-backward distinguishable, yet every $C^1$ KKL PDE solution $T$ on $\mathcal{O}$ with $A + 2I$ Hurwitz has vanishing partial derivative $\frac{\partial T}{\partial x_0}(0) = 0$).
3. **Omitted boundedness hypothesis**: As established in Brivadis et al. (2023), existence of a global immersion on $\mathcal{O}$ requires $\mathcal{X}$ (or $\mathcal{O}$) to be bounded (so backward trajectories cannot escape to infinity or create resonance curves). On unbounded $\mathcal{X} = \mathcal{O} = \mathbb{R}^2$, `fact1_unbounded_domain_counterexample` in [`ErrataCounterexamples.lean`](Papers/arxiv_2310_03187/ErrataCounterexamples.lean) exhibits a complete $C^\infty$ system that is $(\mathbb{R}^2, \epsilon)$-backward distinguishable for every $\epsilon > 0$, yet for every $\rho > 0$ and every diagonal Hurwitz matrix $A = -\mathrm{diag}(d_1, \dots, d_{n_z})$ having an eigenvalue $-d_i < -\max(\rho, 1)$ with $B_i \neq 0$ (including an explicit controllable `KKLObserverSystem 2 1 5`), resonance along $x_0 = \ln d_i$ precludes any $C^1$ KKL PDE solution on $\mathbb{R}^2$.

#### Repaired Formalization
- [`Preliminaries.lean`](Papers/arxiv_2310_03187/Preliminaries.lean) defines `backwardEscapeTime` over backward-invariant intervals $[t, 0]$, formalizes `IsBackwardDistinguishable` on $\mathcal{O} \subseteq \mathcal{X}$ using $\max(\varsigma_{\mathcal{O}+\epsilon}(\xi_1), \varsigma_{\mathcal{O}+\epsilon}(\xi_2)) < t < 0$ (with spatial thickening monotonicity `IsBackwardDistinguishable.mono`), and proves constructive improper-integral and Sylvester–Rosenblum KKL immersion existence theorems (`exists_kklImmersion_of_spectralGap` and `exists_linear_kklImmersion_of_disjointSpectrum`) under standard Lean axioms.

## Source & Attribution

- **Title**: *Synthesis of Data-Driven Nonlinear State Observers using Lipschitz-Bounded Neural Networks*
- **Author(s)**: Wentao Tang
- **Copyright**: Copyright © 2023 Wentao Tang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.03187 (`arXiv:2310.03187v1`); arXiv eess.SY (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Formalization Boundaries

All paper-specific definitions, theorems, witnesses, and counterexamples are organized inside namespace `Papers.arxiv_2310_03187` and exported through [`Papers/arxiv_2310_03187.lean`](Papers/arxiv_2310_03187/). Every theorem is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without introducing extra axioms.

To keep the formalization completely unconditional under standard Lean axioms, the following explicit modeling boundaries apply:

1. **Generic Nonlinear KKL Immersion Existence (Section 2.1, Fact 1)**: The paper cites Brivadis et al. (2023) for Lebesgue almost-everywhere existence of nonlinear immersions $T : \mathcal{O} \to \mathbb{R}^{2n+1}$ on bounded invariant backward-distinguishable domains. Rather than asserting that external measure-theoretic generic existence theorem as an axiom, we prove constructive Bochner-integral and algebraic Sylvester–Rosenblum KKL immersion existence theorems (`exists_kklImmersion_of_spectralGap` and `exists_linear_kklImmersion_of_disjointSpectrum`) under standard Lean axioms, and document the domain hypotheses required by Fact 1 in `## Formalization Notes`.
2. **Stationary Sampling and Continuous-Time White Noise (Section 3, Assumptions 1–2)**: In the statistical generalization analysis, stationary sampling along a trajectory (Assumption 1) is modeled directly by independent identically distributed state samples $X_1, \dots, X_m$, and the continuous-time white-noise covariance relation $\mathbb{E}[\|v_i\|^2] = h^2 \sigma^2$ (Assumption 2) is taken as an explicit second-moment hypothesis rather than derived from continuous-time stochastic differential equations and white-noise distributions.
3. **Repaired Generalization Constants (Section 3, Eqs. (9)–(19) and Theorem 1)**: The literal perturbation constants and inverted Markov confidence quantile $(1 - \alpha/2)^{-1}$ in `arXiv:2310.03187v1` admit explicit counterexamples; `GeneralizationBound.lean` formalizes the amended bound `generalizationExcess` and proves `generalization_loss_bound`, while `ErrataCounterexamples.lean` provides compiling counterexamples to the unmodified expressions (see `## Formalization Notes`).
4. **Numerical Experiments (Section 4, Figs. 2–5)**: We formalize the exact 3D chaotic Lorenz ODE vector field and output map, the 4D diagonal Hurwitz observer filter $(A, B)$ with certified Hurwitz stability, Kalman controllability, and $H_2$ norm $h^2 = 15/16$, the 2-hidden-layer width-8 Wang–Manchester network (`292` parameters), the noise-vs-Lipschitz trade-off inequalities, and a joint intended-domain non-vacuity witness. Empirical PyTorch SGD training trajectories, `cvxpy` semidefinite-program Lipschitz estimates, and numerical ODE plots are experimental runs not simulated inside Lean.

## Module Overview

| Source Section (`arXiv:2310.03187v1`) | Lean Module | Main Formalized Content |
|:--- |:--- |:--- |
| Umbrella export | [`Papers/arxiv_2310_03187.lean`](Papers/arxiv_2310_03187/) | Re-exports all four paper modules |
| Section 2 (Preliminaries, Eqs. (1)–(6), Defs. 1–3, Fact 1) | [`Preliminaries.lean`](Papers/arxiv_2310_03187/Preliminaries.lean) | `AutonomousSystem`, `KKLObserverSystem`, KKL PDE and exponential/asymptotic convergence, `IsBackwardDistinguishable`, constructive/Sylvester KKL existence, `SandwichLayer`, `NeuralObserverNet`, global Lipschitz bound |
| Section 3 (Generalization Analysis, Eqs. (7)–(19), Theorem 1, Remark 1) | [`GeneralizationBound.lean`](Papers/arxiv_2310_03187/GeneralizationBound.lean) | `empiricalLoss`, `generalizationLoss`, `generalizationExcess`, perturbation & Cauchy–Schwarz bounds, Markov & Hoeffding tail inequalities, `generalization_loss_bound`, `wangManchester_kkl_generalization_loss_bound`, `wangManchester_kkl_ltiH2_generalization_loss_bound`, `generalizationExcess_mono_lipschitz` |
| Section 4 (Lorenz Case Study, Eq. (20), Figs. 3–4) & Non-Vacuity | [`LorenzCaseStudy.lean`](Papers/arxiv_2310_03187/LorenzCaseStudy.lean) | `lorenzField`, `lorenzSystem`, `(lorenzLtiA, lorenzLtiB)` Hurwitz/controllability/$H_2$ norm (`15/16`), `lorenzObserverNet` (`292` params), noise-vs-Lipschitz trade-off bounds, `exists_nondegenerate_kkl_generalization_witness` |
| Source Discrepancy Witnesses (Section 2.1 & Section 3) | [`ErrataCounterexamples.lean`](Papers/arxiv_2310_03187/ErrataCounterexamples.lean) | Compiling counterexamples for Markov quantile, unmodified Theorem 1, Eq. (9) $L_T$ factor, origin normalization, and Fact 1 closure/unbounded domains |

## Reusable Mathematical Foundations

General-purpose Cayley-transform neural network and continuous-time control theory developed alongside this formalization are housed in reusable `PaperLib` modules:
- `PaperLib.NumericalAnalysis.NeuralNetwork.LipschitzSandwich`: unit-slope-bounded activations, Cayley-transformed $1$-Lipschitz sandwich layers (`SandwichLayer`), half-sandwich layers (`HalfSandwichLayer`), multi-layer Wang–Manchester networks (`WangManchesterNet`), certified Lipschitz bounds, and sharpness counterexamples.
- `PaperLib.Optimization.Control.KKLObserver`: continuous-time KKL immersions (`Dynamics.IsKKLImmersion`), observer error convergence, continuous-time LTI $H_2$ norms (`Dynamics.ltiH2NormSq`, `Dynamics.ltiH2Norm`), improper Bochner-integral KKL immersion construction (`Dynamics.kklIntegralImmersion`), and backward distinguishability (`Dynamics.IsBackwardDistinguishable`).
