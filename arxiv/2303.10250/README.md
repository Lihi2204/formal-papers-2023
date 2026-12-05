# Discrete-Time High Order Tuner With A Time-Varying Learning Rate (`arXiv:2303.10250v1`)

## Formalization Notes

The notes below record mathematical inaccuracies and typographical slips identified in the compiled
source `main.tex` (`arXiv:2303.10250v1`) during formalization in
Lean 4, together with the Lean counterexamples and sharp corrected statements proved in
`Papers/arxiv_2303_10250/`.

---

### 1. Autoregressive Sign Convention in Parameter Vector (Section 2, Eqs. (1)–(2))

- **Location**: `main.tex`, Section 2, Eqs. (1) and (2).
- **Note**: Eq. (1) writes the autoregressive plant with a minus sign on the
  past outputs,
  $$y_k = -\sum_{i=1}^n a_i^* y_{k-i} + \sum_{j=1}^m b_j^* u_{k-j-d} + \sum_{\ell=1}^p c_\ell^* f_\ell(z_{k-1}, v_{k-d-1}),$$
  whereas Eq. (2) defines the parameter vector with positive entries
  $\theta^* = [a_1^*, \dots, a_n^*, b_1^*, \dots, b_m^*, c_1^*, \dots, c_p^*]^\top$ and
  regressor $\phi_k = [z_{k-1}^\top, v_{k-d-1}^\top, f_1(\dots), \dots, f_p(\dots)]^\top$ with
  $z_{k-1} = [y_{k-1}, \dots, y_{k-n}]^\top$, which yields $+\sum_{i=1}^n a_i^* y_{k-i}$ in
  $\theta^{*\top} \phi_k$.
- **Lean Counterexample & Repair** (`Papers/arxiv_2303_10250/ProblemAndAlgorithm.lean`):
  - `exists_armaLiteralParam_ne_armaPlant` exhibits a concrete plant ($n = 1$, $a_1^* = 1/2$) where
    the literal vector `armaLiteralParam` disagrees with `y_k`.
  - `armaSignedParam` negates the autoregressive block ($-a_1^*, \dots, -a_n^*$), and
    `armaPlant_eq_inner_armaSignedParam` proves $y_k = \langle \theta^*, \phi_k \rangle$ for all
    $k \in \mathbb{Z}$.

---

### 2. Time Domain of Persistent Excitation (Section 2, Definition 2.1, Eq. (7))

- **Location**: `main.tex`, Section 2, Definition 2.1, Eq. (7).
- **Note**: Definition 2.1 requires
  $$\epsilon_1 I \le \sum_{i=k-\Delta T}^{k-1} \phi_i \phi_i^\top \le \epsilon_2 I \quad \text{for all } k \ge 0.$$
  For $0 \le k < \Delta T$, the summation range $k - \Delta T \le i \le k - 1$ includes negative
  indices $i < 0$; on $\mathbb{N}$-indexed regressor sequences (`k : ℕ`), the sum at $k = 0$ is
  empty and equals $0$, which cannot satisfy $\epsilon_1 I \le 0$ for $\epsilon_1 > 0$.
- **Lean Counterexample & Repair** (`Papers/arxiv_2303_10250/ProblemAndAlgorithm.lean`):
  - `exists_isPersistentlyExciting_fin2` constructs alternating unit vectors in $\mathbb{R}^2$
    satisfying the condition for all $k \ge \Delta T = 2$ with $\epsilon_1 = \epsilon_2 = 1$ while
    failing at $k = 0$.
  - `IsPersistentlyExciting` states the condition for all $k \ge \Delta T$ on $\mathbb{N}$, and
    `IsPersistentlyExcitingInt` formalizes the two-sided $\mathbb{Z}$-indexed version for
    $k \ge 0$ (`IsPersistentlyExcitingInt.toNat` restricts it to `IsPersistentlyExciting`).

---

### 3. Norm Subscript Typo in $\ell_p$ Definition (Section 2, Definition 2.2, Eq. (8))

- **Location**: `main.tex`, Section 2, Definition 2.2, Eq. (8).
- **Note**: For $p \in [1, \infty)$, Eq. (8) writes
  $\|\xi\|_\infty = \lim_{k\to\infty} \left(\sum_{i=0}^k \|\xi_i\|^p\right)^{1/p} < \infty$,
  using the subscript $\infty$ (as in the $\ell_\infty$ norm in Eq. (9)) instead of $\|\xi\|_p$.
- **Lean Formalization** (`Papers/arxiv_2303_10250/ProblemAndAlgorithm.lean`):
  - `memℓp_of_real_iff` and `lp_of_real_norm_eq_tsum_rpow` formalize the $\ell_p$ norm on
    Mathlib's `lp (fun _ : ℕ ↦ E) (ENNReal.ofReal p)`.

---

### 4. Missing $2/\eta$ Term in $c_2$ and Strictness Conditions for UGES (Section 4, Eq. (19) and Proof of Theorem 4.3)

- **Location**: `main.tex`, Section 4, Eq. (19) and the proof of Theorem 4.3.
- **Note**: In the Lyapunov increment inequality in the proof of Theorem 4.3, the coefficient of
  $\frac{(1 - \beta)^2}{\eta} (\theta_k - \vartheta_k)^\top F_{k-1}^{-1} (\theta_k - \vartheta_k)$
  is
  $$\frac{\kappa\eta\mathcal{N}_k}{\lambda[(\eta - \kappa)\mathcal{N}_k + \kappa]} + 2 + 2 A_k \mathcal{N}_k.$$
  Expanding the $+ 2$ summand yields $(1 - \beta)^2 (2 / \eta)$, which was dropped when writing
  $c_2$ in Eq. (19) (`rateConstTwo`). In addition, Theorem 4.3 states the non-strict inequalities
  $\lambda \ge 1$ and $\eta \ge \max\{\eta_{\mathrm{thresh},1}, \eta_{\mathrm{thresh},2}\}$;
  however, when $\lambda = 1$, $c_1 = 0$ and hence $\mu_{\mathrm{eff}} = 0$, so uniform global
  exponential stability (UGES) requires the strict tightening $1 < \lambda$ (together with either
  $\beta = 1$ or $\eta > \max\{\eta_{\mathrm{thresh},1}, \eta_{\mathrm{thresh},2}\}$ so that
  $c_{2,\mathrm{eff}} > 0$ as well).
- **Lean Repair** (`Papers/arxiv_2303_10250/StabilityAnalysis.lean`, `Papers/arxiv_2303_10250/MainTheorem.lean`):
  - `rateConstTwoEff` and `lyapunovDecayRateEff` retain the $2/\eta$ term inside the bracket.
    Because $\eta \ge \eta_{\mathrm{thresh},1}(\lambda, \kappa)$ implies
    $\frac{\kappa}{\lambda(\eta - \kappa)} + \frac{4\lambda}{\eta^2} \le \frac{2}{\eta}$
    (`bracket_le_two_div_eta`), `rateConstTwoEff_nonneg` proves $c_{2,\mathrm{eff}} \ge 0$ for all
    admissible hyperparameters (and `rateConstTwoEff_pos` proves $c_{2,\mathrm{eff}} > 0$ whenever
    $\beta = 1$ or $\eta > \max\{\eta_{\mathrm{thresh},1}, \eta_{\mathrm{thresh},2}\}$), and
    `tunerLyapunov_sub_le_rateConsts` proves the exact descent bound with `rateConstTwoEff`.
  - `theoremFourOne_main` explicitly assumes the strict forgetting condition $1 < \lambda$ (and
    $\beta = 1$ or strict $\eta > \max\{\eta_{\mathrm{thresh},1}, \eta_{\mathrm{thresh},2}\}$) to
    guarantee $\mu_{\mathrm{eff}} > 0$ and UGES.

---

### 5. Matrix-vs-Scalar Notation and Transient Factor in Lemma 4.2 (Section 4)

- **Location**: `main.tex`, Section 4, Lemma 4.2.
- **Note**: Lemma 4.2 states
  $F_{\min}^{-1} I = F_{\Delta T - 1}^{-1} + \frac{\kappa \epsilon_2 I}{\lambda (1 - 1 / \lambda^{\Delta T})}$
  and $F_k \ge F_{\min}$ for all $k \ge 0$. This conflates a scalar multiple of $I$ with a
  matrix expression involving $F_{\Delta T - 1}^{-1}$ and omits the transient factor
  $\lambda^{\Delta T - 1}$ needed on the initial window $0 \le k < \Delta T$, where
  $F_k^{-1} \le \lambda^{\Delta T - 1 - k} F_{\Delta T - 1}^{-1}$.
- **Lean Repair** (`Papers/arxiv_2303_10250/GainBounds.lean`):
  - `inv_gainMatrixHist_le_of_ge_window` proves the exact matrix inverse upper bound for all
    $k \ge \Delta T$.
  - `fMin_le_gainMatrixHist` proves the uniform scalar Loewner lower bound
    $F_{\min} I \le F_k$ for all $k \ge 0$ with
    $F_{\min}^{-1} = \lambda^{\Delta T - 1} M_{\Delta T - 1} + \frac{\kappa \epsilon_2}{\lambda(1 - \lambda^{-\Delta T})}$,
    where $F_{\Delta T - 1}^{-1} \le M_{\Delta T - 1} I$.

---

### 6. Incompatibility Between Lemma 4.1's $F_{\max}^{-1} > 0$ Condition and Theorem 4.3's Threshold on $\eta$ (Section 4)

- **Location**: `main.tex`, Section 4, Lemma 4.1 and Theorem 4.3.
- **Note**: Lemma 4.1 assumes
  $F_{\max}^{-1} = \frac{\kappa \epsilon_1 (\lambda - 1)}{\lambda(\lambda^{\Delta T} - 1)} - (\eta - \kappa)\max_i \|\phi_i\|^2 > 0$,
  whereas Theorem 4.3 assumes $\eta \ge \eta_{\mathrm{thresh},1}(\lambda, \kappa) > 2\lambda > \kappa$
  (and in fact $\eta > 2\kappa$, so $\eta - \kappa > \kappa$). In any positive dimension $d \ge 1$,
  taking the trace of the persistent excitation lower bound
  $\epsilon_1 I_d \le \sum_{i=0}^{\Delta T - 1} \phi_i \phi_i^\top$ gives
  $d \epsilon_1 \le \Delta T \max_i \|\phi_i\|^2$, while $\lambda > 1$ gives
  $\lambda(\lambda^{\Delta T} - 1) > \Delta T(\lambda - 1)$. Consequently
  $$\frac{\kappa \epsilon_1 (\lambda - 1)}{\lambda(\lambda^{\Delta T} - 1)} < \kappa \max_i \|\phi_i\|^2 < (\eta - \kappa) \max_i \|\phi_i\|^2,$$
  so $F_{\max}^{-1} < 0$ for every admissible parameter tuple in positive dimension.
- **Lean Proof & Repair** (`Papers/arxiv_2303_10250/MainTheorem.lean`):
  - `fMaxInv_neg_of_isAdmissibleHyperparams` proves $F_{\max}^{-1} < 0$ under `[Nonempty ι]`,
    $\lambda > 1$, `IsAdmissibleHyperparams`, and `IsPersistentlyExciting`.
  - `theoremFourOne_main` assumes uniform two-sided Loewner gain bounds
    $F_{\min} I \le F_k \le F_{\max} I$ ($F_{\min}, F_{\max} > 0$) directly (together with the
    strict forgetting condition $1 < \lambda$ for UGES), and
    `exists_theoremFourOne_main_nonvacuous` proves on $\mathbb{R}^2$ ($\lambda = 1.01$, $\kappa = 1$,
    $\beta = 1$, $\eta = 8$, $F_0 = I$) that all hypotheses of `theoremFourOne_main` hold
    simultaneously.

---

### 7. Omitted Gain Scaling Factors $F_{\max}$ and $F_{\min}$ in Theorem 4.3(ii) (Section 4)

- **Location**: `main.tex`, Section 4, Theorem 4.3(ii).
- **Note**: Theorem 4.3(ii) states
  $$\|\vartheta_k - \theta^*\|^2 + \|\theta_k - \vartheta_k\|^2 \le \exp(-\mu k) V_0.$$
  Because $F_{\max}^{-1} I \le F_{k-1}^{-1} \le F_{\min}^{-1} I$, comparing $V_k$ with the
  Euclidean squared error norm introduces a factor $F_{\max}$ on the right-hand side (from
  $F_{\max}^{-1} (\|\vartheta_k - \theta^*\|^2 + \|\theta_k - \vartheta_k\|^2) \le V_k$) and a
  factor $F_{\min}$ in the decay exponent $\mu_{\mathrm{eff}} F_{\min}$ (from
  $\Delta V_k \le -\mu_{\mathrm{eff}} (\|\vartheta_k - \theta^*\|^2 + \|\theta_k - \vartheta_k\|^2) \le -\mu_{\mathrm{eff}} F_{\min} V_k$).
  When $F_0 > I$, the unscaled inequality already fails at $k = 0$.
- **Lean Counterexample & Repair** (`Papers/arxiv_2303_10250/MainTheorem.lean`):
  - `exists_theoremFourOne_literal_exp_bound_counterexample` constructs an admissible system on
    $\mathbb{R}^2$ with $\lambda = 2$, $\kappa = 1$, $\beta = 1$, $\eta = 10$, $F_0 = 100 I$,
    $F_{\max} = 200$, $\vartheta_0 = \theta_0 = 0$, and $\theta^* = [1, 0]^\top$, where at $k = 0$
    the left-hand side equals $1$ while $\exp(-\mu \cdot 0) V_0 = 1/100$.
  - `tunerTrajectory_lyapunov_exp_decay`, `tunerTrajectory_error_exp_decay`, and
    `theoremFourOne_main` prove the sharp scaled exponential decay bound
    $$\|\vartheta_k - \theta^*\|^2 + \|\theta_k - \vartheta_k\|^2 \le F_{\max} \exp(-\mu_{\mathrm{eff}} F_{\min} k) V_0.$$

---

### 8. Forgetting Factor in RLS Covariance Update and Output Index (Section 5.2, Eqs. (24)–(25))

- **Location**: `main.tex`, Section 5.2, Eqs. (24) and (25).
- **Discrepancies**:
  1. Eq. (24) omits the factor $\bar{\lambda}^{-1}$ on the rank-one downdate
     term, writing
     $P_k = \bar{\lambda}^{-1} P_{k-1} - \frac{P_{k-1} \phi_k \phi_k^\top P_{k-1}}{\bar{\lambda} + \phi_k^\top P_{k-1} \phi_k}$
     instead of scaling the entire bracket by $\bar{\lambda}^{-1}$.
  2. Eq. (25) writes the innovation error using $y_{k+1}$ instead of $y_k$.
- **Lean Formalization** (`Papers/arxiv_2303_10250/SimulationsAndExamples.lean`):
  - `rlsCovarianceStep` formalizes the literal covariance update of Eq. (24), for which
    `inv_rlsCovarianceStep_eq` derives the exact Woodbury inverse update
    $P_k^{-1} = \bar{\lambda} P_{k-1}^{-1} + \frac{\bar{\lambda}^2}{\bar{\lambda} + (1 - \bar{\lambda}) \phi_k^\top P_{k-1} \phi_k} \phi_k \phi_k^\top$
    and `rlsCovarianceStep_eq_gainMatrixStep` establishes the exact correspondence with the
    high-order tuner gain update `gainMatrixStep`; `rlsParamStep` uses the current-step output
    $y_k$ (correcting the $y_{k+1}$ index slip in Eq. (25)).

## Source & Attribution

- **Title**: *Discrete-Time High Order Tuner With A Time-Varying Learning Rate*
- **Author(s)**: Yingnan Cui, Anuradha M. Annaswamy
- **Copyright**: Copyright © 2023 Yingnan Cui, Anuradha M. Annaswamy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.10250 (`arXiv:2303.10250v1`); arXiv math.OC (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview

This directory contains a complete, `sorry`-free Lean 4 formalization of Yingnan Cui and
Anuradha M. Annaswamy, *"Discrete-Time High Order Tuner With A Time-Varying Learning Rate"*
(`arXiv:2303.10250v1`). All declarations are verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero external axioms.

The paper introduces a discrete-time high-order tuner (accelerated Nesterov-type parameter
estimator) equipped with a time-varying matrix learning rate $F_k$ incorporating a forgetting
factor $\lambda \ge 1$ and regularization parameters $\kappa, \eta$, and proves global uniform
exponential stability (UGES) under persistent excitation.

## Module Map

### Paper Modules (`Papers/arxiv_2303_10250/`)

- [`Papers/arxiv_2303_10250.lean`](Papers/arxiv_2303_10250/) — Root umbrella module re-exporting
  all five formalization modules below.
- [`ProblemAndAlgorithm.lean`](Papers/arxiv_2303_10250/ProblemAndAlgorithm.lean) — Section 2 nonlinear ARMA plant
  identification model (Eqs. (1)–(2)), squared prediction error loss and
  exact Fréchet/Euclidean gradient (Eqs. (3)–(5)),
  normalized gradient descent and one-step contraction (Eq. (6)), persistent excitation
  and $\ell_p$/$\ell_\infty$ sequence spaces (Definitions 2.1–2.2, Eqs. (7)–(9)), Section 3 Heavy
  Ball baseline (Eq. (13)), discrete-time high-order tuner with time-varying matrix learning
  rate (Eqs. (14)–(16)), and the Woodbury matrix inverse recurrence (Eq. (20)).
- [`GainBounds.lean`](Papers/arxiv_2303_10250/GainBounds.lean) — Section 4 hyperparameter admissibility thresholds
  ($\eta_{\mathrm{thresh},1}(\lambda, \kappa)$ and $\eta_{\mathrm{thresh},2}(\lambda, \beta)$),
  Loewner matrix-inverse order equivalences, and uniform upper and lower gain-matrix Loewner
  bounds under persistent excitation (Lemma 4.1 and Lemma 4.2).
- [`StabilityAnalysis.lean`](Papers/arxiv_2303_10250/StabilityAnalysis.lean) — Section 4 convergence rate constants
  ($c_1$, $c_2$, $c_{2,\mathrm{eff}}$, $\mu$, $\mu_{\mathrm{eff}}$ in Eqs. (17)–(19)),
  the candidate quadratic Lyapunov functional $V_k$ (Eq. (21)) with two-sided quadratic
  bounds, positive-definite Cauchy–Schwarz inequality, exact algebraic expansion of $\Delta V_k$,
  and the one-step Lyapunov descent inequality (`main.tex` Section 4).
- [`MainTheorem.lean`](Papers/arxiv_2303_10250/MainTheorem.lean) — Main convergence theorem (Theorem 4.3(i)–(ii)):
  monotonic nonincrease of $V_k$, $\ell_\infty$ boundedness of parameter
  errors (Theorem 4.3(i)), sharp scaled exponential decay of $V_k$ and parameter errors
  (Theorem 4.3(ii)), $\ell_p$ membership ($1 \le p \le \infty$) and norm convergence to zero,
  uniform global exponential stability (`Dynamics.IsDiscreteNonautonomousUGESUniform`), zero-excitation
  behavior (Remark 6), non-vacuity witness on $\mathbb{R}^2$, incompatibility proof for
  $F_{\max}^{-1} > 0$ under `IsAdmissibleHyperparams`, and an explicit counterexample to the
  unscaled literal bound in Theorem 4.3(ii).
- [`SimulationsAndExamples.lean`](Papers/arxiv_2303_10250/SimulationsAndExamples.lean) — Section 5 second-order linear
  plant (Eq. (22)), persistently exciting and weak-excitation input signals (Section 5.1, Eq. (23)),
  admissibility verification for the simulation hyperparameters ($\lambda = 1.01$,
  $\kappa = 0.7$, $\beta = 0.6$, $\eta = 3.6$), and recursive least squares (RLS) with
  forgetting factor (Section 5.2, Eqs. (24)–(25)).

### Supporting Reusable Foundation (`PaperLib/`)

- [`PaperLib/Dynamics/DifferenceEquation/NonautonomousStability.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Dynamics/DifferenceEquation/NonautonomousStability.lean)
  — General discrete-time nonautonomous orbits (`Dynamics.nonautonomousOrbit`), uniform global
  exponential stability (`Dynamics.IsDiscreteNonautonomousUGES`,
  `Dynamics.IsDiscreteNonautonomousUGESUniform`), exponential decay $\Rightarrow \ell^p$ and norm
  convergence, and the quadratic nonautonomous Lyapunov stability theorem (Theorem 2.1, Eqs.
  (11)–(12) in the source paper, adapted from Chellaboina and Haddad, *Nonlinear Dynamical Systems
  and Control*, 2008).

## Scope & Mathematical Notes

- Every mathematical definition, lemma, theorem, and remark in Sections 2–5 of `arXiv:2303.10250v1`
  is formalized with complete proofs under standard Lean axioms. Section 5 simulation figures
  (Figures 1–6) depict numerical simulation trajectories of the formalized plant, input
  signals, and RLS comparator; the mathematical equations and admissibility conditions underlying
  those simulations are formalized in `SimulationsAndExamples.lean`, while empirical trajectory
  plots themselves are not mathematical claims.
- Several minor typographical or scaling discrepancies in `arXiv:2303.10250v1` (such as sign/index
  conventions in Section 2, the scalar-vs-matrix and initial-transient factors in Lemma 4.2, the
  $2/\eta$ term in $c_2$ and the strict $1 < \lambda$ tightening for UGES, the incompatibility
  between Lemma 4.1's $F_{\max}^{-1} > 0$ condition and Theorem 4.3's threshold on $\eta$, the
  $F_{\max}$ and $F_{\min}$ scaling factors in Theorem 4.3(ii), and the $\bar{\lambda}^{-1}$
  factor in Eq. (24)) are documented with Lean proofs/counterexamples and sharp amended theorems
  in `## Formalization Notes`.
