# Robust Portfolio Optimization under Ambiguous Chance Constraints (`arXiv:2311.04598v1`)

Lean 4 formalization of Pulak Swain and Akshay Kumar Ojha, *Robust Portfolio Optimization under Ambiguous Chance Constraints* (`arXiv:2311.04598v1`, `template.tex`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical and notational discrepancies identified in the compiled LaTeX source `template.tex` of Pulak Swain and Akshay Kumar Ojha, *Robust Portfolio Optimization under Ambiguous Chance Constraints* (`arXiv:2311.04598v1`), together with compiling Lean counterexamples and amended statements in `Papers/arxiv-2311.04598/`.

### Summary of Findings

1. **Section 3, Eq. (13) (`template.tex` line 318) — Reversed Inequality Sign**
   - **Source statement**: Printed Eq. (13) writes $p(\bm{\mu}, \bm{x}) \ge \psi^+(\alpha^{-1} \bm{\mu}, \bm{x})$, whereas Eq. (11) and Eq. (14) require the upper bound $p(\bm{\mu}, \bm{x}) \le \psi^+(\alpha^{-1} \bm{\mu}, \bm{x})$.
   - **Counterexample**: `Papers.«arxiv-2311.04598».disprove_literal_eq8` (`Papers/arxiv-2311.04598/ErrataSection3And4_1.lean`) takes $\gamma(t) = e^t$, $\alpha = 1$, $P = \delta_0$, $\bm{\mu}^{(0)} = 0$, $\bm{\mu}^{(j)} = 0$, $\tau = -2$, and $\bm{x} = (1/2, 1/2)$, giving $p(\bm{\mu}, \bm{x}) = 0 < e^{-2} = \psi^+(\alpha^{-1}\bm{\mu}, \bm{x})$.
   - **Formalization**: `Papers.«arxiv-2311.04598».eq8_repaired_scaled_bound` (`Papers/arxiv-2311.04598/GeneratingApprox.lean`).

2. **Section 4.1.1, Eq. (32) and Theorem 2 (`template.tex` lines 370–419) — Hinge Truncation and Shift Signs**
   - **Source statement**: Theorem 2 asserts that $1 + \tau - \sum_{j=1}^n \mu_j^{(0)} x_j - \sum_{j=1}^n (\bm{\mu}^{(j)\top}\bm{x}) m_j^L \le 1 - \beta$ is a safe convex approximation to the ambiguous chance constraint Eq. (7) whenever $\mathbb{E}[\zeta_j] \in [m_j^L, m_j^U]$. Two steps in the derivation require additional hypotheses:
     1. Replacing $\mathbb{E}[\max(0, 1 + \tau - \bm{\mu}(\bm{\zeta})^\top \bm{x})]$ by $\mathbb{E}[1 + \tau - \bm{\mu}(\bm{\zeta})^\top \bm{x}]$ drops the positive-part truncation $\max(0, \cdot)$, which underestimates the expectation whenever $1 + \tau - \bm{\mu}(\bm{\zeta})^\top \bm{x} < 0$ occurs with positive probability.
     2. Replacing $-\sum_{j=1}^n (\bm{\mu}^{(j)\top}\bm{x})\mathbb{E}[\zeta_j]$ by $-\sum_{j=1}^n (\bm{\mu}^{(j)\top}\bm{x}) m_j^L$ requires $\bm{\mu}^{(j)\top}\bm{x} \ge 0$ (otherwise $m_j^U$ must be used when $\bm{\mu}^{(j)\top}\bm{x} < 0$).
   - **Counterexamples**:
     - `Papers.«arxiv-2311.04598».disprove_literal_theorem1_hinge` (`Papers/arxiv-2311.04598/ErrataSection3And4_1.lean`) exhibits an independent coordinate measure with $\mathbb{E}[\zeta_j] = 0 \in [0, 0]$, $\bm{\mu}^{(j)\top}\bm{x} \ge 0$, and $\beta = 0.9$ satisfying Eq. (32) ($0.05 \le 0.1$) while failing chance-constraint feasibility ($\mathbb{P}\{\tau \le \bm{\mu}(\bm{\zeta})^\top \bm{x}\} = 0.8 < 0.9$).
     - `Papers.«arxiv-2311.04598».disprove_literal_theorem1_neg_shift` (`Papers/arxiv-2311.04598/ErrataSection3And4_1.lean`) satisfies $1 + \tau - \bm{\mu}(\bm{\zeta})^\top \bm{x} \ge 0$ almost surely with $\bm{\mu}^{(1)\top}\bm{x} = -1 < 0$, satisfying literal Eq. (32) ($0.1 \le 0.3$) while failing feasibility ($\mathbb{P} = 0 < 0.7$).
   - **Formalization**: `Papers.«arxiv-2311.04598».eq10f_repaired_pwl_bound`, `Papers.«arxiv-2311.04598».theorem1_pwl_safe_approx`, and the sharp specialization `Papers.«arxiv-2311.04598».theorem1_pwl_nonneg_shifts_of_ae_nonneg` (`Papers/arxiv-2311.04598/MeanAndBernsteinApprox.lean`).

3. **Section 4.1.2, Eq. (41) and Theorem 3 (`template.tex` lines 447–492) — Logarithm of Expectation vs. Expectation of Logarithm**
   - **Source statement**: From $\mathbb{E}[\exp(\tau - \bm{\mu}(\bm{\zeta})^\top \bm{x})] \le 1 - \beta$, taking logarithms on both sides yields $\log \mathbb{E}[\exp(\tau - \bm{\mu}(\bm{\zeta})^\top \bm{x})] \le \log(1 - \beta)$. Printed Section 4.1.2 instead writes $\mathbb{E}[\tau - \bm{\mu}(\bm{\zeta})^\top \bm{x}] \le \log(1 - \beta)$ (which reverses Jensen's inequality $\mathbb{E}[Y] \le \log \mathbb{E}[e^Y]$), and Theorem 3 omits the independence and moment-generating-function assumptions stated on lines 421–427.
   - **Counterexample**: `Papers.«arxiv-2311.04598».disprove_literal_theorem2_eq12` (`Papers/arxiv-2311.04598/ErrataSection3And4_1.lean`) constructs an independent symmetric law $\zeta_0 \sim \frac{1}{2}\delta_{-10} + \frac{1}{2}\delta_{10}$, $\zeta_1 \sim \delta_0$ ($\mathbb{E}[\zeta_j] = 0$, finite global MGF everywhere) with $\tau = -3$ and $\beta = 0.9$: literal Eq. (41) holds ($-3 \le \log(0.1)$ since $e^3 > 10$), whereas $\mathbb{P}\{-3 \le \bm{\mu}(\bm{\zeta})^\top \bm{x}\} = 0.5 < 0.9$.
   - **Formalization**: True Chernoff/Bernstein MGF and cumulant log-MGF safe approximations `Papers.«arxiv-2311.04598».theorem2_mgf_safe_approx` and `Papers.«arxiv-2311.04598».theorem2_log_mgf_safe_approx` (`Papers/arxiv-2311.04598/MeanAndBernsteinApprox.lean`).

4. **Section 4.2, Lemma 1 (`template.tex` lines 632–641) — Unsigned Shifts and Negative Means**
   - **Source statement**: Lemma 1 asserts for independent $\zeta_j$ with $\mathbb{E}[\zeta_j] \in [m_j^L, m_j^U]$ and $\mathrm{Var}(\zeta_j) = s_j^2$ that:
     - *(i)* $\sum_j (\bm{\mu}^{(j)\top}\bm{x}) m_j^L \le \mathbb{E}[Y] \le \sum_j (\bm{\mu}^{(j)\top}\bm{x}) m_j^U$, and
     - *(ii)* $\sum_j (\bm{\mu}^{(j)\top}\bm{x})^2 s_j^2 + (\sum_j (\bm{\mu}^{(j)\top}\bm{x}) m_j^L)^2 \le \mathbb{E}[Y^2] \le \sum_j (\bm{\mu}^{(j)\top}\bm{x})^2 s_j^2 + (\sum_j (\bm{\mu}^{(j)\top}\bm{x}) m_j^U)^2$,
     where $Y = \sum_j (\bm{\mu}^{(j)\top}\bm{x})\zeta_j$. Part *(i)* requires $\bm{\mu}^{(j)\top}\bm{x} \ge 0$, and squaring in *(ii)* requires $0 \le \sum_j (\bm{\mu}^{(j)\top}\bm{x}) m_j^L$ (otherwise $t \mapsto t^2$ is not monotone on $[L, U]$).
   - **Counterexamples**: `Papers.«arxiv-2311.04598».disprove_literal_lemma1_i`, `Papers.«arxiv-2311.04598».disprove_literal_lemma1_ii_lower`, and `Papers.«arxiv-2311.04598».disprove_literal_lemma1_ii_upper` (`Papers/arxiv-2311.04598/ErrataSection4_2.lean`).
   - **Formalization**: Unconditional sign-aware bounds `Papers.«arxiv-2311.04598».lemma1_mean_bounds` and `Papers.«arxiv-2311.04598».lemma1_secondMoment_bounds`, plus the sharp specialization `Papers.«arxiv-2311.04598».lemma1_of_nonneg_shifts` (`Papers/arxiv-2311.04598/QuadraticAndHigherApprox.lean`).

5. **Section 4.2, Eq. (66) and Theorem 4 (`template.tex` lines 694–730) — Side Conditions for the QCQP Safe Approximation**
   - **Source statement**: Theorem 4 omits the pairwise-independence hypothesis on $\zeta_j$ (used in Lemma 1) as well as the sign conditions $1 + \tau - \bm{\mu}^{(0)\top}\bm{x} \ge 0$, $\bm{\mu}^{(j)\top}\bm{x} \ge 0$, and $\lvert \sum_j (\bm{\mu}^{(j)\top}\bm{x}) m_j^L \rvert \le \sum_j (\bm{\mu}^{(j)\top}\bm{x}) m_j^U$ needed to bound $(\mathbb{E}[Y])^2 \le U^2$ and $-2(1 + \tau - \bm{\mu}^{(0)\top}\bm{x})\mathbb{E}[Y] \le -2(1 + \tau - \bm{\mu}^{(0)\top}\bm{x})L$.
   - **Counterexample**: `Papers.«arxiv-2311.04598».disprove_literal_theorem3_eq22a` (`Papers/arxiv-2311.04598/ErrataSection4_2.lean`) exhibits an independent product law with $1 + \tau - \bm{\mu}^{(0)\top}\bm{x} = 0 \ge 0$, $\bm{\mu}^{(j)\top}\bm{x} = 1 \ge 0$, and $m_j^L = -1/2 < 0 = m_j^U$ satisfying literal Eq. (66) ($1/32 \le 1/10$) while failing feasibility ($\mathbb{P}\{\tau \le \bm{\mu}(\bm{\zeta})^\top \bm{x}\} = 0.8 < 0.9$).
   - **Formalization**: Unconditional QCQP safe convex approximation `Papers.«arxiv-2311.04598».theorem3_qcqp_safe_approx` and sharp specialization `Papers.«arxiv-2311.04598».theorem3_eq22a_of_sign_conds` (`Papers/arxiv-2311.04598/QuadraticAndHigherApprox.lean`).

### Routine Notation Notes

- **Section 1, Eq. (1) vs. Section 2.3, Eq. (5)**: Eq. (1) (`template.tex` line 131) writes target return $\sum_{j=1}^n \mu_j x_j \ge 1$, whereas Eq. (5) (line 207) writes general target return $\bm{\mu}^\top \bm{x} \ge \tau$; both are formalized (`isNominalMarkowitzFeasible_iff` and `isNominalMarkowitzFeasible_one_iff`).
- **Section 2.1, Definitions 1 and 3 (`template.tex` lines 154 and 172)**: Definitions 1 and 3 write $c(\bm{x}, \bm{u}) \le 0$ for robust feasibility, whereas Eq. (2) (line 145) and Eq. (3) (line 184) write $c(\bm{x}, \bm{u}) \ge 0$; `IsRobustFeasible` follows Eq. (2) and Eq. (3) (`0 ≤ c x u`).
- **Section 4 component notation $\mu_j^{(j)} x_j$ (`template.tex` lines 381–490, 618–727)**: Equations in Section 4 write $\sum_{j=1}^n (\mu_j^{(j)} x_j)\zeta_j$ for the inner product $\sum_{j=1}^n ([\bm{\mu}^{(j)}]^\top \bm{x})\zeta_j$ (the two coincide when each shift vector $\bm{\mu}^{(j)}$ is supported on the $j$-th asset, as in Section 5); the formalization uses the full inner product `(shifts j) ⬝ᵥ x`.
- **Section 5, Table 3**: The Section 5 Bernstein example (`nifty_table3_tau15_simplex`) instantiates the paper's literal Eq. (41) formula; see Finding 3 above for the log-MGF Bernstein formulation (`theorem2_log_mgf_safe_approx`).

## Source & Attribution

- **Title**: *Robust Portfolio Optimization under Ambiguous Chance Constraints*
- **Author(s)**: Pulak Swain, Akshay Kumar Ojha
- **Copyright**: Copyright © 2023 Pulak Swain, Akshay Kumar Ojha (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.04598 (`arXiv:2311.04598v1`); arXiv math.OC (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, lemmas, theorems, and analytical numerical-example formulations in the compiled source `template.tex` (Sections 1–5):

- **Markowitz Portfolio Optimization & Ambiguous Chance Constraints (Sections 1–2)**: Empirical asset mean returns and covariance matrices, positive semidefiniteness of sample covariance, equivalence between the nominal Markowitz model (Eqs. (1), (5)) and quadratic programming (`Optimization.IsQPPrimalOpt`), robust counterparts (Definitions 1–4), general ambiguous chance constraints (Eqs. (3)–(4)), and ambiguous chance-constrained portfolio optimization (Eqs. (6)–(8)).
- **Generating-Function Safe Convex Approximations (Section 3)**: Safe convex approximations (Definition 5), Nemirovski–Shapiro generating functions (`ChanceConstrained.IsGeneratingFunction`), unscaled expectation bounds (Eqs. (9)–(12), Theorem 1), and single-scale and scaled-infimum safe convex approximations (Eqs. (13)–(15)).
- **Moment-Based Safe Convex Approximations (Section 4)**:
  - *First-moment piecewise-linear approximation (Section 4.1.1, Theorem 2)*: Sign-aware linear expectation bounds, general piecewise-linear safe convex approximation, and sharp specialization recovering Eq. (32) under non-negative shift weights and almost-sure hinge nonnegativity.
  - *Exponential / Bernstein approximation (Section 4.1.2, Theorem 3)*: Product-independent MGF and log-MGF safe convex approximations (`theorem2_mgf_safe_approx`, `theorem2_log_mgf_safe_approx`).
  - *Mean-variance piecewise-quadratic approximation (Section 4.2, Lemma 1 & Theorem 4)*: Sign-aware first- and second-moment bounds (`lemma1_mean_bounds`, `lemma1_secondMoment_bounds`), unconditional QCQP safe convex approximation (`theorem3_qcqp_safe_approx`), and sharp specialization recovering Eq. (66) (`theorem3_eq22a_of_sign_conds`).
  - *Higher-order extensions (Section 4.3)*: Degree-`k` (`k ≥ 1`) piecewise-power generating functions (`ChanceConstrained.piecewisePowGenFun`) and safe approximations.
- **Indian Stock Market Example (Section 5)**: Positive definiteness of the three-sector Nifty covariance matrix (Table 1), algebraic identities for the Section 5 formulations, and feasibility verification for the reported allocations in Tables 2–4 at target return `τ = 1.5`. (Numerical solver tables across parameter sweeps and efficient-frontier plots in Figures 4–9 are outside the scope of theorem proving.)
- **Statement Discrepancies & Counterexamples**: Several literal inequalities in Sections 3–4 omit sign or convexity hypotheses; `## Formalization Notes` documents each discrepancy alongside compiling product-measure counterexamples and adjusted formulations.

## Module Map

| Module | Declarations & Role |
|:--- |:--- |
| `Papers/arxiv-2311.04598.lean` | Root umbrella importing all submodules below |
| `Papers/arxiv-2311.04598/PortfolioModel.lean` | Sections 1–2: sample moments, nominal Markowitz QP, robust counterpart (Defs. 1–4), ambiguous portfolio chance constraints |
| `Papers/arxiv-2311.04598/GeneratingApprox.lean` | Section 3: safe convex approximations (Def. 5), unscaled (Theorem 1) and scaled (Eqs. (13)–(15)) generating-function bounds |
| `Papers/arxiv-2311.04598/MeanAndBernsteinApprox.lean` | Section 4.1: ambiguity families, piecewise-linear safe approximation (Theorem 2), and Bernstein MGF / log-MGF approximations (Theorem 3) |
| `Papers/arxiv-2311.04598/QuadraticAndHigherApprox.lean` | Sections 4.2–4.3: moment bounds (Lemma 1), piecewise-quadratic QCQP safe approximation (Theorem 4), higher-order extensions, and joint domain witnesses |
| `Papers/arxiv-2311.04598/NumericalExample.lean` | Section 5: Nifty Bank / Infra / IT covariance positive definiteness and safe-approximation verification |
| `Papers/arxiv-2311.04598/ErrataSection3And4_1.lean` | Compiling counterexamples for literal Eq. (13), Eq. (32) (Theorem 2), and Eq. (41) (Theorem 3) |
| `Papers/arxiv-2311.04598/ErrataSection4_2.lean` | Compiling counterexamples for literal Lemma 1 (`i`, `ii`) and Eq. (66) (Theorem 4) |
| `PaperLib/Optimization/ChanceConstrained/GeneratingApprox.lean` | General Nemirovski–Shapiro generating-function safe convex approximations and moment envelopes |
