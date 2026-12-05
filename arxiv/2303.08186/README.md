# A Sharp Harnack Bound for a Nonlocal Heat Equation

Lean 4 formalization of Mateusz Dembny and Mikołaj Sierżęga, *"A sharp Harnack bound for a nonlocal heat equation"*, `arXiv:2303.08186v1`, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record differences from the source statements identified in the compiled LaTeX source `main.tex` (`arXiv:2303.08186v1`, Mateusz Dembny and Mikołaj Sierżęga, *"A sharp Harnack bound for a nonlocal heat equation"*), together with the corresponding Lean 4 counterexamples and sharp amended formulations.

---

### 1. Inverted Temporal Prefactor in Theorem 2.4 and Eq. (2.2)

#### Compiled Source Location

* `main.tex` (`arXiv:2303.08186v1`), Section 2:
  * Theorem 2.4 statement: lines 408 (Eq. (2.2)) and 427,
  * Proof: lines 459, 548, 602, and 606.

#### Description of Discrepancy

In Theorem 2.4 (Eq. (2.2), line 408), the double-sided fractional Harnack inequality is stated as
\[
  \left(\frac{t_1}{t_2}\right) C_* \leq \frac{u(x_2, t_2)}{u(x_1, t_1)} \leq \left(\frac{t_1}{t_2}\right) C^*,
\]
with critical-point evaluations on line 427 written as
\[
  \left(\frac{t_1}{t_2}\right) C_* = \frac{k(x_2 - x_*, t_2)}{k(x_1 - x_*, t_1)}
  \qquad \text{and} \qquad
  \frac{k(x_2 - x^*, t_2)}{k(x_1 - x^*, t_1)} = \left(\frac{t_1}{t_2}\right) C^*.
\]
In the proof, line 471 expresses the Cauchy–Poisson kernel ratio as
\[
  \frac{k(x_2 - y, t_2 - \tau)}{k(x_1 - y, t_1 - \tau)}
  = \left(\frac{t_1 - \tau}{t_2 - \tau}\right) \frac{1 + |\omega - \rho|^2}{1 + |\omega + \rho|^2},
\]
and line 536 evaluates the second factor at either critical point $\hat{y}(\tau) \in \{x_*(\tau), x^*(\tau)\}$ as
\[
  \frac{1 + |\omega - \rho|^2}{1 + |\omega + \rho|^2}
  = \frac{(t_2 - \tau)^2}{(t_1 - \tau)^2} \left(\frac{x_1 - \hat{y}(\tau)}{x_2 - \hat{y}(\tau)}\right).
\]
Multiplying line 471 by line 536 cancels one factor of $(t_1 - \tau)$ and $(t_2 - \tau)$ to yield
\[
  \frac{k(x_2 - \hat{y}(\tau), t_2 - \tau)}{k(x_1 - \hat{y}(\tau), t_1 - \tau)}
  = \left(\frac{t_2 - \tau}{t_1 - \tau}\right) \left(\frac{x_1 - \hat{y}(\tau)}{x_2 - \hat{y}(\tau)}\right),
\]
whereas line 548 writes the inverted prefactor $\frac{t_1 - \tau}{t_2 - \tau}$, propagating $\frac{t_1}{t_2}$ in place of $\frac{t_2}{t_1}$ to lines 408, 427, 459, 602, and 606.

#### Counterexample

Take $x_1 = 0$, $x_2 = 1$, $t_1 = 1$, $t_2 = 2$, and consider the smooth positive global fundamental solution
\[
  u^*(x, t):= k(x - x^*, t), \qquad
  x^* = \frac{1 + 3 + \sqrt{20}}{2} = 2 + \sqrt{5}.
\]
Here $C^*(0, 1, 1, 2) = \frac{\sqrt{5} + 2}{\sqrt{5} + 1} = \frac{3 + \sqrt{5}}{4} \approx 1.309$, so at $x = x^*$ the exact kernel ratio is
\[
  \frac{u^*(1, 2)}{u^*(0, 1)}
  = \frac{k(1 - x^*, 2)}{k(-x^*, 1)}
  = 2 C^*(0, 1, 1, 2)
  = \frac{3 + \sqrt{5}}{2} \approx 2.618,
\]
whereas the paper's upper bound $\left(\frac{t_1}{t_2}\right) C^*(0, 1, 1, 2) = \frac{1}{2} C^*(0, 1, 1, 2) = \frac{3 + \sqrt{5}}{8} \approx 0.655 < 2.618$ fails.

* Lean counterexamples:
  * `Papers.arxiv_2303_08186.cauchyHeatKernel1D_ratio_pointUpper_gt_inv_mul` (`FractionalKernelRatio.lean`), proving that $\left(\frac{\sigma_1}{\sigma_2}\right) C^* < \frac{k(x_2 - x^*, \sigma_2)}{k(x_1 - x^*, \sigma_1)}$ for every $x_1 \neq x_2$ and $0 < \sigma_1 < \sigma_2$.
  * `Papers.arxiv_2303_08186.paper_inverted_prefactor_upper_bound_counterexample` (`FractionalHarnack.lean`), exhibiting the global smooth positive solution $u^*$ at $(x_1, x_2, t_1, t_2) = (0, 1, 1, 2)$.

#### Adjusted formulation

Replacing $\frac{t_1}{t_2}$ by $\frac{t_2}{t_1}$ gives the sharp double-sided bound for all $x_1 \neq x_2$ and $0 < t_1, t_2 < T$:
\[
  \left(\frac{t_2}{t_1}\right) C_* \leq \frac{u(x_2, t_2)}{u(x_1, t_1)} \leq \left(\frac{t_2}{t_1}\right) C^*,
\]
formalized in `Papers.arxiv_2303_08186.sharp_fractional_harnack_bound_const_form`, with exact attainment on $k(x - x_*, t)$ and $k(x - x^*, t)$ proved in `cauchyHeatKernel1D_attains_fractional_harnack_lower` and `cauchyHeatKernel1D_attains_fractional_harnack_upper`.

---

### 2. Indeterminate `0 / 0` Constants and Non-Constant Kernel Ratio at Coincident Spatial Points $x_1 = x_2$

#### Compiled Source Location

* `main.tex` (`arXiv:2303.08186v1`), Section 2:
  * Theorem 2.4 statement: lines 406 and 412–415,
  * Proof: lines 522–525.

#### Description of Discrepancy

1. Theorem 2.4 states Eq. (2.2) for all $x_1, x_2 \in \mathbb{R}$ using the formulas
   \[
     C_* = \frac{\sqrt{\kappa_0} - (t_2 - t_1)(t_2 + t_1) - |x_2 - x_1|^2}{\sqrt{\kappa_0} - (t_2 - t_1)(t_2 + t_1) + |x_2 - x_1|^2},
     \qquad
     C^* = \frac{\sqrt{\kappa_0} + (t_2 - t_1)(t_2 + t_1) + |x_2 - x_1|^2}{\sqrt{\kappa_0} + (t_2 - t_1)(t_2 + t_1) - |x_2 - x_1|^2}.
   \]
   When $x_1 = x_2$, $\sqrt{\kappa_0} = |t_2^2 - t_1^2|$. Consequently, $C_*$ has indeterminate form $0 / 0$ whenever $t_2 \geq t_1$, and $C^*$ has indeterminate form $0 / 0$ whenever $t_2 \leq t_1$.
2. On lines 522–525 of the proof, the case $x_1 = x_2$ is treated by writing
   \[
     m_*(\tau) = m^*(\tau) = \frac{k(0, t_2 - \tau)}{k(0, t_1 - \tau)} = \frac{t_1 - \tau}{t_2 - \tau}.
   \]
   However, for $x_1 = x_2$ and $t_1 \neq t_2$, the kernel ratio as a function of $y \in \mathbb{R}$,
   \[
     \frac{k(x_1 - y, t_2 - \tau)}{k(x_1 - y, t_1 - \tau)}
     = \left(\frac{t_2 - \tau}{t_1 - \tau}\right) \frac{(t_1 - \tau)^2 + (x_1 - y)^2}{(t_2 - \tau)^2 + (x_1 - y)^2},
   \]
   is non-constant in $y$: it equals $\frac{t_1 - \tau}{t_2 - \tau}$ at $y = x_1$ and approaches $\frac{t_2 - \tau}{t_1 - \tau}$ as $|y| \to \infty$. Thus
   \[
     m_*(\tau) = \min\left\{\frac{t_1 - \tau}{t_2 - \tau},\, \frac{t_2 - \tau}{t_1 - \tau}\right\}
     \qquad \text{and} \qquad
     m^*(\tau) = \max\left\{\frac{t_1 - \tau}{t_2 - \tau},\, \frac{t_2 - \tau}{t_1 - \tau}\right\}.
   \]

#### Adjusted formulation

Rationalizing $\left(\frac{\sigma_2}{\sigma_1}\right) C_*$ and $\left(\frac{\sigma_2}{\sigma_1}\right) C^*$ cancels the removable singularity at $x_1 = x_2$ and yields the globally smooth multipliers
\[
  M_*(x_1, x_2, \sigma_1, \sigma_2):= \frac{2 \sigma_1 \sigma_2}{\sqrt{\kappa} + |x_2 - x_1|^2 + \sigma_1^2 + \sigma_2^2},
  \qquad
  M^*(x_1, x_2, \sigma_1, \sigma_2):= \frac{\sqrt{\kappa} + |x_2 - x_1|^2 + \sigma_1^2 + \sigma_2^2}{2 \sigma_1 \sigma_2},
\]
formalized as `fracHarnackMultiplierLower` and `fracHarnackMultiplierUpper` in `FractionalKernelRatio.lean`. At $x_1 = x_2$, they specialize to $\min\{\sigma_1/\sigma_2, \sigma_2/\sigma_1\}$ and $\max\{\sigma_1/\sigma_2, \sigma_2/\sigma_1\}$ (`fracHarnackMultiplierLower_self_left`, `fracHarnackMultiplierUpper_self_left`), coincide with the exact spatial infimum and supremum of the kernel ratio for all $x_1, x_2 \in \mathbb{R}$ (`csInf_cauchyHeatKernel1D_ratio`, `csSup_cauchyHeatKernel1D_ratio`), and yield the unconditional double-sided Harnack bound
\[
  M_*(x_1, x_2, t_1, t_2) \leq \frac{u(x_2, t_2)}{u(x_1, t_1)} \leq M^*(x_1, x_2, t_1, t_2)
\]
for all $x_1, x_2 \in \mathbb{R}$ and $0 < t_1, t_2 < T$ (`sharp_fractional_harnack_bound`, `sharp_fractional_harnack_bound_global`).

## Source & Attribution

- **Title**: *A sharp Harnack bound for a nonlocal heat equation*
- **Author(s)**: Mateusz Dembny, Mikołaj Sierżęga
- **Copyright**: Copyright © 2023 Mateusz Dembny, Mikołaj Sierżęga (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.08186 (`arXiv:2303.08186v1`); arXiv math.AP (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all mathematical definitions, lemmas, propositions, theorems, and proofs in `main.tex` (`arXiv:2303.08186v1`), Sections 1–3, without any spatial growth or initial-trace restrictions on positive solutions:

1. **Classical heat equation (`∂_t w - ∂_{xx}^2 w = 0`)**:
   - Gaussian heat kernel `gaussHeatKernel1D` and strong/smooth solution classes on `ℝ × [τ, T)` and `ℝ × (0, T)`.
   - Widder representation and uniqueness on `ℝ × [τ, T)`, the sharp Gaussian kernel ratio inequality (Eq. (2.1)), the unconditional Hadamard–Pini parabolic Harnack inequality (Eq. (1.2)), and the Aronson–Bénilan–Li–Yau differential Harnack inequality (Eq. (1.1)).
2. **Fractional half-heat equation (`∂_t u + (-Δ)^{1/2} u = 0`)**:
   - Cauchy principal-value half-Laplacian `pvHalfLaplacian1D`, Cauchy–Poisson kernel `cauchyHeatKernel1D`, and strong/classical/smooth solution classes on `ℝ × [τ, T)` and `ℝ × (0, T)`.
   - Widder representation, uniqueness, and interior `C^∞` smoothness on `ℝ × [τ, T)` (Theorem 2.1).
   - One-sided fractional kernel ratio inequality (Lemma 2.2) with equality characterization, and the unconditional one-sided fractional Harnack bound for `0 < t₁ < t₂` (Theorem 2.3).
   - Sharp double-sided fractional Harnack bound for arbitrary `0 < t₁, t₂ < T` (Theorem 2.4 / Eq. (2.2)) in both globally smooth multiplier form (`fracHarnackMultiplierLower`, `fracHarnackMultiplierUpper`) and repaired `C_*`, `C^*` form, exact attainment on fundamental solutions, and global continuation on `ℝ × (0, ∞)` (Section 3).

Literature context theorems cited in Section 1 (`Weber–Zacher 2022`, `Bonforte–Sire–Vázquez 2017`) are background motivation and are not part of the paper's proved results.

## Module Map

- [`Papers/arxiv_2303_08186.lean`](Papers/arxiv_2303_08186/): Top-level umbrella module re-exporting all formalization leaves.
- [`Papers/arxiv_2303_08186/ClassicalHarnack.lean`](Papers/arxiv_2303_08186/ClassicalHarnack.lean): Classical 1D heat equation, Widder representation, Gaussian ratio inequality (Eq. (2.1)), Hadamard–Pini bound (Eq. (1.2)), and Aronson–Bénilan–Li–Yau differential Harnack bound (Eq. (1.1)).
- [`Papers/arxiv_2303_08186/FractionalKernelRatio.lean`](Papers/arxiv_2303_08186/FractionalKernelRatio.lean): Fractional Cauchy–Poisson kernel ratio bounds (Lemma 2.2), auxiliary inequality (Eq. (2.5)), critical points `x_*` and `x^*`, constants `C_*` and `C^*`, smooth multipliers `M_*` and `M^*`, radical quotient form, and time-shift monotonicity.
- [`Papers/arxiv_2303_08186/FractionalHarnack.lean`](Papers/arxiv_2303_08186/FractionalHarnack.lean): Fundamental solution regularity, Widder representation (Theorem 2.1), one-sided fractional Harnack bound (Theorem 2.3), sharp double-sided fractional Harnack bound (Theorem 2.4 / Eq. (2.2)), fundamental-solution sharpness, formalization note counterexample, and global continuation (Section 3).
- `## Formalization Notes`: Detailed record of two formalization notes in `arXiv:2303.08186v1` and their adjusted formulations.
