# Generalized Bernoulli Differential Equation (`arXiv:2307.15755v1`)

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the mathematical definitions, theorems, propositions, lemmas, corollaries, analytical examples, and finite-difference truncation/consistency analysis in *Generalized Bernoulli Differential Equation* by Hector Carmenate, Paul Bosch, Juan E. Nápoles, and José M. Sigarreta (`arXiv:2307.15755v1`).

## Formalization Notes

During the formalization of *Generalized Bernoulli Differential Equation* by Hector Carmenate, Paul Bosch, Juan E. Nápoles, and José M. Sigarreta (`arXiv:2307.15755v1`, `main.tex`), several localized statement discrepancies and formalization adjustments were identified between the compiled preprint text and the underlying mathematics. Each item is documented below together with a compiling Lean counterexample (where applicable) and the sharp amended theorem formalized in `Papers.arxiv_2307_15755`.

---

### 1. Higher-Order Regularity in `Theorem 3(1)`

- **Source location**: `main.tex` (`arXiv:2307.15755v1`, Section 2, lines 173–179).
- **Note**: For $\alpha > 1$, `Theorem 3(1)` states $G_T^\alpha f(t) = T(t, \alpha)^{\lceil \alpha \rceil} D^{\lceil \alpha \rceil} f(t)$ assuming only pointwise existence of $D^{\lceil \alpha \rceil} f(t)$. Our Taylor-remainder proof in [`hasGenLocalDerivWithinAt_of_contDiffOn`](Papers/arxiv_2307_15755/GenLocalCalculus.lean) and [`hasGenLocalDerivWithinAt_of_contDiffAt`](Papers/arxiv_2307_15755/GenLocalCalculus.lean) uses `ContDiffOn ℝ ⌈α⌉ f I` and `ContDiffAt ℝ ⌈α⌉ f t` regularity, respectively, which is slightly stronger than pointwise existence of the $\lceil \alpha \rceil$-th derivative. For $\alpha \in (0, 1]$, `Theorem 3(2)` is formalized as an exact equivalence with `HasDerivWithinAt`.

---

### 2. Duplicated Argument in Interval Additivity (`Theorem 8(4)`)

- **Source location**: `main.tex` (`arXiv:2307.15755v1`, Section 2, line 297).
- **Printed statement**:
  $$\int_a^b \frac{f(\omega)}{T(\omega,\alpha)}\,d\omega = J_{T,a}^\alpha f(t) - J_{T,b}^\alpha f(t) = J_{T,a}^\alpha f(t)(b).$$
- **Note**: The final term contains a typographical duplicated `(t)` before `(b)`. Because $J_{T,b}^\alpha f(b) = 0$, the identity is $J_{T,a}^\alpha f(t) - J_{T,b}^\alpha f(t) = J_{T,a}^\alpha f(b)$.
- **Amended formalization**: [`integral_div_kernel_eq_sub`](Papers/arxiv_2307_15755/GenLocalIntegral.lean) and [`genLocalIntegral_sub_genLocalIntegral`](Papers/arxiv_2307_15755/GenLocalIntegral.lean) in `Papers.arxiv_2307_15755`.

---

### 3. Stability vs. Asymptotic Stability and Basepoint in the Linear Criterion (`Eq. (16)–(17)` and `Lemma 19`)

- **Source location**: `main.tex` (`arXiv:2307.15755v1`, Section 2.1, lines 699–703).
- **Printed statement**: Claims that for the initial value problem
  $$G_T^\alpha y + p(x) y = 0, \quad y(x_0) = y_0 \qquad (\text{Eq. (16)}),$$
  the trivial solution $y(t) \equiv 0$ is *stable* if and only if
  $$J_{T,0}^\alpha(p)(+\infty) = +\infty \qquad (\text{Eq. (17)}).$$
- **Note**:
  1. Divergence of the integral to $+\infty$ characterizes *asymptotic* stability (matching `Lemma 19(2)`, lines 691–692), whereas Lyapunov stability only requires $J_{T,x_0}^\alpha(p)(x)$ to remain bounded below as $x \to +\infty$ (matching `Lemma 19(1)`, lines 689–690). For instance, when $p \equiv 0$, every solution $y(x) = y_0$ is constant and $y \equiv 0$ is Lyapunov stable, while $J_{T,0}^\alpha(0)(x) = 0$ does not tend to $+\infty$.
  2. The lower integration limit in `Eq. (17)` is written $0$ (`J_{T,0}^\alpha`) rather than the initial point $x_0$ (`J_{T,x_0}^\alpha`) appearing in the solution formula on line 706 (which requires $0$ to lie in the domain of $p$ and $T(\cdot, \alpha)$ even when $x_0 > 0$).
- **Lean counterexample**: [`linearHomog_stable_not_tendsto_atTop`](Papers/arxiv_2307_15755/BernoulliEquation.lean) takes $T \equiv 1$, $\alpha = 1$, $p \equiv 0$, and $x_0 = 0$, proving that the trivial solution is Lyapunov stable (`∀ ε > 0, ∃ δ > 0, ...`) while `genLocalIntegral (fun _ _ ↦ 1) 1 0 (fun _ ↦ 0) x = 0` for all $x \in \mathbb{R}$.
- **Amended formalization**: [`linearHomog_stable_iff_bddBelow_genLocalIntegral`](Papers/arxiv_2307_15755/FractionalStability.lean) (Lyapunov stability iff $J_{T,x_0}^\alpha(p)$ is bounded below on $[x_0, \infty)$), [`linearHomog_asymptoticallyStable_iff_tendsto_atTop`](Papers/arxiv_2307_15755/FractionalStability.lean) (asymptotic stability iff $J_{T,x_0}^\alpha(p)(x) \to +\infty$ as $x \to +\infty$), and [`tendsto_genLocalIntegral_zero_atTop_iff`](Papers/arxiv_2307_15755/FractionalStability.lean) (equivalence between basepoints $0$ and $x_0$ when both lie in the interval $I$).

---

### 4. Missing Kernel-Divergence Hypothesis in `Theorem 20` and `Corollary 21`

- **Source location**: `main.tex` (`arXiv:2307.15755v1`, Section 2.1, lines 711–745).
- **Note**:
  1. `Theorem 20` asserts asymptotic stability of the trivial solution of $G_T^\alpha y + p(x) y = g(x, y)$ assuming $0 < p_0 \le p(x)$ and $\lim_{z \to 0} \sup_{x > 0} |g(x, z)| / |z| = 0$ (using $|z|$ in the denominator of `Eq. (20)`), without any divergence condition on the kernel $T$. However, if $\int_{x_0}^{+\infty} (T(\omega, \alpha))^{-1}\,d\omega < \infty$ (for example, $T(\omega, \alpha) = e^\omega$), then $J_{T, x_0}^\alpha(p - \varepsilon)(x)$ remains bounded above as $x \to +\infty$, so solutions $y(x) = y_0 \exp(-J_{T,x_0}^\alpha(p)(x))$ of the unperturbed equation ($g \equiv 0$, $p \equiv 1$) converge to a nonzero limit $y_0 \exp(-\int_{x_0}^\infty (T(\omega,\alpha))^{-1}\,d\omega) \neq 0$. Our formalization in [`perturbedLinear_asymptoticallyStable`](Papers/arxiv_2307_15755/FractionalStability.lean) and [`perturbedLinear_asymptoticallyStable_of_tendsto_sSup`](Papers/arxiv_2307_15755/FractionalStability.lean) adds the explicit hypothesis `hTint : ∀ x₀ ∈ Set.Ioi 0, Tendsto (fun x ↦ ∫ ω in x₀..x, (T ω α)⁻¹) atTop atTop`.
  2. `Corollary 21` inherits this `hTint` kernel-divergence hypothesis from `Theorem 20` in [`bernoulli_trivialSol_asymptoticallyStable`](Papers/arxiv_2307_15755/FractionalStability.lean) and [`bernoulli_trivialSol_asymptoticallyStable_npow`](Papers/arxiv_2307_15755/FractionalStability.lean).

---

### 5. Missing Exponent Condition $n > 1$ for Asymptotic Stability (`Corollary 21`)

- **Source location**: `main.tex` (`arXiv:2307.15755v1`, Section 2.1, lines 743–745).
- **Printed statement**: States that under the assumptions of `Theorem 20` on $p(x)$ (namely $0 < p_0 \le p(x)$) and with $q(x)$ bounded, the trivial solution $y(x) \equiv 0$ of the generalized Bernoulli equation $G_T^\alpha y + p(x) y = q(x) y^n$, $n \neq 0, 1$ (`Eq. (12)`), is asymptotically stable — without restricting the exponent $n$ to $n > 1$ (and without the kernel-divergence hypothesis noted in item 4 above).
- **Note**: `Theorem 20` requires $\lim_{z \to 0} \sup_{x > 0} |g(x,z)| / |z| = 0$. For $g(x,y) = q(x) y^n$ with bounded $q$, $|q(x) y^n| / |y| = |q(x)| |y|^{n-1} \to 0$ as $y \to 0$ holds when $n > 1$, but fails when $n < 1$. For example, with $n = 1/2$, $T \equiv 1$, $\alpha = 1$, $p \equiv 1$, and $q \equiv 1$, the equation $y' + y = y^{1/2}$ admits the exact positive solution
  $$y(x) = \left(1 + \left(\sqrt{y_0} - 1\right) e^{-(x - 1)/2}\right)^2$$
  for every $y_0 > 0$, satisfying $y(1) = y_0$ and $\lim_{x \to +\infty} y(x) = 1 \neq 0$ even for arbitrarily small $y_0 > 0$.
- **Lean counterexample**: [`bernoulli_trivialSol_not_asymptoticallyStable_of_lt_one`](Papers/arxiv_2307_15755/BernoulliEquation.lean) verifies the initial condition, positivity, differential equation, and convergence to $1$ for every $y_0 > 0$.
- **Amended formalization**: [`bernoulli_trivialSol_asymptoticallyStable`](Papers/arxiv_2307_15755/FractionalStability.lean) (for real $1 < n$, with `hTint`) and [`bernoulli_trivialSol_asymptoticallyStable_npow`](Papers/arxiv_2307_15755/FractionalStability.lean) (for natural $n \ge 2$, with `hTint`).

---

### 6. Initial Value $y_0 = 0$, Odd-Rational Exponent Parity, Localization, and `|y|^n` (`Theorem 22(3)–(4)`)

- **Source location**: `main.tex` (`arXiv:2307.15755v1`, Section 2.1, lines 775–781).
- **Printed statement**: Claims that for $y_0 > 0$ (`Theorem 22(3)`), or when $n \in (1,\infty) \cap \mathbb{Q}$ and $1/(1-n) = r/s$ with $s$ an odd integer and $y_0 \in \mathbb{R}$ (`Theorem 22(4)`), there exists a unique solution of $G_T^\alpha y + p(t) y = q(t) y^n$ (`Eq. (21)`) satisfying $y(t_0) = y_0$, given by the closed-form formula $y(t; t_0, y_0)$ of lines 768–771.
- **Note**: Four issues arise in parts (3)–(4):
  1. **Finite-time blowup (localization)**: Nonlinear Bernoulli equations with $n > 1$ (e.g., $y' = y^2$ with $y(0) = 1$) can blow up in finite time, so global existence on all of $I$ does not hold in general. Accordingly, [`existsUnique_bernoulli_pos_local`](Papers/arxiv_2307_15755/BernoulliEquation.lean) (part (3)) and [`existsUnique_bernoulli_odd_local`](Papers/arxiv_2307_15755/BernoulliEquation.lean) (part (4)) localize existence and uniqueness to `[t₀ - h, t₀ + h] ∩ I` for some $h > 0$.
  2. **Pole at $y_0 = 0$**: Since $n > 1$ implies $1 - n < 0$, the term $y_0^{1-n}$ in the constant $C$ on line 770 divides by zero at $y_0 = 0$, and the integrating-factor transformation $z = y^{1-n}$ does not represent the trivial solution $y \equiv 0$. For instance, when $T \equiv 1$, $\alpha = 1$, $p \equiv 0$, $q \equiv 1$, $n = 2$, and $t_0 = 0$, the unique solution with $y(0) = 0$ is $y \equiv 0$, whereas the formula $y(t; 0, 0)$ yields $z(t) = -t$ and $y(t) = -1/t$ (evaluating to $-2 \neq 0$ at $t = 1/2$ and blowing up as $t \to 0$).
  3. **Parity of the numerator $r$ for $y_0 < 0$**: Requiring only the denominator $s$ of $1/(1-n) = r/s$ to be odd does not imply $(y_0^{1-n})^{1/(1-n)} = y_0$ for $y_0 < 0$ when the numerator $r$ is even. For example, $n = 5/2 \in (1,\infty) \cap \mathbb{Q}$ gives $1 - n = -3/2$ and $1/(1-n) = -2/3 = r/s$ with $s = 3$ odd and $r = -2$ even; for $y_0 = -1 < 0$, $(-1)^{-3/2}$ is non-real (evaluating to $0$ under principal real `rpow`), and even with signed odd-denominator roots raising to the even power $r = -2$ maps $-1$ to $+1 \neq -1$.
  4. **`|y|^n` on negative branches**: For rational $n = p/q$ with odd denominator $q$ and even numerator $p$ (or in real-power form on negative values), [`existsUnique_bernoulli_odd_local`](Papers/arxiv_2307_15755/BernoulliEquation.lean) uses `|y t|^n` on the right-hand side (`q t * |y t|^n - p t * y t`) so that the differential equation remains well-defined and real-valued on negative branches.
- **Lean counterexamples**: [`theorem8_part4_zero_formula_counterexample`](Papers/arxiv_2307_15755/BernoulliEquation.lean) (for $y_0 = 0$, $n = 2$) and [`theorem8_part4_even_num_counterexample`](Papers/arxiv_2307_15755/BernoulliEquation.lean) (for $n = 5/2$, $y_0 = -1$).
- **Amended formalization**: [`existsUnique_bernoulli_pos_local`](Papers/arxiv_2307_15755/BernoulliEquation.lean) (local existence and uniqueness on `[t₀ - h, t₀ + h] ∩ I` for $y_0 > 0$), [`existsUnique_bernoulli_zero`](Papers/arxiv_2307_15755/BernoulliEquation.lean) (global existence and uniqueness of the trivial solution $y \equiv 0$ on $I$ when $y_0 = 0$ and $1 < n$), and [`existsUnique_bernoulli_odd_local`](Papers/arxiv_2307_15755/BernoulliEquation.lean) (local existence, uniqueness, and signed odd-rational-power representation `bernoulliGenSolOdd` on `[t₀ - h, t₀ + h] ∩ I` for $G_T^\alpha y + p(t)y = q(t)|y|^n$ when $1 < n$, $1/(1-n) = r/s$ with **both** $r$ and $s$ odd integers, and $y_0 \neq 0$).

---

### 7. Integration Constant in Example 2 (`Eq. (26)–(27)`)

- **Source location**: `main.tex` (`arXiv:2307.15755v1`, Section 2.1, lines 884–893).
- **Printed statement**: For $p(t) = q(t) = e^t$, $I = [0.5, 6]$, $n = 2$, and $T(t,\alpha) = e^{t-\alpha}$, states that choosing $C = 1$ in `Theorem 22` yields
  $$y(t) = \frac{1}{1 - 3 e^{(t - 0.5) e^\alpha}} \qquad (\text{Eq. (27)}).$$
- **Note**: Substituting $p(t) = q(t) = e^t$, $n = 2$, $a = 0.5$, and $T(t,\alpha) = e^{t-\alpha}$ into `Theorem 22(1)` (`Eq. (22)`) gives $z(t) = 1 + (C - 1) e^{(t - 0.5) e^\alpha}$ and $y(t) = z(t)^{-1}$. Thus $C = 1$ gives $z(t) \equiv 1$ and $y(t) \equiv 1$, whereas `Eq. (27)` corresponds to $C = -2$ (so $C - 1 = -3$).
- **Lean verification**: [`bernoulliGenSol_example2_C_one_eq`](Papers/arxiv_2307_15755/BernoulliEquation.lean) proves `bernoulliGenSol ... 1 t = 1`, [`bernoulliGenSol_example2_C_neg_two_eq`](Papers/arxiv_2307_15755/BernoulliEquation.lean) proves `bernoulliGenSol ... (-2) t = example2Sol α t`, and [`hasGenLocalDerivWithinAt_example2Sol`](Papers/arxiv_2307_15755/BernoulliEquation.lean) verifies that `example2Sol α` solves `Eq. (26)` on $[0.5, 6]$.

---

### 8. Three-Point Backward Difference Remainder Sign and Interval (Section 2.2)

- **Source location**: `main.tex` (`arXiv:2307.15755v1`, Section 2.2, line 965).
- **Printed statement**:
  $$y'(t_i) = \frac{1}{2h}\left[3 y(t_i) - 4 y(t_{i-1}) + y(t_{i-2})\right] - \frac{h^2}{3} y^{(3)}(\xi_1), \quad (t_i < \xi_1 < t_i + 2h).$$
- **Note**: Both the sign of the Peano/Taylor remainder and the intermediate-point interval are reversed: for the backward stencil at $t_i, t_i - h, t_i - 2h$, the remainder is $+\frac{h^2}{3} y^{(3)}(\xi_1)$ with $\xi_1 \in (t_i - 2h, t_i)$.
- **Lean counterexample**: [`backwardThreeDiff_printed_sign_ne`](Papers/arxiv_2307_15755/FiniteDifference.lean) proves that for $y(x) = x^3$ at $t = 0$ and $h = 1$, $y'(0) = 0 \neq 2 - \frac{1}{3} y^{(3)}(\xi_1)$ for every $\xi_1 \in \mathbb{R}$.
- **Amended formalization**: [`deriv_eq_backwardThreeDiff_add_remainder`](Papers/arxiv_2307_15755/FiniteDifference.lean) and [`derivWithin_eq_backwardThreeDiff_add_remainder`](Papers/arxiv_2307_15755/FiniteDifference.lean).

---

### 9. Implicit BDF2 Step Coefficient (`Eq. (31)`) and Five-Point Backward Remainder (Section 2.2)

- **Source location**: `main.tex` (`arXiv:2307.15755v1`, Section 2.2, line 969 and lines 978–979).
- **Printed statements**:
  1. `Eq. (31)` (line 969):
     $$3 y(t_i) - 4 y(t_{i-1}) + y(t_{i-2}) + \frac{h p(t_i)}{T(t_i,\alpha)} y(t_i) - \frac{h q(t_i)}{T(t_i,\alpha)} y(t_i)^n = 0.$$
  2. Five-point backward difference formula (lines 978–979):
     $$y'(t_i) = \frac{1}{12h}\left[25 y(t_i) - 48 y(t_i - h) + 36 y(t_i - 2h) - 16 y(t_i - 3h) + 3 y(t_i - 4h)\right] - \frac{h^4}{5} y^{(3)}(\xi_2) \quad (t_i < \xi_2 < t_i + 4h).$$
- **Note**:
  1. Multiplying $y'(t_i) + \frac{p(t_i)}{T(t_i,\alpha)} y(t_i) = \frac{q(t_i)}{T(t_i,\alpha)} y(t_i)^n$ by $2h$ (matching the $\frac{1}{2h}$ denominator of the three-point backward quotient) produces $2h$ rather than $h$ in the $p(t_i)$ and $q(t_i)$ terms of `Eq. (31)`.
  2. In the five-point backward remainder (line 979), the derivative order is printed as $y^{(3)}$ instead of $y^{(5)}$, the sign is printed as minus instead of plus ($+\frac{h^4}{5} y^{(5)}(\xi_2)$), and the intermediate-point interval is printed as $(t_i, t_i + 4h)$ instead of $(t_i - 4h, t_i)$.
- **Lean counterexamples**: [`bdf2LiteralResidual_sub_bdf2Residual`](Papers/arxiv_2307_15755/FiniteDifference.lean) (exact discrepancy between the printed `Eq. (31)` residual and the consistent $2h$ residual) and [`backwardFiveDiff_printed_sign_ne`](Papers/arxiv_2307_15755/FiniteDifference.lean) (showing that for $y(x) = x^5$ at $t = 0$ and $h = 1$, $y'(0) = 0 \neq 24 - \frac{1}{5} y^{(5)}(\xi_2)$ for every $\xi_2 \in \mathbb{R}$).
- **Amended formalization**: [`bdf2Residual`](Papers/arxiv_2307_15755/FiniteDifference.lean) and [`bdf2Residual_consistency`](Papers/arxiv_2307_15755/FiniteDifference.lean) for `Eq. (31)`, and [`deriv_eq_backwardFiveDiff_add_remainder`](Papers/arxiv_2307_15755/FiniteDifference.lean), [`derivWithin_eq_backwardFiveDiff_add_remainder`](Papers/arxiv_2307_15755/FiniteDifference.lean), and [`bdf4Residual_consistency`](Papers/arxiv_2307_15755/FiniteDifference.lean) for the five-point backward scheme.

## Source & Attribution

- **Title**: *Generalized Bernoulli Differential Equation*
- **Author(s)**: Hector Carmenate, Paul Bosch, Juan E. Nápoles, José M. Sigarreta
- **Copyright**: Copyright © 2023 Hector Carmenate, Paul Bosch, Juan E. Nápoles, José M. Sigarreta (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.15755 (`arXiv:2307.15755v1`); arXiv math.GM (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace**: Every declaration is encapsulated inside `namespace Papers.«arxiv-2307.15755»` and re-exported through [`Papers/arxiv-2307.15755.lean`](Papers/arxiv_2307_15755/).
- **Canonical carriers**: Built directly on `Mathlib` and `PaperLib` carriers, including [`PaperLib.Analysis.FractionalCalculus.Conformable`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/FractionalCalculus/Conformable.lean) (for comparison with `HasConformableDerivAt`) and [`PaperLib.Analysis.IntegralEquation.Compact`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/IntegralEquation/Compact.lean) (for Hilbert–Schmidt norm bounds and compactness of integral operators on $L^2([a, b])$).
- **Statement notes**: All formalizable definitions, propositions, lemmas, theorems, corollaries, analytical examples, and finite-difference schemes in `arXiv:2307.15755v1` are proved. Seven localized statement discrepancies in the source preprint are documented in `## Formalization Notes`, accompanied by compiling Lean counterexamples and sharp amended theorems.

## Section-to-Module Map

| Paper Section (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 (Definitions 1–2, Theorems 3–5, lines 142–236): Generalized local derivative $G_T^\alpha$, kernels, $C^{\lceil \alpha \rceil}$ Taylor comparison, calculus rules, chain rule | [`GenLocalCalculus.lean`](Papers/arxiv_2307_15755/GenLocalCalculus.lean) | `genLocalDiffQuot`, `genLocalFilter`, `HasGenLocalDerivWithinAt`, `genLocalDerivWithin`, `conformableKernel`, `khalilKernel`, `almeidaKernel`, `nonconformableExpKernel`, `atanganaBetaKernel`, `hasGenLocalDerivWithinAt_conformableKernel_iff_hasConformableDerivAt`, `hasGenLocalDerivWithinAt_of_contDiffOn`, `hasGenLocalDerivWithinAt_iff_hasDerivWithinAt`, `HasGenLocalDerivWithinAt.linear_comb`, `HasGenLocalDerivWithinAt.mul`, `HasGenLocalDerivWithinAt.div`, `hasGenLocalDerivWithinAt_const`, `hasGenLocalDerivWithinAt_rpow_pochhammer`, `hasGenLocalDerivWithinAt_rpow_gamma`, `hasGenLocalDerivWithinAt_zpow_neg`, `HasDerivAt.comp_hasGenLocalDerivWithinAt` |
| Section 2 (Propositions 6–7, Theorem 8, Propositions 10–11, Eq. (3)–(4), lines 237–387): Integral operator $J_{T,a}^\alpha$, FTC, order/linearity, $L^2[a,b]$ adjoint & Hilbert–Schmidt compactness, linear fractional ODE | [`GenLocalIntegral.lean`](Papers/arxiv_2307_15755/GenLocalIntegral.lean) | `genLocalIntegral`, `continuousOn_genLocalIntegral`, `genLocalIntegral_of_hasGenLocalDerivWithinAt`, `hasGenLocalDerivWithinAt_genLocalIntegral`, `hasConformableDerivAt_genLocalIntegral_khalilKernel`, `genLocalIntegral_linear_comb`, `genLocalIntegral_mono`, `abs_genLocalIntegral_le`, `integral_div_kernel_eq_sub`, `genLocalIntegralL2`, `genLocalAdjointL2`, `adjoint_genLocalIntegralL2`, `hilbertSchmidtNorm_genLocalIntegralL2_le`, `isCompactOperator_genLocalIntegralL2`, `linearGenSol`, `hasGenLocalDerivWithinAt_linearGenSol`, `eqOn_linearGenSol_of_hasGenLocalDerivWithinAt` |
| Section 2.1 (Theorems 12–14, lines 390–524): Generalized fractional Gronwall inequalities | [`FractionalGronwall.lean`](Papers/arxiv_2307_15755/FractionalGronwall.lean) | `genLocalGronwall_le`, `genLocalGronwall_le_Icc`, `genLocalGronwall_ge`, `genLocalGronwall_ge_Icc`, `genLocalGronwall_le_of_nonneg`, `genLocalGronwall_le_of_nonneg_Icc` |
| Section 2.1 (Lemma 15, lines 526–540): Multi-order fractional Picard–Lindelöf local & global existence and uniqueness | [`MultiOrderPicard.lean`](Papers/arxiv_2307_15755/MultiOrderPicard.lean) | `genLocalIntegralVec`, `hasGenLocalDerivWithinAt_genLocalIntegralVec`, `genLocalIntegralVec_of_hasGenLocalDerivWithinAt`, `IsMultiOrderGenLocalSol`, `scaledVectorField`, `existsUnique_multiOrderGenLocalIVP_local`, `existsUnique_multiOrderGenLocalIVP_global` |
| Section 2.1 (Definition 16, Proposition 17, Theorem 18, Lemma 19, Eq. (16)–(17), Theorem 20, Corollary 21, lines 543–745): Stability theory for fractional & Bernoulli equations | [`FractionalStability.lean`](Papers/arxiv_2307_15755/FractionalStability.lean) | `IsGenLocalSol`, `IsTrivialSolStable`, `IsTrivialSolUniformlyStable`, `IsScalarTrivialSolAsymptoticallyStableOnIoi`, `hasGenLocalDerivWithinAt_iff_eq_add_genLocalIntegralVec`, `isTrivialSolUniformlyStable_of_integrable_bound`, `linearHomog_stable_of_liminf_gt_neg_infty`, `linearHomog_asymptoticallyStable_of_tendsto_atTop`, `linearHomog_stable_iff_bddBelow_genLocalIntegral`, `linearHomog_asymptoticallyStable_iff_tendsto_atTop`, `perturbedLinear_asymptoticallyStable`, `perturbedLinear_asymptoticallyStable_of_tendsto_sSup`, `bernoulli_trivialSol_asymptoticallyStable`, `bernoulli_trivialSol_asymptoticallyStable_npow` |
| Section 2.1 (Theorem 22, Examples 1–3, Eq. (24)–(27) & Eq. (34), lines 747–905, 1020–1048): Closed-form Bernoulli solutions & counterexamples | [`BernoulliEquation.lean`](Papers/arxiv_2307_15755/BernoulliEquation.lean) | `bernoulliAuxLinSol`, `bernoulliGenSol`, `oddRatPow`, `bernoulliGenSolOdd`, `bernoulliInitConst`, `bernoulliInitSol`, `hasGenLocalDerivWithinAt_bernoulliGenSol`, `hasGenLocalDerivWithinAt_bernoulliGenSolOdd`, `existsUnique_bernoulli_pos_local`, `existsUnique_bernoulli_zero`, `existsUnique_bernoulli_odd_local`, `example1Sol`, `hasGenLocalDerivWithinAt_example1Sol`, `example2Sol`, `hasGenLocalDerivWithinAt_example2Sol`, `example3Sol`, `hasGenLocalDerivWithinAt_example3Sol_Icc_neg_three_zero`, `linearHomog_stable_not_tendsto_atTop`, `bernoulli_trivialSol_not_asymptoticallyStable_of_lt_one`, `theorem8_part4_zero_formula_counterexample`, `theorem8_part4_even_num_counterexample` |
| Section 2.2 (Eq. (28)–(33), lines 906–990): Uniform mesh, finite-difference truncation bounds, and scheme consistency | [`FiniteDifference.lean`](Papers/arxiv_2307_15755/FiniteDifference.lean) | `fdStep`, `fdGrid`, `deriv_eq_forwardDiff_sub_remainder`, `abs_deriv_sub_forwardDiff_le`, `deriv_eq_backwardDiff_add_remainder`, `abs_deriv_sub_backwardDiff_le`, `deriv_eq_midpointDiff_sub_remainder`, `abs_deriv_sub_midpointDiff_le`, `deriv_eq_backwardThreeDiff_add_remainder`, `abs_deriv_sub_backwardThreeDiff_le`, `deriv_eq_backwardFiveDiff_add_remainder`, `abs_deriv_sub_backwardFiveDiff_le`, `eulerForwardStep_consistency`, `eulerBackwardResidual_consistency`, `midpointStep_consistency`, `bdf2Residual_consistency`, `bdf4Residual_consistency`, `bdf2LiteralResidual_sub_bdf2Residual`, `backwardThreeDiff_printed_sign_ne`, `backwardFiveDiff_printed_sign_ne` |
