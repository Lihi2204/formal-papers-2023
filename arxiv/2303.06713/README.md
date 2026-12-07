# Uniqueness for the Dafermos Regularization Viscous Wave Fan Profiles

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Christos Sourdis, *Uniqueness for the Dafermos regularization viscous wave fan profiles for Riemann solutions of scalar hyperbolic conservation laws* (`arXiv:2303.06713`, submitted 2023-03-12).

## Formalization Notes

Source: `main.tex` (`arXiv:2303.06713`, submitted 2023-03-12).

## Source & Attribution

- **Title**: *Uniqueness for the Dafermos regularization viscous wave fan profiles for Riemann solutions of scalar hyperbolic conservation laws*
- **Author(s)**: Christos Sourdis
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2303.06713 (`arXiv:2303.06713v2`); arXiv math.AP (2023)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All theorems, propositions, corollaries, and remarks from the compiled manuscript (`main.tex`, `arXiv:2303.06713`) are formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Existence and uniqueness of viscous wave fan profiles** (`Theorem 1` / `\ref{thmMain}`): proved for any $f \in C^1(\mathbb{R})$ and $\varepsilon > 0$ (`existsUnique_isDafermosProfile`), covering the constant ($u_L = u_R$), rarefaction ($u_L < u_R$), and shock ($u_L > u_R$) regimes as well as the Burgers specialization $f(u) = u^2/2$ (`existsUnique_isBurgersDafermosProfile`).
- **Uniqueness under the viscous wave fan profile criterion** (`Corollary 1` / `\ref{cor}`): proved almost everywhere in $L^1_{\mathrm{loc}}(\mathbb{R})$ for any $f \in C^1(\mathbb{R})$ (`unique_ae_of_satisfiesViscousWaveFanCriterion`), with an unconditional non-degenerate witness for all inviscid Burgers rarefaction waves $u_L < u_R$ (`satisfiesViscousWaveFanCriterion_burgersRarefactionWave`).
- **Endpoint convexity, concave-flux uniqueness on open state intervals, and Burgers shift invariance** (`Remark 1` / `\ref{remconvex}` and `Remark 3` / `\ref{rem2222}`): proved under the weaker local hypothesis $f \in C^1(u_L, u_R)$ / $f \in C^1(u_R, u_L)$ in `eq_of_isDafermosProfileOn_convexNear`, `eq_of_isDafermosProfileOn_antitoneDeriv`, and `eq_of_isDafermosProfileOn_concaveOn` (with non-vacuity witnesses `exists_isDafermosProfileOn_burgers_lt` and `exists_isDafermosProfileOn_neg_burgers_gt`), together with shift invariance (`contDiff_burgers_translate`, `burgers_ode_translate`).
- **Unbounded Burgers profile and first-integral asymptotics** (`Proposition 1` / `\ref{proburgers}` and `Remark 2` / `\ref{remliu}`): existence, sharp exponential bounds with $c = 1$, super-exponential decay as $\xi \to -\infty$, asymptotic limits as $\xi \to +\infty$, and uniqueness (`existsUnique_burgersUnitWave`).
- **Rarefaction wave asymptotics and convergence for Burgers equation** (`Proposition 2` / `\ref{procorner}`): odd reflection symmetry (`burgers_profile_symm`), uniform boundary-layer expansion with the sharp remainder $\sqrt{\varepsilon}\,O(e^{-(u_R - u_L)/(2\sqrt{\varepsilon})})$ (`burgers_rarefaction_asymptotics`), specialization to $\sqrt{\varepsilon}\,O(e^{-1/\sqrt{\varepsilon}})$ when $u_R - u_L \ge 2$ (`burgers_rarefaction_asymptotics_of_two_le_sub`), uniform $O(\sqrt{\varepsilon})$ convergence to the inviscid rarefaction wave (`burgers_rarefaction_uniform_convergence`), and refutation of the unscaled $e^{-1/\sqrt{\varepsilon}}$ remainder for $u_L = 0, u_R = 1$ (`burgers_rarefaction_unscaled_remainder_counterexample`, `not_burgers_rarefaction_unscaled_remainder`); see `## Formalization Notes`.

## Module Overview

| Module | Source Reference | Key Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2303_06713.Basic` | ODE `\eqref{eqEq}`, Theorem `\ref{thmMain}` (uniqueness), Corollary `\ref{cor}`, Remarks `\ref{remconvex}` & `\ref{rem2222}` | `IsDafermosProfile`, `IsDafermosProfileOn`, `IsBurgersDafermosProfile`, `SatisfiesViscousWaveFanCriterion`, `eq_of_isDafermosProfile`, `unique_ae_of_satisfiesViscousWaveFanCriterion`, `eq_of_isDafermosProfileOn_convexNear`, `eq_of_isDafermosProfileOn_concaveOn`, `burgers_ode_translate` |
| `Papers.arxiv_2303_06713.Existence` | Theorem `\ref{thmMain}` (existence & uniqueness) | `exists_isDafermosProfile`, `existsUnique_isDafermosProfile`, `exists_isBurgersDafermosProfile`, `existsUnique_isBurgersDafermosProfile` |
| `Papers.arxiv_2303_06713.UnboundedBurgers` | Proposition `\ref{proburgers}` (existence & decay), Remark `\ref{remliu}` | `burgersFirstIntegralPhi`, `burgersPhaseTime`, `burgersUnitWave`, `first_integral_const_of_burgers_ode`, `burgersUnitWave_lt_max_add_exp`, `burgersUnitWave_neg_decay`, `tendsto_burgersUnitWave_ratio_atTop`, `tendsto_log_burgersUnitWave_sub_div_atTop` |
| `Papers.arxiv_2303_06713.UnboundedBurgersUniqueness` | Proposition `\ref{proburgers}` (uniqueness) | `eq_burgersUnitWave_of_ode_bounds`, `existsUnique_burgersUnitWave` |
| `Papers.arxiv_2303_06713.RarefactionAsymptotics` | Proposition `\ref{procorner}`, identity `\eqref{eqsyms}`, rarefaction limit | `burgers_profile_symm`, `burgers_profile_midpoint`, `burgersRarefactionApprox`, `burgers_rarefaction_asymptotics`, `burgers_rarefaction_asymptotics_of_two_le_sub`, `burgers_rarefaction_unscaled_remainder_counterexample`, `not_burgers_rarefaction_unscaled_remainder`, `burgersRarefactionWave`, `burgers_rarefaction_uniform_convergence`, `satisfiesViscousWaveFanCriterion_burgersRarefactionWave` |
| `Papers.arxiv_2303_06713` | Top-level export | Re-exports all five modules above |

## 1. Remainder Exponent Scaling in Proposition 2 (`\ref{procorner}`)

- **Source location**: `main.tex`, Proposition 2 (, lines 143–153) and its proof (lines 406–425).
- **Note**: For general $u_L < u_R$, Proposition 2 writes the uniform remainder on $(-\infty, \frac{u_L + u_R}{2}]$ as
  $$u_\varepsilon(\xi) = \sqrt{\varepsilon}\,\texttt{U}\!\left(\frac{\xi - u_L}{\sqrt{\varepsilon}}\right) + u_L + \sqrt{\varepsilon}\,O\!\left(e^{-1/\sqrt{\varepsilon}}\right),$$
  and states that $e^{1/\sqrt{\varepsilon}} O(e^{-1/\sqrt{\varepsilon}})$ is uniformly bounded as $\varepsilon \to 0$. In the proof, the boundary-layer profile $v_\varepsilon(\xi) = \sqrt{\varepsilon}\,\texttt{U}\!\left(\frac{\xi - u_L}{\sqrt{\varepsilon}}\right) + u_L$ is evaluated at $\xi = \frac{u_L + u_R}{2}$, where
  $$\frac{\xi - u_L}{\sqrt{\varepsilon}} = \frac{u_R - u_L}{2\sqrt{\varepsilon}}.$$
  Because $\texttt{U}(z) - z$ decays at exact exponential rate $e^{-z}$ as $z \to +\infty$ (see Remark `\ref{remliu}`), the midpoint discrepancy $v_\varepsilon\!\left(\frac{u_L + u_R}{2}\right) - \frac{u_L + u_R}{2}$ and the resulting uniform remainder on $(-\infty, \frac{u_L + u_R}{2}]$ are of order
  $$\sqrt{\varepsilon}\,O\!\left(e^{-\frac{u_R - u_L}{2\sqrt{\varepsilon}}}\right).$$
  The two exponents coincide in the normalized case $u_R - u_L = 2$ (e.g., $u_L = -1$, $u_R = 1$), and the unscaled bound $\sqrt{\varepsilon}\,O(e^{-1/\sqrt{\varepsilon}})$ holds whenever $u_R - u_L \ge 2$. When $0 < u_R - u_L < 2$, however, $u_\varepsilon\!\left(\frac{u_L + u_R}{2}\right) = \frac{u_L + u_R}{2}$ by odd symmetry (`\eqref{eqsyms}`), while
  $$v_\varepsilon\!\left(\frac{u_L + u_R}{2}\right) - \frac{u_L + u_R}{2} \ge \sqrt{\varepsilon}\,\texttt{U}(0)\,e^{-\frac{u_R - u_L}{2\sqrt{\varepsilon}}},$$
  so $e^{1/\sqrt{\varepsilon}}\,\frac{|u_\varepsilon(\xi) - v_\varepsilon(\xi)|}{\sqrt{\varepsilon}}$ grows at least as $\texttt{U}(0)\,e^{(1 - (u_R - u_L)/2)/\sqrt{\varepsilon}} \to +\infty$ as $\varepsilon \to 0^+$ at $\xi = \frac{u_L + u_R}{2}$.
- **Counterexample in Lean**: `Papers.arxiv_2303_06713.burgers_rarefaction_unscaled_remainder_counterexample` in `Papers/arxiv_2303_06713/RarefactionAsymptotics.lean` proves under standard Lean axioms that for $u_L = 0 < u_R = 1$ (where $u_R - u_L = 1 < 2$), for every $\varepsilon_0 > 0$ and $M \in \mathbb{R}$, there exist $\varepsilon \in (0, \varepsilon_0]$ and a genuine Burgers Dafermos profile `IsBurgersDafermosProfile ε 0 1 u` such that
  $$M < e^{1/\sqrt{\varepsilon}}\,\frac{|u(1/2) - v_\varepsilon(1/2)|}{\sqrt{\varepsilon}}.$$
  Directly from this, `Papers.arxiv_2303_06713.not_burgers_rarefaction_unscaled_remainder` proves the negation of any uniform $\le C\sqrt{\varepsilon}\,e^{-1/\sqrt{\varepsilon}}$ bound on $(-\infty, 1/2]$ as $\varepsilon \to 0^+$.
- **Amended statements in Lean**:
  - `Papers.arxiv_2303_06713.burgers_rarefaction_asymptotics` (`Papers/arxiv_2303_06713/RarefactionAsymptotics.lean`) establishes the general uniform bound
    $$\left|u(\xi) - \left(\sqrt{\varepsilon}\,\texttt{U}\!\left(\frac{\xi - u_L}{\sqrt{\varepsilon}}\right) + u_L\right)\right| \le C\sqrt{\varepsilon}\,e^{-\frac{u_R - u_L}{2\sqrt{\varepsilon}}}, \quad \xi \le \frac{u_L + u_R}{2},$$
    for all $u_L < u_R$ and sufficiently small $\varepsilon > 0$, together with $u(u_L + u_R - \xi) + u(\xi) = u_L + u_R$.
  - `Papers.arxiv_2303_06713.burgers_rarefaction_asymptotics_of_two_le_sub` (`Papers/arxiv_2303_06713/RarefactionAsymptotics.lean`) recovers the unscaled $\le C\sqrt{\varepsilon}\,e^{-1/\sqrt{\varepsilon}}$ estimate whenever $u_L + 2 \le u_R$.
