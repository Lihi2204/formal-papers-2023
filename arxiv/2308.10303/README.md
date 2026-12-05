# Formalization of *Improved Hardy inequalities on Riemannian Manifolds*

Lean 4 formalization of Kaushik Mohanta and Jagmohan Tyagi, *Improved Hardy inequalities on
Riemannian Manifolds* (`arXiv:2308.10303v1`, DOI `10.1080/17476933.2023.2247998`), verified
under **standard Lean axioms** only (zero external megatheorems, zero open-conjecture axioms).

## Source & Attribution

- **Title**: *Improved Hardy inequalities on Riemannian Manifolds*
- **Author(s)**: Kaushik Mohanta, Jagmohan Tyagi
- **Copyright**: Copyright © 2023 Kaushik Mohanta, Jagmohan Tyagi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.10303 (`arXiv:2308.10303v1`); DOI: https://doi.org/10.1080/17476933.2023.2247998; arXiv math.AP (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

- **Pinned source version**: `arXiv:2308.10303v1` (`main.tex`).
- **Axioms**: Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
- **Completeness**: Every compiled definition, lemma, theorem, corollary, and remark in
  `main.tex` is formalized in `namespace Papers.arxiv_2308_10303` on canonical Riemannian
  manifold, gradient, divergence, Lebesgue/Bochner integral, and Sobolev `W1p0` carriers.
- **Numbering note**: In `main.tex`, `\newtheorem{remark}[theorem]{Remark}`
  shares the `[theorem]` counter, so `\label{cor2}`, and `\label{p-estimate}` compile as Corollaries 5–7 and Lemmas 9–10. The
  table below records both the compiled LaTeX number and the exact `\label{...}` alongside the
  Lean declaration names.
- **Errata**: Five repairable discrepancies in `arXiv:2308.10303v1` were identified
  during formalization. Each is accompanied by a formal counterexample theorem (proved under
  standard Lean axioms only in `ErrataPart1.lean` and `ErrataPart2.lean`) and its sharp
  repaired statement in the main modules. See [Formalization Notes](#formalization-notes) for details.

## Module Layout

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2308_10303.lean` | Public barrel re-exporting all modules in `Papers.arxiv_2308_10303`. |
| `Papers/arxiv_2308_10303/Defs.lean` | Compactly supported $C^1$ test functions (`IsCc1On`), $p$-gradient field (`pGradientField`), $p$-Laplace–Beltrami operator (`pLaplaceBeltrami`), constants `hardyConstantC` and `hardyBestCoeff`, and weak weight/subsolution predicates (`WeakSuperharmonicWeight`, `WeakSubquadraticWeight`, `PrintedWeakSubquadraticWeight`, `WeakRemainderSubsolution`). |
| `Papers/arxiv_2308_10303/GreenAndVectorInequalities.lean` | Lemma 9 (`\label{green}`: Green's formula and strong-to-weak PDE bridges on open domains) and Lemma 10 (`\label{p-estimate}`: superquadratic, subquadratic, and general vector inequalities on inner-product spaces and tangent spaces). |
| `Papers/arxiv_2308_10303/HardyInequalities.lean` | Theorem 1 (`\label{hardy1}`: general weighted $L^p$ Hardy inequality on Riemannian manifolds) and Theorem 2 (`\label{main}`: improved Hardy inequality with remainder potential $V$ for both $p \ge 2$ and $1 < p < 2$), plus lower-semicontinuity approximation extensions (`*_lintegral_of_approx`). |
| `Papers/arxiv_2308_10303/SharpnessAndEuclidean.lean` | Corollary 3 (`\label{cor1}`: non-sharpness criterion), Remark 4 (sharpness characterization), Euclidean Riemannian bridge (`mgradient`, `pGradientField`, Green's formula on open subsets of $\mathbb{R}^N$), and `W1p0` closure theorems (`theorem1_hardy_w1p0_of_bdd_weight`, `theorem2_improved_hardy_w1p0_of_bdd_weight`). |
| `Papers/arxiv_2308_10303/EuclideanPowerWeight.lean` | Corollary 5 (`\label{cor2}`: Euclidean power-weight $\rho(x) = \|x\|^d$ improved Hardy inequalities on punctured domains $\Omega \subseteq \mathbb{R}^N \setminus \{0\}$ and full domains $\Omega \subseteq \mathbb{R}^N$ with $p < N + \alpha d$ via radial cutoff approximation). |
| `Papers/arxiv_2308_10303/CriticalBall.lean` | Corollary 6 (`\label{cor3}`: critical $p = N \ge 2$ logarithmic weight $\rho(x) = -\log \|x\|$ improved Hardy inequalities on punctured domains $\Omega \subseteq B_1(0) \setminus \{0\}$ and on the full unit ball $B_1(0)$ with $\alpha < N - 1$). |
| `Papers/arxiv_2308_10303/HalfSpace.lean` | Corollary 7 (`\label{cor4}`: half-space $\mathbb{H}^N = \{x_N > 0\}$ improved Hardy inequality with positive weakly $p$-harmonic function $\varphi$). |
| `Papers/arxiv_2308_10303/Witnesses.lean` | Joint non-vacuity witnesses on concrete Euclidean domains with strictly positive remainder $V > 0$ for Theorems 1–2 (both $p = 2$ and subquadratic $p = 3/2$) and Corollaries 5–7. |
| `Papers/arxiv_2308_10303/ErrataHelpers.lean` | Shared 1D Euclidean integral bridges, $C^1$ Hermite bump functions, and 2D annulus volume identities used in the counterexample proofs. |
| `Papers/arxiv_2308_10303/ErrataPart1.lean` | Formal counterexamples to Erratum 1 (`erratum1_printed_subquadratic_disproof`) and Erratum 2 (`erratum2_corollary3_printed_V_disproof`). |
| `Papers/arxiv_2308_10303/ErrataPart2.lean` | Formal counterexamples to Erratum 3 (`erratum3_corollary4_printed_dim_disproof`), Erratum 4a/4b (`erratum4a_corollary5_printed_pde_disproof`, `erratum4b_corollary5_alpha_ge_disproof`), and Erratum 5 (`erratum5_corollary6_printed_exponent_disproof`). |

## Paper-to-Lean Correspondence

| Paper Claim (`arXiv:2308.10303v1`, `main.tex`) | Lean Declaration(s) in `Papers.arxiv_2308_10303` | Notes |
| :--- | :--- | :--- |
| Theorem 1 (`\label{hardy1}`, `main.tex:162–174`) | `theorem1_hardy_inequality_cc1`, `theorem1_hardy_inequality_lintegral_of_approx`, `theorem1_hardy_w1p0_of_bdd_weight` | Exact match; `C_c^1`, general approximation, and `W1p0` closure. |
| Theorem 2 (`\label{main}`, `main.tex:175–198`) | `theorem2_improved_hardy_cc1`, `theorem2_improved_hardy_cc1_of_two_le`, `theorem2_improved_hardy_cc1_of_lt_two`, `theorem2_improved_hardy_lintegral_of_approx`, `theorem2_improved_hardy_w1p0_of_bdd_weight` | Repaired subquadratic factor `1 / (p - 1 + β)` (Erratum 1). |
| Weak-to-strong PDE bridges (`main.tex:200–226`) | `weakSuperharmonicWeight_of_pLaplaceBeltrami_ineq`, `weakSubquadraticWeight_of_pLaplaceBeltrami_ineq`, `weakRemainderSubsolution_of_pLaplaceBeltrami_ineq` | Exact match on open domains `Ω ⊆ M`. |
| Corollary 3 (`\label{cor1}`, `main.tex:229–231`) | `corollary3_hardy_constant_improved`, `corollary3_not_sharp_of_remainder_subsolution`, `corollary3_no_remainder_subsolution_of_sharp` | Repaired remainder `V = c |\nabla\rho|^p / |\rho|^p` (Erratum 2). |
| Remark 4 (`main.tex:233–235`) | `remark_sharp_iff_no_positive_multiple` | Exact equivalence for `V = c |\nabla\rho|^p / |\rho|^p` (Erratum 2). |
| Corollary 5 (`\label{cor2}`, `main.tex:238–266`) | `corollary4_euclidean_punctured_cc1`, `corollary4_euclidean_cc1`, `weakRemainderSubsolution_norm_rpow_of_pde` | Repaired dimension numerator `N - 1 + (d - 1)(p - 1)` (Erratum 3). |
| Corollary 6 (`\label{cor3}`, `main.tex:271–286`) | `corollary5_critical_punctured_cc1`, `corollary5_critical_ball_cc1`, `weakRemainderSubsolution_neg_log_norm_of_pde` | Repaired PDE sign `+`, factor `φ^{N-1}`, and full-ball condition `α < N - 1` (Errata 4a, 4b). |
| Corollary 7 (`\label{cor4}`, `main.tex:288–306`) | `corollary6_halfSpace_cc1`, `weakRemainderSubsolution_halfSpace_of_weaklyPHarmonic` | Repaired remainder weight `x_N^{α - 1}` (Erratum 5). |
| Lemma 9 (`\label{green}`, `main.tex:322–328`) | `greens_formula_divergence`, `greens_formula_pLaplaceBeltrami`, `greens_formula_pLaplaceBeltrami_symm`, `greens_formula_laplaceBeltrami`, `greens_formula_euclidean_on_open` | Exact match on open subsets of Riemannian manifolds and Euclidean domains. |
| Lemma 10 (`\label{p-estimate}`, `main.tex:330–365`) | `lemma7_p_estimate_general`, `lemma7_p_estimate_of_le_two`, `lemma7_p_estimate_of_two_le` (and Hilbert-space `norm_add_rpow_sub_ge_*`) | Exact match with explicit constructive constant `C(p) = 2^{-2p-1} p` for `p ≥ 2` and `p(p-1)/2` for `1 ≤ p ≤ 2`. |
| Non-vacuity witnesses | `witness_theorem1_theorem2_corollary6`, `witness_subquadratic_halfSpace`, `witness_corollary4`, `witness_corollary5` | Joint hypotheses verified on concrete domains with strictly positive `V > 0`, covering both `p = 2` and subquadratic `1 < p < 2`. |

## Formalization Notes

This document records five repairable mathematical discrepancies identified in Kaushik Mohanta
and Jagmohan Tyagi, *Improved Hardy inequalities on Riemannian Manifolds*
(`arXiv:2308.10303v1`, `main.tex`). Each discrepancy is verified
by a formal counterexample theorem proved under **standard Lean axioms** only in
`Papers.arxiv_2308_10303`, and the corresponding sharp repaired statement is proved in the
main formalization modules.

Note on numbering: in `main.tex`, `\newtheorem{remark}[theorem]{Remark}`
shares the `[theorem]` counter, so `\label{cor2}`, and `\label{cor4}` compile
as Corollaries 5, 6, and 7 respectively. Both the compiled number and the LaTeX label are cited
below.

---

### 1. Subquadratic weight factor in Theorem 2 (`\label{main}`, `\eqref{p<2}`, `main.tex:181–182`)

- **Printed statement (`arXiv:2308.10303v1`, `main.tex:181–182`)**: In the case $1 < p < 2$,
  Theorem 2 assumes for all $\xi \in C_c^1(\Omega)$ with $\xi \ge 0$ that
  $$(p - 1 + \beta) \int_\Omega \langle \nabla \xi, |\nabla \rho|^{p-2} \nabla \rho \rangle \rho^{\alpha + \beta} \ge \int_\Omega \frac{|\nabla \rho|^p}{\rho} \rho^{\alpha + \beta} \xi.$$
- **Why the printed condition is insufficient**: In the proof of Theorem 2 (`main.tex:468–473`),
  Theorem 1 is applied to $w = u \rho^{-(p - 1 + \beta)/p}$ with shifted weight exponent
  $\alpha' = p - 1 + \alpha + \beta$ and $\beta' = \beta$ (equivalently, the strong-form
  condition displayed by the authors themselves at `main.tex:219–220`,
  $-\frac{1}{p - 1 + \beta} \Delta_p \rho \ge \frac{p - 1 + \alpha + 2\beta}{p - 1 + \beta} \frac{|\nabla \rho|^p}{\rho}$).
  Integrating by parts yields the reciprocal factor $\frac{1}{p - 1 + \beta}$ on the left-hand
  side rather than $(p - 1 + \beta)$.
- **Formal counterexample**: `Papers.arxiv_2308_10303.erratum1_printed_subquadratic_disproof`
  (`Papers/arxiv_2308_10303/ErrataPart1.lean`). On $\Omega = \mathbb{H}^1$ with $p = 3/2$,
  $\alpha = 0$, $\beta = 3/2$, and $\rho(x) = x_0^{1/6}$, all standing hypotheses of Theorem 2
  (`WeakSuperharmonicWeight`) and the printed condition (`PrintedWeakSubquadraticWeight`, factor
  $p - 1 + \beta = 2$) hold, while the required condition (`WeakSubquadraticWeight`, factor
  $1/(p - 1 + \beta) = 1/2$) fails.
- **Repair**: Replace the factor $(p - 1 + \beta)$ in `\eqref{p<2}` by $\frac{1}{p - 1 + \beta}$
  (`WeakSubquadraticWeight`), matching `main.tex:219–220`. Proved in
  `theorem2_improved_hardy_cc1_of_lt_two`, `theorem2_improved_hardy_cc1`,
  `theorem2_improved_hardy_lintegral_of_approx`, and `theorem2_improved_hardy_w1p0_of_bdd_weight`.

---

### 2. Missing exponent $p$ in the remainder potential of Corollary 3 (`\label{cor1}`, `main.tex:230`) and Remark 4 (`main.tex:234`)

- **Printed statement (`arXiv:2308.10303v1`, `main.tex:230, 234`)**: Corollary 3 takes
  $V = C \frac{|\nabla \rho|}{\rho}$ (and Remark 4 writes $V = C \frac{\nabla \rho}{\rho}$),
  claiming that existence of a solution $\varphi$ to `\eqref{ode-weak}` implies the Hardy
  constant $\left(\frac{|p - 1 + \beta|}{p}\right)^p$ is not sharp. By contrast, the sentence
  immediately preceding Corollary 3 (`main.tex:228`) writes $V = \frac{|\nabla \rho|^p}{\rho^p}$.
- **Why the printed statement is false**: For $p \neq 1$, $\frac{|\nabla \rho|}{\rho}$ has a
  weaker singularity near $\rho = 0$ than the Hardy weight $\frac{|\nabla \rho|^p}{|\rho|^p}$,
  so a strictly positive subsolution $\varphi$ to `\eqref{ode-weak}` with
  $V = C \frac{|\nabla \rho|}{\rho}$ can exist even when the Hardy constant is sharp.
- **Formal counterexample**: `Papers.arxiv_2308_10303.erratum2_corollary3_printed_V_disproof`
  (`Papers/arxiv_2308_10303/ErrataPart1.lean`). On $\Omega = (0, 1) \subset \mathbb{R}^1$ with
  $p = 2$, $\alpha = \beta = 0$, $\rho(x) = x_0$, $C = C(2)/2 > 0$, and $\varphi(x) = 2 - x_0$,
  all hypotheses of Corollary 3 with $V(x) = C |\nabla \rho(x)| / \rho(x)$ hold
  (`WeakSuperharmonicWeight`, `WeakRemainderSubsolution`), yet the Hardy constant $1/4$ is sharp
  on $\Omega$ (`IsSharpHardyConstant`).
- **Repair**: Use $V = c \frac{|\nabla \rho|^p}{|\rho|^p}$ ($c > 0$), matching `main.tex:228`.
  Proved in `corollary3_hardy_constant_improved`, `corollary3_not_sharp_of_remainder_subsolution`,
  `corollary3_no_remainder_subsolution_of_sharp`, and `remark_sharp_iff_no_positive_multiple`.

---

### 3. Dimension coefficient in Corollary 5 (`\label{cor2}`, `main.tex:242, 246`)

- **Printed statement (`arXiv:2308.10303v1`, `main.tex:242, 246`)**: For $\rho(x) = |x|^d$ on
  $\mathbb{R}^N$, Corollary 5 assumes
  $$\frac{N + (d - 1)(p - 1)}{d(p - 1 + \beta)} \le 0 \quad \text{(and } \le -1 \text{ when } p < 2\text{)}.$$
- **Why the printed condition is false**: Direct calculation of the $p$-Laplacian of $|x|^d$
  for $x \neq 0$ gives
  $$\Delta_p(|x|^d) = \operatorname{div}\!\left(|d|^{p-2} d |x|^{(d - 1)(p - 1) - 1} x\right) = |d|^{p-2} d \bigl(N - 1 + (d - 1)(p - 1)\bigr) |x|^{(d - 1)(p - 1) - 1}.$$
  Because $\operatorname{div}(|x|^\gamma x) = (N + \gamma)|x|^\gamma$ with
  $\gamma = (d - 1)(p - 1) - 1$, the numerator is $N - 1 + (d - 1)(p - 1)$ rather than
  $N + (d - 1)(p - 1)$.
- **Formal counterexample**: `Papers.arxiv_2308_10303.erratum3_corollary4_printed_dim_disproof`
  (`Papers/arxiv_2308_10303/ErrataPart2.lean`). On $\Omega = \mathbb{R}^2 \setminus \{0\}$ with
  $N = p = 2$, $d = -1$, $\alpha = \beta = 0$, $V = 0$, $\varphi = 1$, all printed hypotheses
  of Corollary 5 hold (since $\frac{2 + (-2)(1)}{(-1)(1)} = 0 \le 0$ and $p \ge N + \alpha d$),
  yet the claimed Hardy inequality with constant $1/4$ fails on $C_c^1(\mathbb{R}^2 \setminus \{0\})$.
- **Repair**: Replace $N + (d - 1)(p - 1)$ by $N - 1 + (d - 1)(p - 1)$ in both inequalities
  (`main.tex:242, 246`). Proved in `corollary4_euclidean_punctured_cc1` (Case (ii)) and
  `corollary4_euclidean_cc1` (Case (i)).

---

### 4. Critical-ball PDE and origin integrability in Corollary 6 (`\label{cor3}`, `main.tex:272–285`)

### 4a. Sign error and missing $\varphi^{N - 1}$ factor in the printed PDE (`main.tex:278`)

- **Printed statement (`arXiv:2308.10303v1`, `main.tex:278`)**:
  $$\Delta_N \varphi - \frac{(N - 1 + \alpha + \beta)|\nabla \varphi|^{N-2}}{|x|^2 \log x}\nabla\varphi \cdot x + \frac{V}{C(N)} \le 0.$$
  (Besides the typographic `\log x` for `\log |x|`, two errors occur: substituting
  $\rho(x) = -\log|x|$ into `main.tex:224` yields $\nabla \rho / \rho = (-x / |x|^2) / (-\log |x|) = +x / (|x|^2 \log |x|)$,
  so the middle term carries a `+` sign rather than `-`; and the homogeneity factor $\varphi^{N-1}$
  multiplying $V / C(N)$ is omitted.)
- **Why the printed PDE is false**: Without $\varphi^{N-1}$, the PDE is not $(N - 1)$-homogeneous
  in $\varphi$; scaling a positive solution $\varphi \mapsto \lambda \varphi$ lets arbitrarily
  large positive constants $V > 0$ satisfy the printed PDE while violating the Hardy inequality.
- **Formal counterexample**: `Papers.arxiv_2308_10303.erratum4a_corollary5_printed_pde_disproof`
  (`Papers/arxiv_2308_10303/ErrataPart2.lean`). On $B_1(0) \setminus \{0\} \subset \mathbb{R}^2$
  with $N = p = 2$ and $\alpha = \beta = 0$, for every $C > 0$ (in particular $C = C(2)$) there
  exist a smooth ($C^\infty$) positive $\varphi$ and a positive constant $V$ satisfying the printed
  PDE everywhere on $B_1(0) \setminus \{0\}$ while violating the claimed inequality on
  $C_c^1(B_1(0) \setminus \{0\})$.
- **Repair**: Correct the sign on the middle term from `-` to `+` (matching
  $\nabla(-\log|x|) / (-\log|x|) = +x / (|x|^2 \log|x|)$) and restore the factor $\varphi^{N-1}$
  on the potential term,
  $$\Delta_N \varphi + \frac{(N - 1 + \alpha + \beta)|\nabla \varphi|^{N-2}}{|x|^2 \log |x|} \nabla \varphi \cdot x + \frac{V}{C(N)} \varphi^{N-1} \le 0,$$
  matching `main.tex:224`. Proved in `weakRemainderSubsolution_neg_log_norm_of_pde`,
  `corollary5_critical_punctured_cc1`, and `corollary5_critical_ball_cc1`.

### 4b. Non-integrability at the origin on the full ball $B_1(0)$ when $\alpha \ge N - 1$ (`main.tex:272–285`)

- **Printed statement (`arXiv:2308.10303v1`, `main.tex:272–285`)**: Corollary 6 states the
  inequality for all $u \in W_0^{1,N}(B_1(0))$ (in particular all $u \in C_c^1(B_1(0))$) under
  only $\frac{\alpha + \beta}{N - 1 + \beta} \le 0$ and $N - 1 + \beta \neq 0$, with no upper
  bound on $\alpha$.
- **Why the printed statement is false on the full ball**: Near $x = 0$, in polar coordinates
  $\int_{|x| < 1/2} \frac{dx}{|x|^N |\log |x||^{N - \alpha}} \sim \int_{\log 2}^\infty t^{\alpha - N} dt = +\infty$
  whenever $\alpha \ge N - 1$. For a smooth bump $u \in C_c^1(B_1(0))$ equal to $1$ on
  $B_{1/2}(0)$, $\nabla u = 0$ near $0$ so the gradient integral (`main.tex:282`, LHS of the
  printed inequality) is finite while the Hardy integral (`main.tex:283`, RHS of the printed
  inequality) diverges.
- **Formal counterexample**: `Papers.arxiv_2308_10303.erratum4b_corollary5_alpha_ge_disproof`
  (`Papers/arxiv_2308_10303/ErrataPart2.lean`). On $B_1(0) \subset \mathbb{R}^2$ with
  $N = p = 2$, $\alpha = 2$, $\beta = -3/2$, $V = 0$, $\varphi = 1$, all printed hypotheses hold
  ($N - 1 + \beta = -1/2 \neq 0$, $(\alpha + \beta)/(N - 1 + \beta) = -1 \le 0$), yet the claimed
  inequality fails on $C_c^1(B_1(0))$: in the extended nonnegative Lebesgue integral formulation,
  the Hardy integral is $+\infty$ while the gradient integral is finite.
- **Repair**: Either restrict to punctured domains $\Omega \subseteq B_1(0) \setminus \{0\}$
  (`corollary5_critical_punctured_cc1`, valid for all $\alpha, \beta$ with
  $\frac{\alpha + \beta}{N - 1 + \beta} \le 0$), or on the full ball $B_1(0)$ require
  $\alpha < N - 1$ (`corollary5_critical_ball_cc1`, proved via radial cutoff approximation near
  $0$).

---

### 5. Remainder weight exponent $x_N^{\alpha + 1}$ in Corollary 7 (`\label{cor4}`, `main.tex:304`)

- **Printed statement (`arXiv:2308.10303v1`, `main.tex:304`)**: For $\mathbb{H}^N = \{x_N > 0\}$
  and a positive $p$-harmonic function $\varphi$, Corollary 7 prints the remainder term
  $$-C(p)(p - 1 + \alpha + \beta) \int_{\mathbb{H}^N} \frac{\partial \varphi}{\partial x_N} \frac{|\nabla \varphi|^{p-2}}{\varphi^{p-1}} x_N^{\alpha + 1} |u|^p \, dx.$$
- **Why the printed exponent is false**: Substituting $\rho(x) = x_N$ and $\Delta_p \varphi = 0$
  into `main.tex:224` gives
  $$V(x) = -C(p)(p - 1 + \alpha + \beta) \frac{\partial \varphi}{\partial x_N} \frac{|\nabla \varphi|^{p-2}}{\varphi^{p-1}} \frac{1}{x_N},$$
  so the remainder integrand $V |u|^p \rho^\alpha$ carries $x_N^{\alpha - 1}$, not
  $x_N^{\alpha + 1}$. With $x_N^{\alpha + 1}$, pushing the support of $u$ to large $x_N \to \infty$
  makes the remainder dominate the gradient term by a factor of $R^2$.
- **Formal counterexample**: `Papers.arxiv_2308_10303.erratum5_corollary6_printed_exponent_disproof`
  (`Papers/arxiv_2308_10303/ErrataPart2.lean`). On $\mathbb{H}^1$ with $p = 2$, $\alpha = -2$,
  $\beta = 0$, and $\varphi(x) = x_0$, all standing hypotheses of Corollary 7 hold, yet for every
  $C > 0$ (in particular $C = C(2)$) the printed inequality with $x_0^{\alpha + 1}$ fails on
  $C_c^1(\mathbb{H}^1)$.
- **Repair**: Replace $x_N^{\alpha + 1}$ by $x_N^{\alpha - 1}$ in the remainder integral. Proved
  in `corollary6_halfSpace_cc1`.
