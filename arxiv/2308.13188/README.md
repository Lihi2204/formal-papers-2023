# Generalized Bohr Inequalities for Certain Classes of Functions and Their Applications

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Molla Basir Ahamed, *Generalized Bohr inequalities for certain classes of
functions and their applications*, `arXiv:2308.13188v1` (2023), verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

This document records mathematical and typographical discrepancies identified in the compiled LaTeX
source (`main.tex`) of Molla Basir Ahamed, *Generalized Bohr
inequalities for certain classes of functions and their applications*, `arXiv:2308.13188v1` (2023).
Every item below is accompanied by a public counterexample theorem under standard Lean axioms in
`namespace Papers.arxiv_2308_13188`, together with the corresponding amended theorem.

---

### 1. Exponent Range $p \in (0, 2\pi]$ vs. $p \in (0, 2]$ in Theorem 2.1 and Corollary 2.1

- **Source location**: Theorem 2.1 (`main.tex:272`) and Corollary 2.1 (`main.tex:298`, citing
  Kayumov–Khammatova–Ponnusamy, *Mediterr. J. Math.* 18 (2021)).
- **Note**: Theorem 2.1 and Corollary 2.1 state the exponent range as $p \in (0, 2\pi]$
  (whereas `main.tex:315` writes $p \in [0, 2)$ and specializes to $p = 1, 2$, and the proof step on
  `main.tex:450–453` uses $\frac{1 - |a_0|^p}{1 - |a_0|^2} \ge \frac{p}{2}$, which holds for
  $|a_0| \in [0, 1)$ if and only if $p \le 2$). For every $p > 2$, $\lim_{a \to 0^+}
  \frac{1 - a^p}{1 - a^2} = 1 < \frac{p}{2}$; for instance, at $p = 4$, $\varphi_0(r) = 1$,
  $\varphi_1(r) = 3r$, $\varphi_{k \ge 2}(r) = 0$, $\Phi_k(r) = 0$, and $f(z) = \frac{9}{10} z \in
  \mathcal{B}$, the threshold $R = 2/3$ satisfies $\varphi_0(r) \ge \frac{2}{p}\sum_{k=1}^\infty
  \varphi_k(r)$ on $[0, 2/3]$, yet $A_f(\varphi, 4, 2/3) = \mathcal{C}_f(\varphi, \Phi, 4, 2/3) =
  \frac{9}{5} > 1 = \varphi_0(2/3)$.
- **Counterexamples**:
  `Papers.arxiv_2308_13188.generalized_bohr_C_counterexample_p_gt_two` and
  `Papers.arxiv_2308_13188.generalized_bohr_A_counterexample_p_gt_two`.
- **Amended statements**:
  `Papers.arxiv_2308_13188.generalized_bohr_ineq_C` and
  `Papers.arxiv_2308_13188.generalized_bohr_ineq_A` (over the sharp range $p \in (0, 2]$).

---

### 2. Sharpness Condition When $\Phi_k > 0$ in Theorem 2.1

- **Source location**: Theorem 2.1 (`main.tex:287–290, 476–484`).
- **Note**: Theorem 2.1 states that the minimal positive root $R$ of
  $\varphi_0(r) = \frac{2}{p} \sum_{k=1}^\infty (\varphi_k(r) + \Phi_k(r)\varphi_k(r)^2)$ cannot be
  improved whenever $\varphi_0(r) < \frac{2}{p} \sum_{k=1}^\infty (\varphi_k(r) +
  \Phi_k(r)\varphi_k(r)^2)$ on $(R, R + \varepsilon)$. In the extremal limit $a \to 1^-$ on
  $f_a(z) = \frac{z - a}{1 - az}$, $|a_k|^2 = (1 - a^2)^2 a^{2(k-1)} = O((1 - a)^2)$ is quadratic
  rather than linear in $1 - a$ (unlike `main.tex:477–480`, which factors out a single $1 - a$).
  Consequently, for $p = 1$, $\varphi_0 = 1$, $\varphi_1(r) = r$, $\Phi_1(r) = 4$, and
  $\varphi_{k \ge 2} = \Phi_{k \ge 2} = 0$, the equation yields $R = 1/4$, yet
  $\mathcal{C}_f(\varphi, \Phi, 1, r) \le 1$ holds for every $f \in \mathcal{B}$ on $[0, 1/3]$.
- **Counterexample**:
  `Papers.arxiv_2308_13188.generalized_bohr_C_sharpness_counterexample_pos_Phi`.
- **Amended sharpness theorems**:
  `Papers.arxiv_2308_13188.generalized_bohr_sharp_of_linear_exceeds` (sharpness whenever
  $\varphi_0(r) < \frac{2}{p} \sum_{k=1}^\infty \varphi_k(r)$, matching Corollary 2.1 via
  `Papers.arxiv_2308_13188.generalized_bohr_ineq_A_sharp`) and
  `Papers.arxiv_2308_13188.generalized_bohr_deriv_sufficient` (which formalizes the valid
  sufficiency direction of Theorem 2.1's smooth derivative criterion; the reverse implication does
  not hold at higher-order tangency points where $\varphi'_0(R) = \frac{2}{p} S'(R)$).

---

### 3. Omitted Origin Hypothesis and Series Typos in Section 2.1 `(I)(ii)` and `(I)(iii)`

- **Source location**: Section 2.1 `(I)(ii)` (`main.tex:344–348`) and `(I)(iii)`
  (`main.tex:366–371`), citing Ponnusamy–Vijayakumar–Wirths (2020), Theorem 3.
- **Note**:
  1. Both items omit the hypothesis $f(0) = 0$ ($a_0 = 0$) of Ponnusamy–Vijayakumar–Wirths Theorem 3
     (which reduces $f \in \mathcal{B}$ to $f(z) = z g(z)$ with $g \in \mathcal{B}$).
  2. Item `(I)(ii)` (`main.tex:346`) prints $\sum_{k=1}^\infty |a_k|^2 r^{2k-1}$ in place of
     $\sum_{k=2}^\infty |a_k|^2 r^{2k-1}$: on $f(z) = z \in \mathcal{B}$ (with $f(0) = 0$) at
     $r = 3/5$, the printed expression equals $\frac{3}{5} + 2 \cdot \frac{3}{5} = \frac{9}{5} > 1$.
  3. Item `(I)(iii)` (`main.tex:368`) prints $\left(\frac{r^{-1}}{1+|a_1|} + \frac{1}{1-r}\right)
     \sum_{k=0}^\infty |a_k|^2 r^{2k-1}$ in place of $\left(\frac{1}{1+|a_1|} + \frac{r}{1-r}\right)
     \sum_{k=1}^\infty |a_k|^2 r^{2k-1}$: on $f(z) = z \in \mathcal{B}$ at $r = 2/5 <
     \frac{5 - \sqrt{17}}{2}$, the printed expression equals $\frac{47}{30} > 1$.
- **Counterexamples**:
  `Papers.arxiv_2308_13188.app_I_ii_literal_counterexample` and
  `Papers.arxiv_2308_13188.app_I_iii_literal_counterexample`.
- **Amended statements and sharpness**:
  `Papers.arxiv_2308_13188.app_I_ii_refined_schwarz`,
  `Papers.arxiv_2308_13188.app_I_ii_sharp`,
  `Papers.arxiv_2308_13188.app_I_iii_refined_schwarz`, and
  `Papers.arxiv_2308_13188.app_I_iii_sharp`.

---

### 4. Radius $1 / (3 - |a_0|)$ for Fixed $|a_0| < 1$ in Section 2.1 `(II)(iii)(b)`

- **Source location**: Section 2.1 `(II)(iii)(b)` (`main.tex:437–440`, citing Liu–Liu–Ponnusamy
  (2021), Theorem 4(b)).
- **Note**: The inequality holds for all $0 \le r \le 1 / (3 - |a_0|)$ and the area weight
  $9/8$ is sharp as $|a_0| \to 1^-$. However, for a fixed value of $|a_0| < 1$, the threshold
  $1 / (3 - |a_0|)$ can be strictly enlarged: for example, when $f(0) = 0$ (where
  $1 / (3 - |a_0|) = 1/3$), the inequality holds for every $f \in \mathcal{B}$ on $[0, 2/5]$.
- **Counterexample (strict radius extension at $f(0) = 0$)**:
  `Papers.arxiv_2308_13188.app_II_iii_b_not_sharp_at_zero`.
- **Valid inequality and constant sharpness**:
  `Papers.arxiv_2308_13188.app_II_iii_b_improved` and
  `Papers.arxiv_2308_13188.app_II_iii_b_const_sharp`.

---

### 5. Cubic Leading Coefficient $1 - |a_0|^3$ vs. $1 - |a_0|^2$ in Theorem 3.3

- **Source location**: Theorem 3.3 (`main.tex:548–550`, citing Liu–Liu–Ponnusamy (2021)).
- **Note**: The cubic equation defining $r'_{a_0}$ is printed as
  $(1 - |a_0|^3) r^3 - (1 + 2|a_0|) r^2 - 2r + 1 = 0$ (and described as having a unique positive
  root in $(0, \infty)$) instead of $(1 - |a_0|^2) r^3 - (1 + 2|a_0|) r^2 - 2r + 1 = 0$ with unique
  root in $(0, 1)$. For $a_0 = 1/2$ (`Complex.bohrExtremal (1 / 2)`) at $z = -379/1000$, $|z|$ lies
  strictly below the root $r_{\mathrm{lit}} \in (0, 1)$ of the printed cubic, yet $B(z) > 1$.
- **Counterexample**:
  `Papers.arxiv_2308_13188.refined_indiv_bohr_cubic_typo_counterexample`.
- **Amended statements and sharpness**:
  `Papers.arxiv_2308_13188.existsUnique_refinedIndivSqRadius`,
  `Papers.arxiv_2308_13188.refinedIndivSqRadius_bounds`,
  `Papers.arxiv_2308_13188.refined_indiv_bohr_sq_ineq`, and
  `Papers.arxiv_2308_13188.refined_indiv_bohr_sq_ineq_sharp`.

---

### 6. Koebe Covering Improvement on $[0, 1/3)$ vs. Boundary-Distance Sharpness on $[1/3, 1)$

- **Source location**: Section 3, Theorem 3.4 (`main.tex:586–588`), Theorem 3.5
  (`main.tex:596–601, 773–784`), Corollaries 3.1–3.3 (`main.tex:604–648`), Theorem 3.6
  (`main.tex:669, 799–803`), and Corollaries 3.4–3.5 (`main.tex:689, 703, 708, 713`).
- **Note**: To show sharpness of the harmonic Bohr radii, `main.tex:774–780` evaluates the
  radial limit $\lim_{r \to 1^-} |f_\beta(-r)| = \beta$ for $f_\beta(z) = z + \sum_{n=2}^\infty
  2(1 - \beta) z^n$ and identifies it with the Euclidean boundary distance
  $d(f_\beta(0), \partial f_\beta(\mathbb{D}))$. Because $f_\beta(z) = -\beta \iff
  (z + 1)\bigl((1 - 2\beta)z + \beta\bigr) = 0$, the point $-\beta$ is omitted from
  $f_\beta(\mathbb{D})$ if and only if $\beta \ge 1/3$. When $0 \le \beta < 1/3$, not only does
  $f_\beta$ attain $-\beta$ at $z = -\frac{\beta}{1 - 2\beta} \in \mathbb{D}$, but a contour
  winding-number argument at $r_0 = \frac{1 - \beta}{2(1 - 2\beta)} \in (0, 1)$ shows that **every**
  $f \in \tilde{G}^0_{\mathcal{H}}(\beta)$ covers an open disc of strictly larger radius
  $\rho(\beta) > \beta$, so $d(f(0), \partial f(\mathbb{D})) \ge \rho(\beta) > \beta$ uniformly and
  the Bohr inequality holds strictly past $r_f(\beta)$ whenever $0 < \beta < 1/3$. For
  $\frac{1}{3} \le \beta < 1$, $f_\beta$ omits $-\beta$ and satisfies
  $d(f_\beta(0), \partial f_\beta(\mathbb{D})) = \beta$, making the radii sharp with respect to
  Euclidean boundary distance on $[1/3, 1)$ (and $[1/3, 1/2)$ where $\beta < 1/2$ is assumed).
- **Counterexamples (uniform Koebe gap and radius improvement on $(0, 1/3)$)**:
  `Papers.arxiv_2308_13188.harmonic_boundaryDist_gt_beta_of_lt_third`,
  `Papers.arxiv_2308_13188.harmonic_allu_halder_not_sharp_lt_third`,
  `Papers.arxiv_2308_13188.harmonic_general_bohr_not_sharp_lt_third`,
  `Papers.arxiv_2308_13188.harmonic_cor_3_7_not_sharp_lt_third`,
  `Papers.arxiv_2308_13188.harmonic_seq_bohr_not_sharp_lt_third`,
  `Papers.arxiv_2308_13188.harmonic_cor_3_13_not_sharp_lt_third`,
  `Papers.arxiv_2308_13188.harmonic_cor_3_14_i_not_sharp_lt_third`,
  `Papers.arxiv_2308_13188.harmonic_cor_3_14_ii_not_sharp_lt_third`, and
  `Papers.arxiv_2308_13188.harmonic_cor_3_14_iii_not_sharp_lt_third`.
- **Sharpness on $[1/3, 1)$**:
  `Papers.arxiv_2308_13188.extremalHarmonic_boundaryDist_eq_beta`,
  `Papers.arxiv_2308_13188.harmonic_allu_halder_sharp`,
  `Papers.arxiv_2308_13188.harmonic_general_bohr_sharp`,
  `Papers.arxiv_2308_13188.harmonic_cor_3_7_sharp`,
  `Papers.arxiv_2308_13188.harmonic_cor_3_8_first_sharp`,
  `Papers.arxiv_2308_13188.harmonic_cor_3_8_second_sharp`,
  `Papers.arxiv_2308_13188.harmonic_cor_3_9_first_sharp`,
  `Papers.arxiv_2308_13188.harmonic_cor_3_9_second_sharp`,
  `Papers.arxiv_2308_13188.harmonic_seq_bohr_sharp`,
  `Papers.arxiv_2308_13188.harmonic_cor_3_13_sharp`,
  `Papers.arxiv_2308_13188.harmonic_cor_3_14_i_sharp`,
  `Papers.arxiv_2308_13188.harmonic_cor_3_14_ii_sharp`, and
  `Papers.arxiv_2308_13188.harmonic_cor_3_14_iii_sharp`.

---

### 7. Fixed $n = 1$ Normalization $|a_1| + |b_1| = 1$ and Display Typos in Theorem 3.5 and Corollaries 3.1–3.3

- **Source location**: Theorem 3.5 (`main.tex:596–601, 741–744`) and Corollaries 3.1–3.3
  (`main.tex:604–648`, display typos at `616, 638, 639, 645, 647`).
- **Note**: Every $f = h + \overline{g} \in \tilde{G}^0_{\mathcal{H}}(\beta)$ is normalized
  by $a_1 = h'(0) = 1$ and $b_1 = g'(0) = 0$, so $|a_1| + |b_1| = 1$. In `main.tex:741–744`, the
  $n = 1$ coefficient is bounded above by $2(1 - \beta)$, which is valid for $0 < \beta \le 1/2$
  (so all upper-bound Bohr inequalities hold), but leaves a strict uniform gap $1 < 2(1 - \beta)$
  whenever $0 < \beta < 1/2$ and the $n = 1$ term carries positive weight in $S^f_{\mu,\lambda,m,N}$
  ($N = 1$, $N = 2$ with $\lambda > 0$, or $N \ge 3$ with $\mu > 0$ — including Corollary 3.1
  at $N = 1$, Corollary 3.2 for every $N \ge 1$, and Corollary 3.3). At $\beta = 1/2$,
  $2(1 - \beta) = 1$ restores sharpness across all $(\mu, \lambda, m, N)$ ($\mu, \lambda \ge 0$,
  $m, N \ge 1$), while when $n = 1$ is inactive ($N \ge 2$, $\mu = 0$ or $N \le 2$, and
  $\lambda = 0$ or $N \ge 3$), sharpness holds across $\frac{1}{3} \le \beta < 1$. In addition,
  `main.tex:616` omits the $\le$ relation symbol before $d(f(0), \partial f(\mathbb{D}))$, and
  `main.tex:638, 645` print $r^N$ in place of $r$ when $N = 1$.
- **Counterexamples (uniform radius improvement for $0 < \beta < 1/2$ when $n = 1$ is active)**:
  `Papers.arxiv_2308_13188.harmonic_general_bohr_not_sharp_n1_active`,
  `Papers.arxiv_2308_13188.harmonic_cor_3_7_not_sharp_n1`,
  `Papers.arxiv_2308_13188.harmonic_cor_3_8_first_not_sharp_lt_half`,
  `Papers.arxiv_2308_13188.harmonic_cor_3_8_second_not_sharp_lt_half`, and
  `Papers.arxiv_2308_13188.corollary_3_9_not_sharp_lt_half`.
- **Amended inequalities and sharpness**:
  `Papers.arxiv_2308_13188.harmonic_general_bohr_ineq`,
  `Papers.arxiv_2308_13188.harmonic_general_bohr_ineq_of_n1_inactive`,
  `Papers.arxiv_2308_13188.harmonic_general_bohr_sharp`,
  `Papers.arxiv_2308_13188.harmonic_cor_3_7_bohr_ineq`,
  `Papers.arxiv_2308_13188.harmonic_cor_3_7_sharp`,
  `Papers.arxiv_2308_13188.harmonic_cor_3_8_first`,
  `Papers.arxiv_2308_13188.harmonic_cor_3_8_first_sharp`,
  `Papers.arxiv_2308_13188.harmonic_cor_3_8_second`,
  `Papers.arxiv_2308_13188.harmonic_cor_3_8_second_sharp`,
  `Papers.arxiv_2308_13188.harmonic_cor_3_9_first`,
  `Papers.arxiv_2308_13188.harmonic_cor_3_9_first_sharp`,
  `Papers.arxiv_2308_13188.harmonic_cor_3_9_second`, and
  `Papers.arxiv_2308_13188.harmonic_cor_3_9_second_sharp`.

---

### 8. Basis-Sequence Equation (3.5), Root Existence, and $\sum_{n=2}^\infty n r^n$ in Section 3.2

- **Source location**: Theorem 3.6 (`main.tex:655–669, 789–801`), Corollary 3.4
  (`main.tex:680–690`), and Corollary 3.5 (`main.tex:693, 696–703`).
- **Note**:
  1. Equation (3.5) (`main.tex:667`) prints $F_\beta(r) = r\varphi_0(r) + 2(1 - \beta)
     \sum_{n=2}^\infty \varphi_n(r) - \beta$ instead of $r\varphi_1(r) + 2(1 - \beta)
     \sum_{n=2}^\infty \varphi_n(r) - \beta$ (compare `main.tex:664` and the derivative on
     `main.tex:793`).
  2. Monotonicity and local uniform convergence of $\{\varphi_n(r)\}$ on $[0, 1)$ alone do not imply
     $\lim_{r \to 1^-} F_\beta(r) = +\infty$ (`main.tex:791`) when $\varphi_1$ is bounded below $1$
     and $\sum_{n=2}^\infty \varphi_n(r)$ remains bounded on $[0, 1)$, and at $\beta = 0$ in
     Corollaries 3.4–3.5 (`main.tex:681, 697`) condition (3.3) fails and no root exists
     in $(0, 1)$.
  3. Display `main.tex:693` and Corollary 3.5(i) (`main.tex:701`) print
     $\sum_{n=2}^\infty n r^n = \frac{(2 - r) r}{(1 - r)^2}$ instead of
     $\frac{(2 - r) r^2}{(1 - r)^2}$, making the root of `main.tex:701` strictly smaller than the
     true sharp root $R_2(\beta)$.
- **Counterexamples**:
  `Papers.arxiv_2308_13188.harmonic_seq_eq_phi0_typo_counterexample`,
  `Papers.arxiv_2308_13188.harmonic_seq_no_root_counterexample`,
  `Papers.arxiv_2308_13188.harmonic_cor_3_13_no_root_beta_zero`,
  `Papers.arxiv_2308_13188.harmonic_cor_3_14_no_root_beta_zero`,
  `Papers.arxiv_2308_13188.series_n_mul_pow_typo_counterexample`, and
  `Papers.arxiv_2308_13188.cor_3_14_i_literal_root_not_sharp`.
- **Amended theorems**:
  `Papers.arxiv_2308_13188.harmonic_seq_bohr_ineq`,
  `Papers.arxiv_2308_13188.tsum_mul_pow_from_two`,
  `Papers.arxiv_2308_13188.harmonic_cor_3_13_bohr_ineq`, and
  `Papers.arxiv_2308_13188.harmonic_cor_3_14_i_bohr_ineq`.

## Source & Attribution

- **Title**: *Generalized Bohr inequalities for certain classes of functions and their applications*
- **Author(s)**: Molla Basir Ahamed
- **Copyright**: Copyright © 2023 Molla Basir Ahamed (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.13188 (`arXiv:2308.13188v1`); arXiv math.CV (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, theorems, corollaries, applications, extremal-function constructions, and
sharpness/non-sharpness theorems across Sections 1–3 of `arXiv:2308.13188v1` (`main.tex`)
are formalized in `namespace Papers.arxiv_2308_13188` and proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). Sharpness is proved in all non-degenerate valid
regimes, while parameter regimes where a stated radius or condition is strictly improvable
($p > 2$ or $\Phi_k > 0$ in Theorem 2.1, $0 < \beta < 1/3$ via the uniform Koebe gap, fixed
$|a_0| < 1$ in `(II)(iii)(b)`, and $0 < \beta < 1/2$ with active $n = 1$ terms in Theorem 3.5
and Corollaries 3.1–3.3) are paired with formal counterexample and strict-improvement theorems
documented in `## Formalization Notes`. Note also that harmonic theorems stated in terms of
`boundaryDist` assume non-surjectivity `(harmEval h g '' ball 0 1)ᶜ.Nonempty` to guard against
Mathlib's `Metric.infDist w ∅ = 0` convention.

Table 1 (`main.tex:716–734`) lists decimal approximations of the roots
$R_1(\beta), R_2(\beta), R_3(\beta), R_4(\beta)$ for $\beta \in \{0.1, \dots, 0.9\}$ (with the
$R_2(\beta)$ row reflecting the printed equation without the extra factor of $r$, see
`cor_3_14_i_literal_root_not_sharp`); the exact unique roots in $(0, 1)$, their repaired
rational equations, and their Bohr inequalities and sharpness properties are formalized in
`Papers.arxiv_2308_13188.HarmonicSeriesBohr`.

## Module Map

| Module | Contents | Source lines (`main.tex`) |
|:--- |:--- |:--- |
| `Papers.arxiv_2308_13188.Defs` | Harmonic evaluation `harmEval`, `IsHarmonicOnDisc`, normalized harmonic classes $\mathcal{H}$, $\mathcal{H}_0$, $\tilde{G}^0_{\mathcal{H}}(\beta)$, `boundaryDist`, functionals `bohrFunctionalC`, `bohrFunctionalA`, `harmonicBohrS` (reusing `Complex.IsUnitDiscSelfMap`, `Complex.taylorCoeffAtZero`, and `Complex.harmonicOnNhd_add_conj_of_analyticOnNhd` from `PaperLib`) | 246–307, 390–399, 553–595 |
| `Papers.arxiv_2308_13188.AnalyticBounds` | Carlson–PVW odd/even Toeplitz quadratic-tail inequalities (related to Lemma 3.1), $H^2(\mathbb{D})$ subordination, Rogosinski's partial-sum inequality, Littlewood–Rogosinski radial $L^2$ bound, antitone-weight Abel bounds, Parseval area formula `planarAreaSr_eq_tsum`, and Kayumov–Ponnusamy planar area bound on $[0, 1/\sqrt{2}]$ | 396–400, 519–525 |
| `Papers.arxiv_2308_13188.BohrRogosinski` | Extremal Möbius automorphisms `Complex.bohrExtremal` and Schwarz–Pick bound `Complex.IsUnitDiscSelfMap.norm_apply_le` (from `PaperLib`), Bohr–Rogosinski radii $R_N, R'_N$ (Theorem 3.1), Lemma 3.1, refined Bohr–Rogosinski inequalities (Theorem 3.2), individual refined radii $r_{a_0}, r'_{a_0}$ (Theorem 3.3) | 507–552 |
| `Papers.arxiv_2308_13188.AnalyticBohr` | Classical Bohr $1/3$ theorem, generalized weighted Bohr inequalities Theorem 2.1 and Corollary 2.1 over $p \in (0, 2]$, Remark 2.1, Section 2.1(I)(i)–(iv) refined and lacunary Bohr applications with sharpness | 249–389, 443–491 |
| `Papers.arxiv_2308_13188.ImprovedBohr` | Section 2.1(II)(i)(a)–(b), (ii), and (iii)(a)–(b) improved area-weighted and squared-term Bohr inequalities and sharpness of constants and radii | 390–442 |
| `Papers.arxiv_2308_13188.HarmonicBounds` | Carathéodory reductions, sharp harmonic coefficient bound $|a_n| + |b_n| \le 2(1 - \beta)$ ($n \ge 2$), two-sided growth bounds Eq. (3.11), Koebe disc coverage $B(0, \beta) \subseteq f(\mathbb{D})$ and $d(f(0), \partial f(\mathbb{D})) \ge \beta$ | 570–585, 762–770 |
| `Papers.arxiv_2308_13188.HarmonicBohr` | Extremal mapping `extremalHarmonicH`, $d(f_\beta(0), \partial f_\beta(\mathbb{D})) = \beta$ on $[1/3, 1)$, uniform Koebe improvement $d(f(0), \partial f(\mathbb{D})) \ge \rho(\beta) > \beta$ on $[0, 1/3)$, Allu–Halder's theorem (Theorem 3.4), generalized harmonic Bohr–Rogosinski theorem (Theorem 3.5) and Corollaries 3.1–3.3 with sharpness and non-sharpness coverage | 574–648, 735–785 |
| `Papers.arxiv_2308_13188.HarmonicSeriesBohr` | Basis-sequence harmonic Bohr theorem (Theorem 3.6), Remark 3.1, exact power-series identities for $\sum_{n=2}^\infty (n+1)r^n$ and $\sum_{n=2}^\infty n^\alpha r^n$ ($\alpha = 1, 2, 3$), Corollaries 3.4 and 3.5(i)–(iii) | 650–734, 786–805 |
| `Papers.arxiv_2308_13188.HarmonicBohrSharpness` | Full sharpness/non-sharpness classification for Theorem 3.5 (inactive-$n = 1$ extension, sharpness on $[1/3, 1)$ or at $\beta = 1/2$, Koebe and $n = 1$ non-sharpness) and Corollaries 3.1–3.3, plus Koebe non-sharpness on $(0, 1/3)$ for Theorem 3.6 and Corollaries 3.4–3.5 | 596–715, 735–805 |
