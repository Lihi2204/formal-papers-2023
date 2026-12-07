# Four Types of Variant Euler Harmonic Sums (`arXiv:2301.06317v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Necdet Batir and Junesang Choi, *"Four types of variant Euler harmonic
sums"* (`arXiv:2301.06317v1`, `main.tex`).

## Source & Attribution

- **Title**: *Four types of variant Euler harmonic sums*
- **Author(s)**: Necdet Batir, Junesang Choi
- **Copyright**: Copyright © 2023 Necdet Batir, Junesang Choi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.06317 (`arXiv:2301.06317v1`); arXiv math.NT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are
  an AI-generated mathematical formalization adapted from the source preprint. No endorsement by
  or affiliation with the original authors or copyright holders is implied.

## Scope

Every module and declaration in `Papers/arxiv_2301_06317/` lives strictly inside
`namespace Papers.arxiv_2301_06317` and is proved with zero `sorry`s under **standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or
axiomatized external pillars.

All compiled lemmas, theorems, corollaries, and examples from
`main.tex` (`arXiv:2301.06317v1`) are formalized faithfully on
canonical `Mathlib`, `TauCeti`, and `PaperLib` types (`Complex.Gamma`, `Complex.betaIntegral`,
`Complex.digamma`, `Complex.polygamma`, `Complex.gammaChoose`, `descPochhammer`, `riemannZeta`,
`SelbergClass.hurwitzZetaNat`, `harmonic`, `Harmonic.genHarmonic`, `Complex.harmonicNumber`,
`Complex.harmonicNumberTwo`, `Harmonic.linearEulerSum`, `Harmonic.quadraticEulerSum`,
`perfectPowers`). Six compiled statements in `arXiv:2301.06317v1` contain convergence-domain
omissions, missing factors, or derivative-order/parameter typos and are formally disproved in
[`ErrataCounterexamples.lean`](Papers/arxiv_2301_06317/ErrataCounterexamples.lean), while Corollary 3.6 omits the
half-integer pole exclusion $p \ne (1 - 2k)/2$ (`cor2_6_rhs_poles`); each is paired with its
sharp repaired theorem in the main modules (see `## Formalization Notes` below).

## Module Map

| Module | Contents |
| :--- | :--- |
| [`Papers.arxiv_2301_06317`](Papers/arxiv_2301_06317/) | Umbrella module re-exporting all 13 submodules |
| [`Defs.lean`](Papers/arxiv_2301_06317/Defs.lean) | `betaShift`, `betaKernel`, `genHarmonicC`, `extHarmonic`, `psiLaurentCoeff`, `cubicHarmonicCombo`, `betaMixedDeriv`, `betaMixedDerivShift`, `quadZetaPsi`, `cubicZetaPsi` |
| [`Preliminaries.lean`](Papers/arxiv_2301_06317/Preliminaries.lean) | (1.8)–(1.9), (1.10) bridges, Lemma 2.1 (i)–(v), Lemma 2.2 ((2.9)–(2.11)), holomorphic regularity of `1 / Γ` and Laurent remainders |
| [`BetaBinomialSeries.lean`](Papers/arxiv_2301_06317/BetaBinomialSeries.lean) | Joint analyticity and mixed-partial symmetry of `betaKernel`/`betaShift`, `betaKernel_eq_betaIntegral` ((1.2)), uniform closed-ball bounds, term-by-term iterated differentiation, and sharp Theorem 3.5 ((3.27)) |
| [`BetaShiftSeries.lean`](Papers/arxiv_2301_06317/BetaShiftSeries.lean) | Sharp Theorem 2.3 ((2.13)), (3.7), Theorem 2.4 ((2.14)), and sharp Corollary 3.6 ((3.31)) |
| [`GammaBinomDerivs.lean`](Papers/arxiv_2301_06317/GammaBinomDerivs.lean) | Differential operators $L_2, L_3$ on $\binom{t}{k}$ at $t = n \in \mathbb{N}$ and $x = 0$ evaluations of `betaShift` and `betaKernel` |
| [`TypeOne.lean`](Papers/arxiv_2301_06317/TypeOne.lean) | Theorem 3.1 ((3.1)), Corollary 3.2 ((1.13)), and (1.14) |
| [`TypeTwo.lean`](Papers/arxiv_2301_06317/TypeTwo.lean) | Theorem 3.3 ((3.17)) and Corollary 3.4 ((3.20)–(3.21)) |
| [`TypeThree.lean`](Papers/arxiv_2301_06317/TypeThree.lean) | Theorem 3.7 ((3.35)), Corollary 3.8 ((3.38)), Theorem 3.9 ((3.39)), and repaired Corollary 3.10 ((3.40)) |
| [`TypeFour.lean`](Papers/arxiv_2301_06317/TypeFour.lean) | Repaired Theorem 3.11 ((3.41)), $(p + n + k)^{m + 1}$ counterpart, `iteratedDeriv_cubicZetaPsi`, and repaired Corollary 3.12 ((3.42)) |
| [`Examples.lean`](Papers/arxiv_2301_06317/Examples.lean) | (1.6), (1.12), (1.15), (1.16), (1.17), `Example 1` ((4.1)–(4.4)), and `Example 2` ((4.5)–(4.7)) |
| [`ExamplesZeta.lean`](Papers/arxiv_2301_06317/ExamplesZeta.lean) | `Example 3` ((4.8)–(4.12)) and repaired `Example 4` ((4.14)) |
| [`GoldbachEuler.lean`](Papers/arxiv_2301_06317/GoldbachEuler.lean) | Unique power factorization bijections (`powEquivGeTwo`, `powEquivPerfectPowers`), Goldbach–Euler theorem ((4.13)), and Shallit–Zikan equivalence with (4.12) |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2301_06317/ErrataCounterexamples.lean) | Formal disproofs of the 6 false un-repaired source claims, pole witness for Corollary 3.6, and standing-hypothesis non-vacuity witnesses |

## Theorem Correspondence

| Source Result (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2301_06317` / Upstream) | Status |
| :--- | :--- | :--- |
| (1.1) | `Complex.Gamma_eq_integral` (`Mathlib`) | Canonical carrier |
| (1.2) | `betaKernel`, `betaKernel_eq_betaIntegral` (`Complex.betaIntegral`) | Faithful |
| (1.3) | `Complex.digamma_def` (`Mathlib`) | Canonical carrier |
| (1.4), (1.5) | `Complex.hasSum_polygamma`, `SelbergClass.polygamma_eq_hurwitzZetaNat`, `SelbergClass.hasSum_hurwitzZetaNat` (`PaperLib`) | Canonical carrier |
| (1.6) | `polygamma_add_one_eq` | Faithful |
| (1.7) | `genHarmonicC`, `genHarmonicC_one_right`, `genHarmonicC_ofReal` | Faithful |
| (1.8), (1.9), (1.10) | `harmonic_eq_eulerMascheroni_add_digamma`, `genHarmonicC_succ_eq_zeta_add_polygamma`, `extHarmonic`, `genHarmonicC_eq_extHarmonic`, `extHarmonic_one_eq_harmonicNumber`, `extHarmonic_two_eq_harmonicNumberTwo` | Faithful |
| (1.11) | `Complex.gammaChoose` (`PaperLib`), `gammaChoose_natCast_right` | Canonical carrier |
| (1.12) | `hasSum_euler_harmonic_sq_shifted`, `tsum_euler_harmonic_sq_eq` | Faithful |
| (1.13), (1.14) | `hasSum_euler_harmonic_shifted`, `tsum_euler_harmonic_shifted`, `hasSum_euler_harmonic`, `tsum_euler_harmonic` | Faithful |
| (1.15), (1.16), (1.17) | `linearEulerSum_eq_tsumC`, `linearEulerSum_symm_eq`, `nonlinearEulerSum`, `nonlinearEulerSum_singleton`, `nonlinearEulerSum_pair` | Faithful |
| Lemma 2.1 (i) | `gamma_reflection` (holds on all $\mathbb{C}$ under Mathlib totalized division) | Generalizes |
| Lemma 2.1 (ii)–(v) | `meromorphic_gamma`, `meromorphicOrderAt_gamma_neg_nat`, `tendsto_add_nat_mul_gamma`, `residue_gamma_neg_nat`, `meromorphic_digamma`, `meromorphicOrderAt_digamma_neg_nat`, `tendsto_add_nat_mul_digamma`, `residue_digamma_neg_nat`, `hasSum_digamma_laurent`, `hasSum_polygamma_laurent`, `digamma_add_nat_eq`, `polygamma_add_nat_eq` | Faithful |
| Lemma 2.2 ((2.9)–(2.11)) | `tendsto_digamma_div_gamma_neg_nat`, `tendsto_digamma_sq_sub_polygamma_div_gamma_neg_nat`, `tendsto_deriv_digamma_div_gamma_neg_nat`, `tendsto_digamma_cube_div_gamma_neg_nat`, `tendsto_iteratedDeriv_two_digamma_div_gamma_neg_nat` | Faithful |
| Theorem 2.3 ((2.13)) | `hasSum_betaShift_binom_series`, `tsum_betaShift_binom_series`, `summable_betaShift_binom_series` (disproved on un-repaired domain by `disproof_cor2_1`) | Repaired (`-m < x.re`) |
| Theorem 2.4 ((2.14)) | `hasSum_betaMixedDeriv_nat_one_zero` (proved for all $n \ge 0$, $m \ge 1$) | Generalizes |
| Theorem 3.1 ((3.1), (3.7)) | `hasSum_typeOne_euler_sum`, `tsum_typeOne_euler_sum`, `hasSum_binom_digamma_nat` (omits unused dummy parameters $x, z$; proved for all $n \ge 0$, $m \ge 1$) | Generalizes |
| Corollary 3.2 ((1.13)) | `hasSum_euler_harmonic_shifted`, `tsum_euler_harmonic_shifted` | Faithful |
| Theorem 3.3 ((3.17)) | `hasSum_typeTwo_euler_sum`, `tsum_typeTwo_euler_sum` | Faithful |
| Corollary 3.4 ((3.20), (3.21)) | `hasSum_quadratic_harmonic_diff_shifted`, `tsum_quadratic_harmonic_diff_shifted`, `hasSum_quadratic_harmonic_diff`, `tsum_quadratic_harmonic_diff` | Faithful |
| Theorem 3.5 ((3.27)) | `hasSum_betaKernel_binom_series`, `tsum_betaKernel_binom_series` (disproved on un-repaired domain by `disproof_theorem2_5`) | Repaired (`-(m + 1) < x.re`, `m ≥ 0`) |
| Corollary 3.6 ((3.31)–(3.34)) | `gamma_one_half_sub_nat`, `digamma_one_half_sub_nat`, `digamma_one_half_sub_digamma_one_half_sub_nat`, `hasSum_central_binom_harmonic_series`, `tsum_central_binom_harmonic_series` (omitted half-integer poles witnessed by `cor2_6_rhs_poles`) | Repaired (`p ≠ (1 - 2k)/2`) |
| Theorem 3.7 ((3.35)) | `hasSum_typeThree_euler_sum`, `tsum_typeThree_euler_sum` | Faithful |
| Corollary 3.8 ((3.38)) | `hasSum_inv_mul_add_pow`, `tsum_inv_mul_add_pow` | Faithful |
| Theorem 3.9 ((3.39)) | `hasSum_typeThree_harmonic_euler_sum`, `tsum_typeThree_harmonic_euler_sum` | Faithful |
| Corollary 3.10 ((3.40)) | `hasSum_harmonic_div_mul_add_pow_quadZetaPsi`, `hasSum_harmonic_div_mul_add_pow`, `tsum_harmonic_div_mul_add_pow` (disproved un-repaired by `disproof_cor2_10`) | Repaired (`1 / p^{m + 1}`) |
| Theorem 3.11 ((3.41)) | `hasSum_typeFour_euler_sum`, `tsum_typeFour_euler_sum`, `hasSum_typeFour_euler_sum_succ`, `tsum_typeFour_euler_sum_succ` (disproved un-repaired by `disproof_theorem2_11`) | Repaired (`∂_s^{m - 1}` / `∂_s^m`) |
| Corollary 3.12 ((3.42)) | `iteratedDeriv_cubicZetaPsi`, `hasSum_quadratic_harmonic_diff_div_mul_add_pow`, `tsum_quadratic_harmonic_diff_div_mul_add_pow` (disproved un-repaired by `disproof_cor2_12`) | Repaired |
| `Example 1` ((4.1)–(4.4)) | `hasSum_example1_diff`, `tsum_example1_diff`, `hasSum_example1_sq`, `tsum_example1_sq`, `linearEulerSum_two_two_complex`, `nonlinearEulerSum_one_one_two` | Faithful |
| `Example 2` ((4.5)–(4.7)) | `hasSum_example2_one_zero`, `tsum_example2_one_zero`, `hasSum_example2_one`, `tsum_example2_one`, `hasSum_example2_one_half`, `tsum_example2_one_half` | Faithful |
| `Example 3` ((4.8)–(4.12)) | `hasSum_example3_digamma`, `tsum_example3_digamma`, `hasSum_example3_hurwitz`, `tsum_example3_hurwitz`, `hasSum_example3_hurwitz_eval`, `tsum_example3_hurwitz_eval`, `hasSum_example3_zeta_sub_one`, `tsum_example3_zeta_sub_one`, `hasSum_zeta_sub_one_eq_one`, `tsum_zeta_sub_one_eq_one` | Faithful |
| Goldbach–Euler ((4.13)) | `perfectPowers`, `primitiveBases`, `powEquivGeTwo`, `powEquivPerfectPowers`, `hasSum_goldbach_euler_real`, `hasSum_goldbach_euler`, `tsum_goldbach_euler`, `tsum_goldbach_euler_indicator`, `tsum_goldbach_euler_eq_tsum_zeta_sub_one` | Faithful |
| `Example 4` ((4.14)) | `polygamma_one_half_of_pos`, `hasSum_example4_repaired`, `tsum_example4_repaired` (disproved un-repaired by `disproof_example4`, `disproof_example4_pos`) | Repaired |

## Formalization Notes

Seven compiled results in `main.tex` (`arXiv:2301.06317v1`)
require domain restrictions or typographical corrections relative to the compiled source text.
Each is witnessed in [`ErrataCounterexamples.lean`](Papers/arxiv_2301_06317/ErrataCounterexamples.lean) under all standing
and local source hypotheses using standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), and paired with its sharp repaired theorem in the main modules:

1. **Theorem 2.3 ((2.13), `main.tex:345-351`)**: Because
   $\left|\binom{x}{k}\right| \asymp k^{-\mathrm{Re}(x) - 1}$, the series converges only when
   $-m < \mathrm{Re}(x)$ (in particular, $-m < x$ on $\mathbb{R}$) and diverges whenever
   $\mathrm{Re}(x) \le -m$. `Papers.arxiv_2301_06317.disproof_cor2_1` disproves the un-repaired
   statement at $x = -3/2$, $m = 1$ (every source hypothesis holds, yet every term is strictly
   negative and bounded above by $-1/(k + 1)$, so the series is not summable and partial sums
   diverge); the sharp repair adding $-m < \mathrm{Re}(x)$ is proved in
   `Papers.arxiv_2301_06317.hasSum_betaShift_binom_series`,
   `Papers.arxiv_2301_06317.tsum_betaShift_binom_series`, and
   `Papers.arxiv_2301_06317.summable_betaShift_binom_series`.
2. **Theorem 3.5 ((3.27), `main.tex:840-845`)**: The analytic continuation
   at `main.tex:924-926` extends the RHS to $x \in \mathbb{C} \setminus \mathbb{Z}_{\le -1}$,
   whereas the LHS series converges only on the half-plane $\mathrm{Re}(x) > -(m + 1)$ (and on
   that domain also holds at $m = 0$). `Papers.arxiv_2301_06317.disproof_theorem2_5` disproves
   the un-repaired statement at $p = 1$, $x = -5/2$, $m = 1$ (every term is at least
   $1/(k + 1)$, so the series is not summable and partial sums diverge); the sharp repair adding
   $-(m + 1) < \mathrm{Re}(x)$ (for all $m \in \mathbb{Z}_{\ge 0}$) is proved in
   `Papers.arxiv_2301_06317.hasSum_betaKernel_binom_series` and
   `Papers.arxiv_2301_06317.tsum_betaKernel_binom_series`.
3. **Corollary 3.6 ((3.31), `main.tex:932-939`)**: The half-integers
   $p = (1 - 2k)/2$ ($k \ge 1$) lie in $\mathbb{C} \setminus \mathbb{Z}_{\le 0}$ yet are poles of
   both $\Gamma(s + 1/2)$ and $\psi(s + 1/2)$ (outside the domain $\mathbb{C} \setminus
   \mathbb{Z}_{\le 0}$ for $\psi$ in `main.tex:80`, and explicitly excluded in `Example 2` at
   `main.tex:1202`). While these singularities cancel as removable singularities in the combined
   quotient product (e.g., at $p = -1/2, m = 0$ the analytic limit $-2\pi$ agrees with the
   series), direct pointwise evaluation of $\Gamma(s + 1/2)$ and $\psi(s + 1/2)$ diverges.
   `Papers.arxiv_2301_06317.cor2_6_rhs_poles` witnesses both poles ($\|\Gamma(s + 1/2)\| \to
   +\infty$ and $\|\psi(s + 1/2)\| \to +\infty$); the sharp repair excluding $p = (1 - 2k)/2$
   ($k \ge 1$) is proved in `Papers.arxiv_2301_06317.hasSum_central_binom_harmonic_series` and
   `Papers.arxiv_2301_06317.tsum_central_binom_harmonic_series`.
4. **Corollary 3.10 ((3.40), `main.tex:1044-1055`)**: Applying the
   Leibniz rule to $\frac{(-1)^m}{2 m!} \frac{d^m}{ds^m} (h(s)/s)\big|_{s=p}$ (`main.tex:1066`)
   yields the factor $1 / p^{m + 1}$ on the leading $\ell = 0$ term just as $1 / p^{m - \ell + 1}$
   appears for $\ell \ge 1$; `main.tex:1049` omits this factor.
   `Papers.arxiv_2301_06317.disproof_cor2_10` disproves the un-repaired statement at $p = 2$,
   $m = 0$ ($7/8 \ne 7/4$); the sharp repair is proved in
   `Papers.arxiv_2301_06317.hasSum_harmonic_div_mul_add_pow_quadZetaPsi`,
   `Papers.arxiv_2301_06317.hasSum_harmonic_div_mul_add_pow`, and
   `Papers.arxiv_2301_06317.tsum_harmonic_div_mul_add_pow`.
5. **Theorem 3.11 ((3.41), `main.tex:1077-1098`)**: `main.tex:1084,1088,1092`
   write $\partial^m / \partial z^m$ alongside denominators $(p + n + k)^m$ and prefactor
   $1 / (m - 1)!$, instead of $\partial^{m - 1} / \partial z^{m - 1}$ (whereas differentiating
   `m` times raises the denominator to $(p + n + k)^{m + 1}$ and flips the derivative signs).
   `Papers.arxiv_2301_06317.disproof_theorem2_11` disproves the literal statement at $p = 1$,
   $m = 1$, $n = 0$ ($2 \ne -8 + 2(\zeta(2) + \zeta(3) + \zeta(4)) < 1 < 2$); both consistent
   forms are proved in `Papers.arxiv_2301_06317.hasSum_typeFour_euler_sum` /
   `Papers.arxiv_2301_06317.tsum_typeFour_euler_sum` (with $(p + n + k)^m$ and $\partial_s^{m-1}$)
   and `Papers.arxiv_2301_06317.hasSum_typeFour_euler_sum_succ` /
   `Papers.arxiv_2301_06317.tsum_typeFour_euler_sum_succ` (with $(p + n + k)^{m+1}$ and
   $\partial_s^m$).
6. **Corollary 3.12 ((3.42), `main.tex:1108-1140`)**: `main.tex:1112`
   prints an unbound variable $z^{m - \ell + 1}$ instead of $p^{m - \ell + 1}$, omits the factor
   $-1/3$ (from $g(s)/s = -\frac{1}{3}\partial_x^3[\frac{\Gamma(x+1)\Gamma(s)}{\Gamma(x+s+1)}]_{x=0}$),
   and inherits the $m$ vs. $m - 1$ derivative-order mismatch from Theorem 3.11 (inverting
   the binomial/factorial weights). `Papers.arxiv_2301_06317.disproof_cor2_12` disproves the
   literal statement at $p = 1$, $m = 1$, $z = 1$ ($2 \ne 24 - 6(\zeta(2) + \zeta(3) + \zeta(4))
   < 1 < 2$); the sharp repair $-\frac{1}{3} \sum_{\ell=0}^{m-1}
   \frac{(-1)^\ell}{\ell!\,p^{m-\ell}} g^{(\ell)}(p)$ is proved in
   `Papers.arxiv_2301_06317.hasSum_quadratic_harmonic_diff_div_mul_add_pow` and
   `Papers.arxiv_2301_06317.tsum_quadratic_harmonic_diff_div_mul_add_pow`, alongside
   `Papers.arxiv_2301_06317.iteratedDeriv_cubicZetaPsi`.
7. **`Example 4` ((4.14), `main.tex:1262-1272`)**: `main.tex:1262` states
   *"Setting $p = \frac{1}{2}$"* rather than $p = -\frac{1}{2}$ (which yields $(k - 1/2)^{m+1}$,
   with the $k = 1$ term vanishing since $H_0 = 0$), and omits the factor $(-1)^{m+1} 2^{m+1}$
   on $2\log^2 2 - \zeta(2)$ inherited from Corollary 3.10 ($1/p^{m+1}$ at $p = -1/2$). At
   $m = 0$, the series terms are positive while $\mathrm{Re}(2\log^2 2 - \zeta(2)) < 0$;
   `Papers.arxiv_2301_06317.disproof_example4` (with $(k - 1/2)$) and
   `Papers.arxiv_2301_06317.disproof_example4_pos` (with literal $p = 1/2$) disprove the
   un-repaired statement, while `Papers.arxiv_2301_06317.hasSum_example4_repaired` and
   `Papers.arxiv_2301_06317.tsum_example4_repaired` prove the sharp repaired formula.

- **Standing-hypothesis non-vacuity witnesses**: `Papers.arxiv_2301_06317.nonvacuity_standing_hypotheses`,
  `Papers.arxiv_2301_06317.nonvacuity_cor2_6_hypotheses`, and
  `Papers.arxiv_2301_06317.nonvacuity_example3_hypotheses`.
