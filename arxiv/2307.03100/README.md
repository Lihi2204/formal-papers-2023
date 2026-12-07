# Note on a Numerical Equality Regarding the Eta Invariant on Berger Spheres (`arXiv:2307.03100v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of J. S. Dowker, *"Note on a numerical equality regarding the eta invariant on Berger spheres"*, `arXiv:2307.03100v2` (submitted 6 July 2023).

## Formalization Notes

The notes below record statement discrepancies identified while formalizing J. S. Dowker, *"Note on a numerical equality regarding the eta invariant on Berger spheres"*, `arXiv:2307.03100v2`.

### 1. Prefactor `4 / n!` vs `2 / n!` in the First Line of Equation `(ceen)`

- **Source location**: `main.tex` (`arXiv:2307.03100v2`), Section 3 (`3. A numerical identity`), equation `(ceen)`, line 2433.
- **Printed statement**: Equations (lines 2433–2434) display
  $$c_n = \frac{4}{n!} B_n^{(n)}(n / 2) = \frac{1}{2^{n-1} n!} D_n^{(n)} \qquad (n \text{ even}).$$
- **Note**: Under Nörlund's definition of the $D$-numbers (`[Norlund]`, N. E. Nörlund, *Mémoire sur les polynomes de Bernoulli*, Acta Math. 43 (1922), 121–196; `[Norlund2]`, *Vorlesungen über Differenzenrechnung*, Springer, 1924), $D_{\nu}^{(n)} = 2^{\nu} B_{\nu}^{(n)}(n / 2)$, so $B_n^{(n)}(n / 2) = 2^{-n} D_n^{(n)}$. Consequently, the second line $\frac{1}{2^{n-1} n!} D_n^{(n)}$ of `(ceen)` equals
  $$\frac{2}{n!} B_n^{(n)}(n / 2),$$
  whereas the printed first line $\frac{4}{n!} B_n^{(n)}(n / 2)$ is larger by a factor of $2$ ($= 2 c_n$). Indeed, the spectral zeta value on the round even sphere $\mathrm{S}^n$ is $\zeta_{D^2(\mathrm{S}^n)}(0) = 2 \cdot 2^{n / 2} \zeta_n(0, n / 2) = 2^{n / 2} \cdot \frac{2}{n!} B_n^{(n)}(n / 2)$, so dividing out the spinor bundle dimension $2^{n / 2}$ leaves the prefactor $\frac{2}{n!}$.
- **Counterexample in Lean**: `Papers.arxiv_2307_03100.ceen_printed_factor_four_counterexample_two` (and `Papers.arxiv_2307_03100.four_div_factorial_mul_higherOrderBernoulli_eq_two_mul_etaCoeff`) in `Papers/arxiv-2307.03100/EtaIdentity.lean`. On the $3$-dimensional Riemannian Berger sphere $\widetilde{\mathrm{S}}^3$ ($n = 2$, for every squashing parameter $\rho > -1$ with $\rho \ne 0$, where `bergerSphereMetric 1 ρ` is strictly positive-definite), Weingart's generating function `(Wein)`, Habel's sum `(hab)`, the second line $\frac{1}{2^{2-1} 2!} D_2^{(2)}$ of `(ceen)`, and the paper's own benchmark list `(values)` (line 2413) all give $c_2 = -\frac{1}{6}$ (with $B_2^{(2)}(1) = -\frac{1}{6}$ and $D_2^{(2)} = -\frac{2}{3}$), whereas $\frac{4}{2!} B_2^{(2)}(2 / 2) = -\frac{1}{3} \ne -\frac{1}{6}$.
- **Amended statement in Lean**: `Papers.arxiv_2307_03100.etaCoeff_eq_two_div_factorial_mul_higherOrderBernoulli` (`EtaIdentity.lean`) and `Papers.arxiv_2307_03100.two_div_factorial_mul_higherOrderBernoulli_half` (`NorlundNumbers.lean`) establish
  $$c_n = \frac{2}{n!} B_n^{(n)}(n / 2) = \frac{1}{2^{n-1} n!} D_n^{(n)},$$
  which agrees with `(Wein)`, `(hab)`, `(values)`, and $2^{-n / 2} \zeta_{D^2(\mathrm{S}^n)}(0)$ (`Papers.arxiv_2307_03100.diracZetaEvenSphere_zero_eq_spinFactor_mul_etaCoeff`) for every even integer $n \ge 2$.

## Source & Attribution

- **Title**: *Note on a numerical equality regarding the eta invariant on Berger spheres*
- **Author(s)**: J. S. Dowker
- **Copyright**: Copyright © 2023 J. S. Dowker (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.03100 (`arXiv:2307.03100v2`); arXiv math.DG (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers.arxiv_2307_03100` are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), using no custom axioms and no external megatheorems.

Following the presentation of `arXiv:2307.03100v2`, Weingart's extrinsic generating-function formula `(Wein)` for the Dirac Atiyah–Patodi–Singer $\eta$-invariant $\eta_n(\rho)$ on the $(2n - 1)$-dimensional Berger sphere $\widetilde{\mathrm{S}}^{2n-1}$ and the explicit Dirac squared-operator eigenvalue spectrum $(k + n / 2)^2$ with multiplicity $2 \cdot 2^{n / 2} \binom{k + n - 1}{n - 1}$ on the even-dimensional round sphere $\mathrm{S}^n$ serve as the starting spectral and index-theoretic formulas from the cited literature (spinor bundle differential operators and the Atiyah–Patodi–Singer index theorem on manifolds with boundary are not formalized here). Every analytical proof, meromorphic Barnes spectral zeta continuation, Hurwitz/Riemann zeta decomposition, formal and real-analytic generating-series identity, rational benchmark evaluation, and Riemannian/Sasakian Berger-metric construction in `arXiv:2307.03100v2` is formalized and proved:

- **Equivalence of Weingart's, Habel's, and Nörlund's formulas**: We define `bergerEta n ρ` from Weingart's generating series `(Wein)`, `habelCoeff n` from Habel's conjectured sum `(hab)`, and `etaCoeff n` from Nörlund's $D$-numbers `(ceen)`, and prove $\eta_n(\rho) = c_n \rho^n$ for all $n$ together with $c_n = c_n^{\mathrm{Hab}}$ (and hence $\eta_n(\rho) = c_n^{\mathrm{Hab}} \rho^n$) for all even $n \ge 2$ via an algebraic proof of Nörlund's rising-factorial diagonal Bernoulli expansion and Lagrange–Bürmann inversion along $\sinh X$.
- **Real-analytic Weingart generating function on $|\rho z| < 2$**: Extending $u \mapsto \frac{u}{\sqrt{1 + u^2}\,\mathrm{arsinh}(u)}$ holomorphically to the open complex unit disk $\|u\| < 1$, we prove unconditional Taylor `HasSum` convergence of $1 + \frac{1}{2} \sum_{n=1}^{\infty} \eta_n(\rho) z^n$ to $z \frac{\mathrm{d}}{\mathrm{d}z} \log\bigl(2\,\mathrm{arsinh}(\rho z / 2)\bigr)$ on the sharp domain $|\rho z| < 2$.
- **Barnes spectral zeta continuation and the round even-sphere Dirac conformal anomaly**: Using Gamma-normalized Mellin regularization on the connected punctured half-plane $\{s \in \mathbb{C} : \mathrm{Re}(s) > -1\} \setminus \{1, \dots, n\}$, we construct the meromorphic continuation of $\zeta_n(s, a) = \sum_{k=0}^{\infty} \binom{k + n - 1}{n - 1} (k + a)^{-s}$ for all $n \ge 1$ and $a > 0$, evaluate $\zeta_n(0, a) = \frac{(-1)^n}{n!} B_n^{(n)}(a)$, establish the Hurwitz and Riemann zeta finite-sum decompositions of Footnote 5, and prove $\zeta_{D^2(\mathrm{S}^n)}(0) = 2^{n / 2} c_n$ (with fermionic conformal anomaly $-\zeta_{D^2(\mathrm{S}^n)}(0) = -2^{n / 2} c_n$) for every even $n \ge 2$.
- **Riemannian Berger spheres, Euler angles, and adiabatic collapse**: Using canonical smooth Sasakian structures on odd spheres $\mathrm{S}^{2n-1} \subset \mathbb{R}^{2n}$, we formalize the Reeb-squashed metric $g_{\rho} = \langle \cdot, \cdot \rangle + \rho\,\eta \otimes \eta$, characterize positive-definiteness by $\rho > -1$ ($l_3^2 = 1 + \rho > 0$), prove Reeb-fiber radical collapse in the extreme oblate limit $\rho = -1$, and verify the explicit $3$-dimensional Euler-angle line element `(met3)`.
- **Benchmark tables and concluding remarks**: We verify all seven rational values of $c_n$ on $\widetilde{\mathrm{S}}^3, \widetilde{\mathrm{S}}^7, \dots, \widetilde{\mathrm{S}}^{27}$ ($n = 2, 4, \dots, 14$), all six Cappelli–D'Appollonio Dirac $\zeta(0)$ values on $\mathrm{S}^4, \dots, \mathrm{S}^{14}$ (plus $\mathrm{S}^2$), Footnotes 3, 4, and 6, the Hirzebruch $\hat{A}(2X)^n$ top-term relation, and the spin-$1$ signature evaluation $\frac{2}{3}\rho^2$ on $\widetilde{\mathrm{S}}^3$.

See `## Formalization Notes` for the single prefactor discrepancy ($\frac{4}{n!}$ vs $\frac{2}{n!}$) in the first line of equation `(ceen)`.

## Module Structure & Paper Correspondence

| Module | Paper Section(s) in `arXiv:2307.03100v2` | Main Lean Declarations (`Papers.arxiv_2307_03100`) |
|:--- |:--- |:--- |
| `BergerMetric.lean` | §1, §2 eq. `(met3)` & Footnote 3 (lines 2390–2401), §4 adiabatic collapse (lines 2448–2451) | `bergerMetric`, `bergerMetric_pos_def_iff`, `bergerMetric_neg_one_radical_iff`, `bergerSphereMetric`, `eulerSphere3Map`, `four_mul_bergerSphereMetric_eulerSphere3Map_self`, `bijective_mfderiv_eulerSphere3Map_iff` |
| `NorlundNumbers.lean` | §2 eq. `(hab)` (lines 2402–2409), §3 eq. `(ceen)` & Nörlund/Liu equivalences (lines 2432–2444), §4 Hirzebruch $\hat{A}$ & $L$ series (lines 2452–2454) | `norlundD`, `norlundDSeries_eq_rescale_two_aHatSeries_pow`, `risingFactPoly`, `higherOrderBernoulli_diag_eq_norlund_sum`, `norlundD_diag_eq_habel_sum`, `coeff_eq_coeff_subst_sinhSeries_mul`, `arsinhSeries`, `weingartUnitSeries`, `coeff_weingartUnitSeries`, `norlundD_two_two` .. `norlundD_fourteen_fourteen` |
| `BarnesConformalAnomaly.lean` | §3 Barnes $\zeta$-function, Footnote 5, Cappelli–D'Appollonio $\zeta(0)$ table (lines 2417–2438) | `barnesGenKernel`, `barnesMellinKernel`, `barnesZeta`, `analyticOnNhd_barnesZeta`, `hasSum_barnesZeta`, `barnesZeta_zero`, `barnesZeta_eq_sum_hurwitzZeta`, `barnesZeta_nat_eq_sum_riemannZeta`, `diracZetaEvenSphere`, `diracZetaEvenSphere_zero_even`, `diracZetaEvenSphere_two_zero` .. `diracZetaEvenSphere_fourteen_zero` |
| `EtaIdentity.lean` | §1–§4 synthesis: eqs. `(Wein)`, `(hab)`, `(values)`, `(ceen)`, Footnotes 3, 4 & 6, spin-factor identity, $\rho \to -1$ limit, spin-$1$ remark | `weingartSeries`, `bergerEta`, `habelCoeff`, `etaCoeff`, `bergerEta_eq_etaCoeff_mul_pow`, `etaCoeff_eq_habelCoeff`, `bergerEta_eq_habelCoeff_mul_pow`, `weingartGenFun`, `hasSum_bergerEta_weingartGenFun`, `tsum_bergerEta_succ_eq_mul_deriv_log`, `etaCoeff_two` .. `etaCoeff_fourteen`, `diracZetaEvenSphere_zero_eq_spinFactor_mul_etaCoeff`, `bergerSphere_bergerEta_div_pow_eq_diracZetaEvenSphere`, `fermionicConformalAnomalyEvenSphere_eq`, `bergerSphere_adiabatic_collapse_eta`, `bergerSignatureEta3_eq`, `ceen_printed_factor_four_counterexample_two`, `bergerSphere7_intended_domain_nonvacuity` |
