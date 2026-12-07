# Curious Multisection Identities by Index Factorization (`arXiv:2305.17585`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of every compiled definition, proposition, corollary, example, remark, application, and appendix proof in C. Vignat and M. Milgram's paper on multisection identities by index factorization, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record seven mathematical discrepancies identified in the compiled LaTeX source (`main.tex`, `arXiv:2305.17585`) of C. Vignat and M. Milgram, *A curious multisection identity by index factorization* (published as *Curious multisection identities by index factorization*, Journal of Integer Sequences, Vol. 27 (2024), Article 24.5.5). Each entry cites the exact location in `main.tex`, states the discrepancy, and points to both the formally verified counterexample to the literal printed formula and the amended theorem in `Papers/arxiv_2305_17585/`.

### 1. Proposition 2.2, $q = 0$ specialization (`main.tex:399, 414`)

- **Printed statement**: Line 399 introduces the base parameter as "For any integer $n \ge 2$" (for base $b \ge 2$). In the $q = 0$ specialization on line 414, the paper prints
  $$\prod_{n \ge 1} a_{(bn) \cdot n^j} a_{(bn-1) \cdot b^j} a_{(bn-2) \cdot b^j} \cdots a_{(bn-(b-1)) \cdot b^j} = \prod_{m \ge 1} a_m,$$
  leaving $j$ unbound and writing $n^j$ in the first factor instead of setting $j = 0$.
- **Note**: For $b = 2$ and $j = 1$ with a sequence supported at $m = 1$ (e.g., $a_1 = 2$ and $a_m = 1$ for $m \ge 2$), every index $(2n)\cdot n$ and $(2n-1)\cdot 2$ is at least $2$, so the literal left-hand side equals $1$ while the right-hand side equals $2$.
- **Formalization**: Refuted by `Papers.arxiv_2305_17585.prop2_2_qZero_literal_counterexample` and repaired (with $j = 0$, i.e. $\prod_{n \ge 1} \prod_{r = 0}^{b - 1} a_{bn - r} = \prod_{m \ge 1} a_m$) in `Papers.arxiv_2305_17585.prop2_2_qZero` (`Papers/arxiv_2305_17585/Basic.lean`).

### 2. Corollary 4.1.1, sum version (`main.tex:753`)

- **Printed statement**: Immediately following the two product identities for $j \ge J$ (line 742, indexing multiples of $2^J$) and $0 \le j < J$ (lines 746–748, indexing integers $p \not\equiv 0 \pmod{2^J}$), line 753 prints the sum version as
  $$\sum_{j \ge J,\, n \ge 1} b_{(2n-1)2^j} = \sum_{p \ge 1,\, p \not\equiv 0 \pmod{2^J}} b_p.$$
- **Note**: The indices $(2n-1)2^j$ with $j \ge J$ are precisely the positive multiples of $2^J$, which are disjoint from $\{p \ge 1 : p \not\equiv 0 \pmod{2^J}\}$. Taking $J = 1$ and $b_1 = 1$, $b_m = 0$ for $m \ge 2$ makes the left-hand side $0$ and the right-hand side $1$.
- **Formalization**: Refuted by `Papers.arxiv_2305_17585.cor4_1_1_sum_literal_counterexample` and proved in both corrected forms — `cor4_1_1_sum_ge` ($j \ge J$ matching $p \cdot 2^J$) and `cor4_1_1_sum_lt` ($0 \le j < J$ matching $p \not\equiv 0 \pmod{2^J}$) — in `Papers/arxiv_2305_17585/TruncatedAndDouble.lean`.

### 3. Corollary 5.1.2, general $\mu \ge 1$ prefactor (`main.tex:855`)

- **Printed statement**: For $\mu \ge 1$ and the Lambert series $f(q) = \sum_{n \ge 1} n^\mu \frac{q^n}{1 - q^n}$ and $g(q) = \sum_{n \ge 1} n^\mu \frac{q^n}{1 + q^n}$, line 855 prints
  $$f(q) = \sum_{j, k \ge 0} 2^{2j+k} \left[g\!\left(q^{2^{j+k}}\right) - 2^{\mu+1} g\!\left(q^{2^{j+k+1}}\right)\right].$$
- **Note**: The prefactor $2^{2j+k}$ is the $\mu = 1$ case from Corollary 5.1.1; tracking the homogeneous degree $n^\mu$ through Proposition 5.1 produces $2^{(\mu+1)j + k}$. For $\mu = 2$ and $q = 1/16$ (and likewise at $q = 1/2$), the literal double series converges to a value strictly smaller in real part than $f(q)$.
- **Formalization**: Refuted at $\mu = 2, q = 1/16$ by `Papers.arxiv_2305_17585.cor5_1_2_literal_counterexample` and repaired with the factor $2^{(\mu+1)j + k}$ in `cor5_1_2`, `cor5_1_2_tsum`, and `cor5_1_2_real` (`Papers/arxiv_2305_17585/TruncatedAndDouble.lean`).

### 4. Section 6.1.1, Teixeira proof index bound and alternating sign (`main.tex:925, 952`)

- **Printed statements**:
  1. On line 925, for $a_n = 2^l$ when $n = 2^l$ ($l \ge 0$) and $0$ otherwise, the paper writes $\sum_{n \ge 1} a_n \frac{x^n}{1 + x^n} = \sum_{l \ge 1} 2^l \frac{x^{2^l}}{1 + x^{2^l}}$, omitting the $l = 0$ ($n = 1$) term $\frac{x}{1 + x}$ (whereas line 931 sums from $l \ge 0$).
  2. On line 952, the paper writes $\frac{t}{1 + t} = \sum_{n \ge 1} (-1)^n t^n$ (with matching prose on lines 954–955 reversing the odd/even signs, while the explicit expansion on lines 962–963 prints the correct series $t - t^2 + t^3 - t^4 + \cdots$).
- **Note**: At $x = 1/2$, the literal right-hand side of line 925 omits $1/3$. At $t = 1/2$, $\frac{t}{1+t} = 1/3$ whereas $\sum_{n \ge 1} (-1)^n (1/2)^n = -1/3$.
- **Formalization**: Refuted by `sec6_l925_literal_counterexample` and `sec6_l952_literal_counterexample`, with the corrected identities proved in `teixeira_via_borwein` and `sec6_l952_repaired` (`Papers/arxiv_2305_17585/GeneratingAndQCalculus.lean`).

### 5. Section 8.2, base-$3$ logarithm sign and even-degree polygamma signs (`main.tex:1308, 1345–1348`)

- **Printed statements**:
  1. In Eq. (8.12) (`main.tex:1308`), the leading minus sign from the Taylor expansion Eq. (8.11) (`main.tex:1301`) is omitted from the reordered right-hand side.
  2. In Eq. (8.17) (`main.tex:1345–1348`), substituting $x \mapsto i x$ and $k \mapsto 2k$ into Eq. (8.14) is written with $(-1)^p$ on the left-hand side and $+x^{2k}$ inside the logarithm on the right-hand side, rather than $(-1)^{kp}$ and $(-1)^{k+1} x^{2k}$.
- **Note**:
  1. For Eq. (8.12) at $k = 2, x = 1$, every term on the left-hand side is $\ln(1 - 1/m^2) < 0$, whereas every term on the literal right-hand side is strictly positive.
  2. For Eq. (8.17) at $k = 2, x = 1/2$, the literal left-hand side is real while the literal right-hand side logarithm argument equals $-(x \pi / \sinh(\pi x))(x \pi / \sin(\pi x)) < 0$, giving imaginary part $\pi / 4 \ne 0$.
- **Formalization**:
  1. Eq. (8.12) is shown not to hold as stated by `eq_Ls3C_literal_counterexample` and repaired in `tsum_log_baseThree_reordered` and `tsum_log_baseThree_reordered_real` (`Papers/arxiv_2305_17585/AppsDieckmann.lean`).
  2. Eq. (8.17) is shown not to hold as stated by `eq_Leven_literal_counterexample` and repaired in `hasSum_polygamma_baseThree_even` (with the companion identity for Eq. (8.18), $a(m) = 1 + x^{2k}/m^{2k}$, proved in `hasSum_polygamma_baseThree_even_plus`) (`Papers/arxiv_2305_17585/AppsPolygamma.lean`).

### 6. Proposition 9.1, evaluation of $f(-1/2, z)$ (`main.tex:1652`)

- **Printed statement**: Line 1652 writes $f(-1/2, z) = \frac{1}{\cosh(\pi z)}$ for $f(a, z) = \frac{\Gamma^2(a+1)}{\Gamma(a+1-iz)\Gamma(a+1+iz)}$ (though line 1656 immediately uses the reciprocal value $\cosh(\pi z / 2^{j+1})$).
- **Note**: By Euler's reflection formula, $\Gamma(1/2)^2 = \pi$ and $\Gamma(1/2 - iz)\Gamma(1/2 + iz) = \pi / \cosh(\pi z)$, so $f(-1/2, z) = \cosh(\pi z)$. At $z = 1$, $\cosh(\pi) > 1 > 1/\cosh(\pi)$.
- **Formalization**: Refuted at $z = 1$ by `Papers.arxiv_2305_17585.prop9_1_neg_half_literal_counterexample` and proved with the corrected value in `gammaRatioF_neg_half` (`Papers/arxiv_2305_17585/AdditionalIdentities.lean`).

### 7. Proposition 9.2, shifted parameters in the quadratic Gamma product (`main.tex:1687, 1701–1712`)

- **Printed statement**: For $g(a, b, z) = \prod_{m \ge 1} \left(1 - \frac{z}{m^2 + 2am + b}\right)$, lines 1687 and 1701–1712 state
  $$g(a, b, z) = \prod_{j \ge 0} g\!\left(\frac{a}{2^j} - 1,\; 1 - \frac{a}{2^{j+1}} + \frac{b}{2^{2j+2}},\; \frac{z}{2^{2j+2}}\right).$$
- **Note**: Dividing the denominator $2^{2j+2} n^2 + n(-2^{2j+2} + 2^{j+2} a) + (2^{2j} + b - 2^{j+1} a)$ (line 1700) by $2^{2j+2}$ produces $n^2 + 2\!\left(\frac{a}{2^{j+1}} - \frac{1}{2}\right) n + \left(\frac{1}{4} - \frac{a}{2^{j+1}} + \frac{b}{2^{2j+2}}\right)$. Lines 1687 and 1701–1712 drop the factor of $2$ in the linear coefficient (writing $a/2^j - 1$ instead of $a/2^{j+1} - 1/2$) and write $1$ instead of $1/4$ in the constant term. At $(a, b, z) = (0, 1, -1)$, every factor of the literal right-hand product is real and at least $2$, so the literal product diverges.
- **Formalization**: Refuted at $(a, b, z) = (0, 1, -1)$ by `prop9_2_literal_not_multipliable` and `prop9_2_literal_counterexample`, and proved with the corrected parameters $\left(\frac{a}{2^{j+1}} - \frac{1}{2},\; \frac{1}{4} - \frac{a}{2^{j+1}} + \frac{b}{2^{2j+2}},\; \frac{z}{2^{2j+2}}\right)$ in `prop9_2_repaired` and `prop9_2_repaired_explicit` (`Papers/arxiv_2305_17585/AdditionalIdentities.lean`).

## Source & Attribution

- **Title**: *Curious multisection identities by index factorization* (preprint TeX title: *A curious multisection identity by index factorization*)
- **Author(s)**: C. Vignat, M. Milgram
- **Copyright**: Copyright © 2023 C. Vignat, M. Milgram (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.17585 (`arXiv:2305.17585v2`); Journal of Integer Sequences, Vol. 27 (2024), Article 24.5.5
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: All sections of the compiled preprint `main.tex` (Sections 1–9 and Appendix A) are formalized in `namespace Papers.arxiv_2305_17585`.
- **Statement discrepancies**: Seven printed discrepancies in `arXiv:2305.17585` (`main.tex`) are documented in `## Formalization Notes`; each is paired with both a formal counterexample to the literal printed formula and a formally proved repair.

## Module Map

| Module | Paper Section(s) | Main Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2305_17585/IndexFactorization.lean` | Section 1 | Base-$b$ valuation decomposition $m = (bn - r) b^j$, canonical bijections, valuation partition, and finite-cutoff multiset dualities ($C_b, D_b, E_b$) |
| `Papers/arxiv_2305_17585/MultisectionCore.lean` | Sections 2–3 | General weighted $(\varphi, \chi)$ multisection proofs (Proposition 3.1) and exact finite-block $q$-telescoping (`qBlockFinset`) |
| `Papers/arxiv_2305_17585/MultisectionConvergence.lean` | Sections 2, 4–5 | Base-$2$ and base-$b$ $q$-multisection convergence proofs (Propositions 2.1–2.2), truncated multisections (Proposition 4.1), and double-indexed multisections (Proposition 5.1) |
| `Papers/arxiv_2305_17585/Basic.lean` | Sections 1–2 | Tangent infinite product, base-$2$ and base-$b$ $q$-multisections, Propositions 2.1–2.2, Examples 2.1.1–2.1.3, Corollary 2.1.1 |
| `Papers/arxiv_2305_17585/GeneralMultisection.lean` | Section 3 | Weighted multisections with arbitrary $(\varphi, \chi)$ (Proposition 3.1, Examples 3.1–3.2, Remarks 3.1–3.2, valuation Dirichlet series and cosine sums) |
| `Papers/arxiv_2305_17585/TruncatedAndDouble.lean` | Sections 4–5 | Truncated multisections ($j \ge J$, Proposition 4.1, Corollary 4.1.1) and double-indexed multisections with Lambert series applications (Proposition 5.1, Corollaries 5.1.1–5.1.2) |
| `Papers/arxiv_2305_17585/GeneratingAndQCalculus.lean` | Sections 6–7 | Teixeira's identity (two proofs), Borwein's Dirichlet/Lambert equivalence (Proposition 6.1), base-$b$ generating functions, and $q$-Pochhammer multisections (Propositions 7.1–7.2, Remark 7.1) |
| `Papers/arxiv_2305_17585/AppsHyperbolicAndTrig.lean` | Sections 8.1, 8.3 | Hyperbolic product/series differentiation identities (Hansen Eq. 43.6.4) and trigonometric / Gamma-ratio infinite products |
| `Papers/arxiv_2305_17585/AppsDieckmann.lean` | Section 8.2 (Part 1) | Dieckmann's $n$-th power Gamma products, base-$3$ logarithm and Hurwitz zeta power series, and the master base-$3$ polygamma expansion |
| `Papers/arxiv_2305_17585/AppsPolygamma.lean` | Section 8.2 (Part 2) | Specializations of the base-$3$ polygamma series ($k = 2, 3$, even/odd degrees, and $\sinh$ real/complex forms) |
| `Papers/arxiv_2305_17585/AppsZeta.lean` | Section 8.4 | Zeta–logarithm bridge and evaluations of $\sum (-1)^{j+1} x^{nj} \zeta(nj)/j$ in terms of sine and Gamma products |
| `Papers/arxiv_2305_17585/AppsThetaAndExp.lean` | Section 8.5, Appendix A | Dedekind-eta evaluation of $\prod (1 + e^{-(2m+1)\pi})$ (Hansen Eq. 89.21.4) and exponential/hyperbolic multisection series (including Appendix A) |
| `Papers/arxiv_2305_17585/AppsReciprocal.lean` | Section 8.6 | Applications of the weight $1/(j+1)$ to $\sinh$/$\cosh$, differentiated $\tanh$/$\coth$ and $\mathrm{sech}^2$/$\mathrm{csch}^2$ series, trigonometric continuation ($|x| < 4$), and cubic Gamma product |
| `Papers/arxiv_2305_17585/AppsBernoulliAndTheta.lean` | Section 8.7 | Bernoulli polynomial exponential identity with summation-by-parts interpretation, and recurring Jacobi $\vartheta_2/\vartheta_3$ series |
| `Papers/arxiv_2305_17585/AdditionalIdentities.lean` | Section 9 | Dissection identities for vertical Gamma ratios, digamma sums, and quadratic-denominator Gamma products (Propositions 9.1–9.2) |

## Supporting Reusable Library Modules

The formalization builds on `Mathlib`, `TauCeti`, and `PaperLib` (including `PaperLib.Analysis.SpecialFunctions.GammaFactorization.Basic`, `PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent`, `PaperLib.Analysis.SpecialFunctions.Polygamma`, `PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer`, `PaperLib.NumberTheory.ModularForms.JacobiTheta.RealTheta`, and `PaperLib.NumberTheory.QSeries.ThetaAsymptotics`):

- `PaperLib.Analysis.SpecialFunctions.GammaFactorization.Basic`: balanced Euler–Gamma product factorization, Dieckmann's $n$-th power Gamma product, quadratic-denominator Gamma product, and hyperbolic sine/cosine product evaluations.

## Building

```bash
lake build
```
