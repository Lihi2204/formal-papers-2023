# Improved Formula for the Multi-Section of the Linear Three-Term Recurrence Sequence

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Gary Detlefs and Wolfdieter Lang, *"Improved Formula for the Multi-Section of the Linear Three-Term Recurrence Sequence"* (`arXiv:2304.12937`).

## Formalization Notes

All items below concern the compiled text of Gary Detlefs and Wolfdieter Lang, *"Improved Formula for the Multi-Section of the Linear Three-Term Recurrence Sequence"* (`arXiv:2304.12937`, main.tex). Every counterexample satisfies all standing assumptions of the paper ($p, q, r, s \in \mathbb{Z}$ with $r \neq 0$ and $s \neq 0$).

---

### 1. Missing $(\sqrt{-s})^n$ Prefactor in the Transfer Matrix Trace Formula (Section 3, Eq. 23, line 214)

- **Source statement**: Section 3, Eq. (23) (line 214) states
  $$T\left(n, \frac{r}{2\sqrt{-s}}\right) := \frac{1}{2}\mathrm{Tr}\,\mathbf{Q}^n(r, s) = \frac{1}{2}\left(S\left(n, \frac{r}{\sqrt{-s}}\right) - S\left(n - 2, \frac{r}{\sqrt{-s}}\right)\right).$$
- **Note**: Comparing with the matrix power formula in Eq. (22) (line 210), $\mathbf{Q}^n(r, s)$ carries an overall prefactor $(\sqrt{-s})^n$, so $\frac{1}{2}\mathrm{Tr}\,\mathbf{Q}^n(r, s) = (\sqrt{-s})^n T\left(n, \frac{r}{2\sqrt{-s}}\right)$. Without the factor $(\sqrt{-s})^n$, the middle equality does not hold whenever $(\sqrt{-s})^n \neq 1$. (In addition, the prose on line 216 writes $R(n, x) := T(n, x/2)/2$ instead of $R(n, x) = 2 T(n, x/2) = S(n, x) - S(n - 2, x)$.)
- **Counterexample**: Take $n = 2$, $r = 2 \neq 0$, and $s = -4 \neq 0$, so $\sqrt{-s} = 2$ and $\frac{r}{\sqrt{-s}} = 1$. Then $\mathbf{Q}^2(2, -4) = \begin{pmatrix} 0 & -8 \\ 2 & -4 \end{pmatrix}$, giving $\frac{1}{2}\mathrm{Tr}\,\mathbf{Q}^2(2, -4) = -2$, whereas $\frac{1}{2}(S(2, 1) - S(0, 1)) = \frac{1}{2}(0 - 1) = -\frac{1}{2} \neq -2$.
- **Lean verification & repair**:
  - Counterexample: `trace_qMatrix_unscaled_counterexample` in [`HoradamChebyshev.lean`](Papers/arxiv_2304_12937/HoradamChebyshev.lean).
  - Amended identities: `trace_qMatrix_pow`, `trace_qMatrix_zpow`, and `half_trace_qMatrix_zpow` in [`HoradamChebyshev.lean`](Papers/arxiv_2304_12937/HoradamChebyshev.lean).

---

### 2. Sign Discrepancy in the Fibonacci Trisection Formula for $F(3n + 1)$ (Section 4, Example 2, Eq. (39), line 304)

- **Source statement**: Section 4, Example 2, Eq. (39) (line 304) states
  $$F(3n + 1) = H(1, 3; 4, 1; n) = H01(4, 1; n + 1) - H01(4, 1; n) = -i^n \bigl(S(n, -4i) + i\,S(n - 1, -4i)\bigr).$$
- **Note**: By Eq. (25) with $r = 4$, $s = 1$, and $\sqrt{-s} = i$, one has $H01(4, 1; n + 1) = i^n S(n, -4i)$ and $H01(4, 1; n) = i^{n - 1} S(n - 1, -4i) = -i \cdot i^n S(n - 1, -4i)$. Subtracting gives
  $$H01(4, 1; n + 1) - H01(4, 1; n) = +i^n \bigl(S(n, -4i) + i\,S(n - 1, -4i)\bigr),$$
  so the leading minus sign in the rightmost expression of Eq. (39) is extraneous.
- **Counterexample**: At $n = 0$, $F(3 \cdot 0 + 1) = F(1) = 1$, whereas $-i^0 (S(0, -4i) + i\,S(-1, -4i)) = -(1 + i \cdot 0) = -1 \neq 1$.
- **Lean verification & repair**:
  - Counterexamples: `fib_trisection_part1_erratum_counterexample` in [`BisectionAndExamples.lean`](Papers/arxiv_2304_12937/BisectionAndExamples.lean) and `fibonacci_trisection_part1_source_discrepancy` in [`MultiSectionTheorems.lean`](Papers/arxiv_2304_12937/MultiSectionTheorems.lean).
  - Amended identities: `fib_trisection_part1` in [`BisectionAndExamples.lean`](Papers/arxiv_2304_12937/BisectionAndExamples.lean) and `fibonacci_trisection_part1` in [`MultiSectionTheorems.lean`](Papers/arxiv_2304_12937/MultiSectionTheorems.lean).

---

### 3. Unstated Non-Degeneracy Condition $r^2 + 4s \neq 0$ in the Binet–de Moivre Formula (Section 3, Eq. 18, line 191)

- **Source statement**: Under the standing assumption $r, s \in \mathbb{Z} \setminus \{0\}$, Section 3, Eq. (18) (line 191) writes
  $$H01(r, s; n) = \frac{\lambda(r, s)^n - (-s / \lambda(r, s))^n}{\lambda(r, s) - (-s / \lambda(r, s))}, \qquad \lambda(r, s) = \frac{1}{2}\left(r + \sqrt{r^2 + 4s}\right).$$
- **Note**: For parabolic nonzero integer signatures satisfying $r^2 + 4s = 0$, the characteristic roots coincide: $\lambda(r, s) = \frac{r}{2} = -\frac{s}{\lambda(r, s)}$, so the denominator $\lambda(r, s) - (-s / \lambda(r, s))$ vanishes.
- **Counterexample**: Take $r = 2 \neq 0$, $s = -1 \neq 0$, and $n = 1$. Then $r^2 + 4s = 0$ and $\lambda(2, -1) = 1 = -(-1)/1$, so the denominator is $0$ (evaluating to $0 / 0 = 0$ under totalized field division), whereas $H01(2, -1; 1) = 1 \neq 0$.
- **Lean verification & repair**:
  - Counterexample: `binet_degenerate_counterexample` in [`HoradamChebyshev.lean`](Papers/arxiv_2304_12937/HoradamChebyshev.lean).
  - Amended identities: `horadam01Z_binet`, `horadamZ_binet`, `horadam01Z_binet_complex`, and `horadamZ_binet_complex` in [`HoradamChebyshev.lean`](Papers/arxiv_2304_12937/HoradamChebyshev.lean), explicitly assuming $r^2 + 4s \neq 0$.

---

### 4. Argument Substitution $x \mapsto x^{1/3}$ in Example 1 Trisections (Section 2, Eqs. 12–13, lines 163–164)

- **Source statement**: Applying Eq. (9) ($x \mapsto x^{1/m}$) to Eq. (10), Section 2, Eqs. (12)–(13) (lines 163–164) write
  $$G(3, 1, x) = \frac{1}{3x}\bigl(G(x^{1/3}) + \overline{w}\,G(w\,x^{1/3}) + w\,G(\overline{w}\,x^{1/3})\bigr),$$
  $$G(3, 2, x) = \frac{1}{3x^2}\bigl(G(x^{1/3}) + w\,G(w\,x^{1/3}) + \overline{w}\,G(\overline{w}\,x^{1/3})\bigr).$$
- **Note**: Because Eq. (9) evaluates $V_m^{-1}$ at $x^{1/m}$, substituting $x \mapsto x^{1/3}$ into Eq. (10) yields prefactors $\frac{1}{3 x^{1/3}}$ and $\frac{1}{3 x^{2/3}}$ rather than $\frac{1}{3x}$ and $\frac{1}{3x^2}$.
- **Counterexample**: For $G(x) = x$ at $x = 8$ (with cube root $u = x^{1/3} = 2$), the section $G(3, 1, x) = 1$ evaluates to $1$ at $x = 8$, whereas $\frac{1}{3 \cdot 8}(2 + \overline{w}(2w) + w(2\overline{w})) = \frac{6}{24} = \frac{1}{4} \neq 1$ (and similarly for $G(x) = x^2$ in $G(3, 2, 8)$, where $\frac{12}{192} = \frac{1}{16} \neq 1$).
- **Lean verification & repair**:
  - Counterexamples: `trisection_part1_source_discrepancy` and `trisection_part2_source_discrepancy` in [`MultiSection.lean`](Papers/arxiv_2304_12937/MultiSection.lean).
  - Amended identities: `trisection_part1_poly` / `trisection_part1_tsum` and `trisection_part2_poly` / `trisection_part2_tsum` in [`MultiSection.lean`](Papers/arxiv_2304_12937/MultiSection.lean).
- **Routine typographical notes**: Line 118 omits the imaginary unit in $w(m, k) = e^{2\pi k/m}$ (used as $e^{2\pi i k/m}$ in Example 1, line 155); line 328 prints $H0(r', s'; n - 1)$ for $H01(r', s'; n - 1)$; and lines 480 and 488 omit the column factor $-y$ for $i = 1$ when defining the array entries $AR(l, i)$ and $AS(l, i)$ before summing anti-diagonals with $-y$ included.

## Source & Attribution

- **Title**: *Improved Formula for the Multi-Section of the Linear Three-Term Recurrence Sequence*
- **Author(s)**: Gary Detlefs, Wolfdieter Lang
- **Copyright**: Copyright © 2023 Gary Detlefs, Wolfdieter Lang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.12937 (`arXiv:2304.12937v2`); arXiv math.CO (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Formalization Scope

This formalization covers all mathematical content of `arXiv:2304.12937` (Sections 1–5, Equations 1–58, Lemma 1, Lemma 2, the main multi-section theorems for $H$, $GHml$, $H01$, $GH01ml$, $S$, and $GSml$, the alternative bisections, and Examples 1–5) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), without custom axioms or unproven assumptions.

While the preprint formulates its recurrences over nonzero integer parameters $p, q, r, s \in \mathbb{Z}$ ($r, s \neq 0$), the Lean development establishes the polynomial and formal power series identities over arbitrary commutative rings `R`, and the two-sided integer-indexed recurrences, root-of-unity inversions, and radical formulas over fields `K` and `ℂ` (with explicit non-degeneracy hypotheses `r ^ 2 + 4 * s ≠ 0`, `s ≠ 0`, and `x ≠ 0`). Four statement discrepancies in the source preprint (in Eqs. 12–13, Eq. 18, Eq. 23, and Eq. (39)) are resolved with amended theorems and compiling Lean counterexamples in `## Formalization Notes`.

## Module Structure & Section Mapping

| Paper Section | Lean Module | Key Formalized Contents |
|:--- |:--- |:--- |
| Umbrella Export | [`Papers.arxiv_2304_12937`](Papers/arxiv_2304_12937/) | Re-exports all four paper modules |
| Section 2 (Eqs. 1–13, Example 1) | [`MultiSection`](Papers/arxiv_2304_12937/MultiSection.lean) | `sectionOgf`, `sectionOgf_decomposition` (Eq. 1), `vandermondeMat` & linear system (Eqs. 2–3), deleted-root `chooseSublists` inverse `vandermondeInv` (Eqs. 4–8), `sectionOgf_eq_sum_vandermondeInv` (Eq. 9), and Example 1 $m = 3$ trisection (Eqs. 10–13) |
| Section 3 (Eqs. 14–29) | [`HoradamChebyshev`](Papers/arxiv_2304_12937/HoradamChebyshev.lean) | `horadamSeq`, `horadam01Seq`, two-sided `horadamZ` & `horadam01Z` (Eqs. 14–17), Binet–de Moivre `horadam01Z_binet` (Eq. 18), transfer matrix `qMatrix` powers (Eqs. 19–22), repaired trace `trace_qMatrix_zpow` (Eq. 23), Cassini–Simson `cassini_simson_chebS` (Eq. 24), `horadam01Z_eq_chebS` (Eq. 25), and OGFs `ogfHoradam01`, `ogfHoradam`, `ogfChebS` (Eqs. 26–29) |
| Sections 4–5 (Eqs. 30–37, 41–54, Lemmas 1–2) | [`MultiSectionTheorems`](Papers/arxiv_2304_12937/MultiSectionTheorems.lean) | `horadamSeq_multisection_eq` (Eq. 30), `horadamSumVal` (`SUM(r,s;m)`), `lucasTriangleT` (OEIS A034807), Elkins closed form, Jovovic OGF, Lemma 1(i)–(iii) (Eqs. 31–37), `ghmlOgf_eq`, `horadam01Z_multisection_eq`, `gh01mlOgf_eq`, `chebS_multisection_eq`, `gsmlOgf_eq` (Eqs. 41–49), Section 5 reduction (Eq. 50), `arrayAR`/`arrayAS` & `section5_poly_identity` (Eq. 51), and Lemma 2 bisections (Eqs. 52–54) |
| Section 5 Bisections & Examples 2–5 | [`BisectionAndExamples`](Papers/arxiv_2304_12937/BisectionAndExamples.lean) | Alternative bisections for `H01` & `H` (Eqs. 55–58), Example 2 Fibonacci trisection (Eqs. 38, repaired 39, 40), Example 3 Fibonacci trisection OGFs, Example 4 Chebyshev `S` trisection, Example 5 Chebyshev `S` trisection OGFs, and joint intended-domain witnesses |

## Reusable Mathematical Infrastructure

General results extracted during formalization live in:
- [`PaperLib.RingTheory.PowerSeries.Multisection`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/RingTheory/PowerSeries/Multisection.lean): $m$-section operators on `PowerSeries R`, direct-sum decomposition, root-of-unity Fourier projection, denominator transfer, and deleted-root elementary symmetric Vandermonde inversion.
- [`PaperLib.Algebra.LinearRecurrence.ChebyshevSection`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Algebra/LinearRecurrence/ChebyshevSection.lean): Lucas–Chebyshev triangle (OEIS A034807), Elkins and Jovovic identities, Chebyshev `S`/`C` multi-section and bisection identities, sign-twist invariance, and general Horadam multi-section and bisection theorems.
