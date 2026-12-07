# Common Terms of Generalized Pell and Narayana's Cows Sequences

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Bibhu Prasad Tripathy and Bijan Kumar Patel, *"Common terms of generalized Pell and Narayana's cows sequences"* (`arXiv:2307.03919v1`), solving the exponential Diophantine equation

$$P_n^{(k)} = N_m$$

in non-negative integers $(n, m)$ with $k \ge 2$, where $\{P_n^{(k)}\}$ is the $k$-generalized Pell sequence (`Int.kPellStdSeq k`) and $\{N_m\}$ is Narayana's cows sequence (`narayana`).

## Scope

- **Complete formalization**: Every numbered theorem, lemma, and section of `main.tex` (`arXiv:2307.03919v1`) is formalized inside `namespace Papers.arxiv_2307_03919`.
- **Kernel-verified computations**: All certified rational/fixed-scale logarithm enclosures, Dujella–Pethő reductions (for $2 \le k \le 360$ and $k > 360$), and finite brute-force searches are checked inside the Lean kernel (`decide` / `decide +kernel`).
- **Source discrepancies**: Four mathematical/typographical discrepancies identified in `arXiv:2307.03919v1` (with compiling counterexamples and repairs) are documented in `## Formalization Notes`. Note also that Theorem 1.1 (line 68) writes *"in positive integers with $k \ge 2$"* while listing $P_1^{(k)} = N_0$; we state the full non-negative integer classification (`theorem_1_1`, matching the abstract) alongside the strictly positive-integer restriction (`theorem_1_1_pos`).

## Canonical Carriers & Module Map

The formalization is built on canonical upstream carriers:
- `Int.kPellStdSeq`, `Int.kPellCharPoly`, `Int.kPellRoot`, `Int.kPellBinetCoeff` (`PaperLib.Data.Int.KPell`, `PaperLib.Data.Int.KPellBinet`)
- `Real.supergoldenRatio`, `Complex.supergoldenConj`, `LinearRecurrence.narayanaRec` (`PaperLib.NumberTheory.Real.SupergoldenRatio`)
- `Real.goldenRatio` (`Mathlib.NumberTheory.Real.GoldenRatio`), `Nat.fib` (`Mathlib.Data.Nat.Fib.Basic`)
- `PaperLib.Real.matveev_linearForm_log`, `PaperLib.Real.mul_log_sub_log_lt_of_matveev` (`PaperLib.NumberTheory.DiophantineApproximation.MatveevLaurent`)
- `Real.distInt` (`PaperLib.NumberTheory.Analytic.FareyArcs.Defs`), `Real.convergent` (`TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.Basic`)
- `NumberField.absLogHeight₁`, `TauCeti.mahlerMeasure` (`TauCeti.NumberTheory.Height.*`)

| Module | Contents & Source Correspondence |
|:--- |:--- |
| `KPellTheory.lean` | Section 2.1: unit-disk root bounds, irreducibility of $\Phi_k(X)$, Binet error $< 1/2$, growth bounds (2.7), Lemma 2.1, height bound (2.8), Lemma 2.2, Fibonacci identity $P_n^{(k)} = F_{2n-1}$ ($1 \le n \le k+1$), and non-integrality witness for $g_2(\gamma(2))$. |
| `Narayana.lean` | Section 2.2: `narayana`, monotonicity, Lemma 2.3 ($\alpha^{m-2} \le N_m \le \alpha^{m-1}$), repaired Binet formulas with shift $m+1$ / $m+3$ and unshifted counterexamples, subdominant error $< 1/2$, minimal polynomial and height $h(C_\alpha) = \frac{\log 31}{3}$, and non-integrality witness for $C_\alpha$. |
| `ReductionLemmas.lean` | Sections 2.4–2.5: Dujella–Pethő reduction (Lemma 2.5), de Weger logarithmic/exponential inequalities (Lemma 2.6, strict and non-strict forms), and Sánchez–Luca inequality (Lemma 2.7). |
| `QInterval.lean`, `LogTaylor.lean`, `LogEngine.lean`, `LogBounds.lean` | Certified rational interval arithmetic (`QPair`), Taylor/`atanh` logarithm enclosures at 80–85 decimal digits, root/Binet enclosures, and computable Dujella–Pethő verifier under standard Lean axioms. |
| `GeneralBounds.lean` | Sections 3.1–3.2: index relation (3.14), multiplicative form $\Lambda_1$ and upper bound (3.18), repaired proof of $\Lambda_1 \ne 0$, and Lemma 3.1 ($0.39 m < n < 5.28 \times 10^{16} k^5 \log^3 k$). |
| `FibNarayana.lean` | Section 3 mid-range ($5 \le n \le k + 1$): field $\mathbb{Q}(\varphi, \alpha)$ of degree $6$, Galois embedding fixing $\varphi$ and mapping $\alpha \mapsto \beta$, and proof that $F_{2n-1} \ne N_m$ for all $n \ge 5$. |
| `FiniteSearch.lean` | Section 1 & Section 3.3: exact classification for $n \le 4$, verification of $P_6^{(4)} = N_{13} = 88$, strict monotonicity of $P_n^{(k)}$, and kernel-verified exhaustive search for $2 \le k \le 360$, $n \ge k + 2$, $m \le 329$. |
| `SmallK.lean`, `SmallKCert.lean` | Section 3.3 ($2 \le k \le 360$, $n \ge k + 2$): linear form bound (3.24), one-shot asymptotic Dujella–Pethő reduction for $165 \le k \le 360$, and kernel-verified $10^{74}$-scale Dujella–Pethő certificates for $2 \le k \le 164$, concluding $m \le 329$ and hence $(k, n, m) = (4, 6, 13)$. |
| `HighPrecLog.lean`, `LargeK.lean` | Section 3.4 ($k > 360$, $n \ge k + 2$): certified 240-digit logarithm enclosures, asymptotic linear form $\Lambda_2$ and non-vanishing via Galois embedding, Matveev bound $k < 1.51 \times 10^{18}$, $n < 3.1 \times 10^{112}$, $m < 7.95 \times 10^{112}$, Step 1 reduction via $q_{236}$ ($k \le 1113$), and Step 2 reduction via $q_{75}$ eliminating all $k > 360$. |
| `Main.lean` | Assembly of `theorem_1_1`, `theorem_1_1_pos`, `theorem_2_4`, `theorem_1_1_solutions_inhabited`, and formalization notes counterexamples `delta_cardano_typo_ne_conj` and `lemma_2_6_strict_counterexample_zero`. |

## Axioms

All declarations in `Papers.arxiv_2307_03919` depend only on Lean's standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`) together with one canonical `PaperLib` `@[megatheorem]`:

- `PaperLib.NumberField.matveev_reducedDegree_linearForm_log` (`PaperLib.NumberTheory.DiophantineApproximation.Matveev`), Matveev's (2000, Corollary 2.3) explicit lower bound for homogeneous linear forms in logarithms of algebraic numbers, invoked via `PaperLib.Real.matveev_linearForm_log` and `PaperLib.Real.mul_log_sub_log_lt_of_matveev` (`PaperLib.NumberTheory.DiophantineApproximation.MatveevLaurent`).

## Formalization Notes

The notes below record mathematical and typographical discrepancies identified in the compiled LaTeX source `main.tex` (`arXiv:2307.03919v1`, Bibhu Prasad Tripathy and Bijan Kumar Patel, *"Common terms of generalized Pell and Narayana's cows sequences"*) during formalization, together with compiling Lean counterexamples and the repairs used to establish Theorem 1.1.

### 1. Index shift in the Binet formulas for Narayana's cows sequence (Section 2.2, eqs. `(2.10)`–`(2.11)`, lines 143–157; downstream Sections 3.2–3.4)

- **Source statement**: With initial conditions $N_0 = N_1 = N_2 = 1$ and recurrence $N_{m+3} = N_{m+2} + N_m$, equations `(2.10)` and `(2.11)` state
  $$N_m = p \alpha^m + q \beta^m + r \delta^m = C_\alpha \alpha^{m+2} + C_\beta \beta^{m+2} + C_\delta \delta^{m+2} \quad (m \ge 0),$$
  where $p = \frac{\alpha}{(\alpha - \beta)(\alpha - \delta)}$, $C_x = \frac{1}{x^3 + 2}$ (with $p = C_\alpha \alpha^2$, etc.).
- **Note**: With $N_0 = N_1 = N_2 = 1$, the stated expressions evaluate to $N_{m-1}$ rather than $N_m$; in particular, at $m = 0$ both unshifted expressions equal $0 \ne 1 = N_0$.
- **Compiling counterexamples**:
  - `Papers.arxiv_2307_03919.narayana_binet_pqr_unshifted_zero` and `narayana_binet_pqr_unshifted_ne_zero` (`Narayana.lean`)
  - `Papers.arxiv_2307_03919.narayana_binet_complex_unshifted_zero` and `narayana_binet_complex_unshifted_ne_zero` (`Narayana.lean`)
- **Formalization**: The exact Binet identities for $N_0 = N_1 = N_2 = 1$ carry exponents $m + 1$ and $m + 3$:
  $$N_m = p \alpha^{m+1} + q \beta^{m+1} + r \delta^{m+1} = C_\alpha \alpha^{m+3} + C_\beta \beta^{m+3} + C_\delta \delta^{m+3}$$
  (`narayana_binet_pqr`, `narayana_binet_complex`, `narayana_binet_real` in `Narayana.lean`). This shift propagates consistently into the linear forms $\Lambda_1$ (`m + 3` in `GeneralBounds.lean`), $\Gamma_1$ and $\widehat{\mu}(k)$ (`- 3` in `SmallK.lean`), and $\Lambda_2$, $\Gamma_2$, and $\widehat{\mu}$ (`α^3` in `HighPrecLog.lean` and `LargeK.lean`), with all Dujella–Pethő continued-fraction reductions re-verified for the corrected shifts.

### 2. Typographical formula for the complex conjugate root $\delta = \bar{\beta}$ (Section 2.2, line 140)

- **Source statement**: Line 140 writes
  $$\delta = \bar{\beta} = \frac{1}{3} + w \left(\frac{29}{54} + \sqrt{\frac{31}{108}}\right)^{1/3} + w^2 \left(\frac{29}{54} + \sqrt{\frac{31}{108}}\right)^{1/3}, \qquad w = \frac{-1 + i\sqrt{3}}{2}.$$
- **Note**: Both cube-root terms share the same plus sign inside the radical (and the weights $w, w^2$ are not swapped relative to $\beta$). Because $w + w^2 = -1$, the displayed right-hand side simplifies to the real number $\frac{1}{3} - \left(\frac{29}{54} + \sqrt{\frac{31}{108}}\right)^{1/3} \in \mathbb{R}$, whereas $\bar{\beta}$ has strictly negative imaginary part.
- **Compiling counterexample**: `Papers.arxiv_2307_03919.delta_cardano_typo_ne_conj` (`Main.lean`).
- **Formalization**: Formalized using the canonical complex conjugate `starRingEnd ℂ Complex.supergoldenConj` (`PaperLib.NumberTheory.Real.SupergoldenRatio`).

### 3. Strictness at $x = 0$ in Lemma 2.6 (Section 2.5, lines 220–229)

- **Source statement**: Lemma 2.6 states that if $0 < a < 1$ and $|x| < a$, then
  $$|\log(1 + x)| < \frac{-\log(1 - a)}{a} |x| \qquad\text{and}\qquad |x| < \frac{a}{1 - e^{-a}} |e^x - 1|.$$
- **Note**: The hypothesis $|x| < a$ permits $x = 0$, where both sides of each inequality equal $0$ and the strict inequality `$<$` fails.
- **Compiling counterexample**: `Papers.arxiv_2307_03919.lemma_2_6_strict_counterexample_zero` (`Main.lean`).
- **Formalization**: Both inequalities hold non-strictly (`≤`) for all $|x| < a$ (`lemma_2_6_log_le`, `lemma_2_6_exp_le`) and strictly (`<`) for $0 < |x| < a$ (`lemma_2_6_log`, `lemma_2_6_exp`) in `ReductionLemmas.lean`; every application in Section 3 applies to a nonzero linear form ($\Lambda_1 \ne 0$ or $\Lambda_2 \ne 0$).

### 4. Algebraic-integer argument for $\Lambda_1 \ne 0$ (Section 3.2, lines 275–279)

- **Source statement**: Assuming $\Lambda_1 = 0$, lines 276–279 deduce $g_k(\gamma) = c_\alpha \alpha^{m+2} \gamma^{-n}$ and assert that this implies $g_k(\gamma)$ is an algebraic integer, yielding a contradiction.
- **Note**: Neither $c_\alpha$ nor $g_2(\gamma(2))$ is an algebraic integer: $c_\alpha$ has minimal polynomial $X^3 - X^2 + \frac{10}{31} X - \frac{1}{31} \in \mathbb{Q}[X] \setminus \mathbb{Z}[X]$, and at $k = 2$ one has $g_2(\gamma(2)) = \sqrt{2} / 4$ with $8 g_2(\gamma(2))^2 = 1$. Hence $c_\alpha \alpha^{m+3} \gamma^{-n}$ is not guaranteed to be an algebraic integer (nor is $g_k(\gamma)$ known not to be one by that step alone).
- **Compiling counterexamples**:
  - `Papers.arxiv_2307_03919.not_isIntegral_cAlphaReal` (`Narayana.lean`)
  - `Papers.arxiv_2307_03919.not_isIntegral_kPellBinetCoeff_two` (`KPellTheory.lean`)
- **Formalization**: `Papers.arxiv_2307_03919.lambda1_ne_zero` (`GeneralBounds.lean`) establishes $\Lambda_1 \ne 0$ unconditionally for all $k \ge 2$ and $n \ge k + 2$ using Galois embeddings and conjugate-norm estimates.

## Source & Attribution

- **Title**: *Common terms of generalized Pell and Narayana's cows sequences*
- **Author(s)**: Bibhu Prasad Tripathy, Bijan Kumar Patel
- **Copyright**: Copyright © 2023 Bibhu Prasad Tripathy, Bijan Kumar Patel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.03919 (`arXiv:2307.03919v1`); arXiv math.NT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
