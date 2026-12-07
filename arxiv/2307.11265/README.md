# Unique Common Fixed Point Results for Four Weakly Commuting Maps in $G$-Metric Spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All entries below refer to the compiled LaTeX source `main.tex` of `arXiv:2307.11265v1` (`CC BY 4.0`). Compiling counterexamples on genuine $G$-metric spaces and sharp amended theorems are formalized in `Papers/arxiv_2307_11265/ErrataCounterexamples.lean`.

1. **Proposition 2(ii) (`main.tex:221`)**
   - **Printed statement**: $G(r, y, s) \le G(r, r, y) + G(y, s, y)$ for all $r, y, s \in X$.
   - **Note**: In a non-symmetric $G$-metric space, $G(r, r, y)$ can be strictly smaller than $G(r, y, y)$. On the two-point asymmetric $G$-metric space `(Bool, GMetric.asymMustafaSims)` at $(r, y, s) = (\mathrm{false}, \mathrm{true}, \mathrm{true})$, $G(\mathrm{false}, \mathrm{true}, \mathrm{true}) = 2 > 1 + 0 = G(\mathrm{false}, \mathrm{false}, \mathrm{true}) + G(\mathrm{true}, \mathrm{true}, \mathrm{true})$.
   - **Counterexample and formalization**: `erratum_gProp1_ii_counterexample` refutes the printed inequality; `erratum_gProp1_ii_repaired` (and `proposition_gProp1`) proves the sharp inequality $G(r, y, s) \le G(r, y, y) + G(y, s, y)$.

2. **Proposition 2(vi) (`main.tex:225`)**
   - **Printed statement**: $G(r, u, s) \le G(r, y, y) + G(y, u, y) + G(x, x, s)$ with an unquantified variable $x$.
   - **Note**: Because $x$ is independent of $r, u, s, y$, setting $x = s$ makes $G(x, x, s) = 0$. On $(\mathbb{R}, \mathrm{metricMaxGMetric})$ at $(r, u, s, y, x) = (0, 0, 1, 0, 1)$, $G(0, 0, 1) = 1 > 0 + 0 + 0$.
   - **Counterexample and formalization**: `erratum_gProp1_vi_counterexample` refutes the printed formula; `erratum_gProp1_vi_repaired` (and `proposition_gProp1`) proves $G(r, u, s) \le G(r, y, y) + G(y, u, y) + G(y, y, s)$.

3. **Examples 4 and 5 (`main.tex:322` and `main.tex:325-337`)**
   - **Printed statements**: In Example 4 (`main.tex:322`), the three-point table sets $G(a, a, c) = G(a, c, c) = 3$ while stating $G(a, a, c) \ne G(a, c, c)$. In Example 5 (`main.tex:325-337`), $G$ is prescribed on a metric space $(Y, d)$ by $G(x, x, y) = \kappa d(x, y)$ and $G(x, y, y) = 2\kappa d(x, y)$ for all $x, y \in Y$ ($\kappa > 0$).
   - **Note**: For the table in Example 4 (`main.tex:289-323`), $G$ is indeed non-symmetric, witnessed instead by $G(a, a, b) = 2 \ne 1 = G(a, b, b)$ (`not_symm_finThreeAsymGMetric`), while $G(a, a, c) = G(a, c, c) = 3$ (`erratum_finThreeAsym_diagonal_eq`). In Example 5 (`main.tex:325-337`), $S_3$ symmetry of a $G$-metric requires $G(x, y, y) = G(y, y, x)$; swapping $x$ and $y$ in the first formula $G(x, x, y) = \kappa d(x, y)$ gives $G(y, y, x) = \kappa d(y, x) = \kappa d(x, y)$, whereas the second formula prescribes $G(x, y, y) = 2\kappa d(x, y)$, which is inconsistent whenever $\kappa > 0$ and $d(x, y) > 0$.
   - **Counterexample and formalization**: `erratum_scaledMetric_not_gMetric` proves that no $G$ on $\mathbb{R}$ satisfying both formulas with $\kappa = 1$ is a Mustafa–Sims $G$-metric; `scaledMetricGMetric` provides the consistent scaled $G$-metric $G(x, y, z) = \kappa(d(x, y) + d(y, z) + d(z, x))$.

4. **Union range hypothesis in Corollaries 1 and 6 (`main.tex:592` and `main.tex:876`)**
   - **Printed statements**: Both corollaries assume $SX \subseteq AX \cup BX$ instead of $SX \subseteq AX \cap BX$.
   - **Note**: Under $SX \subseteq AX \cup BX$, $A$ and $B$ can have disjoint ranges, precluding any common fixed point. On the complete $G$-metric space `(Bool, discreteGMetric Bool)` with $A(x) = \top$, $B(x) = \bot$, $S(x) = \top$, and $h = 0$ (respectively $\kappa = 0$), every literal hypothesis of Corollary 1 and Corollary 6 holds, yet $A$, $B$, and $S$ have no common fixed point.
   - **Counterexample and formalization**: `erratum_corollary_1_7_counterexample` and `erratum_corollary_2_8_counterexample` verify all literal hypotheses and the non-existence of a common fixed point; `corollary_1_7_repaired` and `corollary_2_8_repaired` prove the corollaries under $SX \subseteq AX \cap BX$.

5. **Contraction constant in Example 6 (`main.tex:673-681`)**
   - **Printed statement**: On $X = [0, 1]$ with $G(x, y, z) = \max\{|x - y|, |x - z|, |y - z|\}$ and $Ax = x/3$, $Bx = x/6$, $Sx = x/9$, $Tx = x/12$, the text writes $G(Sx, Ty, Ty) = \frac{1}{36}|x - y|$ and $G(Ax, By, By) = \frac{1}{6}|x - y|$ and verifies the contraction with $h = 1/3$.
   - **Note**: In fact $G(Sx, Ty, Ty) = |\frac{x}{9} - \frac{y}{12}| = \frac{1}{36}|4x - 3y|$ and $G(Ax, By, By) = |\frac{x}{3} - \frac{y}{6}| = \frac{1}{6}|2x - y|$. At $(x, y) = (0, 1)$, $G(S0, T1, T1) = 1/12 > 1/18 = \frac{1}{3} \max\{G(A0, B1, B1), G(S0, A0, A0), G(T1, B1, B1)\}$, so $h = 1/3$ does not satisfy equation (1).
   - **Counterexample and formalization**: `erratum_example_2_6_counterexample` refutes $h = 1/3$ at $(0, 1)$; `ex26_contraction_one`, `ex26_contraction_two`, and `ex26_unique_common_fixed_point` prove both contractions and the unique common fixed point $0 \in [0, 1]$ with $h = 3/4 \in [0, 1)$.

## Source & Attribution

- **Title**: *Unique common fixed point results for four weakly commuting maps in $G$-metric spaces*
- **Author(s)**: Talat Nazir, Sergei Silvestrov
- **Copyright**: Copyright © 2023 Talat Nazir, Sergei Silvestrov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.11265 (`arXiv:2307.11265v1`, `main.tex`); arXiv math.GN (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
- **Axioms**: Standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)

## Scope

This formalization covers all definitions, propositions, examples, theorems, and corollaries of `arXiv:2307.11265v1` unconditionally under standard Lean axioms, without relying on the induced metric $d_G$ for the main fixed point proofs (so all results hold in arbitrary, possibly non-symmetric complete $G$-metric spaces).

- **Section 1 (Introduction and Preliminaries on $G$-Metric Spaces)** — formalized in `Papers/arxiv_2307_11265/Examples.lean`:
  - Definition 1 (`main.tex:142-157`): `IsPaperGMetric` and its logical equivalence `isPaperGMetric_iff_isMustafaSimsGMetric` with `GMetric.IsMustafaSimsGMetric`.
  - Examples 1–3 (`main.tex:158-193`): `metricSumGMetric`, `metricMaxGMetric`, `discreteGMetric` (with $G$-completeness `isMustafaSimsComplete_discreteGMetric`), and `nnrealMaxGMetric`.
  - Proposition 1 (`(E1)`–`(E4)`, `main.tex:195-212`): `scaleGMetric`, `minConstGMetric`, `quotientOneAddGMetric`, and `partitionGMetric`.
  - Proposition 2 (`proposition_gProp1`, incorporating the repaired inequalities in parts `(ii)` and `(vi)`), Definitions 2–3 (`MustafaSimsConvergesTo`, `IsMustafaSimsCauchySeq`, `IsMustafaSimsComplete`), Proposition 3 (`proposition_1_3`), Definition 4 (`IsSymmetricGMetric`), Proposition 4 (`proposition_1_5`), the explicit three-point asymmetric $G$-metric of Example 4 (`finThreeAsymGMetric`, `not_symm_finThreeAsymGMetric`), the consistent metric-scaled construction for Example 5 (`scaledMetricGMetric`), and Definitions 5–7 (`Function.Commute`, `Function.MetricWeaklyCommuting`, `GMetric.WeaklyCommuting`).
  - Alternating Jungck iteration (`jungckSeq`, `jungckImageSeq`) and the geometric $G$-Cauchy criterion (`isMustafaSimsCauchySeq_of_pair_geom`).
- **Section 2, Part I (Max-Type Contractions)** — formalized in `Papers/arxiv_2307_11265/MaxContraction.lean`:
  - Induced-metric bound (`theorem_2_1_general_metric_bound`) and joint sequential continuity of $G$ (`tendsto_gMetric_pair`).
  - Theorem 1 (`main.tex:374-390`): `theorem_2_1`.
  - Corollaries 1–5 (`main.tex:581-659`): `corollary_1_7_repaired` (with the corrected intersection hypothesis $SX \subseteq AX \cap BX$), `corollary_2_3`, `corollary_2_3b`, `corollary_2_4`, and `corollary_2_5`.
  - Example 6 (`main.tex:661-685`): `ex26_unique_common_fixed_point` on $[0, 1]$ with contraction constant $h = 3/4 \in [0, 1)$, plus a non-symmetric complete $G$-metric instantiation `asym_max_unique_common_fixed_point` on `(Bool, GMetric.asymMustafaSims)`.
- **Section 2, Part II (Kannan-Type Sum Contractions)** — formalized in `Papers/arxiv_2307_11265/SumContraction.lean`:
  - Induced-metric bounds (`theorem_2_7_symmetric_metric_contraction`, `theorem_2_7_general_metric_bound`).
  - Theorem 2 (`main.tex:687-705`): `theorem_2_7`.
  - Corollaries 6–8 (`main.tex:865-917`): `corollary_2_8_repaired` (with the corrected intersection hypothesis $SX \subseteq AX \cap BX$), `corollary_2_9`, and `corollary_2_10`, plus a non-symmetric complete $G$-metric instantiation `asym_sum_unique_common_fixed_point` on `(Bool, GMetric.asymMustafaSims)`.
- **Source Discrepancies and Counterexamples** — formalized in `Papers/arxiv_2307_11265/ErrataCounterexamples.lean` and documented in `## Formalization Notes`.

## Module Map

| File | Role |
|---|---|
| `Papers/arxiv_2307_11265/Examples.lean` | Definition 1, Examples 1–3, Proposition 1 (`(E1)`–`(E4)`), Propositions 2–4, Examples 4–5, Jungck iteration |
| `Papers/arxiv_2307_11265/MaxContraction.lean` | Theorem 1, Corollaries 1 (repaired) and 2–5, Example 6, asymmetric witness |
| `Papers/arxiv_2307_11265/SumContraction.lean` | Theorem 2, Corollaries 6 (repaired) and 7–8, asymmetric witness |
| `Papers/arxiv_2307_11265/ErrataCounterexamples.lean` | Compiling counterexamples and adjusted formulations for source discrepancies |
