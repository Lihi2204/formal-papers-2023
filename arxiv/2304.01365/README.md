# Finding a Burst of Positives via Nonadaptive Semiquantitative Group Testing (`arXiv:2304.01365v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the problem formulation, information-theoretic lower bounds, and explicit nonadaptive measurement matrix constructions for single-burst semiquantitative group testing (SQGT).

## Formalization Notes

The following notes record parameter-regime and constant-factor discrepancies between the literal statements in `arXiv:2304.01365v1` (the source archive) and the hypotheses required for them to hold in general, together with compiling Lean counterexamples in [`ErrataExamples.lean`](Papers/arxiv_2304_01365/ErrataExamples.lean) and the amended theorems.

### 1. Theorem 1 (`sec_limits.tex`, lines 3–10)

- **Source statement (`arXiv:2304.01365v1`, `sec_limits.tex`, lines 3–10)**: Theorem 1 states without explicit parameter bounds that
  $$m^*_{B(n, \ell, \underline{\eta})} \ge \max\left(\log_{s+1}(n - \ell + 1), \left\lceil \frac{\ell}{2\eta_s} \right\rceil\right), \qquad m^*_{B(n, \le \ell, \underline{\eta})} \ge \max\left(\log_2(n), \left\lceil \frac{\ell}{\eta_s} \right\rceil\right).$$
- **Note**:
  1. The proof of the $\lceil \frac{\ell}{2\eta_s} \rceil$ term (`sec_limits.tex`, line 16) considers bursts $\mathbf{b}^i$ for $0 \le i \le \ell$ and restricts the matrix to its first $2\ell$ columns, which requires $2\ell \le n$. When $2\ell > n$, the bound can fail: for $n = 7, \ell = 5, s = 2, \underline{\eta} = (1, 2)$, the $1 \times 7$ matrix $[1, 1, 0, 0, 0, 0, 0]$ distinguishes all three valid bursts $\mathbf{b}^0, \mathbf{b}^1, \mathbf{b}^2$ (producing outcomes $2, 1, 0$), so $m^*_{B(7, 5, (1, 2))} \le 1 < 2 = \max(\lceil \log_3 3 \rceil, \lceil 5 / 4 \rceil)$.
  2. For the bounded-length bound, when $n = 1, \ell = 1, s = 1, \underline{\eta} = (1)$, there is only a single valid burst $\mathbf{b} = [1]$, so $0$ measurements suffice ($m^*_{B(1, \le 1, (1))} = 0 < 1 = \max(\lceil \log_2 1 \rceil, \lceil 1 / 1 \rceil)$). Thus $2 \le n$ is needed for the $\lceil \ell / \eta_s \rceil$ term (and $0 < \ell \le n$ reflects that bursts in $n$ elements have length $1 \le \ell_{\mathbf{b}} \le n$; for $\ell > n$ the ceiling term $\lceil \ell / \eta_s \rceil$ could exceed $n$).
  3. Because `minMeasFixed` and `minMeasBounded` are formalized via `Nat.sInf` (`sInf ∅ = 0`), lower bounds on $m^*$ require problem feasibility: $\eta_1 \le \ell$ for $B(n, \ell, \underline{\eta})$ and $\eta_1 = 1$ for $B(n, \le \ell, \underline{\eta})$.
- **Lean counterexamples & amended statements**:
  - Counterexamples: `errata_LB_fix_counterexample` and `errata_LB_variable_counterexample` in [`ErrataExamples.lean`](Papers/arxiv_2304_01365/ErrataExamples.lean).
  - Amended theorems: `theorem_LB_fix` and `minMeasFixed_ge_max` in [`LowerBounds.lean`](Papers/arxiv_2304_01365/LowerBounds.lean) (and `theorem_LB_fix_real` in [`OptimalScheme.lean`](Papers/arxiv_2304_01365/OptimalScheme.lean), assuming $2\ell \le n$, together with $\eta_1 \le \ell$ for `minMeasFixed`), and `theorem_LB_variable` and `minMeasBounded_ge_max` in [`LowerBounds.lean`](Papers/arxiv_2304_01365/LowerBounds.lean) (and `theorem_LB_variable_real` in [`OptimalScheme.lean`](Papers/arxiv_2304_01365/OptimalScheme.lean), assuming $2 \le n$ and $0 < \ell \le n$, together with $\eta_1 = 1$ for `minMeasBounded`).

### 2. Lemma 1, Lemma 2, and Theorem 2 (`sec_results.tex`, lines 11–13, 37–47, 72–74)

- **Source statement (`arXiv:2304.01365v1`, `sec_results.tex`, lines 11–13, 37–47, 72–74)**: Lemma 1, Lemma 2 (Section IV-A1, for $s = \ell$), and Theorem 2 state that $\mathbf{m}(c)$, $\mathbf{M}[h]^\infty$, and $\mathbf{K}$ produce $s$-ary (or $(\ell + 1)$-ary) paired Gray code outcomes and distinguish all bursts at distance $> \ell + 1$ using $\lceil \log_{s+1}(\frac{n - \ell + 1}{\ell}) \rceil$ measurements, without explicitly restricting $\eta_s \le \ell$.
- **Note**: Every length-$\ell$ burst contains $\ell$ ones, so the dot product $\mathbf{m}\mathbf{b}^i$ with any binary row is at most $\ell$. When $\eta_s > \ell$, the top quantization level $s$ is never attained and the building blocks $\vec{B}_\ell(\eta_i) = \mathbf{0}^{\ell - \eta_i}\mathbf{1}^{\eta_i}$ (`sec_results.tex`, lines 31, 40) require $\eta_i \le \ell$:
  1. For Lemma 1, taking $n = 25, \ell = 3, s = 2, \underline{\eta} = (1, 4), c = 1$, and $i = 8$ yields quantized outcome $1$, whereas $\mathrm{pairedGrayDigit}(3, \lfloor 8 / 4 \rfloor) = 2$.
  2. For Lemma 2 (Section IV-A1, $s = \ell$), taking $n = 20, s = \ell = 3, \underline{\eta} = (1, 2, 4), h = 1$, and $i = 12$ yields outcome $2$ in row $0$, whereas $(\mathbf{P}_{4, 1} \otimes \mathbf{1}^4)^\infty$ has entry $3$.
  3. For Theorem 2, taking $n = 25, \ell = 3, s = 2, \underline{\eta} = (1, 4)$ gives height $h_{\mathbf{K}} = \lceil \log_3 \lceil 23 / 3 \rceil \rceil = 2$. Since every outcome vector lies in $\{0, 1\}^2$ ($4$ distinct values), no $2 \times 25$ binary matrix can distinguish the $5$ length-$3$ bursts at heads $0, 5, 10, 15, 20$ (pairwise head distance $\ge 5 > \ell + 1$).
- **Lean counterexamples & amended statements**:
  - Counterexamples: `errata_repeat_lemma_counterexample`, `errata_rec_lemma_counterexample`, and `errata_General_Sketch_counterexample` in [`ErrataExamples.lean`](Papers/arxiv_2304_01365/ErrataExamples.lean).
  - Amended theorems: `measOutcome_repeatMeas` and `outcomeMatrix_repeatMeas` in [`RepeatMeas.lean`](Papers/arxiv_2304_01365/RepeatMeas.lean), `measOutcome_recMeas` and `outcomeMatrix_recMeas` in [`RecursiveSketch.lean`](Papers/arxiv_2304_01365/RecursiveSketch.lean), and `theorem_General_Sketch` and `theorem_General_Sketch_ceil` in [`GeneralSketch.lean`](Papers/arxiv_2304_01365/GeneralSketch.lean), all explicitly assuming $\eta_s \le \ell$.

### 3. Theorem 4 (`sec_results.tex`, lines 20–23)

- **Source statement (`arXiv:2304.01365v1`, `sec_results.tex`, lines 20–23)**: Theorem 4 states that stacking $\mathbf{K}$ (Theorem 2) and $\mathbf{R}$ (Theorem 3) solves $B(n, \ell, \underline{\eta})$ using *"roughly $\frac{\ell}{2\eta_s} + \log_{s+1}(\frac{n - \ell + 1}{\ell})$ measurements. This number of measurement is at most twice the number of measurement from the lower bounds reported in Theorem 1."*
- **Note**: Because $\eta_s = 2^{h - 1} + 2$ and $\ell = c 2^h + 1$, the refinement height $c$ satisfies $\frac{\ell}{2\eta_s} = \frac{c 2^h + 1}{2^h + 4} < c$. For finite $h \ge 1$, the actual matrix height $h_{\mathbf{K}} + c$ can exceed twice Theorem 1's lower bound $\mathrm{LB}_{\text{Thm 1}} = \max(\lceil \log_{s+1}(n - \ell + 1) \rceil, \lceil \frac{\ell}{2\eta_s} \rceil)$: for $h = 1, s = 2, \underline{\eta} = (1, 3), c = 10, \ell = 21, n = 42$, all hypotheses of Theorems 1–4 hold ($c > 2(h + 1) = 4$, $2\ell = 42 \le n$), yet $h_{\mathbf{K}} + c = 1 + 10 = 11 > 8 = 2 \cdot 4 = 2 \, \mathrm{LB}_{\text{Thm 1}}$.
- **Lean counterexample & amended statements**:
  - Counterexample: `errata_Optimal_SQGT_scheme_counterexample` in [`ErrataExamples.lean`](Papers/arxiv_2304_01365/ErrataExamples.lean).
  - Amended theorems: `theorem_Optimal_SQGT_scheme` and `theorem_Optimal_SQGT_scheme_real` in [`OptimalScheme.lean`](Papers/arxiv_2304_01365/OptimalScheme.lean) prove that $h_{\mathbf{K}} + \lceil \frac{\ell}{2\eta_s} \rceil \le 2 \, \mathrm{LB}_{\text{Thm 1}}$ (and $h_{\mathbf{K}} + \frac{\ell}{2\eta_s} \le 2 \, \mathrm{LB}_{\mathbb{R}}$), while the actual height $h_{\mathbf{K}} + c$ satisfies the sharp finite-$h$ bound $2^{h - 1}(h_{\mathbf{K}} + c) \le (2^h + 2) \, \mathrm{LB}_{\text{Thm 1}}$ (equivalently $h_{\mathbf{K}} + c < (2 + \frac{4}{2^h}) \, \mathrm{LB}_{\mathbb{R}}$, and $h_{\mathbf{K}} + c < 3 \, \mathrm{LB}_{\text{Thm 1}}$ for all $h \ge 2$).

## Source & Attribution

- **Title**: *Finding a Burst of Positives via Nonadaptive Semiquantitative Group Testing*
- **Author(s)**: Yun-Han Li, Ryan Gabrys, Jin Sima, Ilan Shomorony, Olgica Milenkovic
- **Copyright**: Copyright © 2023 Yun-Han Li, Ryan Gabrys, Jin Sima, Ilan Shomorony, Olgica Milenkovic (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.01365 (`arXiv:2304.01365v1`); arXiv cs.IT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable compiled definitions, examples, facts, lemmas, propositions, theorems, and remarks from `arXiv:2304.01365v1` (`sec_formulation.tex`, `sec_limits.tex`, and `sec_results.tex`) are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms.

Standard problem-feasibility conditions left tacit in the prose (such as $0 < s$, $0 < \ell$, $\eta_1 \le \ell$ for $B(n, \ell, \underline{\eta})$, $\eta_1 = 1$ for $B(n, \le \ell, \underline{\eta})$, and $h \ge 1$ when $\eta_s = 2^{h-1} + 2$) are stated explicitly in the Lean signatures. Three parameter-regime and finite-$h$ constant discrepancies in `arXiv:2304.01365v1` ($2\ell \le n$ and $2 \le n$ in Theorem 1, $\eta_s \le \ell$ in Lemmas 1–2 and Theorem 2, and the finite-$h$ factor $2 + 4/2^h$ vs $2$ for $h_{\mathbf{K}} + c$ in Theorem 4) are documented with compiling Lean counterexamples in `## Formalization Notes` and [`ErrataExamples.lean`](Papers/arxiv_2304_01365/ErrataExamples.lean).

## Module Structure

| Module | Paper Section | Key Formalized Results |
|:--- |:--- |:--- |
| [`Formulation.lean`](Papers/arxiv_2304_01365/Formulation.lean) | Section II | Matrix operators (`reverseCols`, `hcat`, `vcat`, `repCols`, `periodicCols`, `kronOnes`, `shiftLeftCols`), `Burst`, `Thresholds`, `saturationThresholds` (Def. 1), `SolvesFixedBurst` / `SolvesBoundedBurst` / `minMeasFixed` / `minMeasBounded` (Def. 2), `IsGrayCode`, `pairedGrayCode`, `grayCode`, Examples 1–2, Facts 1–2 |
| [`LowerBounds.lean`](Papers/arxiv_2304_01365/LowerBounds.lean) | Section III | Baseline solving matrices (`fixedWindowMatrix`, `idMatrix`), Theorem 1 lower bounds (`theorem_LB_fix`, `minMeasFixed_ge_max`, `theorem_LB_variable`, `minMeasBounded_ge_max`) |
| [`BoundedBurst.lean`](Papers/arxiv_2304_01365/BoundedBurst.lean) | Section IV-B | `integerCodeMatrix`, Example 4 (`integerCodeMatrix_eight`), Theorem 6 (`theorem_Integer_code`), `colbournPhase1Matrix`, `cyclicBlockMatrix`, `colbournSaturationMatrix`, Theorem 7 (`theorem_changes_colbourn_code`, `minMeasBounded_saturation_le_div_add_three`, `minMeasBounded_saturation_le_four_mul_max`) |
| [`GeneralRefinement.lean`](Papers/arxiv_2304_01365/GeneralRefinement.lean) | Section IV-A2 | `DistinguishesBurstsLt`, `singleLargestThreshold`, `IsRefinementBaseMatrix`, Lemma 3 (`lemma_refinementFromBase`), `refinementBaseMatrix`, Example 3 (`exampleB_seven_two`), `generalRefinementMatrix`, Theorem 3 (`theorem_General_Refined`) |
| [`RepeatMeas.lean`](Papers/arxiv_2304_01365/RepeatMeas.lean) | Section IV-A1 | `outcomeMatrix`, `DistinguishesBurstsGt`, `rightOnesBlock`, `leftOnesBlock`, `repeatMeasPeriod`, `repeatMeas`, Lemma 1 (`measOutcome_repeatMeas`, `outcomeMatrix_repeatMeas`) |
| [`RecursiveSketch.lean`](Papers/arxiv_2304_01365/RecursiveSketch.lean) | Section IV-A1 | `recMeas` (Eq. (3)), Lemma 2 (`measOutcome_recMeas`, `outcomeMatrix_recMeas`), `satExactMatrix` and saturation exact theorem (`solvesFixedBurst_saturation_eq_length`), `recSketchMod` ($\mathbf{M}'[i]$), `generalSketchMatrix` ($\mathbf{K}$) |
| [`GeneralSketch.lean`](Papers/arxiv_2304_01365/GeneralSketch.lean) | Section IV-A1 | Window-dot separation analysis and Theorem 2 (`theorem_General_Sketch`, `theorem_General_Sketch_ceil`) |
| [`OptimalScheme.lean`](Papers/arxiv_2304_01365/OptimalScheme.lean) | Section IV-A | Combined Sketch-and-Refine matrix `optimalSQGTMatrix`, Theorem 4 (`theorem_Optimal_SQGT_scheme`, `theorem_Optimal_SQGT_scheme_real`), Remark 1 (`singleThresholdSQGTMatrix`, `remark_single_largest_threshold`, `remark_single_largest_threshold_regime`), `Real.logb` bridges (`theorem_LB_fix_real`, `theorem_LB_variable_real`, `theorem_changes_colbourn_code_real`), and joint non-vacuity benchmarks |
| [`ErrataExamples.lean`](Papers/arxiv_2304_01365/ErrataExamples.lean) | Sections III, IV-A | Concrete counterexamples for Theorem 1 (`errata_LB_fix_counterexample`, `errata_LB_variable_counterexample`), Lemmas 1–2 and Theorem 2 (`errata_repeat_lemma_counterexample`, `errata_rec_lemma_counterexample`, `errata_General_Sketch_counterexample`), and Theorem 4 (`errata_Optimal_SQGT_scheme_counterexample`) |

## Building & Checking

```bash
lake build
lake exe axioms --root Papers
lake exe module-system Papers.arxiv_2304_01365.OptimalScheme Papers.arxiv_2304_01365.ErrataExamples
```
