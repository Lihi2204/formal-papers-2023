# Precomputable Trade-off Between Error and Breakpoints in Piecewise Linearization for First-Order Loss Functions (`arXiv:2309.10666`)

Lean 4 formalization of **Yotaro Takazawa**, *"Precomputable Trade-off Between Error and Breakpoints in Piecewise Linearization for First-Order Loss Functions"* (`arXiv:2309.10666`).

## Formalization Notes

Formalization notes for Yotaro Takazawa, *"Precomputable Trade-off Between Error and Breakpoints in Piecewise Linearization for First-Order Loss Functions"* (`arXiv:2309.10666`):

1. **Grid-size definition in Section 5, Equation (17) (`main.tex:835-838`, `879`, `937`)**:
   - **Note**: Equation (17) defines
     $$N \coloneqq \left\lceil \frac{\sqrt{2}}{2} \sqrt{\frac{W}{\varepsilon}} \right\rceil + 1 > \frac{\sqrt{2}}{2} \sqrt{\frac{W}{\varepsilon}},$$
     where $W = b - a$, and the proofs of Lemma 5.1 (`main.tex:879`) and Lemma 5.3 (`main.tex:937`) subsequently invoke $\frac{W}{2 N^2} > \varepsilon$. However, $N > \frac{\sqrt{2}}{2}\sqrt{W/\varepsilon}$ implies $N^2 > \frac{W}{2\varepsilon}$, i.e. $\frac{W}{2 N^2} < \varepsilon$ (the reverse inequality). Consequently, with $N$ defined by Equation (17), the lower bounds in Section 5.1 (Lemma 5.1, Theorem 5.2) and Section 5.2 (Lemma 5.3, Theorem 5.4) do not hold as stated.
   - **Counterexamples**: In `Papers/arxiv_2309_10666/ErrataCounterexamples.lean`, at $a = 0$, $b = 1$ ($W = 1$), and $\varepsilon = 1/4$, Equation (17) evaluates to $N = \lceil \sqrt{2} \rceil + 1 = 3$ (`natCeil_defN_counterexample`). Both the discrete law `erratum1DiscreteMeas` (`erratum1_discrete_counterexample`) and the atomless continuous law `erratum1ContinuousMeas` (`erratum1_continuous_counterexample`) satisfy all standing assumptions of the paper (`IsProbabilityMeasure`, `Integrable id`, `HasPosCellProb`) and achieve $e_{X, \tilde{X}} \le 1/4 = \varepsilon$ on a single-interval partition ($n = 1$), giving a counterexample to both $|\mathcal{I}| > N$ ($1 \not> 3$) and $|\mathcal{I}| > N / 2$ ($1 \not> 3 / 2$).
   - **Formalized statement**: In `Papers/arxiv_2309_10666/LowerBounds.lean`, `discreteLower_intervalError_gt`, `discreteLower_breakpoints_ge`, `continuousLower_intervalError_gt`, and `continuousLower_breakpoints_gt_half` assume $2 \le N$ and $\varepsilon < \frac{b - a}{2 N^2}$ (equivalently $N < \frac{\sqrt{2}}{2}\sqrt{W/\varepsilon}$, e.g. $N = \lceil \frac{\sqrt{2}}{2}\sqrt{W/\varepsilon} \rceil - 1$ when $W > 2\varepsilon$).

2. **Strict versus non-strict inequality in Section 5.1, Theorem 5.2 (`main.tex:884-895`)**:
   - **Note**: Even when $2 \le N$ and $\varepsilon < \frac{b - a}{2 N^2}$ hold, Theorem 5.2 in Section 5.1 (`main.tex:887`) states the strict inequality $|\mathcal{I}| > N$ (where the proof line `main.tex:893` writes $1 = \sum_{I \in \mathcal{I}} P(X \in I) < |\mathcal{I}| / N$, using $P(X \in I) \le 1/N$ for each cell, which yields a non-strict sum bound). When $\mathcal{I}$ places one breakpoint at each of the $N$ support points $x_1, \dots, x_N$ ($n = N$), every inner cell contains a single atom so $e_{X, \tilde{X}} = 0 \le \varepsilon$.
   - **Counterexample**: In `Papers/arxiv_2309_10666/ErrataCounterexamples.lean`, `erratum2_discrete_strict_ineq_counterexample` takes $a = 0$, $b = 1$, $N = 2$, and $\varepsilon = 1/16 < 1/8 = W / (2 N^2)$ on the discrete law `erratum2DiscreteMeas` (which satisfies `HasPosCellProb` on `twoIntervalPartition 0 (1 / 2) 1`) and verifies $e_{X, \tilde{X}} = 0 \le 1/16$ with $n = N = 2$.
   - **Formalized statement**: `discreteLower_breakpoints_ge` in `Papers/arxiv_2309_10666/LowerBounds.lean` proves the sharp bound $N \le n$.

## Source & Attribution

- **Title**: *Precomputable Trade-off Between Error and Breakpoints in Piecewise Linearization for First-Order Loss Functions*
- **Author(s)**: Yotaro Takazawa
- **Copyright**: Copyright © 2023 Yotaro Takazawa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.10666 (`arXiv:2309.10666`); arXiv math.OC (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable mathematical definition, proposition, lemma, theorem, corollary, and proof in `arXiv:2309.10666` (Sections 1–5 and Appendix A; Section 6 reports empirical Python/SciPy benchmarks) is formalized in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no conditional conjecture hypotheses. Two statement discrepancies in Section 5 (`main.tex:837, 879, 887, 937`) are documented with compiling counterexamples in `## Formalization Notes` and `ErrataCounterexamples.lean`, and proved in sharp amended form in `LowerBounds.lean`.

All declarations live inside `namespace Papers.arxiv_2309_10666`:

1. **General Loss Reduction & Piecewise Linear Approximation (Section 3.1, Appendix A.1)**:
   - `generalLoss_eq_affine_add_expectedMin` and `generalMaxLoss_eq_affine_sub_expectedMin` (Theorem A.4 and Equation (1)) reduce general two-piece affine min-loss and max-loss functions $\ell_X(s)$ to an affine term plus $f_X(s) = \mathbb{E}[\min(s, X)]$.
   - `concaveOn_expectedMin` (Lemma A.1), `continuous_expectedMin`, and `expectedMin_eq_integral_sub_callPriceMeasure` establish concavity and continuity of $f_X$ and relate it to `ProbabilityTheory.callPriceMeasure`.
   - `strictMono_cellMean_fullInterval`, `expectedMin_inducedMeasure_eq_affine_on_Ioc`, and `continuous_expectedMin_inducedMeasure` (Proposition 3.2) prove that the induced discrete distribution $\tilde{X}$ generates a continuous piecewise linear function $f_{\tilde{X}}$ with $n$ breakpoints $\mu_1 < \dots < \mu_n$ on $(a, b]$.
2. **Exact Error Formulas & Quarter-Width Bounds (Sections 3.2–3.3, Appendix A)**:
   - `expectedMin_inducedMeasure_sub_expectedMin_on_innerInterval`, `partitionCellError_eq_intervalError`, and `partitionCellError_eq_prob_mul_oneBreakMax` establish Lemma 3.4.
   - `oneBreakError_max_eq` and `oneBreakError_le_quarter` prove Lemma 3.8 and Theorem 3.9.
   - `intervalError_eq_and_le_quarter`, `oneBreak_cond_max_le_quarter`, `approxError_eq_max_intervalError`, and `approxError_le_max_quarter` prove Lemma 3.5, Theorem 3.6, and Corollary 3.7.
   - `barnett_dragomir_mean_midpoint_bound` and `intervalError_mono` formalize Remark 3.10 and Lemma A.2.
3. **Partition Algorithms, Optimality & Breakpoint Upper Bounds (Section 4)**:
   - `approxError_le_of_algorithmOutput_boundExact`, `approxError_le_of_algorithmOutput_boundQuarter`, and `approxError_le_two_mul_of_algorithmOutput_boundEighth` establish Theorem 4.1 ($e_{X, \tilde{X}} \le \varepsilon$ for $B_{\mathrm{exact}}, B_{1/4}$ and $e_{X, \tilde{X}} \le 2\varepsilon$ for $B_{1/8}$).
   - `algorithmOutput_boundExact_optimal` proves Theorem 4.2: Algorithm $B_{\mathrm{exact}}$ minimizes the number of intervals among all $\varepsilon$-feasible partitions with endpoints in the support $S$.
   - `continuous_breakpoints_le_boundQuarter`, `continuous_breakpoints_le_boundEighth`, and `continuous_breakpoints_le_boundExact` prove Theorem 4.3 for atomless continuous distributions, alongside constructive termination theorems (`exists_algorithmOutput_boundQuarter_of_noAtoms`, `exists_algorithmOutput_boundEighth_of_noAtoms`, `exists_algorithmOutput_boundExact_of_noAtoms`).
   - `discrete_breakpoints_le_boundQuarter`, `discrete_breakpoints_le_boundEighth`, and `discrete_breakpoints_le_boundExact` prove Theorem 4.4 for discrete distributions, alongside constructive termination (`exists_discreteAlgorithmOutput_boundExact`, `exists_discreteAlgorithmOutput_boundQuarter`, `exists_discreteAlgorithmOutput_boundEighth`).
4. **Lower Bounds & Section 5 Repairs (Section 5)**:
   - `discreteLower_intervalError_gt`, `discreteLower_breakpoints_ge`, `continuousLower_intervalError_gt`, and `continuousLower_breakpoints_gt_half` prove the repaired discrete (Lemma 5.1, Theorem 5.2: $n \ge N$) and continuous (Lemma 5.3, Theorem 5.4: $n > N / 2$) breakpoint lower bounds under $2 \le N$ and $\varepsilon < (b - a) / (2 N^2)$.

## Module Map

- `Papers/arxiv_2309_10666/Defs.lean`: core definitions (`partExpectation`, `expectedMin`, `generalLoss`, `generalMaxLoss`, `IntervalPartition`, `HasPosCellProb`, `cellMean`, `condIntervalMeasure`, `inducedMeasure`, `partitionCellError`, `intervalError`, `approxError`, `oneBreakError`, `boundExact`, `boundQuarter`, `boundEighth`).
- `Papers/arxiv_2309_10666/GeneralLoss.lean`: general affine loss reduction (Appendix A.1, Theorem A.4), concavity of $f_X$ (Lemma A.1), and continuous piecewise linearity of $f_{\tilde{X}}$ (Proposition 3.2).
- `Papers/arxiv_2309_10666/ErrorBounds.lean`: exact cell error formulas (Lemma 3.4, Lemma 3.5, Theorem 3.6, Corollary 3.7), quarter-width upper bounds (Lemma 3.8, Theorem 3.9), Barnett–Dragomir midpoint bound (Remark 3.10), and inclusion monotonicity (Lemma A.2).
- `Papers/arxiv_2309_10666/PartitionAlgorithm.lean`: Algorithm 1 specification, uniform error bounds (Theorem 4.1), global optimality of $B_{\mathrm{exact}}$ (Theorem 4.2), and AM-GM step-product counting lemma.
- `Papers/arxiv_2309_10666/ContinuousBounds.lean`: continuous breakpoint upper bounds for $B_{1/4}$ and $B_{1/8}$ (Theorem 4.3) and constructive termination on atomless measures.
- `Papers/arxiv_2309_10666/ExactAlgorithm.lean`: continuity of $y \mapsto B_{\mathrm{exact}}(u, y)$, constructive termination of Algorithm $B_{\mathrm{exact}}$, and the $B_{\mathrm{exact}}$ continuous breakpoint bound.
- `Papers/arxiv_2309_10666/DiscreteBounds.lean`: discrete support specification, constructive termination with single-atom fallback, and discrete breakpoint upper bounds (Theorem 4.4).
- `Papers/arxiv_2309_10666/LowerBounds.lean`: discrete and continuous lower-bound constructions and repaired breakpoint lower bounds (Section 5: Lemma 5.1, Theorem 5.2, Lemma 5.3, Theorem 5.4).
- `Papers/arxiv_2309_10666/ErrataCounterexamples.lean`: compiling counterexamples for the two Section 5 statement discrepancies.
- `Papers/arxiv_2309_10666.lean`: top-level umbrella module re-exporting all submodules.
