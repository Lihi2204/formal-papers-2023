# Applications of Littlestone Dimension to Query Learning and to Compression

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical clarifications and formalization notes encountered when formalizing Hunter Chase, James Freitag, and Lev Reyzin, *Applications of Littlestone dimension to query learning and to compression* (`arXiv:2310.04812v1`).

### 1. Positive-Drop Probability Step in the Proofs of Theorems 2.10 and 3.1 (`main.tex` lines 242 and 270)

- **Source text**: In the proof of Theorem 2.10 (`main.tex`, line 242), the text states:
  > *"The expected drop in the Littlestone dimension of the concept class induced by any query before the algorithm terminates is at least $1/2$ by Theorem 2.9; so the probability that the drop in the Littlestone dimension is positive is at least $1/2$ for any given query."*
  The same lower bound of $1/2$ on the single-step positive-drop probability is invoked in the proof of Theorem 3.1 (`main.tex`, line 270).
- **Mathematical note**: Since $u(B, a) = \mathrm{Ldim}(\mathcal{C}) - \mathrm{Ldim}(\mathcal{C}_{a = B(a)})$ takes integer values in $\{0, 1, \dots, \mathrm{Ldim}(\mathcal{C})\}$ and can exceed $1$ when $\mathrm{Ldim}(\mathcal{C}) \ge 2$, the condition $\mathbb{E}_{a \sim \mu|_{\Delta(A, B)}}[u(B, a)] \ge 1/2$ implies by Markov's inequality the sharp lower bound
  $$\mathbb{P}_{a \sim \mu|_{\Delta(A, B)}}(u(B, a) \ge 1) \ge \frac{1}{2\,\mathrm{Ldim}(\mathcal{C})}$$
  (`one_div_two_mul_littlestoneDim_le_posDropProb` in `Papers/arxiv_2310_04812/RandomEQ.lean`), which equals $1/2$ when $\mathrm{Ldim}(\mathcal{C}) = 1$ (`half_le_posDropProb_of_littlestoneDim_eq_one`) but can be strictly smaller than $1/2$ when $\mathrm{Ldim}(\mathcal{C}) \ge 2$.
- **Compiling counterexample**: Theorem `exists_littlestoneDim_two_posDropProb_lt_half` in `Papers/arxiv_2310_04812/RandomEQ.lean` constructs a $5$-concept class $\mathcal{C} \subseteq \mathrm{Bool}^{\mathrm{Fin}\,4}$ with $\mathrm{Ldim}(\mathcal{C}) = 2$, the strictly positive probability distribution $\mu = (3/8, 3/8, 1/16, 3/16)$ on $\mathrm{Fin}\,4$, and distinct concepts $A = (0, 0, 0, 1)$ and $B = (0, 0, 1, 0)$ in $\mathcal{C}$ such that $\mathrm{queryRank}(\mathcal{C}, \mu, A) \ge 1/2$ and $d_{\mathcal{C}}(A, B) = 1/2$, while $\Delta(A, B) = \{2, 3\}$ has drops $u(B, 2) = 2$ and $u(B, 3) = 0$, so
  $$\mathbb{P}_{a \sim \mu|_{\Delta(A, B)}}(u(B, a) \ge 1) = \frac{1/16}{1/16 + 3/16} = \frac{1}{4} < \frac{1}{2}.$$
- **Resolution in the main theorems**: Both Theorem 2.10 and Theorem 3.1 remain valid as stated:
  - Theorem 2.10 (`expectedThicketQueries_le_two_mul_littlestoneDim` in `Papers/arxiv_2310_04812/RandomEQ.lean`) is proved directly by strong induction on $|\mathcal{C}|$ from $\mathbb{E}_{a \sim \mu|_{\Delta(A, \mathrm{target})}}[u(\mathrm{target}, a)] \ge 1/2$ via linearity of expectation, yielding $T(\mathcal{C}) \le 2\,\mathrm{Ldim}(\mathcal{C})$.
  - Theorem 3.1 (`exists_multiStage_expectedQueries_le` and `exists_multiStage_expectedQueries_le_of_countable` in `Papers/arxiv_2310_04812/RandomTargetEQ.lean`) applies Markov's inequality directly to Theorem 2.10 on each finite stage class $\mathcal{C}_{< N_k}$ with step budget $B = 4d + 1$, giving stage failure probability $\le 1/2$ and total expected query count $\le 16d + 4 = O(d)$.

### 2. Tuple Encoding for $0$-Step and $1$-Step Halting in Theorem 4.4 (`main.tex` line 424)

- **Source text**: In the proof of Theorem 4.4 (`\label{JLbound}`, `main.tex`, line 424), when the greedy algorithm terminates at step $1$ (recording a $1$-element tuple $(c)$) or at step $0$ (recording the empty tuple, encoded as $(c, \dots, c)$ for some $c \in F$), the reconstruction functions $\rho_0$ and $\rho_1$ are adjusted on constant tuples $(c, \dots, c)$.
- **Formalization note**: When $c \in F$ depends on the input domain $F \subseteq X$, $\rho_0$ and $\rho_1$ must work uniformly for every $c \in X$. In `jlReconstructAt` (`Papers/arxiv_2310_04812/Compression.lean`, using `ProbabilityTheory.CompressionScheme` from `PaperLib/Probability/Decision/OnlineRegret/SampleCompression.lean`), on a constant tuple $(c, \dots, c)$, $\rho_0$ outputs $f_{\mathcal{C}}$ when $\mathrm{Ldim}(\mathcal{C}_{(c, 0)}) = d$ (in which case $f$ could not have taken step $(c, 0)$ and must already be exceptional for $\mathcal{C}$) and outputs $f_{\mathcal{C}_{(c, 0)}}$ otherwise; symmetrically, $\rho_1$ outputs $f_{\mathcal{C}}$ when $\mathrm{Ldim}(\mathcal{C}_{(c, 1)}) = d$ and $f_{\mathcal{C}_{(c, 1)}}$ otherwise (`exists_compressionScheme_card_le_succ`, requiring no `[Nonempty X]` assumption).

### 3. Indexing and Partial-Sum Conventions in Section 3 (`main.tex` lines 252 and 266)

- **Subinterval indexing (`main.tex`, line 252)**: The countable family of disjoint open subintervals of $(0, 1)$ is written as $\{(1/(n+1), 1/n) \mid n \in \mathbb{N}\}$ (corresponding to positive integers $n \ge 1$). In Lean, where $\mathbb{N} = \{0, 1, 2, \dots\}$, this family is indexed cleanly as $I_n = (1/(n+2), 1/(n+1))$ for $n \in \mathbb{N}$ (`unitSubinterval` in `Papers/arxiv_2310_04812/RandomTargetEQ.lean`).
- **Prefix probability sum (`main.tex`, line 266)**: The proof of Theorem 3.1 writes $\sum_{i=1}^\infty P(C_i) \ge 1 - \epsilon_k$ for the finite truncation threshold $N_k$; in `exists_prefix_prob_ge` (`Papers/arxiv_2310_04812/RandomTargetEQ.lean`), this is stated with the intended finite partial sum $\sum_{i < N_k} \tau(i) \ge 1 - \epsilon_k$.

## Source & Attribution

- **Title**: *Applications of Littlestone dimension to query learning and to compression*
- **Author(s)**: Hunter Chase, James Freitag, Lev Reyzin
- **Copyright**: Copyright © 2023 Hunter Chase, James Freitag, Lev Reyzin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.04812 (`arXiv:2310.04812v1`); arXiv cs.LG (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, lemmas, facts, and theorems across Sections 2, 3, and 4 of `arXiv:2310.04812v1` in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Thicket Query Graph and Query Rank Lower Bound (Section 2)**:
   - Restricted concept classes $\mathcal{C}_{\bar{x} = \bar{i}}$ and $\mathcal{C}_{a = b}$, Littlestone dimension drop $u(A, a) = \mathrm{Ldim}(\mathcal{C}) - \mathrm{Ldim}(\mathcal{C}_{a = A(a)})$, and the complementary drop inequality $u(A, a) + u(B, a) \ge 1$ whenever $A(a) \neq B(a)$.
   - The loopless thicket query graph $G_{TQ}(\mathcal{C}, \mu)$ as a `WeightedDigraph` (`thicketQueryGraph`), edge weights $d(A, B)$ (`thicketWeight`), extended-real query rank $\inf_{B \in \mathcal{C} \setminus \{A\}} d(A, B) \in \mathrm{WithTop}\,\mathbb{R}$ (`queryRank`, shown strictly greater than $1$ on a `Fin 4` witness `exists_queryRank_gt_one`), opposing-edge inequality $d(A, B) + d(B, A) \ge 1$, partition-cell decomposition of $\Delta(A_i, A_{i+1})$, absence of deficient (degenerate) $l$-cycles for all $l \ge 2$, and existence of a concept $A \in \mathcal{C}$ with query rank at least $1 / 2$.
2. **Thicket Max-Min Equivalence Query Algorithm (Subsection 2.1)**:
   - Expected query complexity $T(\mathcal{C})$ of the thicket max-min learner selecting $A \in \arg\max_{A \in \mathcal{C}} \mathrm{queryRank}(A)$, proving $T(\mathcal{C}) \le 2\,\mathrm{Ldim}(\mathcal{C})$ (Theorem 2.10), alongside the sharp Markov lower bound $\frac{1}{2\,\mathrm{Ldim}(\mathcal{C})}$ on positive-drop probability and an explicit `Fin 4` counterexample showing that single-step positive-drop probability can be $1/4 < 1/2$ when $\mathrm{Ldim}(\mathcal{C}) = 2$.
3. **Equivalence Queries with Random Counterexamples and Random Targets (Section 3)**:
   - The countable disjoint open subinterval class $\{(1/(n+2), 1/(n+1)) \mid n \in \mathbb{N}\}$ of Littlestone dimension $1$ on $((0, 1), \mathrm{unitIntervalLebesgue})$, proving both single-step counterexample skew (`guessedIntervalCounterexampleProb_eq_measure_div`) and the multi-round adaptive proper-learner lower bound (`exists_target_intervalExpectedWrongQueries_gt`): for any measurable adaptive proper learner and any real bound $B$, there exists a target interval whose expected wrong-query count strictly exceeds $B$.
   - The measure-space thicket query graph (`measThicketQueryGraph`), Bochner set-integral equality (`measThicketWeight_eq_setIntegral_div`), extended-real `measQueryRank`, and sequential multi-stage execution of the budgeted thicket max-min learner on finite prefixes covering $1 - 2^{-(k+1)}$ of the target distribution $\tau$, proving an expected query bound of $16 d + 4 = O(d)$ over both $\tau$ and $\mu$ for both enumerated countable classes (`exists_multiStage_expectedQueries_le`) and un-enumerated `Countable` classes with `PMF C` (`exists_multiStage_expectedQueries_le_of_countable`, Theorem 3.1).
4. **Extended $d$-Compression Schemes for Littlestone Classes (Section 4)**:
   - Reusable finite partial concepts (`ProbabilityTheory.FinPartialConcept`), finite restrictions (`ProbabilityTheory.finRestrictions`), and extended $d$-compression schemes (`ProbabilityTheory.CompressionScheme`, `ProbabilityTheory.HasCompression`, `ProbabilityTheory.HasBoundedCompression`) in `PaperLib.Probability.Decision.OnlineRegret.SampleCompression`.
   - Concept slices, exceptional partial concepts, the canonical partial extension $f_{\mathcal{C}}$, and the greedy compression algorithm constructing an extended $d$-compression scheme with at most $d + 1$ reconstruction functions for every concept class of Littlestone dimension $d$ (Theorem 4.4, without assuming `[Nonempty X]`).

## Module Structure & Source Correspondence

| Paper Item (`main.tex`) | Module | Lean Declaration(s) |
|:--- |:--- |:--- |
| Definition 2.1 (lines 151–154) | `Papers/arxiv_2310_04812/ThicketGraph.lean` | `restrictTuple`, `restrictPoint`, `dimDrop` |
| Lemma 2.2 (`\label{ulemma}`, lines 156–158) | `Papers/arxiv_2310_04812/ThicketGraph.lean` | `one_le_dimDrop_add_dimDrop`, `one_le_dimDrop_add_dimDrop_of_finite` |
| Definition 2.3 (lines 161–163) | `Papers/arxiv_2310_04812/ThicketGraph.lean` | `thicketWeight`, `thicketQueryGraph` |
| Definition 2.4 (lines 165–167) | `Papers/arxiv_2310_04812/ThicketGraph.lean` | `queryRank`, `exists_queryRank_gt_one` |
| Lemma 2.5 (`\label{Lem13}`, lines 170–171) | `Papers/arxiv_2310_04812/ThicketGraph.lean` | `one_le_thicketWeight_add` |
| Definition 2.6 (lines 182–184) | `Papers/arxiv_2310_04812/ThicketGraph.lean` | `IsDeficientCycle`, `IsDegenerateCycle`, `IsDeficientGraphCycle` |
| Theorem 2.7 (`\label{nocycles}`, lines 194–195) | `Papers/arxiv_2310_04812/ThicketGraph.lean` | `not_isDeficientCycle_thicketWeight`, `not_isDeficientGraphCycle_thicketQueryGraph` |
| Fact 2.8 (`\label{usefulfact}`, lines 208–209) | `Papers/arxiv_2310_04812/ThicketGraph.lean` | `partitionCell`, `conceptSymmDiff_eq_biUnion_partitionCell`, `disjoint_partitionCell_of_ne` |
| Theorem 2.9 (`\label{qrlowbound}`, lines 227–228) | `Papers/arxiv_2310_04812/ThicketGraph.lean` | `exists_half_le_queryRank`, `exists_fin3_nontrivial_queryRank_witness` |
| Subsection 2.1 & Theorem 2.10 (lines 236–242) | `Papers/arxiv_2310_04812/RandomEQ.lean` | `thicketMaxMinQuery`, `expectedThicketQueries`, `expectedTotalThicketQueries`, `expectedThicketQueries_le_two_mul_littlestoneDim`, `expectedTotalThicketQueries_le` |
| Positive-drop probability note (line 242) | `Papers/arxiv_2310_04812/RandomEQ.lean` | `posDropProb`, `one_div_two_mul_littlestoneDim_le_posDropProb`, `exists_littlestoneDim_two_posDropProb_lt_half` |
| Disjoint interval example (lines 252–255) | `Papers/arxiv_2310_04812/RandomTargetEQ.lean` | `unitSubinterval`, `intervalConceptClass`, `littlestoneDim_intervalConceptClass`, `unitIntervalLebesgue`, `guessedIntervalCounterexampleProb_eq_measure_div`, `exists_threshold_guessedIntervalCounterexampleProb_gt`, `survivingProbENN`, `survivingNegProbENN`, `intervalExpectedWrongQueries`, `tendsto_survivingNegProbENN`, `exists_threshold_intervalSurvivingNegProb_gt`, `exists_target_intervalExpectedWrongQueries_gt` |
| Measure-space thicket graph & budgeted learner (lines 259–273) | `Papers/arxiv_2310_04812/MeasureThicket.lean` | `measThicketWeight`, `measThicketWeight_eq_setIntegral_div`, `measThicketQueryGraph`, `measQueryRank`, `not_isDeficientCycle_measThicketWeight`, `not_isDeficientGraphCycle_measThicketQueryGraph`, `exists_half_le_measQueryRank`, `measThicketMaxMinQuery`, `measExpectedThicketQueries_le_two_mul_littlestoneDim`, `measTruncatedThicketQueries`, `measTruncatedThicketFailProb_le_half` |
| Theorem 3.1 (lines 259–283) | `Papers/arxiv_2310_04812/RandomTargetEQ.lean` | `stageEpsilon`, `exists_prefix_prob_ge`, `sum_choose_half_pow_le`, `measMultiStageExpectedQueries`, `measMultiStageTargetQueries`, `exists_multiStage_expectedQueries_le`, `exists_multiStage_expectedQueries_le_of_countable`, `exists_countable_randomTarget_witness` |
| Definition 4.1 (lines 329–340) | `PaperLib/Probability/Decision/OnlineRegret/SampleCompression.lean` | `ProbabilityTheory.FinPartialConcept`, `ProbabilityTheory.finRestrictions`, `ProbabilityTheory.restrictConcept`, `ProbabilityTheory.CompressionScheme`, `ProbabilityTheory.HasCompression`, `ProbabilityTheory.HasBoundedCompression` |
| Definition 4.2 (lines 352–358) | `Papers/arxiv_2310_04812/Compression.lean` | `conceptSlice`, `IsExceptionalFor`, `eq_of_isExceptionalFor` |
| Definition 4.3 (lines 367–376) | `Papers/arxiv_2310_04812/Compression.lean` | `canonicalPartial`, `canonicalTotal`, `canonicalPartial_eq_some_of_isExceptionalFor` |
| Theorem 4.4 (`\label{JLbound}`, lines 379–426) | `Papers/arxiv_2310_04812/Compression.lean` | `multiSlice`, `exists_compressionScheme_card_le_succ`, `hasBoundedCompression_littlestoneDim`, `hasCompression_littlestoneDim`, `exists_nontrivial_compressionScheme_dim_two` |
