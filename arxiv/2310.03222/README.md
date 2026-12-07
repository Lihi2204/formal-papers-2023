# The Bright Side of Simple Heuristics for the TSP (`arXiv:2310.03222v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *"The Bright Side of Simple Heuristics for the TSP"* by Alan Frieze and Wesley Pegden (`arXiv:2310.03222v1`, *The Electronic Journal of Combinatorics* 31(4), P4.2, 2024).

## Formalization Notes

The notes below record three hypotheses that are used in the proofs or surrounding text of Alan Frieze and Wesley Pegden, *"The Bright Side of Simple Heuristics for the TSP"* (`arXiv:2310.03222v1`, `main.tex`), or in the cited reference of Warnke (2016), but omitted from the literal display of the corresponding theorem environments. Each item is paired with a counterexample proved under standard Lean axioms in [`Errata.lean`](Papers/arxiv_2310_03222/Errata.lean) and the amended theorem statement.

---

### 1. Dominance Condition $\forall k,\; c_k \le d_k$ in Warnke's Typical Bounded Differences Inequality

- **Source location**: `main.tex:194-205` (`\label{Wcon}`, Theorem 3 in `arXiv:2310.03222v1`), restating Lutz Warnke, *"On the method of typical bounded differences"*, *Combinatorics, Probability and Computing* 25(2) (2016), Theorem 2, p. 272.
- **Note**: Warnke (2016, Theorem 2, p. 272) assumes $0 < c_k \le d_k$ so that the typical coordinate step bound $c_k$ does not exceed the worst-case bound $d_k$. The restatement in `main.tex:194-205` omits $c_k \le d_k$. When $\Gamma = \prod_{j \in [N]} \Lambda_j$ has full probability ($\Pr(X \notin \Gamma) = 0$) and $d_k = 0 < c_k$, choosing $\gamma_k \in (0, 1)$ close to $1$ makes $(c_k + \gamma_k (d_k - c_k))^2 = c_k^2 (1 - \gamma_k)^2$ arbitrarily small while the bad-event term $\Pr(X \notin \Gamma) \sum_k \gamma_k^{-1}$ vanishes, making the right-hand side strictly smaller than $\Pr(\lvert f(X) - \mathbb{E}[f(X)] \rvert \ge t)$. In the paper's own application of Theorem 3 (`main.tex:206`), $c_k = \log^2 n$ and $d_k = n$, which satisfies $c_k \le d_k$ for all sufficiently large $n$.
- **Lean counterexample**: `Papers.arxiv_2310_03222.exists_counterexample_without_le` ([`Warnke.lean`](Papers/arxiv_2310_03222/Warnke.lean)) and `Papers.arxiv_2310_03222.counterexample_warnke_missing_c_le_d` ([`Errata.lean`](Papers/arxiv_2310_03222/Errata.lean)), taking $N = 1$, a fair Bernoulli variable on `Bool`, $\Gamma = \mathrm{Set.univ}$, $f(x) = 4 \cdot \mathbf{1}_{x_0 = \mathrm{true}}$, $c_0 = 4$, $d_0 = 0$, $\gamma_0 = 7/8$, and $t = 2$, for which $\Pr(\lvert f(X) - \mathbb{E}[f(X)] \rvert \ge 2) = 1 > 2 e^{-8} + 0$.
- **Amended Lean statements**: `Papers.arxiv_2310_03222.warnke_typical_bounded_differences_pi`, `Papers.arxiv_2310_03222.warnke_typical_bounded_differences`, and `Papers.arxiv_2310_03222.warnke_typical_bounded_differences_lower` ([`Warnke.lean`](Papers/arxiv_2310_03222/Warnke.lean)), adding `(hcd : ∀ k, c k ≤ d k)` (together with standard measurability and `0 ≤ t`).

---

### 2. Dimension Restriction $d > 1$ in the Nearest-Neighbor and Greedy Upper Bound

- **Source location**: `main.tex:172-174` (`\label{t.NN}`, Theorem 2 in `arXiv:2310.03222v1`).
- **Note**: The abstract (`main.tex:148`), introduction (`main.tex:156`), and closing geometric-series step of the proof (`main.tex:240, 243`, dividing by $2^{d - 1} - 1$) explicitly assume $d > 1$, whereas the formal statement of Theorem 2 (`main.tex:172-174`) omits $d > 1$. When $0 < d \le 1$, the exponent $1 - 1/d$ is nonpositive: for $d = 1/2$, $n^{1 - 1/d} = n^{-1} \to 0$ as $n \to \infty$, while every tour visiting at least two points at positive distance $\Delta_0$ has length at least $2 \Delta_0 > 0$.
- **Lean counterexample**: `Papers.arxiv_2310_03222.cantorQuarter_refutes_upper_bound` and `Papers.arxiv_2310_03222.counterexample_theorem2_missing_one_lt_d` ([`Errata.lean`](Papers/arxiv_2310_03222/Errata.lean)), constructing the compact base-$4$ Cantor ultrametric space `CantorQuarter` ($\operatorname{diam} = 1$) equipped with the fair Bernoulli product measure `cantorQuarterMeasure` (`IsProbabilityMeasure`, `IsDiamAhlforsRegular cantorQuarterMeasure (1 / 2)`, and `MeasureTheory.IsAhlforsRegular (1 / 2) cantorQuarterMeasure`), and exhibiting for every $C \in \mathbb{R}$ and $n_0 \in \mathbb{N}$ an $n \ge \max(n_0, 3)$ and an injective $n$-point configuration on which Nearest-Neighbor and Greedy tours exist and every cyclic tour has length $\ge 2 > C n^{1 - 1/(1/2)}$.
- **Amended Lean statements**: `Papers.arxiv_2310_03222.theorem2_heuristics_upper_bound` and `Papers.arxiv_2310_03222.theorem2_heuristics_upper_bound_ahlfors` ([`HeuristicsUpperBound.lean`](Papers/arxiv_2310_03222/HeuristicsUpperBound.lean)), including `(hd : 1 < d)`.

---

### 3. Finiteness of the Measure (`[IsFiniteMeasure μ]`) Under the Open-Ball Diameter Definition of Ahlfors Regularity

- **Source location**: `main.tex:160-164` (`\eqref{e.ahlfors}`) and `main.tex:172-174, 232-236` (`\label{t.NN}` and `\eqref{e.ballbound}` in `arXiv:2310.03222v1`).
- **Note**: Equation `\eqref{e.ahlfors}` (`main.tex:160-164`) defines $d$-Ahlfors regularity via open balls $C r^d \le \mu(B(p, r)) \le D r^d$ for $0 < r \le \operatorname{diam}(\mathcal{M})$, and Theorem 2 (`main.tex:172-174`) asks only that the bounded metric space $\mathcal{M}$ admit a $d$-Ahlfors regular measure (without requiring $\mu(\mathcal{M}) < \infty$). However, step `\eqref{e.ballbound}` (`main.tex:233-235`) bounds the size $\lvert \mathcal{B}_k \rvert$ of a pairwise-disjoint family of half-radius open balls using $\lvert \mathcal{B}_k \rvert \cdot C (\Delta / 2^{k + 1})^d \le \mu(\mathcal{M})$, which requires $\mu(\mathcal{M}) < \infty$. Because $B(p, \operatorname{diam}(\mathcal{M}))$ is an *open* ball, points at exact distance $\operatorname{diam}(\mathcal{M})$ from $p$ lie outside $B(p, \operatorname{diam}(\mathcal{M}))$, allowing infinitely many mutually unit-separated components inside a bounded space of diameter $1$. (By contrast, under Mathlib/`PaperLib`'s closed-ball `MeasureTheory.IsAhlforsRegular d μ`, metric boundedness automatically implies `IsFiniteMeasure μ` because $\mathcal{M} \subseteq \overline{B}(p, \operatorname{diam}(\mathcal{M}))$.)
- **Lean counterexample**: `Papers.arxiv_2310_03222.sheetedSquare_refutes_upper_bound` and `Papers.arxiv_2310_03222.counterexample_theorem2_missing_isFiniteMeasure` ([`Errata.lean`](Papers/arxiv_2310_03222/Errata.lean)), constructing the bounded second-countable Borel metric space `SheetedSquare` ($\mathbb{N} \times [0, 1/2]^2$ with distance $1$ across distinct sheets, so $\operatorname{diam}(\mathcal{M}) = 1$) equipped with counting-times-Lebesgue measure `sheetedMeasure` satisfying `IsDiamAhlforsRegular sheetedMeasure 2` ($d = 2 > 1$) and `¬ IsFiniteMeasure sheetedMeasure`. Placing $n$ distinct points on distinct sheets forces every tour to have length $n > C \sqrt{n}$ for large $n$.
- **Amended Lean statements**: `Papers.arxiv_2310_03222.theorem2_heuristics_upper_bound` ([`HeuristicsUpperBound.lean`](Papers/arxiv_2310_03222/HeuristicsUpperBound.lean)), adding `[IsFiniteMeasure μ]` on `IsDiamAhlforsRegular μ d`, alongside `Papers.arxiv_2310_03222.theorem2_heuristics_upper_bound_ahlfors` on canonical `[MeasureTheory.IsAhlforsRegular d μ]` (where `IsFiniteMeasure μ` is derived automatically from `Bornology.IsBounded (Set.univ : Set M)`).

## Source & Attribution

- **Title**: *The Bright Side of Simple Heuristics for the TSP*
- **Author(s)**: Alan Frieze, Wesley Pegden
- **Copyright**: Copyright © 2024 Alan Frieze, Wesley Pegden (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.03222 (`arXiv:2310.03222v1`); DOI: https://doi.org/10.37236/12651; *The Electronic Journal of Combinatorics* 31(4), P4.2 (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, main theorems, statement-discrepancy counterexamples, and Euclidean unit-square instantiations in `Papers.arxiv_2310_03222` are formalized **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external megatheorem axioms:

- **Optimal TSP lower bound on $d$-Ahlfors regular spaces** (`\label{t.lb}`, `main.tex:167-169, 184-211`): proved on both the paper's open-ball diameter-range predicate `IsDiamAhlforsRegular μ d` (`theorem1_optimal_tour_lower_bound`) and canonical `MeasureTheory.IsAhlforsRegular d μ` (`theorem1_optimal_tour_lower_bound_ahlfors`), bounding optimal tour length `ProbabilityTheory.euclideanTourLength` below by $C n^{1 - 1/d}$ eventually almost surely for i.i.d. samples.
- **Warnke's typical bounded differences inequality** (`\label{Wcon}`, `main.tex:194-205`): proved from first principles (`warnke_typical_bounded_differences_pi`, `warnke_typical_bounded_differences`, `warnke_typical_bounded_differences_lower`) via stopped coordinate-splicing martingales and Hoeffding moment-generating function bounds, including the dominance condition $\forall k,\; c_k \le d_k$ from Warnke (2016, Theorem 2) documented in `## Formalization Notes`.
- **Nearest-Neighbor and Greedy heuristic upper bounds** (`\label{t.NN}`, `main.tex:172-174, 212-248`): proved on both `IsDiamAhlforsRegular μ d` with `1 < d` and `[IsFiniteMeasure μ]` (`theorem2_heuristics_upper_bound`) and canonical `MeasureTheory.IsAhlforsRegular d μ` with `1 < d` (`theorem2_heuristics_upper_bound_ahlfors`, where finiteness of $\mu$ follows automatically from metric boundedness), establishing both universal $O(n^{1 - 1/d})$ bounds and tour existence for Nearest-Neighbor and Greedy executions. See `## Formalization Notes` for counterexamples when $d \le 1$ or $\mu(\mathcal{M}) = \infty$.
- **Constant-factor approximation on $\Omega(\sqrt{n})$ and random unit-square instances** (`main.tex:148, 154`): `UnitSquare.lean` establishes $2$-Ahlfors regularity of $[0, 1]^2$ (`UnitSquare`), proves constant-factor heuristic optimality whenever the optimal tour has length $\Omega(n^{1 - 1/d})$ (`heuristics_constant_factor_of_optimal_ge`, `unitSquare_constant_factor_of_optimal_ge`), and instantiates both main theorems simultaneously on the canonical countable i.i.d. uniform sequence on $[0, 1]^2$ (`unitSquare_typical_constant_factor_approx`).

## Canonical Carriers Reused

| Mathematical object | Canonical upstream carrier |
|:--- |:--- |
| Cyclic tour length & optimal TSP tour length | `ProbabilityTheory.cycleTourLength`, `ProbabilityTheory.euclideanTourLength` (`PaperLib.Probability.StochasticGeometry.EuclideanTour.Basic`) |
| Graph-theoretic Hamiltonian cycles & prefix graphs | `SimpleGraph`, `SimpleGraph.Walk.IsHamiltonianCycle` (`Mathlib.Combinatorics.SimpleGraph.Hamiltonian`) |
| Ahlfors-regular Borel measures & open-ball packing | `MeasureTheory.IsAhlforsRegular`, `MeasureTheory.IsOpenBallAhlforsRegularWith` (`PaperLib.Analysis.MetricMeasure.AhlforsRegular`, `PaperLib.MeasureTheory.Geometric.VitaliPacking`) |
| Bounded differences, Hoeffding MGF & Borel–Cantelli | `ProbabilityTheory.HasBoundedDifferences`, `MeasureTheory.Measure.integral_exp_mul_sub_integral_le_of_abs_sub_le`, `ProbabilityTheory.measure_limsup_eq_zero_of_summable_measureReal` |
| Unit cube $[0, 1]^2$ & uniform Lebesgue measure | `EuclideanSpace.unitCube 2`, `EuclideanSpace.unitCubeMeasure 2` (`PaperLib.Probability.StochasticGeometry.EuclideanTour.Basic`) |

## Source-to-Module Mapping

| Source location (`arXiv:2310.03222v1`) | Module | Principal Lean declarations (`namespace Papers.arxiv_2310_03222`) |
|:--- |:--- |:--- |
| `\eqref{e.ahlfors}` (`main.tex:160-164`), tour & Nearest-Neighbor setup (`main.tex:154, 219-225`) | [`Defs.lean`](Papers/arxiv_2310_03222/Defs.lean) | `IsDiamAhlforsRegularWith`, `IsDiamAhlforsRegular`, `isDiamAhlforsRegular_iff_measureTheory_isAhlforsRegular`, `isHamiltonianCycle_of_perm`, `IsNearestNeighborTour`, `exists_isNearestNeighborTour`, `IsNearestNeighborTour.star_property` |
| Greedy TSP heuristic & property $(\star)$ (`main.tex:154, 219-225`) | [`Greedy.lean`](Papers/arxiv_2310_03222/Greedy.lean) | `greedyPrefixGraph`, `GreedyAvailable`, `greedyAvailable_iff_degree`, `IsGreedyExecution`, `IsGreedyTour`, `exists_isGreedyTour`, `IsGreedyTour.star_property` |
| Theorem 3 (`\label{Wcon}`, `main.tex:194-205`) | [`Warnke.lean`](Papers/arxiv_2310_03222/Warnke.lean) | `HasTypicalBoundedDifferences`, `warnke_typical_bounded_differences_pi`, `warnke_typical_bounded_differences`, `warnke_typical_bounded_differences_lower` |
| Theorem 1 (`\label{t.lb}`, `main.tex:167-169`, proof `184-211`) | [`LowerBound.lean`](Papers/arxiv_2310_03222/LowerBound.lean) | `isolatedEvent`, `isolatedIndicator`, `isolatedCount`, `cycleTourLength_ge_mul_isolatedCount`, `euclideanTourLength_ge_mul_isolatedCount`, `expectation_isolatedCount_ge`, `badBallClusterSet`, `measureReal_badBallClusterSet_le`, `hasTypicalBoundedDifferences_isolatedCount`, `theorem1_optimal_tour_lower_bound`, `theorem1_optimal_tour_lower_bound_ahlfors` |
| Theorem 2 (`\label{t.NN}`, `main.tex:172-174`, proof `212-248` & `\eqref{e.ballbound}` `233-235`) | [`HeuristicsUpperBound.lean`](Papers/arxiv_2310_03222/HeuristicsUpperBound.lean) | `IsStarBallFamily`, `dyadicShell`, `pairwiseDisjoint_half_balls_dyadicShell`, `card_dyadicShell_le`, `sum_radii_le_of_isStarBallFamily`, `theorem2_heuristics_upper_bound`, `theorem2_heuristics_upper_bound_ahlfors` |
| Statement-discrepancy counterexamples (`main.tex:172-174, 194-205`) | [`Errata.lean`](Papers/arxiv_2310_03222/Errata.lean) | `counterexample_warnke_missing_c_le_d`, `CantorQuarter`, `counterexample_theorem2_missing_one_lt_d`, `SheetedSquare`, `counterexample_theorem2_missing_isFiniteMeasure` |
| $[0, 1]^2$ Ahlfors regularity & constant-factor approximation (`main.tex:148, 154, 160-174`) | [`UnitSquare.lean`](Papers/arxiv_2310_03222/UnitSquare.lean) | `UnitSquare`, `unitSquareMeasure`, `unitSquare_isDiamAhlforsRegular`, `instIsAhlforsRegularUnitSquare`, `heuristics_constant_factor_of_optimal_ge`, `unitSquare_constant_factor_of_optimal_ge`, `unitSquare_typical_constant_factor_approx` |
