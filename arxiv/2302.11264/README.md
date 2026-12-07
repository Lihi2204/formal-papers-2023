# Approximation Ineffectiveness of a Tour-Untangling Heuristic

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the worst-case and average-case approximation ratio bounds for the X-opt
tour-untangling heuristic on the Euclidean Traveling Salesperson Problem.

## Formalization Notes

The notes below record four minor mathematical discrepancies identified in the proofs of Section 3 of
Bodo Manthey and Jesse van Rhijn, *"Approximation Ineffectiveness of a Tour-Untangling Heuristic"*
(`arXiv:2302.11264v3`, `main.tex`), together with compiling Lean 4
counterexamples and amended formulations in `Papers/arxiv_2302_11264/PotentialCounterexample.lean`,
`Papers/arxiv_2302_11264/AverageCaseLemmas.lean`, and `Papers/arxiv_2302_11264/AverageCase.lean`.
None of the main theorem statements of the preprint are affected.

---

### 1. Central Distance $d(x, u)$ in the Seven-Point Non-Monotonicity Construction

- **Source location**: `main.tex`, Section 3 (`Average Case`, proof
  of Theorem 3.1, lines 473, 483, and 547–548, `arXiv:2302.11264v3`).
- **Note**: In the 7-point construction consisting of an equilateral triangle $abc$ of side
  length $1$ with centroid $x$, and three outer points $u, v, w$ placed at distance $L \gg 1$ from
  $b, c, a$ with small interior angle $\angle cub = \angle avc = \angle awb = 1 / L$, line 473
  (and Type 5 in the table on line 483) states that
  $$d(x, u) = d(x, v) = d(x, w) = L - \frac{1}{4\sqrt{3}} + o(1),$$
  and lines 547–548 evaluate the longest 7-vertex noncrossing tour length as
  $6L - 3.5 + \frac{3}{4\sqrt{3}} + o(1)$. Because $x$ is the centroid of the unit-side
  equilateral triangle $abc$, $d(x, b) = \frac{1}{\sqrt{3}}$ and $\angle xbc = 30^\circ$, so the
  projection of $x - b$ onto the limiting ray from $b$ toward $u$ has length
  $\frac{1}{\sqrt{3}}\cos 30^\circ = \frac{1}{2}$ rather than $\frac{1}{4\sqrt{3}}$. Thus
  $$d(x, u) = d(x, v) = d(x, w) = L - \frac{1}{2} + o(1)$$
  (matching Type 4). The conclusion of Theorem 3.1 remains valid: the longest
  7-vertex noncrossing tour has length $6L - 4 + \frac{1}{\sqrt{3}} + o(1) < 6L - 3 + o(1) =
  \ell(T)$ for sufficiently large $L$.
- **Lean witness and repair**: `Papers.arxiv_2302_11264.counterexample_dist_center_far`
  (`Papers/arxiv_2302_11264/PotentialCounterexample.lean`) proves that at $L = 100$,
  `dist (cePt 0) (cePt 4) < 100 - 1 / (4 * Real.sqrt 3)`, and establishes the two-sided
  asymptotic bound `L - 1 / 2 ≤ dist (cePt 0) (ceU L) ≤ (L - 1 / 2) + 1 / (L - 1 / 2)` for all
  `1 / 2 < L`.

---

### 2. Vertical Strip Width in $C_6$ When $\alpha \nmid n$

- **Source location**: `main.tex`, Section 3 (`Average Case`, proof
  of Theorem 3.3, lines 863–866, `arXiv:2302.11264v3`).
- **Note**: The proof partitions the central rectangle $C_6 = [c, 1 - c] \times [c, 1]$ into
  $k = \lfloor n / \alpha \rfloor$ vertical strips of width $\alpha \cdot \frac{1 - 2c}{n}$. When
  $\alpha$ does not divide $n$, $k \cdot \left(\alpha \cdot \frac{1 - 2c}{n}\right) < 1 - 2c$, so
  the $k$ strips cover only $\bigl[c,\, c + k\alpha\frac{1 - 2c}{n}\bigr] \times [c, 1]$ and leave a
  positive-area right-hand strip of $C_6$ uncovered.
- **Lean witness and repair**: `Papers.arxiv_2302_11264.counterexample_strip_width_gap`
  (`Papers/arxiv_2302_11264/PotentialCounterexample.lean`) verifies that for $n = 15$,
  $\alpha = 10$, $c = 1 / 10$, and $k = \lfloor 15 / 10 \rfloor = 1$, strips of width
  $\alpha(1 - 2c)/n = 8 / 15$ cover only $[1 / 10, 19 / 30] \times [1 / 10, 1]$ and leave the
  sub-rectangle $[19 / 30, 9 / 10] \times [1 / 10, 1] \subseteq C_6$ uncovered with area $6 / 25$,
  while defining the strip width as $(1 - 2c) / k$ partitions $C_6$ completely for every $k \ge 1$
  and $0 < c < 1 / 2$.

---

### 3. Conditioning on $|C_i \cap X| \ge 31$ ($i \in \{1, \dots, 5\}$) for Small $n$

- **Source location**: `main.tex`, Section 3 (`Average Case`, proof
  of Theorem 3.3, lines 869–886 and 921–955, `arXiv:2302.11264v3`).
- **Note**: The proof conditions on the event that each of the five boundary rectangles
  $C_1, \dots, C_5$ contains at least $31$ points, and then bounds the expected strip contribution
  $\mathbb{E}[\ell(P_{S_i}) \mid |S_i \cap X| \ge 2] \cdot \mathbb{P}(|S_i \cap X| \ge 2)$ using
  the unconditional binomial distribution of $|S_i \cap X|$. For small $n$ (such as $n \le 155$),
  placing at least $31$ points in each of the five pairwise-disjoint interior regions
  $C_1^\circ, \dots, C_5^\circ$ accounts for all $5 \times 31 = 155$ points, forcing $C_6 \cap X =
  \emptyset$. For general $n \ge 10000$, decomposing the product measure $\lambda_2^{\otimes n}$
  into its exact area-weighted mixture over all cell-assignment maps $\kappa \in \{0, \dots, 5 + k
  - 1\}^n$ avoids conditional-probability distortion and yields `theorem_averagecase` directly.
- **Lean witness and repair**: `Papers.arxiv_2302_11264.counterexample_conditioning_n155`
  (`Papers/arxiv_2302_11264/PotentialCounterexample.lean`) proves that for $n = 155$ and
  $c = 1 / 10$, having at least $31$ points in each of the five disjoint open interior boxes
  $C_1^\circ, \dots, C_5^\circ$ forces $|C_6 \cap X| = 0$; `Papers.arxiv_2302_11264.theorem_averagecase`
  (`Papers/arxiv_2302_11264/AverageCase.lean`) proves the unconditional $\Omega(\sqrt{n})$
  expectation lower bound for all $n \ge 10000$.

---

### 4. Exterior Endpoints in Rectangular Path Extension (Lemma 3)

- **Source location**: `main.tex`, Section 3 (`Average Case`, Lemma 3, lines 644–681,
  `arXiv:2302.11264v3`).
- **Note**: The statement of Lemma 3 allows the extending endpoints $y_A \in S_A \subseteq A$ and
  $y_C \in S_C \subseteq C$ to lie anywhere in the closed rectangles $A$ and $C$ (where $A$ and $C$
  share distinct edges of $B$ and may meet at a corner), whereas line 678 of the proof invokes the
  fact that *"the endpoints of $e$ and $f$ lie outside of $B$"*. Without requiring $y_A \in A
  \setminus B$ and $y_C \in C \setminus B$, $A$ and $C$ can meet at a shared corner $y \in A \cap
  C$ and choosing $y_A = y_C = y$ violates simple-path injectivity even when $x_A \ne x_C$ and
  $S_B \subseteq B$. Requiring `yA ∈ (Φ '' A) \ (Φ '' B)` and `yC ∈ (Φ '' C) \ (Φ '' B)` matches
  the proof's exterior-endpoint assumption while holding for all points `z` in closed `Φ '' B` and
  arbitrary Euclidean orientation `Φ`.
- **Lean witness and repair**: `Papers.arxiv_2302_11264.counterexample_path_extension_boundary`
  (`Papers/arxiv_2302_11264/AverageCaseLemmas.lean`) witnesses the shared-corner degeneracy on
  $B = [0, 1]^2$, $A = [-1, 0] \times [0, 1]$, $C = [0, 1] \times [1, 2]$;
  `Papers.arxiv_2302_11264.lemma_path_extension` proves the full permutation-preserving
  (`τ j.castSucc.succ = (σ j).castSucc.succ`) extension across arbitrarily oriented closed
  rectangles `Φ '' B` with `yA ∈ (Φ '' A) \ (Φ '' B)` and `yC ∈ (Φ '' C) \ (Φ '' B)`.

## Source & Attribution

- **Title**: *Approximation Ineffectiveness of a Tour-Untangling Heuristic*
- **Author(s)**: Bodo Manthey, Jesse van Rhijn
- **Copyright**: Copyright © 2023 Bodo Manthey, Jesse van Rhijn (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2302.11264 (`arXiv:2302.11264v3`); arXiv cs.DS (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical content (`arXiv:2302.11264v3`)**: All mathematical definitions,
  observations, lemmas, propositions, and theorems in `main.tex`
  (Sections 1.1, 2, and 3; Sections 4 and 5 consist solely of numerical simulations and
  qualitative discussion with no formal mathematical statements) are formalized and proved in
  Lean 4:
  - **Section 1.1 (Definitions and Notation)**: noncrossing planar Hamiltonian tours (X-opt local
    optima), worst-case X-opt length (`worstXOptLength`), optimal tour length (`optimalTourLength`),
    approximation ratio (`xOptApproxRatio`), and boundary-edge niceness (`isNiceForRect`) for
    axis-aligned rectangles.
  - **Section 2 (Worst Case)**: the $\Omega(n)$ worst-case approximation ratio lower bound
    $\frac{n}{2}(1 - \epsilon)$ for even $n \ge 4$ (`theorem_worstcase`), the odd-$n$ variant
    $\frac{n - 1}{2}(1 - \epsilon)$ for odd $n \ge 3$ (`remark_worstcase_odd`), and the general
    metric TSP $n / 2$ upper bound (`metric_tsp_tour_ratio_le_half_card`,
    `xOptApproxRatio_le_half_card`).
  - **Section 3 (Average Case)**: the 7-point non-monotonicity counterexample showing that adding
    a point can strictly decrease the maximum length among all noncrossing tours
    (`theorem_counterexample`), the six preliminary geometric and probabilistic lemmas
    (`lemma_nonempty`, `observation_intersection`, `lemma_hamiltonian_path`,
    `lemma_path_extension`, `lemma_nice`, `lemma_uniform_expect`), and the average-case
    $\Omega(\sqrt{n})$ lower bound on $\mathbb{E}[\mathrm{worstXOpt}(X) / \mathrm{OPT}(X)]$ for
    $n \ge 10000$ i.i.d. uniform points in $[0, 1]^2$ (`theorem_averagecase`).

## Module Overview

### Paper Modules (`Papers/arxiv_2302_11264/`)

| Module | Paper Section (`main.tex`) | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2302_11264/Defs.lean` | Section 1.1 (lines 184–216) | `isXOptLocalOptimum`, `worstXOptLength`, `optimalTourLength`, `xOptApproxRatio`, `rectClosestPoint`, `isNiceForRect` |
| `Papers/arxiv_2302_11264/WorstCase.lean` | Section 2 (lines 280–354) | `theorem_worstcase` (Theorem 2.1), `remark_worstcase_odd`, `metric_tsp_tour_ratio_le_half_card`, `xOptApproxRatio_le_half_card` |
| `Papers/arxiv_2302_11264/PotentialCounterexample.lean` | Section 3 (lines 452–553) | `theorem_counterexample` (Theorem 3.1), `counterexample_dist_center_far`, `counterexample_strip_width_gap`, `counterexample_conditioning_n155` |
| `Papers/arxiv_2302_11264/AverageCaseLemmas.lean` | Section 3 (lines 576–752) | `lemma_nonempty`, `observation_intersection`, `lemma_hamiltonian_path`, `lemma_path_extension`, `counterexample_path_extension_boundary`, `isNiceForRect_comp_symm_iff`, `lemma_nice`, `lemma_uniform_expect` |
| `Papers/arxiv_2302_11264/AverageCase.lean` | Section 3 (lines 841–958) | `theorem_averagecase` (Theorem 3.3) |

### Supporting Library Modules (`PaperLib/`)

- `PaperLib.Geometry.Euclidean.NoncrossingTour.Basic`: planar segment noncrossing predicates,
  linear separation criteria, $2$-opt uncrossing and strict length reduction, Borel measurability
  of noncrossing tours, existence of noncrossing Hamiltonian paths with fixed endpoints, and
  axis-aligned rectangles with boundary-edge distances and unique-nearest-point niceness.
- `PaperLib.Geometry.Euclidean.NoncrossingTour.PathExtension`: weak half-plane separation,
  full-edge adjacency of axis-aligned rectangles, noncrossing path extension across distinct
  boundary edges, ordered vertical-strip paths, and block-tour gluing.
- `PaperLib.Probability.StochasticGeometry.EuclideanTour.RectangleNice`: uniform Borel
  probability measures on axis-aligned rectangles, the $6 / n$ boundary-edge niceness failure
  bound, and finite-partition mixture decompositions of `EuclideanSpace.unitCubeMeasure 2`.
- `PaperLib.Probability.StochasticGeometry.EuclideanTour.Serpentine`: deterministic
  boustrophedon strip-serpentine $O(\sqrt{n})$ unit-square TSP upper bound, binomial
  region-hitting lower-tail Chernoff bounds, independent uniform spacing expectation, and
  almost-sure general position in $[0, 1]^2$.

See `## Formalization Notes` for mathematical notes on four proof discrepancies in Section 3 of
`arXiv:2302.11264v3` together with their Lean counterexamples and amended statements.
