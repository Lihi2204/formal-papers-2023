# Integer Linear Programming Formulations for Triple and Quadruple Roman Domination Problems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2305.00730v1` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record statement discrepancies identified in the compiled LaTeX source
`ws-dmaa.tex` of `arXiv:2305.00730v1` (*Integer Linear Programming Formulations for Triple and
Quadruple Roman Domination Problems* by Sanath Kumar Vengaldas, Adarsh Reddy Muthyala,
Bharath Chaitanya Konkati, and P. Venkata Subba Reddy), together with compiling Lean 4
counterexamples on finite connected simple graphs and amended statements in
`namespace Papers.arxiv_2305_00730`.

---

### 1. Active Closed Neighborhood Display in Section 1 (`ws-dmaa.tex:86–95`, `arXiv:2305.00730v1`)

- **Source location**: Section 1, lines 86–95 of `ws-dmaa.tex` in
  `arXiv:2305.00730v1`.
- **Note**: In the definition of a general $[k]$-Roman dominating function ($k$RDF), the
  displayed formulas read
  $$h(AN[u]) \ge |AN(u)| + k, \quad AN(u) = \{z : z \in N(u) \text{ and } f(v) \ne 0\}, \quad AN[u] = AN(u) \cap \{u\}.$$
  Because every simple graph $G$ is irreflexive ($u \notin N(u)$), the intersection
  $AN(u) \cap \{u\}$ is always empty, making $\sum_{z \in AN(u) \cap \{u\}} f(z) = 0 < |AN(u)| + k$
  for every $k \ge 1$ whenever $f(u) \le k$. Consequently, under the literal intersection every
  $[k]$-Roman dominating function with $k \ge 1$ is forced to be identically $k + 1$. Consistent
  with line 71 ($N[v] = N(v) \cup \{v\}$) and the cited definition of Abdollahzadeh Ahangar et al.
  (2021), the intended active open and closed neighborhoods are
  $AN(u) = \{z \in N(u) \mid f(z) \ne 0\}$ and $AN[u] = AN(u) \cup \{u\}$, with condition
  $f(AN[u]) \ge |AN(u)| + k$, which recovers Roman, double Roman, triple Roman, and quadruple
  Roman domination for $k = 1, 2, 3, 4$.
- **Lean witness and amended definition**:
  - `Papers.arxiv_2305_00730.literalActiveIntersectionFinset_eq_empty` and
    `Papers.arxiv_2305_00730.eq_succ_of_isLiteralKRomanDominatingFunction` in
    `Papers/arxiv_2305_00730/DominationDefs.lean` prove $AN(u) \cap \{u\} = \emptyset$ and that
    every literal $k$RDF with $k \ge 1$ satisfies $f(u) = k + 1$ for all $u$.
  - On connected $K_3$ (`connected_top_fin_three`), `isKRomanDominatingFunction_k3FourZeroZero`
    and `not_isLiteralKRomanDominatingFunction_k3FourZeroZero` in
    `Papers/arxiv_2305_00730/LiteralILPErrata.lean` show $(4, 0, 0)$ is a valid $[3]$-RDF that
    fails the literal $AN(u) \cap \{u\}$ condition.
  - `activeClosedNeighborFinset` and `IsKRomanDominatingFunction` in
    `Papers/arxiv_2305_00730/DominationDefs.lean` formalize $AN[u] = AN(u) \cup \{u\}$, and
    `isKRomanDominatingFunction_{one,two,three,four}_iff` (in `DominationDefs.lean` and
    `RomanVariants.lean`) verify exact equivalence with Roman, double Roman, triple Roman, and
    quadruple Roman domination.

---

### 2. Fractional Cross-Term Aggregation and Missing Two-Label-$3$ Support in Constraints (1b), (2b), and (3b) (`ws-dmaa.tex:170, 215, 285`, `arXiv:2305.00730v1`)

- **Source location**: Section 2.1 (, eq. (1b), line 170), Section 2.2
  (, eq. (2b), line 215), and Section 2.3 (, eq. (3b), line 285) of
  `ws-dmaa.tex` in `arXiv:2305.00730v1`.
- **Note**: For a vertex $v$ with $f(v) = 0$, the 3RDF condition requires at least one
  neighbor of label $4$ ($\sum_{u \in N(v)} s_u \ge 1$), or at least three neighbors of label $2$
  ($\sum_{u \in N(v)} q_u \ge 3$), or two distinct neighbors $u, w$ with $f(u) \ge 2$ and
  $f(w) = 3$. In equations (1b), (2b), and (3b), these clauses are summed into the single
  rational inequality
  $$p_v + q_v + r_v + s_v + \sum_{u \in N(v)} s_u + \frac{1}{3} \sum_{u \in N(v)} q_u + \frac{1}{2}(t_v + x_v) \ge 1.$$
  This single rational sum exhibits both false positives and false negatives, and alters the
  optimal objective value:
  1. When $f(v) = 0$ and $v$ has exactly two neighbors of label $2$ and no neighbors of label $3$
     or $4$, we have $\sum_{u \in N(v)} q_u = 2$ and $t_v = 1, x_v = 0$, so
     $\frac{1}{3}(2) + \frac{1}{2}(1 + 0) = \frac{7}{6} \ge 1$, satisfying literal (1b)/(2b) even
     though $v$ fails the 3RDF condition. On the 6-vertex connected Hajós graph $S_3$, placing
     label $2$ on the inner triangle and $0$ on the three outer vertices is literally M3RDP-1 and
     M3RDP-2 feasible with objective value $6 < 7 = \gamma_{3R}(S_3)$.
  2. Conversely, when $f(v) = 0$ and $v$ has two neighbors of label $3$ and no neighbors of label
     $2$ or $4$, the 3RDF condition at $v$ holds (two distinct neighbors $u, w$ with
     $f(u) = 3 \ge 2$ and $f(w) = 3$), yet $t_v = 0$ and $x_v = 1$, giving
     $0 + 0 + \frac{1}{2}(0 + 1) = \frac{1}{2} < 1$ and violating literal (1b)/(2b).
- **Lean counterexamples and amended formulation**:
  - On connected $K_3$ (`connected_top_fin_three`),
    `isLiteralM3RDP1Feasible_k3Counterexample220`, `isLiteralM3RDP2Feasible_k3Counterexample220`,
    and `not_isTripleRomanDominatingFunction_k3Counterexample220` in
    `Papers/arxiv_2305_00730/LiteralILPErrata.lean` prove that $f = (2, 2, 0)$ satisfies literal
    M3RDP-1 and M3RDP-2 while failing to be a 3RDF.
  - Conversely, `isTripleRomanDominatingFunction_k3Counterexample330`,
    `not_isLiteralM3RDP1Feasible_k3Counterexample330`, and
    `not_isLiteralM3RDP2Feasible_k3Counterexample330` prove that $f = (3, 3, 0)$ is a valid
    label-$1$-free 3RDF on $K_3$ violating literal (1b)/(2b).
  - On the connected 6-vertex Hajós graph $S_3$ (`hajosGraph`, `hajosGraph_connected`),
    `tripleRomanDominationNumber_hajosGraph` proves $\gamma_{3R}(S_3) = 7$, while
    `literalM3RDP1Opt_hajosGraph_lt` and `literalM3RDP2Opt_hajosGraph_lt` prove that the optimal
    objective values of literal M3RDP-1 and M3RDP-2 are at most $6 < 7$.
  - `IsM3RDP1Feasible` and `IsM3RDP2Feasible` in `Papers/arxiv_2305_00730/TripleRoman.lean`
    formalize the repaired integer constraints — shown in `isM3RDP1Feasible_iff_linear` and
    `isM3RDP2Feasible_iff_linear` to be identically equivalent to the pure integer linear
    inequality $3(p_v + q_v + r_v + s_v) + \sum_{u \in N(v)} (q_u + 2 r_u + 3 s_u) \ge 3$ — and
    `m3rdp1Opt_eq_tripleRomanDominationNumber`, `m3rdp2Opt_eq_tripleRomanDominationNumber`, and
    `m3rdp1Opt_eq_m3rdp2Opt` establish **Theorem 1** for every finite simple graph $G$.

---

### 3. Reversed Inequality Sign in Constraint (3c) of M3RDP-3 (`ws-dmaa.tex:289–290`, `arXiv:2305.00730v1`)

- **Source location**: Section 2.3 (, eq. (3c), lines 289–290) and Theorem 2
  (lines 299–318) of `ws-dmaa.tex` in `arXiv:2305.00730v1`.
- **Note**: The text preceding M3RDP-3 states (`ws-dmaa.tex:277`): *"Further optimising the
  above ILP formulation M3RDP-2 we can remove constraint (2d)."* However, in printing equation
  (3c), the inequality direction from (2c) ($\sum_{u \in N(v)} (q_u + r_u + s_u) \ge q_v$) is
  reversed to
  $$\sum_{u \in N(v)} (q_u + r_u + s_u) \le q_v.$$
  Under the literal $\le q_v$ constraint, on connected $K_3$ no feasible M3RDP-3 assignment exists,
  contradicting the inclusion $S_2 \subseteq S_3$ used in the proof of Theorem 2
  (`ws-dmaa.tex:308`).
- **Lean counterexample and amended theorem**:
  - `not_exists_isLiteralM3RDP3Feasible_k3` in `Papers/arxiv_2305_00730/LiteralILPErrata.lean`
    proves that under literal $\le q_v$ in (3c), no feasible M3RDP-3 assignment exists on
    connected $K_3$.
  - `IsM3RDP3Feasible` (proved equivalent to pure integer linear constraints in
    `isM3RDP3Feasible_iff_linear`) restores $\ge q_v$ in (3c) while omitting (2d), and
    `IsM3RDP2Feasible.isM3RDP3Feasible` ($S_2 \subseteq S_3$),
    `isM3RDP2Feasible_of_isM3RDP3Feasible_eq_opt`, `m3rdp2Opt_eq_m3rdp3Opt`, and
    `m3rdp3Opt_eq_tripleRomanDominationNumber` in `Papers/arxiv_2305_00730/TripleRoman.lean`
    establish **Theorem 2** for every finite simple graph $G$.

---

### 4. Fractional Cross-Term Aggregation in Constraints (4b), (4c), (5b), and (6b) (`ws-dmaa.tex:412–417, 450–451, 515–517`, `arXiv:2305.00730v1`)

- **Source location**: Section 3.1 (, eqs. (4b)–(4c), lines 412–417), Section 3.2
  (, eq. (5b), lines 450–451), and Section 3.3 (, eq. (6b),
  lines 515–517) of `ws-dmaa.tex` in `arXiv:2305.00730v1`.
- **Note**: Analogously to (1b)/(2b)/(3b) in Section 2, equations (4b), (5b), and (6b) sum
  fractional threshold ratios
  $$\frac{1}{2}(x_v + z_v) + \frac{1}{2}(z_v + y_v) + \frac{1}{2}(a_v + y_v) + \frac{1}{2}\sum_{u \in N(v)} s_u + \frac{1}{2}\sum_{u \in N(v)} r_u + \frac{1}{4}\sum_{u \in N(v)} q_u$$
  into a single rational inequality (and similarly in (4c)):
  1. When $f(v) = 0$ and $v$ has a single neighbor of label $4$ ($z_v = 1$,
     $\sum_{u \in N(v)} s_u = 1$), the terms $\frac{1}{2} z_v + \frac{1}{2} z_v + \frac{1}{2} \sum s_u$
     already contribute $\frac{3}{2} \ge 1$, making $(4, 0, 0)$ feasible for literal M4RDP-1,
     M4RDP-2, and M4RDP-3 on connected $K_3$ with objective value $4 < 5 = \gamma_{4R}(K_3)$.
  2. When $f(v) = 0$ and $v$ has three neighbors of label $2$ and no neighbors of label $\ge 3$,
     we have $\sum_{u \in N(v)} q_u = 3$, $x_v = 1$, and $a_v = 1$, contributing
     $\frac{1}{2} + \frac{1}{2} + \frac{3}{4} = \frac{7}{4} \ge 1$ even though a label-$0$ vertex
     with only label-$2$ neighbors requires at least four label-$2$ neighbors under a 4RDF.
  3. In constraint (4c) (`ws-dmaa.tex:417`), when $f(v) = 1$ and $v$ has only a single neighbor of
     label $3$ ($y_v = 1$, $\sum_{u \in N(v)} r_u = 1$), the terms
     $\frac{1}{2} y_v + \frac{1}{2} \sum r_u = 1 \ge p_v$ satisfy literal (4c) even though a
     label-$1$ vertex with a label-$3$ neighbor requires an additional neighbor of label $\ge 2$.
- **Lean counterexamples and amended theorems**:
  - On connected $K_3$ (`connected_top_fin_three`), `isLiteralM4RDP1Feasible_k3Counterexample400`,
    `isLiteralM4RDP2Feasible_k3Counterexample400`, `isLiteralM4RDP3Feasible_k3Counterexample400`,
    `not_isQuadrupleRomanDominatingFunction_k3Counterexample400`, and
    `literalM4RDP{1,2,3}Opt_top_fin_three_lt` in `Papers/arxiv_2305_00730/LiteralILPErrata.lean`
    prove that $(4, 0, 0)$ is literally feasible for M4RDP-1, M4RDP-2, and M4RDP-3 while failing to
    be a 4RDF, yielding literal optimal values at most $4 < 5 = \gamma_{4R}(K_3)$.
  - On the connected path $P_3$ (`p3Graph`, `p3Graph_connected`),
    `isLiteralM4RDP1Feasible_p3Counterexample132` and
    `not_isQuadrupleRomanDominatingFunction_p3Counterexample132` show that $(1, 3, 2)$ satisfies
    all literal constraints of M4RDP-1 (via fractional leakage in (4c)) while failing to be a
    4RDF.
  - On connected $K_4$ (`connected_top_fin_four`), `isLiteralM4RDP2Feasible_counterexampleK4Vars`
    and `not_isQuadrupleRomanDominatingFunction_counterexampleK4Vars` show that $(2, 2, 2, 0)$
    satisfies literal M4RDP-2 while failing to be a 4RDF.
  - `IsM4RDP1Feasible`, `IsM4RDP2Feasible`, and `IsM4RDP3Feasible` in
    `Papers/arxiv_2305_00730/QuadrupleRoman.lean` formalize the repaired integer formulations —
    proved equivalent to pure integer linear constraints in `isM4RDP{1,2,3}Feasible_iff_linear` —
    and `m4rdp1Opt_eq_quadrupleRomanDominationNumber`,
    `m4rdp2Opt_eq_quadrupleRomanDominationNumber`, `m4rdp1Opt_eq_m4rdp2Opt`,
    `m4rdp2Opt_eq_m4rdp3Opt`, and `m4rdp3Opt_eq_quadrupleRomanDominationNumber` establish
    **Theorem 3** and the Section 3.3 M4RDP-3 equivalence for every finite simple graph $G$.

## Source & Attribution

- **Title**: *Integer Linear Programming Formulations for Triple and Quadruple Roman Domination Problems*
- **Author(s)**: Sanath Kumar Vengaldas, Adarsh Reddy Muthyala, Bharath Chaitanya Konkati, P. Venkata Subba Reddy
- **Copyright**: Copyright © 2023 Sanath Kumar Vengaldas, Adarsh Reddy Muthyala, Bharath Chaitanya Konkati, P. Venkata Subba Reddy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.00730 (`arXiv:2305.00730v1`); arXiv cs.DM (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This directory formalizes the mathematical definitions, lemmas, and theorems in Sections 1–3 of
`arXiv:2305.00730v1` on canonical `SimpleGraph V` carriers under standard Lean axioms:

- **Section 1**: Dominating functions and domination number $\gamma(G)$ (bridged
  to `SimpleGraph.IsDominatingSet` and `SimpleGraph.dominationNumber`), Roman dominating functions
  and Roman domination number $\gamma_R(G)$ (with $\gamma(G) \le \gamma_R(G) \le 2\gamma(G)$),
  double Roman dominating functions and $\gamma_{dR}(G)$, triple Roman dominating functions (3RDF)
  and $\gamma_{3R}(G)$, quadruple Roman dominating functions (4RDF) and $\gamma_{4R}(G)$, and
  general $[k]$-Roman dominating functions ($k$RDF) and $\gamma_{[kR]}(G)$, together with exact
  identifications $\gamma_{[kR]}(G) = \gamma_R(G), \gamma_{dR}(G), \gamma_{3R}(G), \gamma_{4R}(G)$
  for $k = 1, 2, 3, 4$.
- **Section 2 (–)**: Integer linear programming formulations M3RDP-1,
  M3RDP-2, and M3RDP-3 for the minimum triple Roman domination problem (proved equivalent to pure
  integer linear inequalities), **Lemma 1** (absence of adjacent vertices with labels $1$ and $4$
  in any optimal $\gamma_{3R}$-function), **Theorem 1** (elimination of label $1$ via
  closed-neighborhood label rearrangements and equivalence of M3RDP-1 and M3RDP-2), and
  **Theorem 2** (equivalence of M3RDP-2 and M3RDP-3 upon removing the per-vertex
  mutual-exclusivity constraint $q_v + r_v + s_v \le 1$, including the proof that every optimal
  M3RDP-3 solution lies in $S_2$).
- **Section 3 (–)**: Integer linear programming formulations M4RDP-1,
  M4RDP-2, and M4RDP-3 for the minimum quadruple Roman domination problem (proved equivalent to
  pure integer linear inequalities), **Lemma 2** (absence of adjacent vertices with labels $1$ and
  $5$ in any optimal $\gamma_{4R}$-function), **Theorem 3** (elimination of label $1$ via
  closed-neighborhood label rearrangements and equivalence of M4RDP-1 and M4RDP-2), and the
  **Section 3.3 M4RDP-3 equivalence theorem** (equivalence of M4RDP-2 and M4RDP-3 upon removing
  $q_v + r_v + s_v + t_v \le 1$).
- **Section 4**: Empirical solver timings from IBM CPLEX 22.1 on random
  Erdős–Rényi graphs; this section contains benchmark tables and no mathematical statements.

Where the literal single-sum rational inequalities printed in constraints (1b)/(2b)/(3b), (3c), and
(4b)/(4c)/(5b)/(6b) exhibit cross-term fractional leakage, missing two-label-$3$ support, or a
reversed inequality sign, we formalize both the repaired integer linear formulations (for which
Theorems 1–3 and Section 3.3 hold on every finite simple graph) and the literal rational
formulations together with compiling counterexamples on finite connected simple graphs ($K_3$,
$K_4$, $P_3$, and the 6-vertex Hajós graph $S_3$) documented in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 (, `ws-dmaa.tex:66–99`) | `Papers/arxiv_2305_00730/DominationDefs.lean` | `labelingWeight`, `neighborCountEq`, `neighborCountGe`, `oneCount`, `IsDominatingFunction`, `isDominatingFunction_iff_isDominatingSet`, `sInf_labelingWeight_isDominatingFunction_eq_dominationNumber`, `IsRomanDominatingFunction`, `romanDominationNumber`, `dominationNumber_le_romanDominationNumber`, `romanDominationNumber_le_two_mul_dominationNumber`, `IsDoubleRomanDominatingFunction`, `doubleRomanDominationNumber`, `activeNeighborFinset`, `activeClosedNeighborFinset`, `literalActiveIntersectionFinset_eq_empty`, `IsLiteralKRomanDominatingFunction`, `eq_succ_of_isLiteralKRomanDominatingFunction`, `IsKRomanDominatingFunction`, `kRomanDominationNumber`, `isKRomanDominatingFunction_one_iff`, `kRomanDominationNumber_one`, `isKRomanDominatingFunction_two_iff`, `kRomanDominationNumber_two` |
| Section 1 (, `ws-dmaa.tex:79–97`) & Rearrangements | `Papers/arxiv_2305_00730/RomanVariants.lean` | `IsTripleRomanDominatingFunction`, `isTripleRomanDominatingFunction_iff_exists_neighbors`, `isKRomanDominatingFunction_three_iff`, `tripleRomanDominationNumber`, `kRomanDominationNumber_three`, `IsMinTripleRomanDominatingFunction`, `IsQuadrupleRomanDominatingFunction`, `isQuadrupleRomanDominatingFunction_iff_exists_neighbors`, `isKRomanDominatingFunction_four_iff`, `quadrupleRomanDominationNumber`, `kRomanDominationNumber_four`, `IsMinQuadrupleRomanDominatingFunction`, `replaceOneWithZero`, `shiftOneToNeighbor` |
| Section 2 (–, `ws-dmaa.tex:105–319`) | `Papers/arxiv_2305_00730/TripleRoman.lean` | `isTripleRomanDominatingFunction_replaceOneWithZero_of_adj_four`, `no_adj_one_four_of_isMinTripleRomanDominatingFunction` (**Lemma 1**), `exists_no_one_isTripleRomanDominatingFunction_le`, `exists_no_one_isMinTripleRomanDominatingFunction`, `tripleRomanDominationNumber_eq_sInf_no_one`, `M3RDP1Vars`, `M3RDP2Vars`, `IsM3RDP1Feasible`, `IsM3RDP2Feasible`, `IsM3RDP3Feasible`, `isM3RDP1Feasible_iff_linear`, `isM3RDP2Feasible_iff_linear`, `isM3RDP3Feasible_iff_linear`, `m3rdp1Opt_eq_tripleRomanDominationNumber`, `m3rdp2Opt_eq_tripleRomanDominationNumber`, `m3rdp1Opt_eq_m3rdp2Opt` (**Theorem 1**), `IsM3RDP2Feasible.isM3RDP3Feasible`, `five_le_vertexWeight_and_le_nine_of_two_le_sum`, `isM3RDP2Feasible_projectToS2`, `objective_projectToS2_le`, `objective_projectToS2_lt_of_exists_two_le_sum`, `isM3RDP2Feasible_of_isM3RDP3Feasible_eq_opt`, `m3rdp2Opt_eq_m3rdp3Opt` (**Theorem 2**), `m3rdp3Opt_eq_tripleRomanDominationNumber`, `tripleRomanDominationNumber_top_fin_three` |
| Section 3 (–, `ws-dmaa.tex:323–531`) | `Papers/arxiv_2305_00730/QuadrupleRoman.lean` | `isQuadrupleRomanDominatingFunction_replaceOneWithZero_of_adj_five`, `no_adj_one_five_of_isMinQuadrupleRomanDominatingFunction` (**Lemma 2**), `exists_no_one_isQuadrupleRomanDominatingFunction_le`, `exists_no_one_isMinQuadrupleRomanDominatingFunction`, `quadrupleRomanDominationNumber_eq_sInf_no_one`, `M4RDP1Vars`, `M4RDP2Vars`, `IsM4RDP1Feasible`, `IsM4RDP2Feasible`, `IsM4RDP3Feasible`, `isM4RDP1Feasible_iff_linear`, `isM4RDP2Feasible_iff_linear`, `isM4RDP3Feasible_iff_linear`, `m4rdp1Opt_eq_quadrupleRomanDominationNumber`, `m4rdp2Opt_eq_quadrupleRomanDominationNumber`, `m4rdp1Opt_eq_m4rdp2Opt` (**Theorem 3**), `IsM4RDP2Feasible.isM4RDP3Feasible`, `five_le_vertexWeight_of_two_le_sum`, `isM4RDP2Feasible_projectToS2`, `M4RDP2Vars.objective_projectToS2_le`, `m4rdp2Opt_eq_m4rdp3Opt`, `m4rdp3Opt_eq_quadrupleRomanDominationNumber`, `quadrupleRomanDominationNumber_complete_fin_three`, `quadrupleRomanDominationNumber_complete_fin_four` |
| Literal Rational ILPs & Connected-Graph Formalization notes Witnesses | `Papers/arxiv_2305_00730/LiteralILPErrata.lean` | `IsLiteralM3RDP1Feasible`, `IsLiteralM3RDP2Feasible`, `IsLiteralM3RDP3Feasible`, `literalM3RDP1Opt_hajosGraph_lt`, `literalM3RDP2Opt_hajosGraph_lt`, `not_exists_isLiteralM3RDP3Feasible_k3`, `IsLiteralM4RDP1Feasible`, `IsLiteralM4RDP2Feasible`, `IsLiteralM4RDP3Feasible`, `literalM4RDP1Opt_top_fin_three_lt`, `literalM4RDP2Opt_top_fin_three_lt`, `literalM4RDP3Opt_top_fin_three_lt`, `isLiteralM4RDP1Feasible_p3Counterexample132`, `not_isQuadrupleRomanDominatingFunction_p3Counterexample132`, `isLiteralM4RDP2Feasible_counterexampleK4Vars`, `not_isQuadrupleRomanDominatingFunction_counterexampleK4Vars` |
