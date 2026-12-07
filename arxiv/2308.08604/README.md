# A Study of $v$-Number for Some Monomial Ideals (`arXiv:2308.08604v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Prativa Biswas and Mousumi Mandal, *"A study of $v$-number for some monomial
ideals"* (`arXiv:2308.08604v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

The notes below record statement discrepancies identified in the compiled LaTeX source
(`main.tex`, `arXiv:2308.08604v1`) during formalization, together
with compiling Lean 4 counterexamples and sharp amended statements in `namespace
Papers.arxiv_2308_08604`.

### 1. Section 3, Remark 3.2 (Alternative Optimal Stable Set for $P_{4t+1}$)

- **Source location**: `main.tex`, Remark 3.2 (lines 611–617,
  `arXiv:2308.08604v1`).
- **Note**: For $n = 4t + 1$, Remark 3.2 states that $A_n = \{x_2, x_6, \dots, x_{4t-2}\}$
  is an alternative stable set corresponding to $v(P_n)$ (i.e. $A_n \in \mathcal{A}_{P_n}$ with
  $|A_n| = t$). While $A_1 = \emptyset \in \mathcal{A}_{P_1}$ for $t = 0$, for every $t \ge 1$
  ($n \ge 5$) the open neighbor set $N_{P_n}(A_n) = \{x_1, x_3, x_5, \dots, x_{4t-1}\}$ omits
  both endpoints of the terminal edge $\{x_{4t}, x_{4t+1}\}$ and therefore is not a vertex cover of
  $P_n$.
- **Counterexample (`Papers.arxiv_2308_08604.PathAndCycle`)**:
  `pathGraphAltWitness_not_mem_graphVSet` proves that for every $n \ge 5$ with $n \equiv 1 \pmod 4$,
  `pathGraphAltWitness n ∉ graphVSet (SimpleGraph.pathGraph n)`.
- **Amended statement (`Papers.arxiv_2308_08604.PathAndCycle`)**:
  `pathGraphAltWitness_mem_graphVSet` proves that `pathGraphAltWitness n ∈ graphVSet
  (SimpleGraph.pathGraph n)` whenever $n \not\equiv 1 \pmod 4$ (with cardinality `⌊n / 4⌋` for
  $n \equiv 0, 1 \pmod 4$ and `⌊n / 4⌋ + 1` for $n \equiv 2, 3 \pmod 4$ by
  `ncard_pathGraphAltWitness`).

### 2. Section 3, Proposition 3.7 ($1$-Clique Sum of a Cycle and a Path)

- **Source location**: `main.tex`, Proposition 3.7
  (lines 707–764, `arXiv:2308.08604v1`).
- **Note**: Proposition 3.7 states that if $H$ is a $1$-clique sum of a cycle $C_n$ and a
  path $P_m$, then $v(C_n) + v(P_{m-2}) - 1 \le v(H) \le v(C_n) + v(P_{m-2})$, without specifying
  which vertex of $P_m$ is identified with the cycle vertex. The proof immediately assumes the
  gluing vertex is an endpoint of $P_m$ by labeling $V(P_m) = \{x_1, t_2, \dots, t_m\}$ along the
  path. When the gluing takes place at an interior vertex of $P_m$, the upper bound can fail:
  joining $C_3$ and $P_7$ at the middle vertex $x_4$ of $P_7$ yields a graph $H$ with $v(H) = 3$,
  whereas $v(C_3) + v(P_5) = 1 + 1 = 2$.
- **Counterexample (`Papers.arxiv_2308_08604.CliqueSumAndJoin`)**:
  `vNumber_oneCliqueSum_cycleThree_pathSeven_interior` proves
  `graphVNumber (oneCliqueSum (SimpleGraph.cycleGraph 3) (SimpleGraph.pathGraph 7) ⟨0, _⟩ ⟨3, _⟩) = 3`.
- **Amended statement (`Papers.arxiv_2308_08604.CliqueSumAndJoin`)**:
  `vNumber_oneCliqueSum_cycle_path` (and `vNumber_oneCliqueSum_cycle_path_edgeIdeal`) proves
  $v(C_n) + v(P_{m-2}) - 1 \le v(H) \le v(C_n) + v(P_{m-2})$ for all $n \ge 3$ and $m \ge 2$ when
  $H$ is the $1$-clique sum of $C_n$ and $P_m$ joined at an endpoint of $P_m$.

### 3. Section 3, Theorem 3.10 (Complete Join of Two Graphs)

- **Source location**: `main.tex`, Theorem 3.10 (lines 830–843, `arXiv:2308.08604v1`).
- **Note**: Theorem 3.10 states $v(D_1 * D_2) = \min\{v(D_1), v(D_2)\}$ for the join of two
  graphs $D_1$ and $D_2$, omitting the hypothesis that $D_1$ and $D_2$ each contain at least one
  edge ($D_1 \neq \perp$ and $D_2 \neq \perp$). The proof uses that $N_{D_1}(A)$ is nonempty (which
  holds when $E(D_1) \neq \emptyset$) and that any $B \in \mathcal{A}_{D_1 * D_2}$ is nonempty. If
  $D_1 = K_1$ is the edgeless graph on one vertex and $D_2 = K_2$, then $v(D_1) = 0$ (witnessed by
  $A = \emptyset \in \mathcal{A}_{K_1}$), $v(D_2) = 1$, and $D_1 * D_2 \cong K_3$ has
  $v(D_1 * D_2) = 1 \neq 0 = \min\{v(D_1), v(D_2)\}$.
- **Counterexample (`Papers.arxiv_2308_08604.CliqueSumAndJoin`)**:
  `vNumber_join_edgeless_counterexample` proves
  `graphVNumber ((⊥ : SimpleGraph (Fin 1)).join (⊤ : SimpleGraph (Fin 2))) = 1` and
  `min (graphVNumber (⊥ : SimpleGraph (Fin 1))) (graphVNumber (⊤ : SimpleGraph (Fin 2))) = 0`.
- **Amended statement (`Papers.arxiv_2308_08604.CliqueSumAndJoin`)**:
  `vNumber_join` (and `vNumber_join_edgeIdeal`) proves
  $v(D_1 * D_2) = \min\{v(D_1), v(D_2)\}$ for all finite non-edgeless simple graphs $D_1 \neq \perp$
  and $D_2 \neq \perp$.

### 4. Section 4, Proposition 4.20 (Regularity–$v$-Number Gap in One Variable)

- **Source location**: `main.tex`, Section 1 (line 268) and
  Proposition 4.20 (lines 1110–1117, `arXiv:2308.08604v1`).
- **Note**: Section 1 defines $S = K[x_1, x_2, \dots, x_t]$ without restricting $t \ge 2$,
  and Proposition 4.20 states without a variable-count hypothesis that for any positive integer $n$
  there exists an $\mathfrak{m}$-primary monomial ideal $I \subset S$ such that
  $\mathrm{reg}(S / I) - v(I) = n$. The proof on line 1116 constructs
  $I = \langle x_i^{a_i} \mid 1 \le i \le t \rangle + \langle x_1^{a_1 - u} x_2^{a_2 - (u + n)} \rangle$,
  which requires at least two distinct variables $x_1, x_2$. For $t = 1$ ($S = K[x_1]$, and
  likewise $t = 0$), every $\mathfrak{m}$-primary monomial ideal $I = \langle x_1^a \rangle$
  ($a \ge 1$) satisfies $\mathrm{reg}(S / I) = a - 1 = v(I)$, so
  $\mathrm{reg}(S / I) - v(I) = 0 \neq n$ for all $n > 0$.
- **Counterexample (`Papers.arxiv_2308_08604.Regularity`)**:
  `castelnuovoMumfordReg_eq_vNumber_of_isMPrimary_fin_one` proves that every $\mathfrak{m}$-primary
  monomial ideal $I$ in `MvPolynomial (Fin 1) K` satisfies $\mathrm{reg}(S / I) = v(I)$ (with
  explicit non-vacuity witness `isMPrimaryMonomialIdeal_span_X_pow_fin_one` for
  $\langle x_0^a \rangle$, $a > 0$), and
  `not_exists_mPrimary_castelnuovoMumfordReg_sub_vNumber_eq_fin_one` (together with
  `not_exists_mPrimary_castelnuovoMumfordReg_int_sub_vNumber_eq_fin_one`) proves that no such ideal
  exists in `MvPolynomial (Fin 1) K` for any $n > 0$.
- **Amended statement (`Papers.arxiv_2308_08604.Regularity`)**:
  `exists_mPrimary_castelnuovoMumfordReg_sub_vNumber_eq` and
  `exists_mPrimary_castelnuovoMumfordReg_int_sub_vNumber_eq` prove that for all $t \ge 2$ and
  $n > 0$, `regVNumberGapIdeal K t n` is an $\mathfrak{m}$-primary monomial ideal realizing
  $\mathrm{reg}(S / I) - v(I) = n$, and `exists_mPrimary_castelnuovoMumfordReg_sub_vNumber_eq_iff`
  shows that such an ideal exists in `MvPolynomial (Fin t) K` if and only if $t \ge 2$.

## Source & Attribution

- **Title**: *A study of $v$-number for some monomial ideals*
- **Author(s)**: Prativa Biswas, Mousumi Mandal
- **Copyright**: Copyright © 2023 Prativa Biswas, Mousumi Mandal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.08604 (`arXiv:2308.08604v1`); arXiv math.AC (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Boundaries

- **Carriers and generality**: All declarations live inside `namespace Papers.arxiv_2308_08604`
  and operate directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers
  (`MvPolynomial`, `Ideal.associatedPrimes`, `Hypergraph`, `SimpleGraph`, `Matrix`, and
  `TauCeti.castelnuovoMumfordReg`) over fields `K` and finite vertex sets `V`.
- **Scoped items**:
  - Definitions 2.5 ($r$-clique sum) and 2.6 (multi-factor join $G_1 * \cdots * G_r$) are
    formalized in the binary cases (`oneCliqueSum` for $r = 1$ and `SimpleGraph.join` for $r = 2$)
    that appear in the results of Section 3.
  - Remark 4.17 (a literature observation citing Ficarra–Sgroi Corollary 4.6 and Theorem 4.4 for
    edge ideals with linear resolution) is not separately formalized; Example 4.18 on $P_5$ is
    formalized directly (`vNumber_pathGraph_five_edgeIdeal_pow`).
- **Formalization notes**: Four statement discrepancies in `arXiv:2308.08604v1` (Remark 3.2 for
  $n = 4t + 1 \ge 5$, Proposition 3.7 without an endpoint hypothesis on $P_m$, Theorem 3.10
  without non-edgeless hypotheses on $D_1, D_2$, and Proposition 4.20 in $t = 1$ variable without
  $t \ge 2$) are documented with compiling Lean counterexamples and sharp amended statements in
  `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section | Compiled TeX Items | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| §1–§2 Preliminaries | §1 (`v(I)`, `v_P(I)`), Def. 2.1, Prop. 2.10, Prop. 2.11 | `Papers.arxiv_2308_08604.Basic` | `vNumberAt`, `vNumber`, `minGenDegree`, `IsMPrimaryMonomialIdeal`, `colon_singleton_monomial_eq_span_minimal`, `minGenDegree_sub_one_le_vNumberAt`, `vNumber_le_vNumber_colon_add_deg` |
| §2 Combinatorial $v$-Number | Defs. 2.2, 2.7, 2.8, Thm. 2.9 | `Papers.arxiv_2308_08604.Combinatorial` | `IsClutter`, `clutterVSet`, `clutterVNumber`, `graphVSet`, `graphVNumber`, `vNumber_hypergraph_edgeIdeal_eq_clutterVNumber`, `vNumber_simpleGraph_edgeIdeal_eq_graphVNumber` |
| §3 Paths & Cycles | Thm. 3.1, Rem. 3.2, Lem. 3.3, Prop. 3.4 | `Papers.arxiv_2308_08604.PathAndCycle` | `pathGraphWitness`, `vNumber_pathGraph`, `pathGraphAltWitness_mem_graphVSet`, `pathGraphAltWitness_not_mem_graphVSet`, `not_both_endpoints_mem_of_optimal_pathGraph`, `vNumber_cycleGraph` |
| §3 $1$-Clique Sums (Examples) | Def. 2.5 ($r = 1$), Ex. 3.5, Ex. 3.6 | `Papers.arxiv_2308_08604.CliqueSum` | `oneCliqueSum`, `oneCliqueSumCommIso`, `vNumber_oneCliqueSum_example34`, `vNumber_oneCliqueSum_example35` |
| §3 Clique Sums & Joins | Def. 2.6 ($r = 2$), Prop. 3.7, Cor. 3.8, Prop. 3.9, Thm. 3.10 | `Papers.arxiv_2308_08604.CliqueSumAndJoin` | `vNumber_oneCliqueSum_cycle_path`, `vNumber_oneCliqueSum_cycleThree_pathSeven_interior`, `vNumber_oneCliqueSum_cycle_path_eq`, `vNumber_oneCliqueSum_cycle_cycle`, `vNumber_join`, `vNumber_join_edgeless_counterexample` |
| §4.1 $\mathfrak{m}$-Primary Ideals | $\mathcal{M}$, Thm. 4.1, Cor. 4.2, Prop. 4.3, Cor. 4.4, Prop. 4.5 | `Papers.arxiv_2308_08604.MPrimaryIdeals` | `mPrimaryMatrixSet`, `vNumber_eq_sInf_trace_sub_card`, `vNumber_eq_sInf_matrixTrace_sub_card`, `vNumber_bivariate_mPrimary`, `vNumber_le_sum_purePowers_sub_card`, `eq_purePowerIdeal_iff_vNumber_eq`, `exists_vNumber_le_vNumber_pow` |
| §4.2 Powers of Monomial Ideals | Prop. 4.6, Thm. 4.7, Cor. 4.9, Prop. 4.10, Ex. 4.11, Lem. 4.12, Prop. 4.13 | `Papers.arxiv_2308_08604.IdealPowers` | `vNumber_pow_eq_vNumber_colon_add_deg`, `exists_vNumber_pow_le_linear`, `vNumber_le_vNumber_colon_homogeneous_add_deg`, `vNumber_pow_eq_linear_of_colon`, `vNumber_pow_eq_of_vNumber_eq_minGenDegree_sub_one`, `vNumber_bivariateMidIdeal_pow`, `colon_purePowerIdeal_pow`, `vNumber_purePowerIdeal_pow` |
| §4.2 Powers of Edge Ideals | Ex. 4.8, Rem. 4.14, Prop. 4.15, Cor. 4.16, Ex. 4.18 | `Papers.arxiv_2308_08604.EdgeIdealPowers` | `vNumber_trivariateCounterexampleIdeal_sq_ne`, `vNumber_bot`, `vNumber_edgeIdeal_pow_le`, `vNumber_edgeIdeal_pow_eq_of_vNumber_eq_one`, `vNumber_cycleGraph_five_edgeIdeal_pow`, `vNumber_pathGraph_five_edgeIdeal_pow` |
| §4.3 Regularity | Def. 2.12, Thm. 4.19, Prop. 4.20 | `Papers.arxiv_2308_08604.Regularity` | `vNumber_le_castelnuovoMumfordReg`, `exists_castelnuovoMumfordReg_eq_coe_of_isMPrimary`, `castelnuovoMumfordReg_eq_vNumber_of_isMPrimary_fin_one`, `isMPrimaryMonomialIdeal_span_X_pow_fin_one`, `not_exists_mPrimary_castelnuovoMumfordReg_sub_vNumber_eq_fin_one`, `exists_mPrimary_castelnuovoMumfordReg_sub_vNumber_eq`, `exists_mPrimary_castelnuovoMumfordReg_sub_vNumber_eq_iff` |
| Umbrella | All formalized results | `Papers.arxiv_2308_08604` | Publicly re-exports all nine submodules |
