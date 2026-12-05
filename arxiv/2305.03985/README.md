# Minimum-Membership Geometric Set Cover, Revisited (`arXiv:2305.03985`)

Lean 4 (`v4.36.0`) formalization of Sayan Bandyapadhyay, William Lochet, Saket Saurabh, and Jie Xue,
*"Minimum-Membership Geometric Set Cover, Revisited"* (`arXiv:2305.03985`), carried out in
`namespace Papers.arxiv_2305_03985` strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

## Scope

This formalization proves unconditionally under standard Lean axioms:

- **Theorem 1.2** (`Papers.arxiv_2305_03985.thm_square`): Polynomial-time `648`-approximation
  algorithm running in `O((|S| + |S'| + |Q| + 1)^6)` steps for generalized MMGSC with axis-parallel
  unit squares (Section 2: Lemma 2.1, Facts 2.2–2.5, Lemma 2.6, multiplicative weights LP solver,
  and one-corner greedy rounding).
- **Theorem 1.3** (`Papers.arxiv_2305_03985.thm_half`): Polynomial-time approximation scheme
  (PTAS) running in `n^{O(1/ε)}` steps achieving a `(1 + ε)`-approximation for generalized MMGSC
  with halfplanes (Section 3: Facts 3.1–3.4, Lemma 3.5, exact `n^{O(opt)}` decision/optimization
  algorithms, Definition 3.6, Lemma 3.7 local search, and Lemma 3.8 additive-2 guarantee).
- **Lemma 4.1 & Theorem 4.2** (`Papers.arxiv_2305_03985.lem_decomp`,
  `Papers.arxiv_2305_03985.thm_reduction`): Grid-decomposition reduction from minimum-ply
  geometric set cover (MPGSC) to minimum-size geometric set cover for similarly sized fat objects
  in `ℝ^d`, together with fatness verifications for unit and similarly sized squares and disks
  (`unitSquares_isFat`, `similarlySizedSquares_isFat`, `unitDisks_isFat`,
  `similarlySizedDisks_isFat`).
- **Theorem 1.4 (unit and similarly sized squares)**
  (`Papers.arxiv_2305_03985.thm_ply_unitSquares`,
  `Papers.arxiv_2305_03985.thm_ply_similarlySizedSquares`): Self-contained, unconditional
  `O(n log⁴ n)` (`Õ(n)`) constant-approximation algorithms for MPGSC with unit squares and
  similarly sized axis-parallel squares. For unit and similarly sized disks (cited at
  `main.tex:897` via Agarwal–Pan 2014 and Chan–He 2020), we formalize the reduction
  `thm_reduction` and fat-object properties `unitDisks_isFat` and `similarlySizedDisks_isFat`
  without introducing external axioms (see `## Formalization Notes`).

All step-counted algorithms use `Cslib.Algorithms.Lean.TimeM` and comparison-based sorting via
`Cslib.Algorithms.Lean.TimeM.mergeSort`.

## Source & Attribution

- **Title**: *Minimum-Membership Geometric Set Cover, Revisited*
- **Author(s)**: Sayan Bandyapadhyay, William Lochet, Saket Saurabh, Jie Xue
- **Copyright**: Copyright © 2023 Sayan Bandyapadhyay, William Lochet, Saket Saurabh, Jie Xue (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.03985 (`arXiv:2305.03985`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalized Results

Every compiled definition, fact, lemma, and theorem of `main.tex`
(lines 1–920) maps as follows (all declarations live in `namespace Papers.arxiv_2305_03985`):

| Source Item (`main.tex`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| Definition 1.1 (`main.tex:140-143`, generalized MMGSC) | `IsSetCover`, `pointMemb`, `memb`, `mmgscOpt` | `Defs.lean` |
| Theorem 1.2 (`\label{thm-square}`, `main.tex:145-147`) | `thm_square`, `mmgscUnitSquaresAlg_spec`, `mmgscUnitSquaresAlg_time_le` | `UnitSquaresMain.lean` |
| Theorem 1.3 (`\label{thm-half}`, `main.tex:153-155, 848`) | `thm_half` | `HalfplanePTAS.lean` |
| Theorem 1.4 (`\ply*`, `main.tex:171-173, 893-899`, squares) | `thm_ply_unitSquares`, `thm_ply_similarlySizedSquares`, `axisSquaresCellAlg_spec` | `NearLinearSquares.lean` |
| Theorem 1.4 (`\ply*`, `main.tex:171-173, 893-899`, disks reduction) | `thm_reduction`, `unitDisks_isFat`, `similarlySizedDisks_isFat` | `MPGSC.lean` |
| Lemma 2.1 (`\label{lem-grid}`, `main.tex:223-236`) | `lem_grid` | `UnitSquares.lean` |
| Fact 2.2 (`main.tex:264-273`, LP lower bound) | `fact_lp_le_opt` | `UnitSquares.lean` |
| Fact 2.3 (`main.tex:283-290`, 4-corner quarter coverage) | `fact_corner_quarter` | `UnitSquares.lean` |
| Fact 2.4 (`\label{fact-nogap}`, `main.tex:316-355`) | `fact_nogap`, `fact_nogap_minSize` | `UnitSquares.lean` |
| Fact 2.5 (`\label{fact-sqgeo}`, `main.tex:357-368`) | `fact_sqgeo` | `UnitSquares.lean` |
| Lemma 2.6 (`main.tex:375-423`, one-corner additive 2) | `lem_onecorner_add_two`, `lem_onecorner_add_two_corner` | `UnitSquares.lean` |
| Section 2.4 (LP solver & rounding, `main.tex:429-448`) | `oneCornerGreedy_spec`, `mwuSearchM_spec`, `mmgscUnitSquaresCellAlg_spec` | `UnitSquaresGreedy.lean`, `UnitSquaresMWU.lean`, `UnitSquaresMain.lean` |
| Fact 3.1 (`\label{fact-2propR}`, `main.tex:465-491`) | `fact_2propR`, `fact_2propR_i`, `fact_2propR_ii`, `fact_2propR_inter_counterexample` | `HalfplaneGeometry.lean` |
| Fact 3.2 (`\label{fact-2propH}`, `main.tex:493-533`) | `fact_2propH`, `fact_2propH_i`, `fact_2propH_ii` | `HalfplaneGeometry.lean` |
| Fact 3.3 (`\label{fact-regular}`, `main.tex:546-565`) | `fact_regular` | `HalfplanePolygon.lean` |
| Fact 3.4 (`main.tex:592-608`, consecutive polygon edges) | `HCompatiblePolygon.fact_consecutive_edges` | `HalfplanePolygonConverse.lean` |
| Lemma 3.5 (`\label{lem-shortcycle}`, `main.tex:651-697`) | `lem_shortcycle` | `HalfplaneExact.lean` |
| Section 3.1 exact algorithms (`main.tex:700-703`) | `halfplaneExactDecisionAlg_spec`, `halfplaneMinSizeCoverAlg_spec`, `halfplaneExactAlg_spec` | `HalfplaneExactAlgs.lean` |
| Definition 3.6 (`main.tex:714-717`, `k`-expandable / `k`-stable) | `Prec`, `Preceq`, `IsKExpandable`, `IsKStable` | `HalfplaneLocalSearch.lean` |
| Lemma 3.7 (`\label{lem-localsearch}`, `main.tex:723-756`) | `lem_localsearch` | `HalfplaneLocalSearch.lean` |
| Lemma 3.8 (`\label{lem-adderr}`, `main.tex:760-819`) | `lem_adderr`, `lem_adderr_pointwise`, `lem_adderr_card_counterexample` | `HalfplanePTAS.lean` |
| Lemma 4.1 (`\label{lem-decomp}`, `main.tex:859-874`) | `lem_decomp` | `MPGSC.lean` |
| Theorem 4.2 (`\label{thm-reduction}`, `main.tex:879-888`) | `thm_reduction`, `gridMpgscAlg_spec` | `MPGSC.lean` |
| Non-degenerate joint-hypothesis witnesses | `witness_thm_square`, `witness_thm_half`, `witness_lem_decomp`, `witness_thm_reduction_disks`, `witness_thm_ply_unitSquares`, `witness_thm_ply_similarlySizedSquares` | `Witnesses.lean` |

## Module Overview

- `Papers/arxiv_2305_03985.lean` — Top-level umbrella re-exporting all 21 submodules.
- `Defs.lean` — Points, set cover, membership, ply, `UnitSquare`, `AxisSquare`, `Disk`,
  `Halfplane`, `IsFatObjectClass`, and step-counted `TimeM` list/sorting utilities wrapping
  `Cslib.Algorithms.Lean.TimeM.mergeSort`.
- `UnitSquares.lean`, `UnitSquaresGreedy.lean`, `UnitSquaresMWU.lean`, `UnitSquaresMain.lean` —
  Grid decomposition, LP relaxation, one-corner rounding, multiplicative weights LP solver, and
  Theorem 1.2 (`thm_square`).
- `HalfplaneAngles.lean`, `HalfplaneGeometry.lean`, `HalfplaneHelly.lean`,
  `HalfplanePolygon.lean`, `HalfplaneCycleDP.lean`, `HalfplanePolygonConverse.lean`,
  `HalfplaneExact.lean`, `HalfplaneExactAlgs.lean`, `HalfplaneLocalSearch.lean`,
  `HalfplanePTAS.lean` — Angular geometry, Facts 3.1–3.4, Helly check, cycle DP, Lemma 3.5, exact
  `n^{O(opt)}` algorithms, local search (Lemma 3.7), additive-2 bound (Lemma 3.8), and Theorem 1.3
  (`thm_half`).
- `MPGSC.lean` — Lemma 4.1 (`lem_decomp`), `d`-dimensional fat-object grid reduction Theorem 4.2
  (`thm_reduction`), and fatness verifications for unit and similarly sized squares and disks.
- `DomSweep.lean`, `YoungLP.lean`, `DomMinCover.lean`, `NearLinearSquares.lean` — 1D segment-tree
  dominance sweep (`O(N log N)`), Young's multiplicative-weights covering-LP solver
  (`O(log³ N * B_mv)`), exact 1-corner dominance-cover sweep (`O(N log N)`), and unconditional
  `O(n log⁴ n)` MPGSC algorithms for unit and similarly sized squares (Theorem 1.4).
- `Witnesses.lean` — Concrete non-degenerate witnesses instantiating Theorems 1.2, 1.3, 1.4
  (squares), Lemma 4.1, and Theorem 4.2 (disks).

## Formalization Notes

1. **Union vs. intersection in halfplane redundancy (`main.tex:460`, `arXiv:2305.03985`)**:
   In the preliminary definitions of Section 3 (`main.tex:460`), a halfplane $H \in \mathcal{R}$
   is printed as redundant if $\bigcap \mathcal{R} = \bigcap (\mathcal{R} \setminus \{H\})$,
   whereas the subsequent proofs of Fact 3.1 (`main.tex:465-491`) and Section 3 use
   union-redundancy $\bigcup \mathcal{R} = \bigcup (\mathcal{R} \setminus \{H\})$. Under the
   literal intersection wording, Fact 3.1(i) does not hold: for
   $\mathcal{R} = \{x \ge 0,\, y \ge 0,\, x + y \ge 1\}$, no halfplane is intersection-redundant
   and $\bigcup \mathcal{R} \ne \mathbb{R}^2$, yet replacing $x + y \ge 1$ with $x + y \ge 2$
   preserves $\bigcup \mathcal{R}$. This counterexample is formalized in
   `Papers.arxiv_2305_03985.fact_2propR_inter_counterexample` (`HalfplaneGeometry.lean`), while
   `IsRedundant`, `fact_2propR`, and all downstream theorems use the intended union definition.

2. **Membership vs. cardinality in Lemma 3.8 (`main.tex:761, 837-842`, `arXiv:2305.03985`)**:
   The statement of Lemma 3.8 (`\label{lem-adderr}`, `main.tex:761`) and its recall in Section 3.3
   (`main.tex:837-842`) print $|\mathcal{Z}| \le \mathsf{opt}(S, S', \mathcal{H}) + 2$, whereas
   the proof (`main.tex:763-819`) bounds the membership of each point $p \in S'$ by
   $\mathsf{opt}(S, S', \mathcal{H}) + 2$, i.e.,
   $\mathsf{memb}(S', \mathcal{Z}) \le \mathsf{opt}(S, S', \mathcal{H}) + 2$. Under the literal
   cardinality inequality, four points $(\pm 2, 0), (0, \pm 2)$ covered by four pairwise-disjoint
   halfplanes $x \ge 1, x \le -1, y \ge 1, y \le -1$ satisfy $\bigcup \mathcal{H} \ne \mathbb{R}^2$,
   form a $1$-stable minimum-size set cover $\mathcal{Z} = \mathcal{H}$ with
   $\mathsf{opt}(S, S, \mathcal{H}) = 1$, and have $|\mathcal{Z}| = 4 > 1 + 2$. This
   counterexample is formalized in `Papers.arxiv_2305_03985.lem_adderr_card_counterexample`
   (`HalfplanePTAS.lean`), while `lem_adderr`, `lem_adderr_pointwise`, and `thm_half` establish
   the intended membership bound and PTAS.

3. **Comparison-based grid bucketing in Theorem 4.2 (`main.tex:879-888`, `arXiv:2305.03985`)**:
   The step-counted grid reduction `Papers.arxiv_2305_03985.thm_reduction` groups points and
   objects by grid cell deterministically via `Cslib.Algorithms.Lean.TimeM.mergeSort` rather than
   RAM hashing, yielding time bound $O(T(n) + n \log n)$. Whenever $T(n) = \Omega(n \log n)$ (in
   particular for all $\widetilde{O}(n)$ geometric set-cover algorithms), this coincides with
   $O(T(n))$.

4. **Disk instances of Theorem 1.4 (`main.tex:171-173, 893-899`, `arXiv:2305.03985`)**:
   For unit squares and similarly sized axis-parallel squares, `thm_ply_unitSquares` and
   `thm_ply_similarlySizedSquares` (`NearLinearSquares.lean`) prove Theorem 1.4 unconditionally
   in $O(n \log^4 n) = \widetilde{O}(n)$ steps under standard Lean axioms by formalizing a 2D
   dominance-sweep oracle, Young's covering-LP algorithm, and an exact 1-corner dominance-cover
   sweep. For unit disks and similarly sized disks, the proof at `main.tex:897` invokes external
   $\widetilde{O}(n)$ constant-approximation algorithms for minimum-size disk set cover
   (Agarwal–Pan 2014; Chan–He 2020) relying on 2D/3D shallow cuttings and dynamic lower envelopes.
   To keep this formalization strictly under standard Lean axioms with no external axioms, we
   prove the reduction `thm_reduction` and verify fatness of unit and similarly sized disks
   (`unitDisks_isFat`, `similarlySizedDisks_isFat`, instantiated in `witness_thm_reduction_disks`),
   so any future formalization of an $\widetilde{O}(n)$ minimum-size disk set-cover algorithm
   plugs directly into `thm_reduction`.
